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
private def s27873 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3473789) (lf 111057922768934) (lf 548875)) (node (lf 3825639449) (lf 8855193846986918133790) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 738678858970333196) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554793) (lf 127552744914956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 783720897659125804) (lf 9224471026222716846154) (lf 1269787)) (node (lf 12819325111) (lf 8855401018067335692328) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 137449758998550) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099197104318) (lf 16509747222) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 98967590600869) (lf 1144034160575987779) (lf 98967590600869) (lf 98967590600869)) (node (lf 99135754527527676485861384) (lf 9371900848231422787630) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 1107983375673507890) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 134155988795496) (lf 3227941) (lf 3227941))) (node (node (lf 7583703087) (lf 8855256894083166552088) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 8855365009061525962828) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 163848) (lf 16577896691) (lf 16577896691)) (node (lf 3342675) (lf 1126007667169984534) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42334217805837) (lf 900799095143686160) (lf 9076680887656518287410) (lf 42334217805837)) (node (lf 4094124059) (lf 9371765731446508404766) (lf 4094124059) (lf 4094124059)) (node (lf 67626072694811) (lf 1318950) (lf 67626072694811) (lf 67626072694811)) (node (lf 1702429936633724986) (lf 7453223273088327909388) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 119857371906203) (lf 927837185984978990) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564857) (lf 9297978762848117375020) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 88521021685786) (lf 761945) (lf 761945)) (node (lf 3252619) (lf 111061680865316) (lf 3252619) (lf 3252619))) (node (node (lf 128104984289445) (lf 9371630615761105649680) (lf 128104984289445) (lf 128104984289445)) (node (lf 129207314784459) (lf 8855392017465150701620) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 1157540566511796298) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309867) (lf 134148203397140) (lf 3309867) (lf 3309867))) (node (node (lf 16174686353) (lf 9297870667660967264284) (lf 16174686353) (lf 16174686353)) (node (lf 133055538430163) (lf 9371927887421373104206) (lf 133055538430163) (lf 133055538430163)) (node (lf 1675407239156768852) (lf 2550300680) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3539297) (lf 882790193923670042) (lf 3539297) (lf 3539297)))) (node (node (node (lf 82209907429036952849055752) (lf 1080947480969371672) (lf 9076707919149887209540) (lf 82209907429036952849055752)) (node (lf 1126004373065261234) (lf 8855419026968287068190) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 120410684874907) (lf 17248927854) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372076526007534436538) (lf 9002920912068589207564) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 990895282853224588) (lf 1116992771199623222) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 614467) (lf 8855392013067104190508) (lf 614467) (lf 614467)) (node (lf 1712289) (lf 90170758889508) (lf 1712289) (lf 1712289)) (node (lf 3244301) (lf 16509747238) (lf 3244301) (lf 3244301))) (node (node (lf 1417261) (lf 6346382606463792283672) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 9298276005921082507318) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735787) (lf 1157560358258262098) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375425) (lf 1044942872669356052) (lf 3375425) (lf 3375425))) (node (node (lf 64325255864341) (lf 8855247889082935050268) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 9372063002007264231514) (lf 134705007206597) (lf 134705007206597)) (node (lf 9150688575524852891828) (lf 115454224154632) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3285391) (lf 801730896981180452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 47832447049751) (lf 783713201077731358) (lf 8560235117180634153034) (lf 47832447049751)) (node (lf 12685107373) (lf 8855256902879259574312) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 141302814277652) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609606779068) (lf 884756) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270367) (lf 1080976068271767619) (lf 270367) (lf 270367)) (node (lf 125358554316997) (lf 7600896323561772761134) (lf 125358554316997) (lf 125358554316997)) (node (lf 1099005867796758692) (lf 141303216980006) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424537) (lf 135253084520516) (lf 3424537) (lf 3424537))) (node (node (lf 846773498580074636) (lf 9371657641756916432920) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131406606491851) (lf 9298239979323086733370) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372022478413690945710) (lf 135250735710316) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3539273) (lf 945846087204503574) (lf 3539273) (lf 3539273))) (node (node (lf 1499191) (lf 7600977378459460927516) (lf 1499191) (lf 1499191)) (node (lf 135804653068499) (lf 97867339808776) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310323415) (lf 1126010965704917000) (lf 140204310323415) (lf 140204310323415)) (node (lf 3309943) (lf 8781596025174830497828) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 40134926016521) (lf 3383707) (lf 1126010965704917030) (lf 40134926016521)) (node (lf 8120639513) (lf 6715398556030482104350) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 909815644810723340) (lf 14564368537) (lf 14564368537)) (node (lf 136905641238713) (lf 135249326424076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 32437539397643) (lf 918828887084392492) (lf 9076843034835289964626) (lf 32437539397643)) (node (lf 12819292335) (lf 9150666016837537234984) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 88521021112346) (lf 14967070935) (lf 14967070935)) (node (lf 1056893) (lf 97866870046746) (lf 1056893) (lf 1056893))) (node (node (lf 30239724216359) (lf 1135043453861691459) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077641) (lf 9371927869829187059758) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803241) (lf 909834887673495620) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 16375513196) (lf 3162407) (lf 3162407))) (node (node (lf 3288670225) (lf 9371864807339775852568) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 8855419052257054507084) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 311304) (lf 16846348531) (lf 16846348531)) (node (lf 3424599) (lf 1071967769371164694) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112711552966797) (lf 981863889644314640) (lf 8781560004074392862770) (lf 112711552966797)) (node (lf 4228341787) (lf 8855274911780210950174) (lf 4228341787) (lf 4228341787)) (node (lf 138003542139091) (lf 13154656324) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067229371) (lf 909804095509151756) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1286173) (lf 1116988373153112110) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 8855337969871575646252) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 1157559254988521498) (lf 1827033) (lf 1827033)) (node (lf 3318163) (lf 130852890460196) (lf 3318163) (lf 3318163))) (node (node (lf 127555161366692) (lf 6862900443329807499280) (lf 127555161366692) (lf 127555161366692)) (node (lf 128656686547147) (lf 9297996782744185028662) (lf 128656686547147) (lf 128656686547147)) (node (lf 1639378441600868428) (lf 141300801044554) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3359023) (lf 945846087204503572) (lf 3359023) (lf 3359023))) (node (node (lf 168229171806259) (lf 6862945485923151052828) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158341) (lf 9372081009808703979598) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 134148203380744) (lf 139104664576213) (lf 139104664576213)) (node (lf 3260771) (lf 7748434236359582302234) (lf 3260771) (lf 3260771)))) (node (node (node (lf 114361021759633) (lf 711654507528044572) (lf 8781596042767016542276) (lf 114361021759633)) (node (lf 1126004372998078618) (lf 9372026940224896368670) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8191345281055680184474) (lf 17248993398) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019293) (lf 8781596011980690964492) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52231030431771) (lf 981886979388497978) (lf 52231030431771) (lf 52231030431771)) (node (lf 11953868503918762827842) (lf 9298122878036193493036) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1925349) (lf 1098968479837356068) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 127555295051826) (lf 3457297) (lf 3457297))) (node (node (lf 4094009357) (lf 6862891440528599253016) (lf 4094009357) (lf 4094009357)) (node (lf 121509793800333) (lf 8043699252721969889338) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735759) (lf 1071984265468428392) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506497) (lf 1044946171204288532) (lf 3506497) (lf 3506497))) (node (node (lf 101716973740197) (lf 9371765730346996776988) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070630109380) (lf 10805583892) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827109511255) (lf 1098976173398310920) (lf 69827109511255) (lf 69827109511255)) (node (lf 3457393) (lf 7453367401470543560740) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1252047979033116695) (lf 1080950779504255006) (lf 9076743951245441122378) (lf 1252047979033116695)) (node (lf 12685058205) (lf 7600959370658021179432) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 134151224066068) (lf 16980353243) (lf 16980353243)) (node (lf 69827243663455) (lf 16778215444) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1319071) (lf 1080977167783411779) (lf 1319071) (lf 1319071)) (node (lf 1761481) (lf 9297996778346138517550) (lf 1761481) (lf 1761481)) (node (lf 16577847527) (lf 137449758998566) (lf 16577847527) (lf 16577847527)) (node (lf 3277083) (lf 13556875338) (lf 3277083) (lf 3277083))) (node (node (lf 7449468967) (lf 7895963151853741735960) (lf 7449468967) (lf 7449468967)) (node (lf 7583965263) (lf 9298077857433082495048) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946225) (lf 1099009161767583854) (lf 62129856946225) (lf 62129856946225)) (node (lf 3342667) (lf 115454224154646) (lf 3342667) (lf 3342667))) (node (node (lf 65424633159703) (lf 8043735265026314502172) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 141302814277640) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 1098993765584617480) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 3424633) (lf 1044932977064558630) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 106507) (lf 3506559) (lf 1108000964973576230) (lf 106507)) (node (lf 16711622839) (lf 6715425577628246376478) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978131) (lf 1098966829160628236) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445854496202495295672) (lf 76968364261388) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50029859659787) (lf 1116987273641484332) (lf 1108000964973789266) (lf 50029859659787)) (node (lf 17114325167) (lf 7527055302971760164908) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 882794047985975322) (lf 14967038159) (lf 14967038159)) (node (lf 2105597) (lf 10335649818) (lf 2105597) (lf 2105597))) (node (node (lf 161631833538599) (lf 6198790635077291409424) (lf 161631833538599) (lf 161631833538599)) (node (lf 1044953874766045380) (lf 9372062977818008420398) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9150666052579048063144) (lf 141300398391364) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326247) (lf 137454926381166) (lf 3326247) (lf 3326247))) (node (node (lf 11879702697) (lf 9372080980121890029592) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157712302146) (lf 9298239989218691383372) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16846315699) (lf 14093533192) (lf 16846315699) (lf 16846315699)) (node (lf 3539291) (lf 115455969345558) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112161730035853) (lf 1143993478645571600) (lf 8560235103986494619698) (lf 112161730035853)) (node (lf 67623924949019) (lf 8043681222930297585694) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139035) (lf 17248632906) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578791643) (lf 7748515293456293724172) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 51129237069837) (lf 1080962874132160564) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 7896125292435443646508) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 90170758316068) (lf 1810649) (lf 1810649)) (node (lf 3449251) (lf 11945787430) (lf 3449251) (lf 3449251))) (node (node (lf 3959808045) (lf 8043618164838932889616) (lf 3959808045) (lf 3959808045)) (node (lf 59928551710789) (lf 9371864823832450269238) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 1157559258209747018) (lf 1957999) (lf 1957999)) (node (lf 3227955) (lf 127550328455188) (lf 3227955) (lf 3227955))) (node (node (lf 102266796671155) (lf 6862963500321660567580) (lf 102266796671155) (lf 102266796671155)) (node (lf 102762974726248130400632900) (lf 9298276022413756923988) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641074869) (lf 135247849242632) (lf 136905641074869) (lf 136905641074869)) (node (lf 3211625) (lf 9076680874462378754074) (lf 3211625) (lf 3211625)))) (node (node (node (lf 46732801155093) (lf 819740898585133084) (lf 1071964470836559940) (lf 46732801155093)) (node (lf 4094124061) (lf 9297933724652820332584) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 90170758299668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 180244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10551960982613844549654) (lf 1144016568389754938) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 117111747322053) (lf 9298239971626505338924) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1157562554194542628) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 135251876560946) (lf 3277077) (lf 3277077))) (node (node (lf 90673421238059478307602444) (lf 9371648634557661675544) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 9371873833230728282170) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 1108013062487457896) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195205) (lf 1071972167417741332) (lf 3195205) (lf 3195205))) (node (node (lf 134702591025317) (lf 7822257242551085383708) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 137449759055994) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684415537923154006) (lf 1107993268392067080) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3178869) (lf 8560199067492894195748) (lf 3178869) (lf 3178869)))) (node (node (node (lf 48929945346057) (lf 900812289283219496) (lf 9003056054142271029322) (lf 48929945346057)) (node (lf 16980091037) (lf 8855355982071061905448) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 97867339808790) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634747966) (lf 11945787414) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 1080980466318344259) (lf 1351717) (lf 1351717)) (node (lf 1892567) (lf 9371846805035894243374) (lf 1892567) (lf 1892567)) (node (lf 66528037642313) (lf 1044932980890206258) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 137452510462026) (lf 3490077) (lf 3490077))) (node (node (lf 130854635831471) (lf 7895981166252251250712) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965257) (lf 9150539933640156676168) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 1126030759531855982) (lf 132507192074449) (lf 132507192074449)) (node (lf 3457359) (lf 909824986230177814) (lf 3457359) (lf 3457359))) (node (node (lf 104465954169010) (lf 9298140883638609985564) (lf 104465954169010) (lf 104465954169010)) (node (lf 5973385289) (lf 134151224066056) (lf 5973385289) (lf 5973385289)) (node (lf 9372058511608756486326) (lf 9395421196) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 3539321) (lf 945863679390810150) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1155085) (lf 756683906732064784) (lf 1126034055449444390) (lf 1155085)) (node (lf 12416524441) (lf 6863008537417445982238) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195859) (lf 1318934) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727731871803) (lf 945832893064855564) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10404369013426501148682) (lf 819750794189783086) (lf 9224444009022999085138) (lf 10404369013426501148682)) (node (lf 1056831) (lf 9371729710346070769708) (lf 1056831) (lf 1056831)) (node (lf 14966972575) (lf 945844442769276954) (lf 14966972575) (lf 14966972575)) (node (lf 3187075) (lf 137449289236506) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999399) (lf 7895891089861657165840) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175256454401242972170) (lf 8043618184630142189620) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9150666052578913616040) (lf 1157560357318737988) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162411) (lf 107756703105044) (lf 3162411) (lf 3162411))) (node (node (lf 11879686289) (lf 6862900449926877265948) (lf 11879686289) (lf 11879686289)) (node (lf 133605361361107) (lf 9372081008709192351820) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 16509747208) (lf 68727597867093) (lf 68727597867093)) (node (lf 3440993) (lf 135247849947158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 44533509398537) (lf 783709902542848024) (lf 8560199085085080240196) (lf 44533509398537)) (node (lf 105015911276699) (lf 8043735266125826129950) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356811) (lf 17248878696) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134010) (lf 9224254819355742208012) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 121506572230797) (lf 927841584031490102) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105521) (lf 9371864818334892130348) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 1157536165915082788) (lf 1777873) (lf 1777873)) (node (lf 3178761) (lf 15570108454) (lf 3178761) (lf 3178761))) (node (node (lf 163831125229612) (lf 9372026932528314974224) (lf 163831125229612) (lf 163831125229612)) (node (lf 100344827939109294114947084) (lf 9150548930943806783542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 1157552661676752978) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391797) (lf 1044932977064558612) (lf 3391797) (lf 3391797))) (node (node (lf 1482805) (lf 6862972507520915324956) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 9298276023513268551766) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705544077493) (lf 945846087204503560) (lf 134705544077493) (lf 134705544077493)) (node (lf 3244397) (lf 9076707896060143026202) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1243039680132513813) (lf 981870486714081308) (lf 9003083072441500418116) (lf 1243039680132513813)) (node (lf 4094009373) (lf 6715425583125804515368) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 111061479538708) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 13153894420) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 999903581619609754) (lf 1080973869248479299) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1026937276964864197) (lf 7896026214343152943150) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241445) (lf 127554154201126) (lf 15638241445) (lf 15638241445)) (node (lf 3211543) (lf 127556503011396) (lf 3211543) (lf 3211543))) (node (node (lf 103365905588388) (lf 6862900447727854010392) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448523) (lf 8855419042361449857082) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762366017710) (lf 130852689133676) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3342661) (lf 90162503909398) (lf 3342661) (lf 3342661))) (node (node (lf 1098981675520925874) (lf 9150422815860589019164) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14564384979) (lf 88521021014024) (lf 14564384979) (lf 14564384979)) (node (lf 140204444672215) (lf 111057922768904) (lf 140204444672215) (lf 140204444672215)) (node (lf 3211639) (lf 9076707901557701165092) (lf 3211639) (lf 3211639)))) (node (node (node (lf 14496825497) (lf 1080956277062393896) (lf 1107996566927278154) (lf 14496825497)) (node (lf 8523341883) (lf 9150512894450206359592) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 17247862806) (lf 6376087639) (lf 6376087639)) (node (lf 140204578889967) (lf 15570108438) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 160532187676709) (lf 1117010363385823299) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729796874249) (lf 9298086850338686091310) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361844068098120) (lf 1071954578654478386) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490079) (lf 134154512400466) (lf 3490079) (lf 3490079))) (node (node (lf 15973466287) (lf 7896017195049270280216) (lf 15973466287) (lf 15973466287)) (node (lf 14027448521) (lf 8855419050058031251528) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731804336) (lf 1126035157578367094) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3195219) (lf 1044942872669356054) (lf 3195219) (lf 3195219))) (node (node (lf 135252682408119) (lf 6641584558137745408030) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973286937) (lf 88520081440780) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 97865930522636) (lf 66528440393785) (lf 66528440393785)) (node (lf 3277179) (lf 1107993268392067110) (lf 3277179) (lf 3277179)))))) (node (node (node (node (node (lf 17314627594) (lf 3506557) (lf 1071967769371164710) (lf 17314627594)) (node (lf 8120639541) (lf 9371702681051725103134) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 1157515273583230988) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554745) (lf 9396125708) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 17044376608779) (lf 819749694678155308) (lf 9224480033421971603530) (lf 17044376608779)) (node (lf 12819325103) (lf 9150548923247225389096) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 141304022384662) (lf 8523604047) (lf 8523604047)) (node (lf 9445881518900173848766) (lf 16778215446) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125355869667493) (lf 1117024657037197379) (lf 125355869667493) (lf 125355869667493)) (node (lf 14027399365) (lf 9150548926545760272430) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388489) (lf 1157560356110778418) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260709) (lf 135255500439656) (lf 3260709) (lf 3260709))) (node (node (lf 3288703017) (lf 9150404799263056248856) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 9298086866831360507980) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 180232) (lf 16846332147) (lf 16846332147)) (node (lf 3391829) (lf 945866977925742614) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887797121271134789642) (lf 918813493921603600) (lf 9224254840246463135794) (lf 9887797121271134789642)) (node (lf 8254890043) (lf 7600896314765679738910) (lf 8254890043) (lf 8254890043)) (node (lf 104576584825608357357961242) (lf 2105382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204713140467) (lf 7748371178268217606156) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 981886983952629915) (lf 954858784151855150) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 9371765739143089799212) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 141297579819034) (lf 1056857) (lf 1056857)) (node (lf 3260675) (lf 115459727441956) (lf 3260675) (lf 3260675))) (node (node (lf 128105521160357) (lf 6862891436130552741904) (lf 128105521160357) (lf 128105521160357)) (node (lf 129207314800843) (lf 9150666023434607001652) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 1044946175029739594) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326251) (lf 945840589646282772) (lf 3326251) (lf 3326251))) (node (node (lf 1466419) (lf 9371657643955939688476) (lf 1466419) (lf 1466419)) (node (lf 133055538446547) (lf 9150666037728258162766) (lf 133055538446547) (lf 133055538446547)) (node (lf 1675407239156768820) (lf 97859890479112) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3162467) (lf 1098962979258679322) (lf 3162467) (lf 3162467)))) (node (node (node (lf 96767761850508) (lf 1116976278525206552) (lf 9224281871739832057924) (lf 96767761850508)) (node (lf 9224227824150620029082) (lf 9150566932148176764958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 16375881844) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 9076707888363561631756) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1135007169977540662) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9150539918246993887276) (lf 680003) (lf 680003)) (node (lf 9445732885817342951584) (lf 141298250907684) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293453) (lf 16778215462) (lf 3293453) (lf 3293453))) (node (node (lf 3288702989) (lf 6420169582758764707864) (lf 3288702989) (lf 3288702989)) (node (lf 112713566560397) (lf 9372062982216054931510) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 1157562557281550418) (lf 132507192090831) (lf 132507192090831)) (node (lf 3408193) (lf 1071964470836232212) (lf 3408193) (lf 3408193))) (node (node (lf 64324987297813) (lf 6863008536317934354460) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 9298276037806919712880) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 130849265991688) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3375473) (lf 909817289648685092) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1252030385236410391) (lf 837756396606275614) (lf 945866979670638666) (lf 1252030385236410391)) (node (lf 12685107357) (lf 9150404808059149271080) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 10805411860) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609204125884) (lf 15972810772) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270365) (lf 1117004865827602499) (lf 270365) (lf 270365)) (node (lf 14430101705) (lf 7896044228741662457902) (lf 14430101705) (lf 14430101705)) (node (lf 16040927463) (lf 141303619682342) (lf 16040927463) (lf 16040927463)) (node (lf 3473689) (lf 137452107808836) (lf 3473689) (lf 3473689))) (node (node (lf 1433647) (lf 6346436649659320827928) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 9298276008120105762874) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 141303753916524) (lf 1974385) (lf 1974385)) (node (lf 3162443) (lf 1098968476816801814) (lf 3162443) (lf 3162443))) (node (node (lf 30239992635415) (lf 8043699236229295472668) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650899) (lf 111061479538696) (lf 16577650899) (lf 16577650899)) (node (lf 140204310323383) (lf 1044950569250865160) (lf 140204310323383) (lf 140204310323383)) (node (lf 3342711) (lf 9002956954059747770404) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1188972293469110281) (lf 3408255) (lf 1044950569250865190) (lf 1188972293469110281)) (node (lf 12416639157) (lf 6862972508620426952734) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 141296640294924) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360920) (lf 137448349712396) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50029725442059) (lf 927836086473351212) (lf 9224416987425234813010) (lf 50029725442059)) (node (lf 12819292319) (lf 9298239969427482083368) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 141297579245594) (lf 14967070927) (lf 14967070927)) (node (lf 1056889) (lf 107762474844186) (lf 1056889) (lf 1056889))) (node (node (lf 1324087980348211239) (lf 1144050653250650179) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 15638143177) (lf 9150666020136072118318) (lf 15638143177) (lf 15638143177)) (node (lf 132506789159081) (lf 1157536168062566468) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211559) (lf 16509747308) (lf 3211559) (lf 3211559))) (node (node (lf 7583703081) (lf 8855401009271242670104) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 9298140910026889052236) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 11945787400) (lf 16577880275) (lf 16577880275)) (node (lf 3539287) (lf 1098989367538040854) (lf 3539287) (lf 3539287)))) (node (node (node (lf 94568470151309) (lf 1080943082922860560) (lf 9002920932959310135346) (lf 94568470151309)) (node (lf 67624193450011) (lf 9150422816960100646942) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439131) (lf 17248583748) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067163867) (lf 945832893064986636) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 15944730714125) (lf 1135002771931029550) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 9150485875051465343020) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 1157560354500165658) (lf 1827025) (lf 1827025)) (node (lf 3326211) (lf 134151425392676) (lf 3326211) (lf 3326211))) (node (node (lf 127555698237604) (lf 7526983229984559317008) (lf 127555698237604) (lf 127555698237604)) (node (lf 128657491853515) (lf 8855337975369133785142) (lf 128657491853515) (lf 128657491853515)) (node (lf 1639378441600868396) (lf 1071967772794011722) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3506479) (lf 1044925280483049492) (lf 3506479) (lf 3506479))) (node (node (lf 102816619602099) (lf 8043537106642709839900) (lf 102816619602099) (lf 102816619602099)) (node (lf 46734814781461) (lf 9371927890719907987540) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 135247849226248) (lf 139104933028053) (lf 139104933028053)) (node (lf 3309923) (lf 7453367395972985421850) (lf 3309923) (lf 3309923)))) (node (node (node (lf 936845490254913676) (lf 756690503801831452) (lf 9002956971651933814852) (lf 936845490254913676)) (node (lf 1548349) (lf 6420241649148895789096) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 16778535034) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 9076743917160580661260) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52231030431767) (lf 1080966172667043898) (lf 52231030431767) (lf 52231030431767)) (node (lf 1459208065542299714) (lf 8855419034664868462636) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1990885) (lf 1157559255659610148) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 11946262578) (lf 3490065) (lf 3490065))) (node (node (lf 7315365933) (lf 7526974227183351070744) (lf 7315365933) (lf 7315365933)) (node (lf 990906280989769924) (lf 9371864826031473524794) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735727) (lf 1157555961688080488) (lf 140203907735727) (lf 140203907735727)) (node (lf 3522881) (lf 1071967769371164692) (lf 3522881) (lf 3522881))) (node (node (lf 134702591025331) (lf 7379535384781250838556) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653364932) (lf 141302814277665) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827109511223) (lf 1125997771565187080) (lf 69827109511223) (lf 69827109511223)) (node (lf 3482023) (lf 7748515306650433257508) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745439023113) (lf 1116979577060089886) (lf 9224317903835385970762) (lf 13745439023113)) (node (lf 16980091061) (lf 7822320299542938452008) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 141303619682324) (lf 14832853149) (lf 14832853149)) (node (lf 69827243663423) (lf 10334978070) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1319069) (lf 1117005965339246659) (lf 1319069) (lf 1319069)) (node (lf 15503909071) (lf 9371783754641110941742) (lf 15503909071) (lf 15503909071)) (node (lf 1958119) (lf 1157532868319674418) (lf 1958119) (lf 1958119)) (node (lf 3375389) (lf 130855440597066) (lf 3375389) (lf 3375389))) (node (node (lf 7449600047) (lf 8855193843688383250456) (lf 7449600047) (lf 7449600047)) (node (lf 5436465169) (lf 8855365006862502707272) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 1157559260625666158) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3457357) (lf 134148203528214) (lf 3457357) (lf 3457357))) (node (node (lf 93696104730989123407855638) (lf 8043744272225569259548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 10805411848) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957968232630) (lf 1108000964973576200) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 3449251) (lf 97863783039014) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 221195) (lf 3539327) (lf 1126015363751493670) (lf 221195)) (node (lf 12416622761) (lf 7896017198347805163550) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978123) (lf 1157559254048997388) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 801717702841516044) (lf 2056315) (lf 2056315))) (node (node (lf 50031738740763) (lf 1135001672419401772) (lf 1126015363751706706) (lf 50031738740763)) (node (lf 17114325151) (lf 7600842279266732589100) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 1157532866709061658) (lf 17114587351) (lf 17114587351)) (node (lf 2105593) (lf 130852219371546) (lf 2105593) (lf 2105593))) (node (node (lf 1384489) (lf 6346364587667236257808) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1071964470836232225) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424553) (lf 135256305746036) (lf 3424553) (lf 3424553))) (node (node (lf 11879702673) (lf 6198817663272125448220) (lf 11879702673) (lf 11879702673)) (node (lf 1522266157846519874) (lf 9372026965513663807564) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16309182643) (lf 15570108424) (lf 16309182643) (lf 16309182643)) (node (lf 3318163) (lf 1071972167417741334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 918828892453732493) (lf 702645109250031640) (lf 8781596032871411892274) (lf 918828892453732493)) (node (lf 8254873627) (lf 8043699237328807100446) (lf 8254873627) (lf 8254873627)) (node (lf 122610245066955) (lf 14094180434) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578660539) (lf 882782500026875916) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85837127663781805736280084) (lf 1116991671687995444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 8043699245025388494892) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 141298250334244) (lf 1810641) (lf 1810641)) (node (lf 3482023) (lf 13153894438) (lf 3482023) (lf 3482023))) (node (node (lf 3154485259) (lf 9371783738148436525072) (lf 3154485259) (lf 3154485259)) (node (lf 42336231399437) (lf 9150512902146787754038) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 1157560357721391178) (lf 69826572574799) (lf 69826572574799)) (node (lf 3277107) (lf 882803388063301652) (lf 3277107) (lf 3277107))) (node (node (lf 133053122248883) (lf 7822194192156302082076) (lf 133053122248883) (lf 133053122248883)) (node (lf 102762974726248130400632852) (lf 9372062998708729348180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 137447140933640) (lf 139104664461525) (lf 139104664461525)) (node (lf 3342697) (lf 9224254827052323602458) (lf 3342697) (lf 3342697)))) (node (node (node (lf 46732801187861) (lf 837755297094647836) (lf 1098986069003436100) (lf 46732801187861)) (node (lf 8389107771) (lf 7379481348182792060968) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 141298250317844) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 11006148628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592731) (lf 927851479636181059) (lf 122608365592731) (lf 122608365592731)) (node (lf 125907840344261) (lf 9298276000423524368428) (lf 125907840344261) (lf 125907840344261)) (node (lf 133056612319460) (lf 141299189956646) (lf 133056612319460) (lf 133056612319460)) (node (lf 3293461) (lf 137450899849266) (lf 3293461) (lf 3293461))) (node (node (lf 97318390243469) (lf 6198817661073102192664) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806795) (lf 8043735281518988918842) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773452463) (lf 1157560359734657128) (lf 140203773452463) (lf 140203773452463)) (node (lf 3227973) (lf 1108013059601661972) (lf 3227973) (lf 3227973))) (node (node (lf 134702859460773) (lf 7896044218846057807900) (lf 134702859460773) (lf 134702859460773)) (node (lf 65427317907539) (lf 88520081375240) (lf 65427317907539) (lf 65427317907539)) (node (lf 1684415537923153974) (lf 1126007667169984520) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3277173) (lf 909817291930681380) (lf 3277173) (lf 3277173)))) (node (node (node (lf 84628054252200188107210772) (lf 918826688061136936) (lf 9076843030437243453514) (lf 84628054252200188107210772)) (node (lf 4228341815) (lf 9298077839840896450600) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 127554154201110) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634616894) (lf 13153894422) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 1117009263874179139) (lf 29140078370853) (lf 29140078370853)) (node (lf 126458200178888) (lf 8855355985369596788782) (lf 126458200178888) (lf 126458200178888)) (node (lf 66528037642281) (lf 1157552659529269298) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 127557442535506) (lf 3522845) (lf 3522845))) (node (node (lf 15973351599) (lf 8043555118842196099096) (lf 15973351599) (lf 15973351599)) (node (lf 5436416017) (lf 9298113886230101524552) (lf 5436416017) (lf 5436416017)) (node (lf 132507192074417) (lf 1157562559160598638) (lf 132507192074417) (lf 132507192074417)) (node (lf 3490127) (lf 1098976173398310934) (lf 3490127) (lf 3490127))) (node (node (lf 1107989974287311026) (lf 9371927859933582409756) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8120901717) (lf 141303619682312) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 84671790792716) (lf 2039929) (lf 2039929)) (node (lf 3187075) (lf 107759387836454) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 24740957921293) (lf 774698305241579536) (lf 7453367409167124955186) (lf 24740957921293)) (node (lf 16711622825) (lf 8043600158137004769310) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195803) (lf 2105366) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243499579) (lf 7231817308207136849932) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008792731) (lf 837765192699297838) (lf 102815008792731) (lf 102815008792731)) (node (lf 466993) (lf 7822230229749414133804) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 1157540563290570778) (lf 17114587295) (lf 17114587295)) (node (lf 3195139) (lf 11006165028) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241161) (lf 8043465042451602014224) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500754599946) (lf 9150422829054728552500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846282987) (lf 1126007669787672644) (lf 16846282987) (lf 16846282987)) (node (lf 3195179) (lf 111055640641556) (lf 3195179) (lf 3195179))) (node (node (lf 16174686381) (lf 7526983236581629083676) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970954121427) (lf 8855392031758801862734) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727597867061) (lf 16778215432) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473761) (lf 1108016358136594454) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10035389081661512712200) (lf 810731500307120152) (lf 909834884116725828) (lf 10035389081661512712200)) (node (lf 138001528610995) (lf 8043744273325080887326) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610245001371) (lf 1319020) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372081034555501002938) (lf 7748542315054057996300) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 990879889489084556) (lf 954863182198366262) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105505) (lf 8855364991469339918380) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 1157540563961659428) (lf 2105561) (lf 2105561)) (node (lf 3211529) (lf 884774) (lf 3211529) (lf 3211529))) (node (node (lf 163830319906826) (lf 9372080975723843518480) (lf 163830319906826) (lf 163830319906826)) (node (lf 100344827939109294114897932) (lf 9371909859828724056118) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740367253550) (lf 141301337915474) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3424565) (lf 1098976173398310932) (lf 3424565) (lf 3424565))) (node (node (lf 29140480991253) (lf 8043564128240474112028) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 9372062999808240975958) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513108) (lf 97859890626568) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3309933) (lf 945840591391571994) (lf 3309933) (lf 3309933)))) (node (node (node (lf 30238650343447) (lf 1080949679992627228) (lf 9076870048736472842308) (lf 30238650343447)) (node (lf 8389107757) (lf 7822230227550390878248) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 141300800765972) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975708) (lf 13556596756) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 999903581619609754) (lf 1117002666804314179) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 116561924391109) (lf 9150404811357684154414) (lf 116561924391109) (lf 116561924391109)) (node (lf 16443547845) (lf 141302814277670) (lf 16443547845) (lf 16443547845)) (node (lf 3277079) (lf 13154222148) (lf 3277079) (lf 3277079))) (node (node (lf 96768634421388) (lf 7822131139562495524888) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040730831) (lf 9150566947541339553850) (lf 16040730831) (lf 16040730831)) (node (lf 8855513644349823500462) (lf 141303216980076) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408201) (lf 801730896981164054) (lf 3408201) (lf 3408201))) (node (node (lf 1098979476296319140) (lf 9297996768450533867548) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415315) (lf 90170758299656) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672183) (lf 1071967769371164680) (lf 140204444672183) (lf 140204444672183)) (node (lf 3228023) (lf 9224281854147646013476) (lf 3228023) (lf 3228023)))) (node (node (node (lf 118759605141657) (lf 1116985074618228776) (lf 9003083075740035301450) (lf 118759605141657)) (node (lf 4228309023) (lf 8855392010868080934952) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 130852689133590) (lf 6376087631) (lf 6376087631)) (node (lf 140204578824383) (lf 884758) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517413531813) (lf 1144031961552699459) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098593321028) (lf 8855392014166615818286) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621361844068098088) (lf 1157555958064201778) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522847) (lf 135254024044626) (lf 3522847) (lf 3522847))) (node (node (lf 1450033) (lf 8855247886883911794712) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 9372026963314640552008) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731607728) (lf 1157562559697469558) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3227987) (lf 1071964470836232214) (lf 3227987) (lf 3227987))) (node (node (lf 135252682399922) (lf 6715371534432717832222) (lf 135252682399922) (lf 135252682399922)) (node (lf 8120901657) (lf 141296639574028) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 107761535320076) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3342715) (lf 1126007667169984550) (lf 3342715) (lf 3342715)))))) (node (node (node (node (node (lf 22541666230281) (lf 3539325) (lf 1098989367538040870) (lf 22541666230281)) (node (lf 3825541145) (lf 6862963501421172195358) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 1157522970164740108) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456473) (lf 130851279847436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 32437673631771) (lf 837764093187670060) (lf 8781695129655400267858) (lf 32437673631771)) (node (lf 12819325087) (lf 8855419032465845207080) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 738678859909857306) (lf 6375989279) (lf 6375989279)) (node (lf 2105473) (lf 90170288537626) (lf 2105473) (lf 2105473))) (node (node (lf 125356406538405) (lf 1135039055815114819) (lf 125356406538405) (lf 125356406538405)) (node (lf 14564270277) (lf 9371909855430677545006) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 1125997774183022642) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309861) (lf 137454523727976) (lf 3309861) (lf 3309861))) (node (node (lf 3288702993) (lf 9371765728147973521432) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 8855392030659290234956) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 10334978056) (lf 16443662547) (lf 16443662547)) (node (lf 3539285) (lf 1044946171204288534) (lf 3539285) (lf 3539285)))) (node (node (node (lf 95118293082253) (lf 927820693310562320) (lf 7748542335944778924082) (lf 95118293082253)) (node (lf 67624059232283) (lf 7896044219945569435678) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357895706) (lf 11946696754) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140459) (lf 801717702841647116) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 119859250954395) (lf 963865983540813870) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564833) (lf 8043618180232095678508) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 1071945232335880218) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3285391) (lf 127554355527716) (lf 3285391) (lf 3285391))) (node (node (lf 101166882300068) (lf 8043483056850111528976) (lf 101166882300068) (lf 101166882300068)) (node (lf 1053962173398221003) (lf 9298239976024551850036) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129722466349) (lf 1157552661139882058) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391789) (lf 90162503909396) (lf 3391789) (lf 3391789))) (node (node (lf 168228903354419) (lf 6641584557038233780252) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 9298239990318203011150) (lf 1744981) (lf 1744981)) (node (lf 1675405039931916340) (lf 107756703088648) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3195235) (lf 1107970178647638042) (lf 3195235) (lf 3195235)))) (node (node (node (lf 114359947894924) (lf 1134990677303123992) (lf 8560235113882099269700) (lf 114359947894924)) (node (lf 1126004373065261210) (lf 9298140884738121613342) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407790235) (lf 17248977012) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 8560235083095773691916) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 34636696870935) (lf 1144014369366499382) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 2900034) (lf 1071946882073083940) (lf 2900034) (lf 2900034)) (node (lf 3408145) (lf 107764085456946) (lf 3408145) (lf 3408145))) (node (node (lf 3020201997) (lf 6641530511643681980440) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 9372080996614564446262) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090799) (lf 127554154233960) (lf 132507192090799) (lf 132507192090799)) (node (lf 3440961) (lf 1098986069003108372) (lf 3440961) (lf 3440961))) (node (node (lf 93091568025198314593337380) (lf 7896026204447548293148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990910679573217476) (lf 9372081032898448162936) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9298276040562678857908) (lf 134148203528200) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3408241) (lf 1071946878649942052) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1252047977422454807) (lf 900806791725080606) (lf 8781596046065551425610) (lf 1252047977422454807)) (node (lf 16980091067) (lf 9371765736944066543656) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 17247862804) (lf 14832853205) (lf 14832853205)) (node (lf 2089087) (lf 16375513108) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 1135019264605519939) (lf 270361) (lf 270361)) (node (lf 1695945) (lf 8043618181331607306286) (lf 1695945) (lf 1695945)) (node (lf 16577798375) (lf 135250735710246) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 115462277578826) (lf 3490073) (lf 3490073))) (node (node (lf 3288719399) (lf 6641584554839210524696) (lf 3288719399) (lf 3288719399)) (node (lf 1071978771065200842) (lf 9372062984415078187066) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 62129856946281) (lf 137449758998636) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244363) (lf 107756703236118) (lf 3244363) (lf 3244363))) (node (node (lf 65424633258023) (lf 9371864809538799108124) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577716439) (lf 141300800765960) (lf 16577716439) (lf 16577716439)) (node (lf 140204310192311) (lf 115455969345544) (lf 140204310192311) (lf 140204310192311)) (node (lf 3375481) (lf 909824986230177830) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1188989886728962057) (lf 3441023) (lf 115455969345574) (lf 1188989886728962057)) (node (lf 12416639145) (lf 7895990176750040891422) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 1071945231396356108) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 909804095509004300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738724379) (lf 981879282807103532) (lf 1071972167417954386) (lf 50031738724379)) (node (lf 17114325175) (lf 9372026945722454507560) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 801729254693158938) (lf 17114587355) (lf 17114587355)) (node (lf 1056881) (lf 111061009776666) (lf 1056881) (lf 1056881))) (node (node (lf 161631296618535) (lf 1144052852273938499) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107132035269) (lf 9298239972726016966702) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 1157540566109143108) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260711) (lf 134156391448686) (lf 3260711) (lf 3260711))) (node (node (lf 7583703057) (lf 9371909843336049639448) (lf 7583703057) (lf 7583703057)) (node (lf 12470404365078758056002) (lf 9371927886321861476428) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16577880243) (lf 13153894408) (lf 16577880243) (lf 16577880243)) (node (lf 3359067) (lf 1107996566926999574) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112160656195725) (lf 1116971880478695440) (lf 9076707909254282559538) (lf 112160656195725)) (node (lf 3959840795) (lf 9297996769550045495326) (lf 3959840795) (lf 3959840795)) (node (lf 138003542139083) (lf 13557309514) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067032763) (lf 7748434228663000907788) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 33537051025429) (lf 1144009971319988270) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548449) (lf 9298059827641410191404) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 1125988427864424474) (lf 2105567) (lf 2105567)) (node (lf 3350935) (lf 135250937036836) (lf 3350935) (lf 3350935))) (node (node (lf 127555698294953) (lf 8043492064049366286352) (lf 127555698294953) (lf 127555698294953)) (node (lf 128657491869899) (lf 9150485880549023481910) (lf 128657491869899) (lf 128657491869899)) (node (lf 1639371844329504812) (lf 1157555959674814538) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3162419) (lf 1107975676205760532) (lf 3162419) (lf 3162419))) (node (node (lf 133602945179827) (lf 8855193845887406506012) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158293) (lf 9150666041026793046100) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 137447140917256) (lf 139104933028021) (lf 139104933028021)) (node (lf 3342691) (lf 7748515301152875118618) (lf 3342691) (lf 3342691)))) (node (node (node (lf 29139004497941) (lf 774704902311346204) (lf 9076743947946906239044) (lf 29139004497941)) (node (lf 4094124085) (lf 8855211866882985787432) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 17249026170) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 9224317869750525509644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614550798358) (lf 1116994970222878778) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463588810818) (lf 9298140892434703007788) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1925351) (lf 1157560355171254308) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 130853829984306) (lf 3522833) (lf 3522833))) (node (node (lf 7315234829) (lf 7895909108658213191704) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989769868) (lf 8043708259921224646714) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507191861423) (lf 1099005863232700520) (lf 132507191861423) (lf 132507191861423)) (node (lf 3547567) (lf 1098989367538040852) (lf 3547567) (lf 3547567))) (node (node (lf 103915996995749) (lf 7527109337371195686940) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269854716100) (lf 141303619682337) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440148023) (lf 909834881834975240) (lf 66528440148023) (lf 66528440148023)) (node (lf 3506545) (lf 882795694166409252) (lf 3506545) (lf 3506545)))) (node (node (node (lf 31337759301653) (lf 774711499381112872) (lf 1044946171472969802) (lf 31337759301653)) (node (lf 12684992669) (lf 7896107275837910876200) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 135250735710228) (lf 14832804045) (lf 14832804045)) (node (lf 69826975227999) (lf 11006148630) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1319065) (lf 1135020364117164099) (lf 1319065) (lf 1319065)) (node (lf 1761487) (lf 8855337970971087274030) (lf 1761487) (lf 1761487)) (node (lf 2023655) (lf 1157536166854606898) (lf 2023655) (lf 2023655)) (node (lf 3391773) (lf 134153975529546) (lf 3391773) (lf 3391773))) (node (node (lf 11142328850567662002214) (lf 6641602569237720039448) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436448841) (lf 9150512912042392404040) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 1108016361022341230) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490125) (lf 137447141064726) (lf 3490125) (lf 3490125))) (node (node (lf 135802102669491) (lf 8855419025868775440412) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401673) (lf 17247862792) (lf 5973401673) (lf 5973401673)) (node (lf 9150697582724241866934) (lf 1071984262045827080) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3473785) (lf 1098976173398310950) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 5033385995) (lf 684626312694005776) (lf 1071984262045827110) (lf 5033385995)) (node (lf 12416622745) (lf 8043591150937750011934) (lf 12416622745) (lf 12416622745)) (node (lf 51133398212635) (lf 1157560353560641548) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827377979483) (lf 882782497342144524) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738707979) (lf 1144008871808360492) (lf 9003083080138081812562) (lf 50031738707979)) (node (lf 516153) (lf 8855220876281263800364) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 909815645750247450) (lf 14967038111) (lf 14967038111)) (node (lf 2105585) (lf 134150754304026) (lf 2105585) (lf 2105585))) (node (node (lf 22542605918217) (lf 6420151563962208682000) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500821782594) (lf 7896026217641687826484) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 9150634525732254580904) (lf 1157555959272161348) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457321) (lf 137455329034356) (lf 3457321) (lf 3457321))) (node (node (lf 16174686383) (lf 6346391615862070296604) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 9298276018015710412876) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 884744) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375457) (lf 1098993765584617494) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187857) (lf 756688304778575896) (lf 9002956961756329164850) (lf 1187857)) (node (lf 103916399648923) (lf 9371864810638310735902) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003676356819) (lf 17248698450) (lf 138003676356819) (lf 138003676356819)) (node (lf 138004481663163) (lf 8781532961585907662860) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 85837127663781805736280076) (lf 837769590745808950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 8855355984270085161004) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 801730904430362660) (lf 2105565) (lf 2105565)) (node (lf 3514795) (lf 13556596774) (lf 3514795) (lf 3514795))) (node (node (lf 3959791627) (lf 7600977371862391160848) (lf 3959791627) (lf 3959791627)) (node (lf 59928551710733) (lf 9371900852629469298742) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 1126010968322555978) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309875) (lf 909824986230177812) (lf 3309875) (lf 3309875))) (node (node (lf 133053390684339) (lf 8043555121041219354652) (lf 133053390684339) (lf 133053390684339)) (node (lf 102762974726248130400518164) (lf 9150666042126304673878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461493) (lf 90162503909384) (lf 139104664461493) (lf 139104664461493)) (node (lf 3178861) (lf 8560199061995336056858) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1243039678521868309) (lf 900805692213452828) (lf 1107993268392394820) (lf 1243039678521868309)) (node (lf 4094074909) (lf 8855220874082240544808) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 97867339808788) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672121417788) (lf 311316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 104464343359642) (lf 954873077803057219) (lf 104464343359642) (lf 104464343359642)) (node (lf 125908377215173) (lf 7822230230848925761582) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 141300398063654) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 111063828348996) (lf 3326229) (lf 3326229))) (node (node (lf 103915460010125) (lf 6420178589958019465240) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407095882) (lf 9371900854828492554298) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 140203773255855) (lf 1126027460996972648) (lf 140203773255855) (lf 140203773255855)) (node (lf 3260741) (lf 84664945688598) (lf 3260741) (lf 3260741))) (node (node (lf 846777897163571364) (lf 8043618171436002656284) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 65426781003799) (lf 1318920) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684412239320891446) (lf 945866977925742600) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3309941) (lf 8781559996377811468324) (lf 3309941) (lf 3309941)))) (node (node (node (lf 84628054252200188107210760) (lf 927833887450095656) (lf 9224416983027188301898) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 9371864816135868874792) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 141302814277654) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186097745982) (lf 13556596758) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 160531650773029) (lf 1144030862041055299) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 9298077843139431333934) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 97867340283954) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 14093746258) (lf 3359007) (lf 3359007))) (node (node (lf 130854635831471) (lf 7895990173451506008088) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965201) (lf 8855401035659521736776) (lf 7583965201) (lf 7583965201)) (node (lf 132507191877809) (lf 1157560360539963508) (lf 132507191877809) (lf 132507191877809)) (node (lf 3539279) (lf 909834881834975254) (lf 3539279) (lf 3539279))) (node (node (lf 1107989974287311026) (lf 6346436652957855711262) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 5973385241) (lf 137449758998536) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 90169349013516) (lf 66528440393833) (lf 66528440393833)) (node (lf 3219847) (lf 1071964470836232230) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 42333143965709) (lf 783705504496336912) (lf 7748515314347014651954) (lf 42333143965709)) (node (lf 1531963) (lf 8855256897381701435422) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 10805788698) (lf 67626072694859) (lf 67626072694859)) (node (lf 1702429936701104218) (lf 7748326142271943819276) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 120407194837147) (lf 900815587818102830) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 9150395803058917769260) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 1044923634571608090) (lf 778329) (lf 778329)) (node (lf 3219847) (lf 97867541135396) (lf 3219847) (lf 3219847))) (node (node (lf 57727112224777) (lf 8855121781696298680336) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 9298059832039456702516) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 1157562556342026308) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 115454224023572) (lf 3244331) (lf 3244331))) (node (node (lf 11879653521) (lf 7895918118056491204636) (lf 11879653521) (lf 11879653521)) (node (lf 119861130461395) (lf 9150539936938691559502) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528305913909) (lf 1476558856) (lf 66528305913909) (lf 66528305913909)) (node (lf 3490145) (lf 1126030756914511894) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10035389090458612408332) (lf 819738699561877528) (lf 8781560013969997512772) (lf 10035389090458612408332)) (node (lf 138001260109979) (lf 8855401012569777553438) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356763) (lf 2105452) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372081034554964132026) (lf 8560199054298754662412) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282853224602) (lf 981884780365242422) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9445588753034933305504) (lf 9298086849239174463532) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 1044925284308811812) (lf 1777825) (lf 1777825)) (node (lf 3293449) (lf 15972810790) (lf 3293449) (lf 3293449))) (node (node (lf 163831125213194) (lf 5829873772398985314328) (lf 163831125213194) (lf 163831125213194)) (node (lf 114912724082885) (lf 9150666024534118629430) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648379043718479918) (lf 1157555960211685458) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3359031) (lf 909834881834975252) (lf 3359031) (lf 3359031))) (node (node (lf 64324987412517) (lf 6862999529118679597084) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 9150666044325327929434) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513076) (lf 107756703236104) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3211631) (lf 8781596019677272358938) (lf 3211631) (lf 3211631)))) (node (node (node (lf 47830836387863) (lf 1116978477548462108) (lf 9224444001326417690692) (lf 47830836387863)) (node (lf 8389107741) (lf 7379517376979811090472) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 141301337702420) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975676) (lf 14093533204) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 122058542678175) (lf 1135017065582231619) (lf 122058542678175) (lf 122058542678175)) (node (lf 125358017413317) (lf 9297978763947629002798) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443547813) (lf 17247862822) (lf 16443547813) (lf 16443547813)) (node (lf 3293463) (lf 130855037943876) (lf 3293463) (lf 3293463))) (node (node (lf 103365905588364) (lf 8043492068447412797464) (lf 103365905588364) (lf 103365905588364)) (node (lf 14966972619) (lf 9298140900131284402234) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762365821102) (lf 134151224066156) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3424585) (lf 882795691481792534) (lf 3424585) (lf 3424585))) (node (node (lf 1098981675319574692) (lf 9371783744745506291740) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16577667287) (lf 10804838408) (lf 16577667287) (lf 16577667287)) (node (lf 136905775308983) (lf 1098989367538040840) (lf 136905775308983) (lf 136905775308983)) (node (lf 3252619) (lf 8560235096289913225252) (lf 3252619) (lf 3252619)))) (node (node (node (lf 118759605141657) (lf 1134999473396146216) (lf 9076870052035007725642) (lf 118759605141657)) (node (lf 4228243487) (lf 9150539916047970631720) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 141303216979990) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099734106334) (lf 15972810774) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905692598437) (lf 1080983764853276739) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532530700077006856) (lf 9150539919346505515054) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1621357445551554600) (lf 1098976176418750514) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178789) (lf 137453047332946) (lf 3178789) (lf 3178789))) (node (node (lf 3288719401) (lf 9297969744653746339864) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 9372062992111659581512) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 9395339272) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3277139) (lf 1098986069003108374) (lf 3277139) (lf 3277139))) (node (node (lf 3825655833) (lf 7895963155152276619294) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 725164211797442572) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445145505848) (lf 111060070252556) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3391869) (lf 945866977925742630) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 40133852274697) (lf 3359103) (lf 1107996566926999590) (lf 40133852274697)) (node (lf 8120639529) (lf 8043555122140730982430) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 882794047046451212) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238745) (lf 134149814779916) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50029859676187) (lf 900814488306475052) (lf 9003056058540317540434) (lf 50029859676187)) (node (lf 17114325179) (lf 9371927866530652176424) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 1157515274522755098) (lf 8523603999) (lf 8523603999)) (node (lf 1056895) (lf 10335076378) (lf 1056895) (lf 1056895))) (node (node (lf 125356406571173) (lf 1144046255204073539) (lf 125356406571173) (lf 125356406571173)) (node (lf 15638012101) (lf 9298140893534214635566) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 1157562555134066738) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 15972810860) (lf 3326245) (lf 3326245))) (node (node (lf 7583703085) (lf 8043618169236979400728) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 8855401037858544992332) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 11006148616) (lf 16443662515) (lf 16443662515)) (node (lf 3359063) (lf 111057922768918) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112711552868493) (lf 954842291477438480) (lf 909824988512075826) (lf 112711552868493)) (node (lf 67624193450035) (lf 8043618172535514284062) (lf 67624193450035) (lf 67624193450035)) (node (lf 121510733439179) (lf 17248436274) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140443) (lf 882782497342275596) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119859250970779) (lf 1080959575597277230) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105535) (lf 9371783753541599313964) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 1157555956453589018) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 11006738468) (lf 3293443) (lf 3293443))) (node (node (lf 1044936280432255140) (lf 6198817656675055681552) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 119860593524939) (lf 8043618185729653817398) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792233005) (lf 111061479817290) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506477) (lf 909817289648668692) (lf 3506477) (lf 3506477))) (node (node (lf 168229171789875) (lf 6715371533333206204444) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327672045651) (lf 9372062995410194464846) (lf 64327672045651) (lf 64327672045651)) (node (lf 1675407238955171892) (lf 127550328307720) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3228003) (lf 7231925402294775332890) (lf 3228003) (lf 3228003)))) (node (node (node (lf 936845490254913676) (lf 1143997876692082712) (lf 945863681135755332) (lf 936845490254913676)) (node (lf 1126003273486450842) (lf 9371927861033094037534) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675210) (lf 16510099574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084797) (lf 945832894810177548) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52228882915351) (lf 927843783054745658) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412161093) (lf 8855401020266358947884) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1157555957124677668) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 111062620389426) (lf 3440913) (lf 3440913))) (node (node (lf 7315234853) (lf 6715317487938654404632) (lf 7315234853) (lf 7315234853)) (node (lf 114912724033677) (lf 8043681238323460374586) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 141302814310504) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473729) (lf 1107993268392067092) (lf 3473729) (lf 3473729))) (node (node (lf 93091568025198314593222676) (lf 8043600157037493141532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716114) (lf 1319041) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023543) (lf 909824986230177800) (lf 2023543) (lf 2023543)) (node (lf 3441009) (lf 7453286336677250744356) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1252047979033067543) (lf 981871586225709086) (lf 9002956974950468698186) (lf 1252047979033067543)) (node (lf 12685058221) (lf 8043618178033072422952) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 141303216979988) (lf 14832853197) (lf 14832853197)) (node (lf 69827243729007) (lf 16509747220) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270353) (lf 981897974504865859) (lf 270353) (lf 270353)) (node (lf 15503909065) (lf 8855274920576303972398) (lf 15503909065) (lf 15503909065)) (node (lf 1908967) (lf 141303753916454) (lf 1908967) (lf 1908967)) (node (lf 3522841) (lf 127556905664586) (lf 3522841) (lf 3522841))) (node (node (lf 4228243495) (lf 6715371531134182948888) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 8855355999663247949896) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 141304022384748) (lf 62129856946257) (lf 62129856946257)) (node (lf 3293515) (lf 111055640772630) (lf 3293515) (lf 3293515))) (node (node (lf 65424633258007) (lf 8043708243428550230044) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568621101266) (lf 127554154201096) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372063017957968363734) (lf 1071972167417741320) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 3408249) (lf 945853783786012710) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1812045835) (lf 3473791) (lf 1071972167417741350) (lf 1812045835)) (node (lf 12416639129) (lf 8043564129339985739806) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 1157555955514064908) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 1071933684510261260) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 32437673615371) (lf 1080958476085649452) (lf 1098993765584830546) (lf 32437673615371)) (node (lf 12819226783) (lf 9372062974519473537064) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 1157522971104264218) (lf 14967070879) (lf 14967070879)) (node (lf 2105599) (lf 115459056353306) (lf 2105599) (lf 2105599))) (node (node (lf 161631833489447) (lf 5756068777307456864272) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107668906181) (lf 9298276001523035996206) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 1157552660737228868) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 135255903092846) (lf 3309863) (lf 3309863))) (node (node (lf 11879702701) (lf 9372026936926361485336) (lf 11879702701) (lf 11879702701)) (node (lf 1522263958689046594) (lf 9150666036628746534988) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16846315731) (lf 13556596744) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 1126010965704917014) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112161729937549) (lf 1134986279256612880) (lf 9224281861844227407922) (lf 112161729937549)) (node (lf 8254873651) (lf 9371783745845017919518) (lf 8254873651) (lf 8254873651)) (node (lf 121510733373595) (lf 13557047370) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578857179) (lf 7453367388276404027404) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 33537051025421) (lf 819754092724666420) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 7600977387255553949740) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 1157562553523453978) (lf 1826977) (lf 1826977)) (node (lf 3416479) (lf 137449960325156) (lf 3416479) (lf 3416479))) (node (node (lf 1044936280432255140) (lf 9371765723749927010320) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1679437) (lf 9371846809433940754486) (lf 1679437) (lf 1679437)) (node (lf 1639378441399271468) (lf 1098989370558283850) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3195187) (lf 107756703236116) (lf 3195187) (lf 3195187))) (node (node (lf 133603213615283) (lf 6641602571436743295004) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 9298239993616737894484) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 107756703105032) (lf 136905641205973) (lf 136905641205973)) (node (lf 3178857) (lf 882790196608270362) (lf 3178857) (lf 3178857)))) (node (node (node (lf 46731190542357) (lf 783712101566103580) (lf 9224317900536851087428) (lf 46731190542357)) (node (lf 4094124077) (lf 9150359772062875484200) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 141297579147284) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727329366077) (lf 9003083041655174840332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10551960982613844549658) (lf 1135009369000796218) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1459212463857246274) (lf 9150666019036560490540) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1990887) (lf 1125990077601628196) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 134152364916786) (lf 3178773) (lf 3178773))) (node (node (lf 59926403915789) (lf 8043483061248158040088) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989720716) (lf 8855364999165921312826) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773485263) (lf 1157559260223012968) (lf 140203773485263) (lf 140203773485263)) (node (lf 3178821) (lf 1107996566926999572) (lf 3178821) (lf 3178821))) (node (node (lf 134702322573477) (lf 7600896313666168111132) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 141303753916449) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 1071964470836232200) (lf 69826975031351) (lf 69826975031351)) (node (lf 3539313) (lf 7748542328248197529636) (lf 3539313) (lf 3539313)))) (node (node (node (lf 31337759301641) (lf 783718698635870248) (lf 8781695125257353756746) (lf 31337759301641)) (node (lf 16980091053) (lf 9371846801737359360040) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 141303753916436) (lf 16980353237) (lf 16980353237)) (node (lf 69826975227967) (lf 311318) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1319057) (lf 1144027563506122819) (lf 1319057) (lf 1319057)) (node (lf 1892559) (lf 9150485876150976970798) (lf 1892559) (lf 1892559)) (node (lf 1908841) (lf 1157540564901183538) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 135253487173706) (lf 3473693) (lf 3473693))) (node (node (lf 12752126127) (lf 7822194189957278826520) (lf 12752126127) (lf 12752126127)) (node (lf 5436448785) (lf 8855392028460266979400) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 1157560360137310318) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3359055) (lf 882803388063301654) (lf 3359055) (lf 3359055))) (node (node (lf 135802505322675) (lf 9150566931048665137180) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973401625) (lf 130852689133576) (lf 5973401625) (lf 5973401625)) (node (lf 9372063017957162926262) (lf 9395404812) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 3506553) (lf 909834881834975270) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 614411) (lf 702640711203520528) (lf 1108019656671526950) (lf 614411)) (node (lf 16711622837) (lf 8855247890182446678046) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 1318932) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979451) (lf 909804095509020684) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404369013426366930954) (lf 810743594935025710) (lf 9076870056433054236754) (lf 10404369013426366930954)) (node (lf 516145) (lf 9297942734051098345516) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 1157536165243994138) (lf 17114587343) (lf 17114587343)) (node (lf 3162371) (lf 135250265948186) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 7526956208386795044880) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175202411205714526218) (lf 9371765743541136310324) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9150666052579047833768) (lf 1157559257807093828) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522857) (lf 90162369576980) (lf 3522857) (lf 3522857))) (node (node (lf 11879686313) (lf 6715326497336932417564) (lf 11879686313) (lf 11879686313)) (node (lf 133605092925651) (lf 9372062994310682837068) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 15972810760) (lf 2007157) (lf 2007157)) (node (lf 3408225) (lf 1108013059601661974) (lf 3408225) (lf 3408225)))) (node (node (node (lf 44531361882121) (lf 774702703288090648) (lf 7748542345840383574084) (lf 44531361882121)) (node (lf 138001394393267) (lf 8043708244528061857822) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245066907) (lf 15570575464) (lf 122610245066907) (lf 122610245066907)) (node (lf 9372081034555501134042) (lf 9076680866765797359628) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 85837127663781805736230924) (lf 900819985864613942) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9150503889449974857772) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 1157532867380150308) (lf 1810593) (lf 1810593)) (node (lf 3547567) (lf 14093533222) (lf 3547567) (lf 3547567))) (node (node (lf 3959808011) (lf 9371864802941729341456) (lf 3959808011) (lf 3959808011)) (node (lf 59928551661581) (lf 8855401025763917086774) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 1157562556744679498) (lf 62129856700463) (lf 62129856700463)) (node (lf 3326259) (lf 945853783786012692) (lf 3326259) (lf 3326259))) (node (node (lf 133053390700723) (lf 9297933718055750565916) (lf 133053390700723) (lf 133053390700723)) (node (lf 119311307530437) (lf 9372026971011221946454) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664330421) (lf 909817289648668680) (lf 139104664330421) (lf 139104664330421)) (node (lf 3195245) (lf 9002920919765170602010) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1243039680132481045) (lf 918820090991370268) (lf 1126007667170312260) (lf 1243039680132481045)) (node (lf 8389107765) (lf 9150368779262130241576) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 141300398063636) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792886373586534460) (lf 11945787412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122056529404058) (lf 981894675969933379) (lf 122056529404058) (lf 122056529404058)) (node (lf 125908377247941) (lf 9297969756748374245422) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 141301337702438) (lf 15638241477) (lf 15638241477)) (node (lf 3162391) (lf 115461874925636) (lf 3162391) (lf 3162391))) (node (node (lf 846773498580074636) (lf 6641539518842936737816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1504262754990161999) (lf 8043744288718243676218) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 9372026984762366017742) (lf 1157562558757945448) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3293509) (lf 1107970178647539734) (lf 3293509) (lf 3293509))) (node (node (lf 9002857885867424759972) (lf 8855274910680699322396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 2105352) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684415537855774774) (lf 1044946171204288520) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3342709) (lf 9002920925262728740900) (lf 3342709) (lf 3342709)))) (node (node (node (lf 84628054252200188107194376) (lf 954855485616971816) (lf 1098989367538319434) (lf 84628054252200188107194376)) (node (lf 4228341791) (lf 8855364989270316662824) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 10805411862) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711701987074490430) (lf 14093533206) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 160532187643941) (lf 1080981565829988419) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 9150512897748741242926) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 141299190431794) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408159) (lf 130855977467986) (lf 3408159) (lf 3408159))) (node (node (lf 130854635831471) (lf 6715425574329711493144) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027448525) (lf 9150548940839411433544) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804368) (lf 1157562559563251828) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3162451) (lf 945863679390810134) (lf 3162451) (lf 3162451))) (node (node (lf 135252279746738) (lf 6420223629252828135454) (lf 135252279746738) (lf 135252279746738)) (node (lf 8120901705) (lf 10805673996) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 9395552268) (lf 66528440393817) (lf 66528440393817)) (node (lf 3244411) (lf 1098986069003108390) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 42334217707533) (lf 810727102260609040) (lf 8781532982476628590642) (lf 42334217707533)) (node (lf 33539064487963) (lf 9150404802561591132190) (lf 33539064487963) (lf 33539064487963)) (node (lf 50033349713947) (lf 17248321572) (lf 50033349713947) (lf 50033349713947)) (node (lf 1702428837122097210) (lf 7231862344203410636812) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 102265185861787) (lf 918829986596020270) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564861) (lf 9297969755648862617644) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 1157552657918656538) (lf 778321) (lf 778321)) (node (lf 3227907) (lf 107763145932836) (lf 3227907) (lf 3227907))) (node (node (lf 89464347826477860678565896) (lf 9297843639466133225488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129206509478091) (lf 9371864822732938641460) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 945866983227408458) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 127550328324116) (lf 3260715) (lf 3260715))) (node (node (lf 16174686377) (lf 8043492070646436053020) (lf 16174686377) (lf 16174686377)) (node (lf 133055269994707) (lf 8855419053356566134862) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727329169461) (lf 90162369560584) (lf 68727329169461) (lf 68727329169461)) (node (lf 3514795) (lf 1126035154961088534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10035389090458612408328) (lf 900803493190197272) (lf 9002920942854914785348) (lf 10035389090458612408328)) (node (lf 855787295844221082) (lf 9371909846634584522782) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003407855819) (lf 15973228654) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 909804097791148044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939724) (lf 1080963973643788342) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 9371873825534146887724) (lf 565315) (lf 565315)) (node (lf 2105553) (lf 1157552658589745188) (lf 2105553) (lf 2105553)) (node (lf 3326217) (lf 16375513126) (lf 3326217) (lf 3326217))) (node (node (lf 163831125229578) (lf 6198808653873847435288) (lf 163831125229578) (lf 163831125229578)) (node (lf 114912724082829) (lf 9372026953419035902006) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740299874350) (lf 1157559258746617938) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3350935) (lf 945863679390810132) (lf 3350935) (lf 3350935))) (node (node (lf 64324987412501) (lf 8043591149838238384156) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 9298239996915272777818) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618382004) (lf 111055640772616) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3244399) (lf 9224317877447106904090) (lf 3244399) (lf 3244399)))) (node (node (node (lf 47832447000599) (lf 1144000075715338268) (lf 9224480030123436720196) (lf 47832447000599)) (node (lf 12685107381) (lf 7896026211044618059816) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 127554154201108) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 15570108436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 1144024264971190339) (lf 1318945) (lf 1318945)) (node (lf 125358554284229) (lf 9371765740242601426990) (lf 125358554284229) (lf 125358554284229)) (node (lf 15369543845) (lf 130852689133606) (lf 15369543845) (lf 15369543845)) (node (lf 3326231) (lf 134153572876356) (lf 3326231) (lf 3326231))) (node (node (lf 103365704188044) (lf 8855148807692109463576) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040714443) (lf 9371927876426256826426) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762097385646) (lf 141303619682412) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3457353) (lf 909817289648668694) (lf 3457353) (lf 3457353))) (node (node (lf 1098981675520925860) (lf 8043681221830785957916) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14967038163) (lf 17247289352) (lf 14967038163) (lf 14967038163)) (node (lf 140204310421719) (lf 1107996566926999560) (lf 140204310421719) (lf 140204310421719)) (node (lf 3277175) (lf 945846088949710884) (lf 3277175) (lf 3277175)))) (node (node (node (lf 118759605141657) (lf 1144006672785104936) (lf 9076897073632771997770) (lf 118759605141657)) (node (lf 8523341855) (lf 9298113868637915480104) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 134151224066070) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 16375513110) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229502117) (lf 1135026961187029059) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532535098593320968) (lf 9298113871936450363438) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1621361843598065704) (lf 1157559256599134258) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195173) (lf 130857453863016) (lf 3195173) (lf 3195173))) (node (node (lf 3288719377) (lf 7896026202248525037592) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 9372081006510169096264) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 909804095508938760) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3293523) (lf 1107993268392067094) (lf 3293523) (lf 3293523))) (node (node (lf 8120639543) (lf 8043537107742221467678) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 1157509776025010188) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955257345633878072) (lf 115458116829196) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3416479) (lf 1044946171204288550) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p27873 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x327c1d4856515f5321e858813897ff0b0c85e84c516821e9c8628c870d42051c38e813896830b0c8594a4d8586087426a84dd21660abc15c8159056a049c34a8ca3190e293464f4adf8f522ffc5a084b50d52103c85386930d1e12ec15c82b5054e05c426985830b1216441e18d0303e633bc67d8cff19d605a41d48adf1602172c57e47a997fe2d04354840f214e0ae415390df222205c4269859119f60b0c349868f056a0a9c2c485911a0607cc26281690f522b7c352877d21d60e4a888d0a70d522d045ff90df0d221a3c2658639043a135c16191111a9642cc64f5111843a42f410e84df055e0ae40ac82a702e20b0c8888ca7002642c4865511189ae0ad415c84df024e1a54349856502d22c2c52a8a9109ee2bcc1698aeca1bf1a5415c82b5055e34f4677859109a6137c26b8cbb024e056469c8d3b149b045c0a3856514992ffe35490a70d221a3c15c82a7099e18e410e817117fe326c69e816921421c7435087a71a76139c86f8d38989f0d0c1704bffa14e1a4434784cf0c72444410e84c7096a12b43548449081e1a4c25d82bb055e313c2dd85bd21b60e940dc80bd078a449c895912917fe43146518c87029a449409c512b85720abc1a1815900610e461618390a2530b0c10e90a10e3a1a843bd8390a24f329c6638d5b0026432c0a3912581f243e438c4c4f8586103c6278d6b223e445a627c2c3043a313c8598ca8989f0b0c10e840f098a1e9c3d486a10d4a1c743be8391075a4284627512185864482891d0e50eed44861d48390a17b0b0c65190b1217944468539110a19f000c86780f8a223133c88846cf8fe61b3a88fc3ad18cd442e161859b0b32069c8858390a23b1e4c3bf511b8586167c88b51138f821df25a0c6a92226160c2c48b4118692cce34a86930d1e2d0c59e8533166531be1f382f296832d046548d75058608b48834b4198de068c15382b503e6103c5a086a50f520b0c2624b4185861a4c34887330efa06945a0839095bf0b0c349868f02d2131456f8adb0f521724352877d07254466262870b0fea1e92637c1e51aea0b0c2078c6f222f0e4488ac77d0d4a43ea637c3ad18dd444e0d190a722231a4434782af054e443e11f8638a21b0b0c1c981a922171dfc3c98734a21335d41d48d188d53429c348868f0b1e10fc3548638a20f0794607c4c5181e06a2882c68f056a0a9c0f885e8968316742cf8b40a2071c2c34e872f035101660558058a203428c39750ff8d3a1c2c08750fd877a16ea87dc7a9098943e63f986fca1ef43d460784c4a1eb06f40d350f38582439a876d0ad0ec9325e0df84c5034e303e3d48a4f8f821cca354c21d081e293c6538d2d00260b0464b8d5b0d5205043b3d0b102791aa66538013096a0aec15790ed027a1c84354876721b20cd460750ed896a0aec157814d181f303c05e8030992f34b4160832f216a4362527ca4f043a325a875c5cd21d3173c58850d98582005c18c4c97a1b21e9c350871d192d436627690d8a1bf159487650d9854e0ae40b884c5058205a486c50db8d261a440e785bc952f42d418d4a918d2a1a4486f8a96949f0a9c15c8171043a103c25f84b509a6293c86d84d909ae0d2c87590e9055e0ae40ac86950d2234a45488cb8a1d3325c87490f18e4243be3c98766a1d70abc15c81590d2a1a446888cb7152305a454850db854e0ae40b890db21d543a615f801706320cc461e50db82d2325c38e86a10f4e43b434990e909e6436c69250ed8d2a229c26250eb82d2325c38d869d0e160432874c8a90989325e0b490a1027e005c64b4a4f89a634b420790dd149d439e18c87650d421a7e34f8002949f356c16080170d260ae415a82af1ade42d418c83311a2a137c26d84d702b2331c0938d6b1a96051c2fa8117149d42d685d8764a14f1a4434784d10a3e429c31d90b51879438e0db81e1022142d685a82c1081e0a9c15c817121c61e9c350871d0eca005c18c90e702d23102873d0df027543963f9874ea1c7436c85a50dd8d261a3c86e50e185a20d2a86fc6950d2214942938b0ca16b12d42568449054e0ae40b884d1099a1324349868f192e34b46948169216a436486ec3e30bcd431e863870aa1b30ad41538d33098a07e486e50b580261e943d3869d0d421c2c38e90c9027608b40a0814719da32e40db810303c2044c0854a91828e2a4454bca970a422a52853c2a7057205c428f84d1099a1a4c347821d0c6a429c2f490b521b234b4699816921421c7435087a7098a4376349868f113222b42e588a8a1b3087486c90b4a1b70b0426250d9802a435e16090d5898a1eac353c6a90d4e000a869c0f721a3000c867c6fd0fe61a5a866c0ab0045432e850813d2187051c66350bda142356a85acc97218a0b0486150a7843a134426681e1214e325c86280172179429e15a82a703f242d485390c9802604fa853c1e1214d42d60b48d2d0d261a3c2f383e3213e107c85a50c78d3a1a6e34d8002a18b05a465350c3802e430626290af027d42fe3ee871ca17b429c09f50bb8d4242e63d384c4a16b005416086950d2242d46ad84c50f4e1a8438e8765027a0c6485bc5250a4e2efa85ac2c121674284858c4c5215f1c74856c7dd0f4d42ae0b490a9a142429e08890a58e36428e3fa870aa143004c0b4813ea13f34f484ec16919ad0e36161838ca1370dc40c584f50ad9) (q (ReplayFast.packedGroup 6 0x2cd63478695167e1a4c5a180d9165e13c43488b451a8e148c55182b9055e05723c1c68f0d2a2cfc3498b4301b22cbc2788691168a2cd42cc878322770b7c8a184db1a9d1e0e348868f168a1a4c5a18b350b321a5459f80d9165e13c425f84b5056a0abc3c18b31069e00648c3913b1abe148c5518027125e4644103820322fa29928c3c4b5097e1a3c3488b450d2a2cfc06c8b2f0f062cc41a780190d262d0c27882b9056a351c2918aa3004e24bc8c882070406299458b80fb025d44ee34a86930d2213542dd84cf0a1d1e0e29082c71a211d3e1d58c648d33136c17040d98d1e1a5459f8691168a03645988521095a0aec15c82b5055e0a9c17480dd227631e459d8a2100ba261206cc6950d2612fc25d84b50f060364168831109ce144426a83cc81b31a3c34a8b3f0f06299406c8691168a12ec15d82b50d32148c8c38aa28d331a443478b450d262d0c59a85990d2a2cfc3c18a6509e60cbc6a38d5f09aa0bd434788c50d261a442e285bb0372161c67b81a50e5a1a643a782cb060e34423c1cc3d0d1e1a5459f8691168a12fc25d84b50a46466c5519183125e1e0c1a78311003213bc8c88b35232646548c651938d1e1a4c8ce8b42a31b1a3c34a8b3f06ea0634073869316861a148c651918d221a3c5a28695167e0dd40c680e70d262d0c342859907e646362ff87e90d621b1c01e47838d1e1a5459f8691168a148c551919b0d262d0c34284bb096a0aec15a82af058a0b4459a859907e6116c5f984ef0bfe1f9c3578783076a01fc4c2804f23192fce15c82b502590366347869316861a5459f8691168a12fc25d82b9056a464427784f314ca2fb4188812f0a46148426f8aa3166203ec1688b170b8a166c5f940cb8d221a3c5a28685095a0aec153846304ba129405a829d0196020406c8a20a3231a3c3498b430d2a2cfc3488b45097e12d45f685230a422a8c598919b2332464c1a78019004e00a449789c901ce0634231825d231e1b1435786ed016a02dc8c8919d87f645cc4c2519b8d1e1a4c5a184bb05760ad48c2c20923094666347869316862cd41f98691168a166434a8b3f17da1484598852315461a1415c82af0bfe1fa435886c717d2460c5f9892f09aa06342e285bb231e133c0b0919781f614428c7c019004e24bc073918ea32b165c1e651938d1e1a5459f8691168a0b44598852117d94646040868f0d262d0c34a8b3f0d222d1434284bf097612d415d82af079a02f42cb89c90bfe195c05587e90a4614843588aa316621b1c1a78027125e06348c7c375008146364e480290181195e12e84630bfe195c8c5c7e723131ffc3fe5187a30624bc002918580fe26128c1c4bf05760ae4013804aa3031d6438380f8a2ff1c143abc7930ead45f658b80fb03bd1b9e35b86e6a2f733cc1178d56a2f335dc1178cfea2ef0b2c8bac4c50e9e157e3f987a28abb157c266855ca2e712ec15d82b500f545962c79164a2e3164411e81b6a2df356c0b48cdca1b713742c390da8efb0e4c351c0030efa1f04351516d89d2155a8b5c23d013d45a638486b98fe61ae28b3d11902214596348868f0c6e110c354516385720a9c0b75161838603e24dbc68f092e130a4d8c9b104a6093c4db49b19362096c4ed515f81d602f28aec4a50ce6201c3ca515581d611ac8aa515b81d6098c14082bca2b345142245157831e05728aac48b0985454e20283c6a297122c629914a8aff1a541c2857ea2a31a542bf4c5388ca119c1704c5198a6314415e47438e860a72857c4c5215e04ea8a7c5650a7945360da85930b0e0f1a8a5c379060a130a8a2c39d073e163c22645efa28a0a722f5c5eb099e17ba8a4c8070dd5451e2c485e68f3b1adc3d0476d8d621fa2393c7ff0f051ad635a879d09490cee12d845f0a4e054419d87270f3e1db28a2c741100f202440346d98fea1b628a1c4d705bd4506151829f02b944fe2c881b6980714343084c019806300415e513d8a3e0d2a667cccf19a20af289dc0ed225a12ec15e473b8fd61cea89cc58909a544de07d826703ad44d626f834a81ab03a406a513381d203b44a947a98f521b6238fc7c10e3d44c616984d2a1e343c409e512f8b22134a896c0ed00f944ae074828501a944a627484d2a24f19e427485f0a24b146c26946778d0e19da888c7ff0dd9440e346856d053a1f243e58746a1d71dec86fc7dd0fed432e18382f2a18b137426947c38b1a134a3c3c8090f0d1dbe3e188090edd42f638c87b58fe61ed264dc6990f6a14a257ad11902191a7634e87a58f4a131236dc7c10db52a4634a86910d1e2ea429a8ba48e231a445488af48d531a5434782b9054e1aa428d8c9b02de1562356c71107261ab43c050b1a1f21c22526c6950d262932853c6ad0e45326e27586a897ff1a9c3904bb58d5a1c425a0d10302211a9639986a5167b1a8c0014adf8d2a1a4c27a84f71679293627a84f717691ea63fa87788ecb1f743b246a98d221a3c15782a7214e1aa431e86370b2208fa38ec74f0d321a5e34b80028d53429c348868f081e1aa43d48adf099618e410e8a4d194e34f468a80131ab62d046b584d509ba352c66390cb022e051c350c71d01ea1a843804b4185862bee1d491168e0f1ab43834a4d843a293464d8d0d00260afc84f90c0949b0a9c15c8171043a12d434a84bb149a0f0c5ff84d902d22d046548ca31926) (ReplayFast.packedGroup 6 0x2a4a5a1c4bf095a13ac1b24b3f8a7214dc3c84b0397162e242918ab28b67038c027820500ed16a62d485b309a515be346818b09ea15ba023c199008d1f6624686828ba72b6c8748b028a771c2c3de87d9021614ec27985d2966b429409c4389871206840244b3184e21982597c37f08ce130a2b6c68d0ad92c7e2db846f0cbd2c5e34882170b5a1832060c0eb01812c4e2c683a28ebf097432a46fb894e12ac1a646b787fe12441bc84c2884712943af80d0819b038c23e808700c2033421186b70df50aee15684b7057618b4330446181ce007423080b6954700a41369156951b08241fd86c9894a1b24039407b880601ea53ac5890c7129be34a869309ce1f2618387c8927713b449d4991840e047a49dc58b21b91cf61a1802c8d9b1b343a6876080fb1a443478a6f16fe0aec25f84bb05720ad4024893b00fa1cf44c84a6f85ca1a443478ba914de1a5462091630ab91b2e3cf86ca94df1a44347879105720a9c298853702ee2c4a01ec18d06ea00f2532c58109aa292627284d28fd3136c3f446f18f3e1bc2517c2bf22ed27ce2c084d293cb136c26949a393ca27cc4ee8093134527964f28a2f010e2d7a523cca70aca327a51aca35046608b46834a35995e08bc64749e5811a021452349c9846604f24c7c4eb0aad262666d8d5303ca33ca49cc25d08c6194c8c585fa926f0574081492f89be0b7a3fecc9f0bea32aa38ac7cb0e291fa63498691077a16142dd46e18fd61b823f3c3c502a11d163a2829c8f93135c28747918d1e1a548b9898f0d2a1a3c25682bb054e03745248791176e017460d47c781ca01dc02087c58dc21fac36347918d2a1a3c25f82bb05720ba40248b7b12721cf60038bd68dcb202439e46af8f3e1b9204dc6950d1e026c27886ae81371a54347809b16f51e0e252803d0d661e6a3afc6f50f291b2637087eb0f311ace35986c88d6f1adc3c846f590121bd23aec5d70e5e1ce63fa87d88d8b13442dd46b199ee358c15a82a70eb91abe27b8a8c8b7f137408245179a320cc4699409b89e629ba01ac0350d1e1a545c986911732026c29185171571089e15c82b50249071616780bda2fe03da04dcbed006a330c34782b9056a049466e811514e9012e35b86cc806b1a3c3498b970d222e6434a8b93006a29d4279804b1572040c29184d91a8d012e025809a813b0ae4153817081371a4c3478b970d2a2e4c01a8a7509e630e203fc59103b1012e349804b01fe1a5401a84e70a21012e349868f172e1a545c9803514ea13cc3488b99163e04142cd84dd09b2353a01ac68f0d262e5c3488b990d2a2e4c25d82bb056a00d42cd8b1f01f62ae42918bed00fe31944c4806b18f100d63478035126e12fc15c82bb009100d60258035013603ec017409b8d1e12ec15d82b5163e16fc349868f172e080c3488b9904ae1a545c9818d01ce03c434284b505760abc1fd86c5009a279405e87830d5e1ce43fe81c501360a743a286b10fd21d7a04dc1a30d1e1a445cc86850f8a28d404d809d16962e3411384570ca51f1615a82a704f607c406547838d261a3c5cb82030d0a1f9c3afc5ff09de2fca362c6930d1e2e5c10186911732095c34a8b9306ea0634073804b003203c40e387390d5e1b1401e404b85720abc0ae868f0d2a2e4c02589370d222e6425a82bb055e2ae42918c0b003603044f2404b897e0aec15c804a8ebb33740f981e501951c968ba82ce8e2f1e8c26246ed898a43b418b45c58d661f222dfc07f1311146615a82af03bd145e15c82af02b10c0628c84c70a2d061e3e5875e82a3171426585be81b31d743f587c681971a5434986910d1e1a1425d84b5168a2cfc5a180d9165e0dc41fb84f10f062cd40658aa3030e148c2b787c70d621d740a886ed060105460a880190d1e45cc4c280d9165e12fc15d82b9000e012c49741518d1e1a5459f80d9165e0dc43498b4309e21a445a280cb1546148c34281870ade1f143578725166a357c2cd8b1704b60ad415781510caf03c40ef40cb8d1e2cd434a8b3f0d262d0c06c8b2f09e21a445a282b5055e195c2cd8b1701962cc42908d4703be1a5434980ff01f61462376c2c50799032e3478693168645cc4c2820901ca036459783f70d2a2cfc1b891830e2e00640148027139224bc0c6918f0d8a1b1c36486af0d621acc37686e10e8e1e6c06580748e2f460c347869316861a445a286570b362c5c8b9898504121a5459f80d9165e13c41fb8371097e12d415c82af069e058416280f101f60c0453287610316047c35b87168caf1a3c3498b4322e626141048b350d2a2cfc06c8b2f09e20fdc1b88691168a1a1425f84b51abe17fc29087ed16621acc3af91830602195c162834ea3071a3c8b9898501b22cbc0039183125d2cd63478695167e1a4c5a180d9165e13c41fb83710d222d1434284bb05760ad42cb8b351546061c291856f0f8e1ac43f491850bfd2cd659a84d50d261a4434a80d90a1e133c2de851905720abc8bec0fb02b1195e00c868f0d2a2cfc3498b4301b22cbc27883f706e21a1410485ff0fd21ac432b80e50d8e2724012892f031a010232bc0190d1e1a5459f86931686036459784f107ee1a445a286850cae4634290892f004e2cc259ac68f0d2a2cfc3488b450d262d0c06c8b2f09e2351c2908b310a462a8c2cb83f709760aec15a8b350032009c49791852319))) (q (q (ReplayFast.packedGroup 6 0xe7a8d2c58f0745468e38e82caa34306e40d2519f86f615ea8cec3a50fa5466e0dc8150a333146c4f251958aca13f28c9c0a101d602e42615191831e05628c7c3ad071d46362c184d509a543a60f390e880d307a4034518b85ea0b2231ed0a7027518ee31e84d10c75461e08a80f4a30b0ddc16e518383d20442399c1e50e651be637c829c8ee30d5c3b88796a2e70cbc1d282e0a2cb135c8a182dd07fa11b426151378a26143c10d90ed88021832875c4d709a543a60de81a4a1c70aa40ac50dd822a2bd286bc1b9218b051c07c50bb8226040a856c5f50b491f4e3e984c4a13701ac683c0670db62cf2657c6a70e6a0692653c2370369323e26f8106984f0e0c0244c1b843a04f2605c79b0e59300e26f8bc186920b825dec28b01b92ede1d582ce9753047407a46978d3e1a5c85f90f90f7304f407c821d0f712e9e13786629733058c2b1855a972f0eac3e84b93845a1c7a4f2c58313c92e2e11681a7027a06e40a0810696fb17d43d287390ba92a3628d84eb0f8124e6130815c90131ad440847ff839e1f723fac4df05c11fce2fa83ad0b491fae19882ce8fbb164411e81b48fa744741c747d1871e1f2e89182ce8f83160c86247b9837206d23d8d0ef06351e7e16190d48d5b0b0c356469d85861a723c9c68912711dce0728a8c819b116406645b387ea16ca3afc6890ebd1d363498c02859f0afc16745ff8d1617fa2fec68b0bf902d607180b48167038c05940b781c602da339c6870ce519d634386748ce31a1c338403b81ce00ea164c2bf05910b3615f82cc85970afc16545fb8d1617ea328c6890ca10106073804080ef039403b407381ca01ca03ac0e500e9194e34486528cab1a2432a431785820c5a18cc2c106310c56160831486370b0418d456b8d1a15aa379c74d0de51cfe3cf87728df31e7c37c40038e7e000a39bc73f0e6d1b7e39f86de8dab1cfc36a46bf8e7e1afa36ec7930db91b4e3c986d28d871e4c36146bd8f261af23b8c7cb0ee11dae3e5876a8f131fac3c4478f8ffe1e3a3c6c8090f191ebe3e087d28dd31f0437446d18f821b423d5c7dd0f711b063ee86c08f431fd43d846bb8fea1aea3cdc7f30fa11e663f987ae898b1eac26244a58f4212923cbc79b09491e563cc84a48e931e5c25247478f2a129214ec74905391aae3a3829c80071aac001438f85860e3a1c9c2c30725033e07080ce807f039c01f40d181c20342576c51f15d915be1b8856e8fb31a3c3ec4b1f8d222c7a598c6911661011e077804680f703b403d4b7b84c2455a01ec0e700792de6109913695232cfc548404581de0112021c0ef008501260778048817703ac05d40bf81d602fa06ec0e901b915f634a857c8af71a542bd45798d2a15e22bbc6950aed1fde346909a80f303b403c46638d22198a308c6930c211a0e34786828c1f1a4c307460d8d261832305c6930c15035e07480d681b703a406d46818d1e1a0233fc68f0cfd19f6347867c8cc31a44330465f8d22197a32ec6910cb9196e348865a871303bc1c447138fd61c4a38fc1a90e3e04f23cec6430c7d1d2e14e84a50f3a1d2a3d1c4c516861e8a3a0c74105391efe14e874d0e951cce0d4813f0e3f1c7c39947a7802e435a3bfc4c5181e1eac3d387930fba1dfc3fb8b7b072505e626290ad0f7d05ce0b982a302f12db65b68ce08e5320243944af78cce2bda53ac6910d1e29d25bbc6451a9d2db667d81e51add2dae333879095db1a4434784450b1218da541c21d16812936526809a9503078410e81b694bb17d42ea4a578d2a295c52e84f709e62daa52ec6950d262e8c27a8b6c949b29745264a6d88820cb2534c6910d1e10fc31b47df8f821f7a3fcc7c10ff129762e78a5c8d5311143544a538d26294a52bc6950d2629a252ac4450c6d294e52a8aed14ae13c45294a4d8d2629b43498a81149a2a0a536ca8116ee13cc53646fd81f2157e262855f0df92a1e349868f0f222f042798a8696eb1a543488791177e185c5ac4a7b8b3229ea5a8c645098a187c86f87a6969f1f743df4b438fe61bf407a4b33a1461d42596c52100692c1617a811306012bde31090bb0fed2a1634a869316f22ef427b8a8494ab1a543498a5495e32e9c57b8535174514ee276853a95031a545404aef86a2058c2ae453b8d1e133c26686910a7618dc2078639043a0ad41538c2318921aa48b28445047a30d45a184eb03e6309c62081e5221a2e2c2e48b3295032a045268b7481371a4c347879101362c1427a8b7c8d3b188487583928a7713ac34782b9054e05c427384ed189a310461c8c2318922bbc0b4866703c222b434e853a95df13b427386930d1e310461c8c23189205a433380cb0f222c4417384f115e12bb627984f515dd29565858a5509ee2bb2595cb3f0d2a1a3c5a7853516a12b7e0f08c0e8e471c8c310873f0ff51c2e3fa870b21c5298688a839294bb1a543498a5d15be2cac2798b2c94bb1a543498a6114c613c452e4b8da232043a53ccae70c2e2c32534ca7714f213c45344b058d261a3c04d8a8e8ba7078c607453f8cce14fa065c6930d1e174c06585cb0b922b62065c68f0d26174c06585cd16091ef63fa87bc97171e442738c390aca30f2541c4f115052dfe66b81e519dd1fa66ba8d410fd234623d6c7ad09892dee2e786209697186c30c807c968b131c16e4a95810e2a92549ca950a66) (ReplayFast.packedGroup 6 0x137468e92271aed02de6a182c323fe355c26b84d51a3a2f146bb409794aa025a04ccd430d2a1a4c25d84b509be137426c8d1d078635dc6ab83a90aca17d45d6409799062eec2078b5f1892132c26486910d1e12d4256844b0c721aa466b821d03f6025c26e82c3217242fc6458013027a051c6594097858608742988b2b0f4a43ec3d09113012e327c5238ca90ffa13ec27c811305ea1a44349869517860e4c88d83cf164606ac5264097858642e485f90fb22261ba4009839321920e4409e8099012e0f541e9816b08ba052c0a6814701a21bdc88880b707560eb466584df1a2d2cae26b84d9058643ec85c9113217e2cac09e8147196e44846654b2b80260e4464983a9195107ee1618cab00262cac6ba910f09ae136468c8ccd0752051c0fd8390a21f004c1618d5321f642e42b286e9222642fc3c88099012e0e4409e827f090e0eb41d3814b029a19cc8a480b6965713745958ccc9907312426584c90d221a3c25a84ad055e0a9c52a910f089529565dd840f189229546a18d7b058643ec889839307aa320a5ddc40f1892132c29d86930d1e179c1e78bbb1a86308e1618a6097771aa461145d185861a4c34886670f4a1eb487d807d0e721cdc88985d107260e3c2cc8b4b074a357c8cd81a696bf31e46248d3b0586132c349868f097612b491f8b5f1946490c1f38d6314aa359c333807d177643ec889838f0b32357c26d874f1a21295626584c90d221a3c52a52438996312469d853b0d261a3c2f481e1058614c466e87a5214645bc088523f8a761a4c34783cf07aa179c6b14b5f989234ec26584c90d221a3c5af8d670c6e1aa466e4b5f80260204161868f096a12b415782a70c261084119844b048a2d7c5ba8535218131262648a69247e24ec6245241a1f203e2624cc3d189a3124333879100fa15943228c3909aa311291fc4c90a761a5434791630ab2310291ec441065528665128a1900be256291dd0e5059d2cae0a3876695c32cac570523986860ca291bc64f0e95475e00b86910d1e42e418d90bf081e04f410e8b4b0c7648d2877c22f181d34b63d38d2c999f1644348868f096a12b48eb4af1897e12b41b28af094af13bc5f98a5695df0ae415a82af054e359c0a38cce86370b0419880170f5a131485390ef02760c6c5778b3f1a2948d669b83311a3948ce3338d6a98c30bdc5f64af1813a2bc255fc09d157d315e8d5852e95df1a54347801702762bbc18d47b18d221a3c31b8639081e08743d84b71838603da2afc55f22c231825b7cae71a1a0eb462b4a6b8d2a1a4c5b88a6b09e62dba3d8c0170f610c5e00b8316a463045c07a90b102191ece5da87b2a45f07840dc81b2a3af18e431b823d089118f608991d6862f18f418b4a518d2a1a4452884f315a12bb616190b894eb0abc1538a7515da08fa534c58f14d12f1615f86930d221a3c26287170eae43e416780f9075216742cf9213178948b629d86950d1e0d7c2ab47238e4604fa915c40f08822bdc1198ca8a453167c37e522787521f4a912d10d19d5488e25d84b5072a0f0a56ac6930d222b52910c3a90719487e8ba82cca43b05a4086521b802e42fc3b2813f167e0c6a350c6a102791ec63d8813e94f31a543488a78a43346243a447b18f621c8290bc5f51ad52bc655f86950d261a3c578516782d2459a90acbb5022131760b48110961b10745304a1d8a662c320fdc1fb0ef526064c0805d14392bf669c83a91a9d2b9e1d483af18b92b8657086950d1e2b9c5754ad595fa2bfc2cd8ad4a42735043338d4295cf14cc57352119aae199c6a9471f845e004438f520f8756319a87fd0ff0dfd431e863810ea41b05a46114a938d2a1a3c54950af82d242ba55fcb3f0d2a1a4c3478b0b0a662c42549cabb15262a6255dcb3f0d2a1a3c55d8535157d294e5298b3f14ad2fa6008813a97bf48345f4811717bd483608a811d19b50a6e07387970f2a1acc370803f053601da905c46508994826136815ca40f08648965205880a0ff4179520389b60efc900c30505bd47fe2b291ab0a5930ae6148c2b098547f62c78443074113ee2fa84faa15306d40d9821d03c242a28fdc20b03e931d6082826722ad1cce116873298e731d463982bca3f305a457a51f78ca646243a151f587aa0e3a8ddc3312375008e18c808d004547c60f2810e8fb31f6414691f10cc547ce0f4810ea3e3129c34151ef89be050408381b9065e149c3fa83a50b4d47b622191a4a177050485d51eb85560ac40ec51e983ce06a239fc73f0539479e320863908d247128f2c1e50215478e0f281a4a3c304ec0a091df8206044c08651dd87024542653c591039a329a8edc38123b3066c2bd51d7837204128d0c1e5021e044c8d051d58fbe1c328d0d1a10209474e32784570e9501a61ea80688bdf17bc33a51d1839e06ca8e7c4df0afe067c0cd810283a3048c0e885bea39b103c1c847eb875e1faa8e5c1691d3518f631e8768a393163c1d0839f07b210d23ecc63f0c720a343ec51c78c8218dc1328662a38b09ac33151c3842218328e0d17f01e946fe38081fba17e04f20fbc1fb054207da8dec11315e946ee18c840f07420e9416751b9877a0b7a8dbc11b021d46d626b830705b946ce26d83bd05c146c60f481e51ce146be10d860c886b10a421a84c2a35b18fc331829f0d0546ae3da8716a353136c16e51a7877a)) (q (ReplayFast.packedGroup 6 0x14ec34a86930d1e17d42cd85991a66179c9118b2101fe2b020a5c2bf0d2a1a4c0a58b8f14e2166427b87a2830712fc04b84b5226a136426e84df01fa132c26486950d261a4434782c10306353c6878331006a096c6a986671aae18dc18d8b91171e0b1c2e49223170d0c6e26584c90a6614d43d8425b899614ec34786930bce0f3c26f84d91a1e137449d8d3915fa1f4a0c1c4dd09be025c34a86930d2212d4256856503060cc468b831b178617d428b893b04b6343468e8447083a2efa18dc33109be137468b809709961324348868f0a4e191491a8637081e0c6a12dc68f0d2213242658639043a18dc20780970a761a4c2f385e912760f3c0f08d0d199e48920c1c5650f220b0425f8097096a44d426e84df099614ec34a86930d1e1a140a58b8f14e2081c27b8b670dd22f343f38b8507e6116c0c18d750bf6179c3f782e31702120c1a986b48307081c333866f23fe096c0c191f68fcf345c1d287a3a2ea0b22374c6950d262e3c25d84b50bea0b1c2cc83c30e2e24ec87282c91a310b1e34a8693171e16645c2414b8d2a1a4c3488b9114e613cc5ca40fd9a5a025e0a587e70586025c26584c90d221a3c15c82af02b2137c26e80fd058e18dc207922d1a2a2bec6b540fd8992025c07e922d1ab50b1e9168d7281fb12d40a582af0572056426f84bb189213741e180fd09b21f9c04b84c9245a1a5434986911a2a35ac6a583a90c8a2ebc5d884f314fd052e04b84c9245a1ba46b787a30296135c26d92171a95052e3f384c9245a025c0a587fd05861a5468a8a4d148e2ad456390fb22260ca419582e3081e2aa4163838c948f1a4404b84c9245a356c0a587fd149a294468a87e706520cac20782e3148e0b0c3488521155a43ec163911307192946564852115612936264922d012e34543f3814b065e291a3d1c7e7099248b404b814b0ffa356c34a86930d222b4c5678521149a1f9c264922d012e356c16187a30e2e43e40a587fd0d261a54567869115a6148455b8d4b09be0b4c6638aab09ea03d2374c14b0ffa025c264922d1ab61f9c16186950d261a443748ad3159e148455b8a5109be136c16b8cc71ad648a45614a51812e13249168d5b0dd21f9c0a587fd0d261a54567869115a61484526cd15148f2e5c63347a382961ff4264922d0fce025c6248693097612d426b84d51a2a0f0c6b583a915851ba63f384c9245a025c0a587fd18921a4425d84b50dd2352c26b84d509b234541e18d6b198e0ea41c78ac50eee166c92046e98fce1324916809702961ff416186e909be136c6b587d309de0ae415a8599024e2942374c7e7099248b404b8d15241e132491680971a2a1f9c0a587fd0dd2137466382c3148e293427b87a2949b132491680971a2a1f9c265853b0d1e1a4c2f3814b0ffa356c34a8aa9059a0b8c3a987550f56444c296838d065e103c1924a4789e213cc50ed1c105991ba668a82c30dd11ff604b84c9245a356c3f382c3028e331c26f84dd1a2a1ba69138d6a8297025c264922d0fce132c29d86930d1e0f3c2f38d6f07aa31f204cc7fd1ac5025e6248b5f012e02640a586e90c8a287469f46e9829602645af8c49148e159469c84d90dd1291e0a58c49148e34fc04c8b5f0d2a1a4425d84b5028e32ec26f83c31a1a2b9c5d74a479892052c04c8b5f143b1374374c1471975052e04c809716be1324161814b0aca1ba485c87ab169e437c294832f06560ca41a8840f0a7a04c430f46e9812e2d7c0a585650f22199c04c86450dd235d426e87fd828e3332374c5650f22185427d414b812e02645af84cb0a761a4c3478c3909ae13540a585230c8a149c3c88d170cce35d42f383cf148d052e04b807d0cce12d461c84d50976312426b83c3058602645af86950d22052c6ba8d1907522ebc38b85252475052e16184cb0a761a3c34985e903c230e40a587ad0dd2483490a41fb80fa1a543488a1d15f1052e90684b509aa12ec62484d7078614c434882b9054e05dc5b78afe8133025c5af8c4903f605ac0a5809718922d7c0fd87910aca01f432287fd02d6132c29d868f0d2602642f383cf09ae135468b8a47972e31aa3fecd3909aa34fa0fdc1fb0fcf312461a41fb8132025c5af81fb09f6185429787ab15d91bde3d5852c8dd3336c26a8ce289f7132c29d868f0d26179c1e78c2283f71324197832b081e0b0c265853b0d1e1a4c04c85e7079e298204cc09716be3124309809902d6484c16186670d2212ec25a82b9055e07ec6ba864507a6135c26c8d1907860ea40ac8ac487a7354c2b291ab0a5507ee3498691097612d426d84dd199a1bf40dc87e682d71e44290807c81331a5434980990cce01f4322814b09ae135426c8d1719960afc38b90f921ca03d458282ca82971e442b286930d2202dc69c84db09ba0b0c6878cbf0e2e43e487280f9059e06e41d28150813335041618098816f1e4403e856516ed026638b91ff0f6a354c29784d50c8a35d204bcb5f1892132c26486910d1e025c31b832b02960cbc6bd809919a22bbc05b414b899614ec34786930bce0f3c34884c9012e18dc6248d4316be0cac197814b15de05ac16184d703f505ae34786910996132404b863718922d7c29d86930bce0f3c195832f02962bbc6a182c302d613540fdd1ff1aad05ae68e8d43058635dc1d4872482971a3c34884cb099218dc6a182c309be) (ReplayFast.packedGroup 6 0x1a445814097812e027426c822681fb1b3417f409d97e6025a04dc1471abd025e04d8317013a149407e85650296025c1608331030e32fc68784db0abe353a0c3c4d70b71025e04d8317013a149407e85650296025c65c8d2509ae13546858d31057e1eb4383916118b5027607e82c7062e026c2b280970d2a1a4c34884bf096a027469284d706020d2c68582f511ca45da04ec2c704b6025c34884bf095a027427d8097097e12d4169834a813b0b1c03e80fd062e14d43498691030e027458741878d2a1a4c18082c701fa0c5c04d85650296025c34884bf096a061c5b4834b05ae136c89d8b730a32167458e418781fa026c18b856517960b04163807d0ace096c04b868507ee145c0c390b906361d946ab83150cd2104c3cb45178d2212fc25a84ad05f60b141a584fb86ca2e0a18bc4bf012e12b43488695058e096c1b28ba4858f096c04d814b01fa025c26586950d2612fc25a84fb069614fc16384e106020c5c3c885170cde2e3c5c082e3170e17246ba86450dd235ea28bc53b0d2a1a4c34784bb096a179c49d82e307862e8c5c08b9b0662166468b43178a46148425f8097096a0c5a163c0fd01360b1c12d853f0a46148425f8097096a13ec18bc34b006a14d418b42c7858e1a3c34884cb099218dc207853f09f6096c04d85170cdf149c2dcc2c1012e475a28bc2c10b710b1e3c884d50a7e0b0425f8097096a13ec1a5825b013603f434a86930cde484416382c1012e199c30a85170b7119be3c884d5058212fc04b84b506961a54256893b088e19bc6878d57066218545c4466f896a025c256893b088e132c29d868f0d26179c3c884bf06961a543378615058f347491a82c68cdf1a545cf82e3150914fe27d853f09aa025c692825b097e12b4337836514ad19be25f84bb062114fe04b814b197213ec68582bf01361a5434984e11a621314180875705ea14fc29382ca89f7026c04b80fd09ae136c27d8d251a62191469b866f1a6617d4578466f8d1e1a4426484cb0c72087431b840f012e14ec34985e70bd224ec1e781e11a42333c8868cec89f719bc3c884db01fa1d3c27d86e91aed13ee33386151aea24ec27d8d3e8e9f03f40a5809b04b6135c33780970d2a12fc25686450dd233445ef836514ed1ba634786910992132c31c821d0c6e103c160921b217119be26d84d704b6026c04b80fd09961324348868f0aca14846928d4f058219146ab8637081e16e685a831484b7026c07e825b09ae16e42b28c388b7316e412d84db09ae03f41a8814b0d2a1a4c60f8c39188a19bc16a86e917ad16e607e8b3f06a21d3a12dc0fd012e1a5434884bf096a0d2c12d80350b7214cc5c8425b897e12d412d809b097612b41988c2a8b7303f404d84bf012e12d41a585b9167e1a5404e8af28f471db43ca425b81fa2cfc1a8825b0e9f02740fd425b812e052c65c8351013603f434a869304b6135c26d8d251a62159433782d517ca1ba608e8a7b151119be04e8a5284b7026c07e8097097e12d41a5825b0b7314cc596425b812e052c65c8d0b01361a54349825b1a62138418082f5145e149c29fc2bf0f5a1c5c38390e501f2167c166425b812e342c15f84bf096a0d2c04d86950d261354692825b0a4e0b1e5388b8f09ee45da12dc0971a16052c65c809709aa349415f87ad0e0e2ea45f241838d2a1a4403e853315a105e60bc853e813703f404d8d67012e34a4160866f2171026e07e814b0306358c04d80971a52132c34784bb096a12b4309866700fa096c16385b9088e2a1c6a384d709aa0f0c6af8599175516e60c18d63012e34a416084cb058e2bdc10e82b5055e0e7c37481b50b72077a374c22f19ed0b1e207841d074634ea12dc0fd0306358c04b8d29058243ec3ef8667079e175c63c81e919b9060e04b8d290582132c29d86930d1e179c2f4893b079e078469d8183161a359a0c1cd3b012e132c26486910d1e18dc31c8ccf081e08748868cf68137052c66180971a520b0407e84cb099214ec34986910d1e026c26b8d4721f642e4889818304b6358c2f3893b079e34ec1c9840f083a18dc6b3425b8cde096a0c1c6930d1e2a3c08e8bec8137025c69482c101fa12fc25d818309aa351c1638d63217219bc6b386670622026a337c0971a52132c26486910d1e18dc31c840f043a486a163c4d5012e34a416084cb0a761a4c34785e712760f3c69d919d1a8e34443a782c689f343ec1a9ca4f03490b1e34a86930d1e2eb45d98a7d0a6613d45ce82e314d5060e0a58d110d2a1a4c2708d5f06020bd404b8d2905821c5c87282c70599052e26f84dd029634446af8183058f0ebc632418389be137425d84b5079a060a12dc6671acd060e26f84dd029613646a380970306096c69482c11a221a4c53e84c509ea1d5c166425b9abe025c69482c11a22132c29d86930d1e096a0c1c14b09ba357c04b84df09b2351c69482c11a22132c29d86930d1e060c12dc5f51ac6179c49d83cf244e34ea0c1c14b09be344404b8d2909b2351c16087170f32318427c414b812e136426e84df01fa060c6928565029634946988d0b0d2a1a4c34884bb096a2f0c2fa8d33127634841e183a9175d052e04b84df1a1612fc25a913509ba34c426c8d250aca052c15f84cb09921a4434785270c8a34dc31b825b0e2e1e6427c82f717c9096e04b84d91a4a137469884df0996)))) (q (q (ReplayFast.packedGroup 6 0x29820d6c0991ab602dc04d8c4d0c2a191435685871ad502666268667013205a46734099816e31340d682af054e026c33380991aea161c12082c31ac61dfc11781af057207fa0d7c5230a6a321a0d6cc4d0136199c04c8d750b0e1dfc11782af054e04c612086950d220ae43584099989a199c6b180b705861a5434882b9054e191404c821d035a06bc0d88ad1026207fe0b8899c8363358c04b853b0d2a1a4c15c82af028205648cb83d2835f026c05b838b0b2e16546b18c4d0c8a12ec25a914d0fd106b662680990446087404d80b70716165c2ca86671ac619ac33482c3012e14ec34a86930a6a159c2b48a070f4a1c5c28890a30f36044c0d681b103c2042c67341ad81360e2c2cb85951ac631343228517179e025c348868505720abc0dc81ad0b4e168c1d283f322120e9c3a58c4f03fe057418b8aa08133026c05b838b0b2e165462686671ac6191434a869105720a9c04c81af0d61026605b8c4d0cce0e2c04d82c31ac619142cb859501321c64349869105720a9c3f4853502e22b5c56a859d161d1fa634a86930d222f0c592859d175d1c6604b86950a761a4c28785971ac60e2c161809b09a2313428b84bb096a0f0c168832b081e2d4204ccc4d0cce358c04d80970d2a1a4450383d316c2050404c81af020d02de04d8c4d016e1c642c2858b145e1fa46ad86671ac528be9198d748fd302dc04d87190b1631342c9877f045e19143f44a078aca48423bfc77f19f51fa615782a701361c642c982410b1602dc34a869105720ad45b0817103e62ba4594853516d91c6605b8c4d01361a5434882b9055e0a9c69d8d3d0e3216042c68d3f048233bc322822f0d632d8429a817515d102de04d8c4d00fa02dc2c0858b1a7e191469d40b780fa1e44626809b0d1e0abc15380b70d6234ec29186451a7e161c1208cef045e23443d690a7213e04e2358c09b0b261ac415782a70136164c1208585012e1a5429d86930a1e01f42688c4d0a2e19148bc8d751ad61fa4915893b85ca0cb205bc09b189a24ec5038d471a9634e42c280b6940f0abc15382410f22026c62686930d1e16e42c28a0719ee357c6b1822f0bea2d92503c07d0f221594502c6451ad516e62dc8d3a9277026c62685930b0e34ec05b8d3c8eff199c6814719a42634f2388c18714891ab61618d6f0efe33ea2afc08713b514fe0df8c6483f714742694183a17604e204ecae915d61854572409b987a026c28b80970a76134c28e8c408137025c29d84d3189a026c5a5809d0c8a18543c885230a2e00d418f80350a62313428b80970a761a5434982b9055e0a9c0b88a9315c205640ae82410686436c68b80b719c60afc288816923790276626809b169614c428b869105720a9c906817103f622ac18f87110282321a04dc5310a2e025c29d86950d261a4434782b9054e14fc269855f0306179c2f483cf03c205c404d90db013a07ec1918b070a6a2efa0fdca9103f50276626864519c605a408886ad1275026e29882b9054e14fc0c181710d2614ec34785e903c2179c1e78c4d012e134c2af82af02b202745498147196605a408881fb0c8a185c356809a8307313429f80970a76134c2af86670d261a4415c82af140a33340ac8099013a2aec0c186450c2e35d409c85bd0e3206e492041838d22060c55e4a05989a157c33385310a2e1a5434882b9054e436c6ba8645140a2efc1918a9102e207ea502c5310a2e1a4415c82a70a6a14cc0b88af906462c1a2afc5310a2e1a3c15c82a7006a0c7c1908ba1167e05c4584453f989a157c322807d0cce0abc15382410a2e14ec34986910d1e28141178a351a06179c2f483cf0a7e159429a8cf3140e0b0c47f844119dd281e04b86950a761a4c2888113189a08bc0f087ad176a042c669453f989a191428b80970a761a543488b75120a110485c84c509a633bc3d5911d06424884295838d19d605341d28c4f0a7d28163228691119e2d422afc2af054e090404b86930d22281450385bb0b7a0e940dc8c4d1466157c11787e9145d157e6818ceb0abe29bc6794a33989a025c29d86950d260afc51784c5045e1d5c681855f0cce33cc0b5918b0a1d1fa634782c3057e234433387e8945f313457b87ad1a061cdc0d34a07855e0a9c1208c4d0d1e35d48bc866711a22bda49dc93b1a7d2816349853b2209278e15382b503e1267653c87908137025c29d84d3055e0ae40ac86930d2202744ce89e315c206ac2de809b1995278e28b851d2185267628b80970a76134c28e86930d222a4c69e8d6b0b7616f41ca81ab1549027628b831f064602724cbc5170a3a48b24cac2bf21a9251e243827f22b91ff613f86748db734f41ea8d6e80c71b6c03147d187521f423f3c1bf09f11ec63d287a123291d964ce805b12991d3e4cb805d128d1bbe4f18a33010a2d22374c44301411b364ca8a07011a281234cc395089119be05a803d0d661bba2dcc5651a7900d60b58034813b1a54348809d15662b342908aca813b050434a8691216e02722afc56516d5156608d810c8a7f0e9434c8c13075a2fea28cc233027d145e3d38c3089f7051c07a44bf93f6297c02e89668827078c0d2431ba41a310218bcd63029a305218ad0a702790bfe8689186858f17d42b2890284b70afc3d642278b0e134a0c3cb5d010a27c204bc4c90d2a1a3c29d80970297458c2ac409d8d2a) (q (ReplayFast.packedGroup 6 0x27c23580c082b7056c155815e82030ac4154820b02ba0402526c18d06ea15b23e2c20907f601d43e2803e81a309f40684a47841a06440964a35841217ea24dc49b01b9168e2c985a3225606da2d1c5930516168c06d848f074528ce1a18b4482ab129c259836482a7054c0aa8098945f0a3424985e50d05281e1358b1e8f230b8c3c882dd08da24ba502c4010c15278e1c3804893bb0dec2bb49a589be04124cec2930936036a4cbc4690cc1159e1d4856693131234319867e9277102c203892e926718ec32085830cc51fa62ab8561032b06548a847b38912026c1ff83fd125d1e460a58491125e0ff404d477f89be1fd419582dd080a122c23283790135174624485d08e9b19142d34719a432194a36dc4eb0ab51afe23a80c08d6f11c406046b1820e084c08146ad85ee0b2a354c3850af91a56236809a84cf040c13381048d270ddc1b24691892e1a02347c6bf0eb11a16035800c8cdf1034903466b8a1a04ba334c48b09220e8a324c43f234917461ff816a8b970d04182809a8b7308342b445a38516125406e4569832e098404c4567859e448c1c845458482027a29fc593073d14ee1c285768a2f0ff427fc4910135130e27486790bcd12ee2c881b4896b0b0454b44ad8b2206ca21ac1e3218d0f4e136915e874f1004307431b87fa0e541f343178a36138c8c642bd84361d32101c2030b3617ea15cc26f0cc10ad608d84ff0f66043a157c5450af50a9e8c686628493259452d804f1349091e1878514844710fc19541ff8b1244a20eec46708da0e820edc031005a066402441b18a3a0d141944035806a45920d7c035232506b601a91c882f300d421a416b806a2cba0a5c0350d6d04c601a914a819700d48aa40b7806a456a04dc0350985026601a82bc812f091c14f824880fb077415481da806b00d404c858300fa025c67f85170a3e29d46ba89971ad61a443478ce30d5205a40f28a830c75025e04b807d13c5025e04b8131013617d405b89970a2e00d428f807d14ea1a5434991631616032c56d409b81360b0c03e80b70a2e00d428f8a750f4a1ef44cb8d6f229e0d4467386a9065904c64cb831a819715945b64097932e0c6c04d82c30a2e00d428f807d14ea025c29d86950d26032c6738d53237a1442065c517006a147c03e8a7501360b0c87d8a4f098a4474348916301960f3c0988cf319b626241c791e30b3e2b72098c09b05861e9485180970a761a54349851114de044c913807d19d6479466a40b7816e026c03e8cf7006a02642c18d5f058643ec527853f034d02de03e8cf7006a145c348868f043a08b431d84451945026e28b80350a3e29a404c85831a7e34ec03e8a75016e1e943de8d41013634e42fa89971a7a2afc84e914e816f145c01a851f14d201f453a8d410132160c69f809b1a7217d434a86931206265c2dc409b8a2e00d428f8a6901360afc5378d0c81371a4c34a853b012e14440898517006a147c534807d14ea35043d290a319ae2dfc087409980fa145c01a851f0d221a3c15782a70c6e18e4222823e80fb145c01a851f012e14ec89740358136134434a868f0a76052c04d8c4d016e0b0c09885810b0e00d46b78cfb045e441c6704035826205ac01a809b0b0e31340b4822f19a500d662680b70586026c0988587013201f43c881792172437c324864b0a4600d415782a704821a3c15c8aa70c420574013802908420064499866f13b905e604d81310b0202dc1618d630f5a1cdc0bc416b813604c42c080b7058642e43d68717217e1cdc872816b02f2358a0b5c09b0262161c04c807d0f22313428b80970a761a54349816b006a1594291813917d208bc8bd8c050a1e0d0c17a82cb19d505e615782a7013604c42c38241013202dc62686930d1e33dc11785d1035217345b24131813201f405b82c3189a026c2688517055e0a9c0d68131043a09042c68c450c8a358c8b78af702f2103c1a8832c82633114626809900fa06b4098809b05720a9c322822f19ee16346b181af02e2313404c807d035a191405b838b0586026c2688517012e14ec34a86930d1e12ec25a8b110b3217d40bc8b011a8e0d441e1850f05a20ca20d7c09900fa3134322916e835b28146ad413181321a3c15c82a7026205c4671816915d504c6349868f01322d9403e80b7071612ec25a8599078e2d5204cc0b7189a026c3498691055e0a9c04c85810b1a09040988cf71abe08bc0d68131189a026c04c858d19ee08bc05b85811abe0abc15382410d260ad430a910b2236076458d4131816e0b0c88a80b7013602642c68581189a04c43228cff0c2a185c16186930d1e0e4c1e78adf0bd504c60d783cf026231345a58c23016d06be04c868f0d2617ac04d858d13c504c60d782af054e026c04c858d026106be15782a7013602642c682410b0202dc62686930d22356c6b58cfb0c8a08bc0d6cb6305861a4c3478c0f0f5a078439b85eb034e0f3c2ce87d2813302dc626809b09a2145c04b853b0d2a1a4c04c8d6f035a06c42c38a2f035e17d42078d4b1276143a0d8c0991ade06b42e581b1016e0b0c6268c0f0efd06b60d8809901361a4c34882af054e07fc6b58587048206b45b141ff8132356c05b82c3189a191438b879b223e16820d8cc4d013235bc05b8b4b0c2e06bc05b838b0d261a440d88bb90db631f20d8c4bb095a0f9a0d7c2c30b92) (ReplayFast.packedGroup 6 0x12f425782b3054a00ec341867f0c1a146c2c1863e8077094c34480e901d6267c13b80ef124a0fac01c80df09820adc2e385db138e016c0fe8c810cf215ec4f6818d045a1d0437281ea807312bc1528613007619fc04e85db0bb200e411980e901da12dc15686130cc203bc06f80eb09820adc513893116ba27544c38b57164e1a24231825d00c20fbc24081fd04f631dc3228c7f0c0245445ac818d06ea1d2a01cc613095e0a9433f85c70d0212dc156866101d2037c07684170842106c11282990abe1a2401c80870cee286451283ef00eb1e543c483d680731a2407480ef01be03ac4cc89231386274c02d81fd04f60fbc1eb8c770f161e1c32586e70e821d1c01c8074844b03a40758646813b00ec25b82ad0c26198407480eb013a0894323c093011a18644d042258c2612bc152867f0b8e1a0407780eb129208943238677010e248c1ba836b13ae15244e7464785320fec10484b7055a184c330855f0d12106c20b80ef01be03ac26082b705361ad427787ef22a217ec323874b0e22021c491818d13ad1c4607780e9125206345144225896e0ab430986610abe0a6425782a50d0214c433f85c70e2208924a4c0e901d628ac04389d88abf03a4075855e8e2303bc0758677010e09f449189b906ea152c4eb467781de03a4494837506d628a42a48a22853303a407580ed1292021c4ac4225852e0a5414c841b082e03a406f80eb09820adc1fd829b0d6a13bc3f787cd22a217ec322856b1452021c4eb409d8c2612bc152803b0d0214c433f85c7096e0ab433080ef01d2037c26082b701da02748a8895d044a289c4988b5d130e2d6c5ac868904ba08241fd818d06ea19dc02586e70f7e0314115c03d015601ca112c0ef01d2037c112822b07d602145218a45125a1c44520495d81de037c07580ed13aa27c44f78925129e27b4112822b0e231a2410483fb031a0dd43df86778fe21f3c2fd86450ad5027630984af054a00ec33f85c70d0212dc156866109de08cc04e4509810a118c52243eb81d203ac076895d010a253a14dc68b04120fec3d185fc813b14c407780e901be03ac0768a2712622d744ea898716b61a24231820907f617f43f687ef0b8a29345ac8549169a12141b586b4807712dc15686130cc203bc07480df01d6130415b80ed13461a1c3888a2d144e24c45ae89d5130e121c231809d07d606340c48b5914ce4544284850b16b62d1c1fd800706e61e5c14d86b3015600ea1f5c0eb13aa12dc15686130cc22d74231825d01d2289c243827f01da261c07789310d0e037c26082b707d60a743df88130cee171c5688b5922a22b545ad8507168e0dcc1fc874a95ab03ac4ea84b7055a184c3308b5d08c603a4513848701da261c07789310d0e037c2e483fb16ae1ad41b9836b168e0b8c5a64ad181be1efc3e780ed130e03bc49884bd05660dd4526874b09de0fec3078b5a87d703a4513848704fe03b44c380ef12621a1c25e82b301be08140fe82090402299c5938b5b16322b3c5ac837515a2183c55985c70bba2d4c33b8b5707d62022568c4ef0a1a15b45a387cd07f21ad2567c4c1056e14248a8409d896e0ab4309866101d203ac4d18711145a130415b85310af62d6429a809d159b0adc15281708d5700fc35986aa8e2303a4075861b0c2e1c42516c0e901d618542afc55f1459056615682b702b12b2e2d786108e6705a43994ac9868648e4195813105b92b1e10581f895830a442a98176957f11ac1e946a38d460e4211ac23503692af60a280f495770854204912c87e70fcc2cc85fa956f19fc18b8682956b00a435f4ab3842e16c43084ab1877e0f0404d4aad8026000a555c18f02ad2aa6195837706592a9e233834c8eab1d548898a8e8f67119c497837f0f652a865368441152f13441d14a9386860c9a2dcc51f238d145e14081070b7216fa0eec3770b1e07742c791a50a2e0e82548c3b722852a3e1d58390950f14741964a858da21c0a392c2bf0e492a0e27290ea94ff0b0c88b4a7d89ce0c1c26b851294f7130425b834b14e909065378a7904820c7453ac0ef01d600b251fc67922d928f60e785be848328f4194832f01de03ac53c873d14fe090461b80010e2e439416582f717a928f607780eb064200b453c424189ce09024c5c0e901da2cdc51e805b1315263607480ed167628fc02d898c848329d425782410716135425b918d09a6112c2c38a7a94f300445fb4a75848229d453c8329065e0e2c25e84af081e0f9c27382f300220c1c6088567180d29e6194832f048203bc075840f0e7a2a0a53ac32909ca29f42698a7909b229d2541ca7f0ace310a53fc4bd095e130425b8c2a94fb090425b84af0716162422585890b1a29ee07480eb055a0a942a24a79898212dc875834e94ef12f425b83c705b129d615682b702b229ce07780eb005509061208c33088229c60098c1c94df005c6164241848203bc075802d14ad29ae0f1811084830904534c01700263252530c6010b79296e274858b09a509061208a57802e0044604424194ae03ac074809f01de00ac0a0832f01d203ac15684c1096e0adc15280171a3e34243748241057234d469381590b2644d452d8d2f077a073c2e14a5b8002191462b4a57898212dc162834a94ab43c486c4a538dc21d12528c4d50c021452352c6a503511a6623284890d31057e21083928183))) (q (q (ReplayFast.packedGroup 6 0x8843df8189031a27fc10f8a40844312f40748205040227fc50a85b10579071e25e82b301d2204c40286730b8e18342cb85ab0441061625e84af05660a942ec808f8c1e2adc306407f81d203ac1398279143608944d1407781d200ec04280ef125a09441f580390566037c07582ad00fe27fc0028189040a06144d1822914821a341ba808f04e6286c1128a4309e601dc3e38041009a1b1c50a876d0e2617fc4c885970cad01de1028189000a03a407582ad056e006400d80ab0d9a01dc0b086e301e21c544c8408f840a0624002829d011e1b2c0e3422981de03a449680df09820adc2bd8549011228dc507836b04ea2f1c355418587d6081407780e9010a24b40c4800504a2037c26082b70d0e09e404787bf053a02ac40986cb0082127c1ba8675148214c42bd407f81d200ec04280ef125a0fac01c80df01d60ab425b818500fe0a540fe82090402286c5218a15159e29041ba8225134608a42e385dd147611fc33988110d6a1424126c5ad0cc508a607480eb010a08944d180ef125a0dd412884bd0566037c58b860f23861424522863b09de165c6bc86531002200c2e286b50cda2932112c4bd095e0acc15285db0c1e2adc8e1407f845201fa0f9c4af05660a9433f81f30b2218fa101c4af05660ab425b82b7054a1984331862500b2080c09386830bc61f02044c4c1056e152c2bd407f807602140c280ef01d224b401c80df01d60ab426084b7056e01fc0bf818d141e2904157857b043e14c42a6854b146228dc4d1893306e6120c33086750a12202203fc03b010a061407780e9125a09441f58039097a037c3df8745053a201437086cb03d628c403f8a150112290c15e85970b5a1424110c6531489022601d808501d201fc50a83eb01de24b406f818504a21d14370829d0d9607ac518821f14821bc43df8785100a219c04482ad096e088433185970b6e28e422e804f08c2468c1da422180760944042803901d203ac15682b70a1229143af86530b36148c50a917d0d99087e26082b70a1645420f5c00706e601dc0e3c0ab00810616074868d0d1629045678a4280ff00ec1f5804d182d00ee1f582b301de03a406f80eb055a12dc15b899f124a09dc01d89f10cc6165c03f85ad0b5626fc4f4824d040201441fa8bc9011e26ac56789ed031a1d14370873b00ee071c00380f10cd6277a047c0050312294c03b407f896e0ab4075803b13e2198c2cb80e9133e023c13b80ef124a0fac26082b713de08241fd807f22a227b40c68375030a07ac127824d043e26d44df82211356001427985ff19e21fb40e786b302c200640204221855a0adc8be41eb81d603bc4928375031a0fec104868b0b2e12bc06f82a50f7e1d0414e87f10f9e1bd439486cb0bfe28d427884f30b8e277c34185310ad607ac07580e9133e121424089e705c627aa0f5c0eb10b207ac3d6420385660adc2a987c1024d07ae25782a50b8e1a0c29880eb01de24940c680e9133e2ed485381eb0276053401e41eb81a247cc0b6418581d603bc49282b7098200ec4f883eb13de08241fd807f22a227b40c6868b096e0ab433086630b06165c074899f011e09dc01c80df0c82268c28f848704421efc40987f10cea17fc2b28533096a349a03fc0eb13de1a2c25b82ad0cc2198c2c1859701d2267c13b80ef124a037c26082b709de0c5c26a85ff0af61fc44f6818d0f7e093c12689b5137e016432084cd22fa144202cc4af054a18945328ab6807703a4075899f04ee03bc49283eb0982190c129803b13de08241fd81eb0c760164277807f030a05fc0c689b5137627b42a591d880ff190c31d83fb04121a2407584af0566037c15682a50f7e1fc42fe85ff0b8e165c2cd8683137e146c03f863e80b3190c10483fb03d618ec34480eb01de249425780df09820adc152915113da06341ba87bf053a1fc436586af00b217f488185c70a621a0a02cc80501d60adc260915113da190c31d803901d212dc27889df00b2194432a85f50b32117c6b089e90dde1624168913d0c7d016607582b7098245444f684f113be20143f880ef124a0dd41fd82090d122164074899f0072037c29086ef0406194c25285990b36031c3d6803d00e61b5402c420387f612bc07584c1096e0a94326845b146a27a42e382d10d060d2c1af8a8683d71a2407580ef124a03a44cf8039095e037c26082b7054a35940f5867f1346121c10184ef22a227b40c685650bdd080e07480eb133e121c34480ef124a037c10189ed031a0dd43df874b0fe219342ff420381d203ac4cf84870d1203bc49280df09820adc2bd85310cea203440888130eda1efc2ff817f0c9a26ec35a854d06d6279a0f5c68901d603bc492803901d2037c26085c703d613bc2fe87e50fe2201c3df818502fe06344da89bb13da47642a585310ce2268a0f5c5c70072359434480eb01de249425e80e901be130425b82b722a235544f68565031a13c427985210a461efc4ef89ab0dde26d440987f10ce217ec1f982031346165c4f489bf16f20b441e1858d036e1794589403b84a61a2432180e901d6267c13b80ef124a0fac01c84bd0566037c26082b7007618ec4d18d6503d6454430786111aaa27b42e385970aca0634338880b102646243df86530402116c4df85b113d107ae01c80eb01de24945fa8007000a277c28689aa813b00145fa403b8c86) (ReplayFast.packedGroup 6 0xee26a86010a2100e607580e90072028c60e4039807600e4049808d012a03ac074884921a900e60748039007603ac4cc808b10c6435201cc03b053203bc07480df01d60ab425b808708fa248c02089a30d0e01644eb8375007a198433189330b2e147c01c89490b5616b44e889bd08a60fd4028874918b21c9c20f83b2807312dc156803d0cc20104499851f09921334331859701de03ac01d8087124601644eb837501d2268c343847d0532130410483fb00fe022427889cb00e603ac01d808700b2275c23e80e90082268c34380ef12460dd414c83fb10a6024401c80df0d6a20443d68077214e14d409f408981be348c2ff84150f4501fe2f980ef01d6248c4eb837501be130425b84ef0a1e17fc3f786b500e7115422989cd21c2274201ec07301de03ac01d8087124601644eb8375031a03a402089a30d0e00f423e82990072037c2af863b08ae35946b885651aaa01fc4a4820907f61d2c35a864f0fde17fa03fc0ef01d6248c5fa8007000a272c28689a880e703bc075803b010e248c02c89d706ea0634074804113461a1c01e847d053200e425e82b301be0ab425b85310cea203c40885c50ada13bc03f86610abe115c35a83fb129201cc308407f855a12dc28d893280e7165c40591891022037c07584570ca61ad412b83f5137a16c44e8405981d203ac02089a30d0e00f4077803b010e248c23e82990072130415b857b22a214c427780590cea157c31d880d1022204c22b8d650eda01cc4a48acf013a26a2039c0ef01d6248c06f820907f617fc35a864f06d61efc4e7817f0a9a26e2020c03d01de03ac01d8087124611f401c84bd0566037c26082b70082275c2bd91510112151c2a4854100b226e44e780730abe05fc1b58c3b18961a2433c8317188e183462189490bee17e491b4041807a03ac01d8087053200e425e84af05660a94020807f015a252411289c300b6320433c808e815b14c407780eb010e248c4dc8375031a1a34429809108fa0a6406f83fb015a1ad43a3872b0f9a1bd40b6856d01a213cc02d90c6815b03ac15684b708ae276c330862509d601ca03fc03b010e03ac02089b9007a11f414c84af055a12dc15286830d0201fc2e3894907f602b422b89db0cc618942cb8073146a17842f187e513a6270c37a806101a1010601e803b010e12bc07582b7054a010434186810b8e01fc4a480ad08ae276c3128ac100e502b601d829907f6082407780eb010e248c1ba818d0d1a00f423e80df055a12dc15b829b0e961ad427987ef135217ec2cb86630abe26c412b917d137901fe25782a50d0603bc075808712460dd40c6868d08fa0a6415980df055a12dc15b8225030a270c4e9805b03fa31dc1f78c7b0aca31cc300866318fe474c2af404181de03ac043892306ea1a3423e829901be14c42a885530aaa273c0398041129208940c289c313a6016c1f7842280830fec020407381d60ab425b845708a6276c4e885a90cc5010607780eb12460dd434680df0ee100f607780eb0076021c491885301220a6401c80e9052e09fc062827d04f6268c4dc89c3011208944eb894906ea1f1400286a713521c3c101810b159a33a42a8867903e500ee07480eb0076289c01e8b59008209fc13e89a301122b92020c0eb007627540748a2709820adc01e8b590af6454402c818704ba118c29880ed130e01045ad83fb041201cc07789310072037c03f89a3090e19d440888130d6a1efc1b5817f169a1534572407f89820adc2bd80ef126203a451380df011215245728b4d02fe12141b5874a80ef121c3fe4059855a12dc33083170cc500f6076803b130e01045ad83fb041201cc07589d501de24c40748a2701be0ab425b82b7031a0dd403b81870cc2198c02c803d04aa096405680af16322a943e3800522fa299a02cc0ed130e03bc49880e9144e03ac13f80c504fa09ec4d187c515ca2c9c02c8005148e299a01ec07f06ea06343a5829d01621b2c01e407f831a01fa03bc18d07f6082412e807700ff0324063829d0d961abc115407784ba118c1ba818d07f608243a584a5018a012c01e80ab0ee50106039803b01da261c07589d501de24c40748a27007212f415980df055a12dc0f58041040a07f41008a67164e2c64567822516b2268c1ba848700ee198c30682bd030e171c5a3846307f2251a03bc0ed130e03ac4ea80e9144e037c2cb85b10b5a2d4c0c3845d07ea1c62039c03b01d2289c01c80eb055a130425b82b70d1a1a1c3448bd116b2268c0c386250af645442a382a6808300ec10f81eb00ee03b44c380eb13aa03bc49880e9144e00e425e82b301be0ab425b82b7053a1d0c3a286cb0d5e071c8c48713168e01cc53380050b662d4c03f86630c22061c277850708c61d7c08f8b5901e20dd42918041154a00640b040738076087c0f5807701de24c401c8acf00e60dd45ac421f81d2289c075827f04f6268c1128b2683d703ac01d89d501d2289c15684b704aa097458c824d030d01ce076898701d62754077893101d2289c25e80df053a1d0c3579189038e2d1c15e807f16a611741fa804f0e96031c03941c78d5e1b2c1fc81ea80ff165c2d5818708c6194a03bc0ef126206240c68a67159e2d6201dc03901de03a406f80eb07d600ec0428251125a01dc24e84a309420fd41f783f907f628e451d8a31148601fc0c289a3038e)) (q (ReplayFast.packedGroup 6 0x29822abc32d0c5e155a2ffc51f0dc914f628f85fe826f078c3d290d5181e428c09b8110821b05a408684f50a791f4e17a85f30a291f3e0b481828e63038c07280548e5f0eac14b41838f9a06e40d3872f0e62428c85f818302191f3608281070226050459a810c8f970e043d547c7892610523e2c5150f57067c2bd47a38a3a13a44f9479d8b0218042dd4791802627223c6c51d0af501ce1ea80728f17020c02a4789833a0122310c4930cf901ce0f48072871f1ea41c745ad8b5a1882365c3ab06520cb4197840f0d951e1e0088e0a8d971f2c5474073883a01cc36583928f0b01ac03346bd889200e22dec5810b791a1635e86848eff00446fe46ab802a3b9213dc1e3045e1aaa09ac7070e6e03e409a81a684870a9425b82ad048609ea251c1bf09451dce39b84a3845e069a07ac4a301e91dc61d586ae8a33004c28c473b89261a02384c1e70e111c0e28d87028b7b180439d85bd08de0f12118c23123d11d7e0a3801317251a4634885e68ebb180401e8515033e467a3a6d0fb0fbe01ca3a5c47103b51d1628f832c8e8712cc255837f08960c9a1f5c2bf07d61c5a3a0c51f22711cee30085c08d1f0bdc08d80af0d1e1a12399c16923c11cb62c891248e57180408380ad8b8202b42de47298a3e44ba38ec7a503d2428c62e4719837e1d32389d1190e251c5614386828e27078c27c863d021d1c462e185bb042e0e9a370c51f0dc1093e85c87ad217e1cdc12747099eae078c7d247038b1e134a380c22d03c642aa37bd0f917511bc60f18cae84bf097c0ec46a5802608b40f186a48ddf42f429646eb80d6015a373c2f70d091b96222832a8b6b16d431c46e38ad60b3a370c6b5087210b428446d5845e06a2365d11d0fc11b1e11690a08d6b0cb427f832a8d670a240b746af87aa0932355c16916811a8e2f986650bcd1a462f6828d0d2119de0f380728ceb084430846238c461eb2339c67320e2135c81f467389aa136c81c4671875209322f1c0130bc519b60a6813c8cd719ac7f184d9210d19ae26e84d51fb9197e82384db211d195e2ee81170e1243e42fd46558caa137c26d8f628cab3d7426e8f7c8ca7004486a4651829e4582327c6cf0e5919360cd91508c8f3a9426f8ed8854f0a9c88085dc8c8744040d2449b837e126a09ac135000518a687f85fa8c471c1c2fd4299875e070c14c45ff888a0cb22fdc1bb01ed17e60dd85f783c604542f7d0ff01ed169e207879d0b4d17967d9822d2045177608b85dc8bc708b409e45e1822647c22eec1e3021d176e117813c8b97132426387e88b8b0e9453f44a3894614b22dbc1e70eb914a63d58528838b0eac0dd81c48b6708c487b45ad8e6e1fea2d5c0131d1516a603581c3075a047402b8a8516e115265d48549059516963838b708adb0eb4351456b8dee1d4a1e5c1c30795157e035896a8aab045c08e8dc08aa70eac08e806b05ee02bc347800c8aa345442ad454b8e3a02ba2a4c52509f9151e015802f08ea457a28bc48b2415143608b81151b25142613f809b06b20ca20d0c19b034200ba281c32d06521224233844a89ff0d7413f40318056309c01844c3842e184225ac7af0b4d0f361fe83cc89471eac38043cb8c8a169c1e587d689430afc90f43d78996131c1eb449fa3020b3a24ec22d0ecd09fe19f827e87a70f4c017449b845a069a23ec32d155213fa231c4b309720f32230c6790c6d114e3ac82cc851f132426380dd02fe0a3c2b04451962a284402e8976889f123c06b441f883e284c02d8978884739c41168e6a883f018402f8956882f0e7c20b83a28837064c02443f387e639940dd8ece882f11941e6435381ee0d4c381441585221a02209c57106fe0c021fcc4690cb50fce0de81c31cad095e167825707210fbe60585a687d7439405743d78cf217a21e5c70721890f2610d8610876b01ac02a43b3846642821b5c115021d0d2e232846d06550d1608b831b83d2043c8ea8a5c857b132426382bc84f309e412a8ef884f30ea413c42bd8616140c04d848d0aad0ae63e5838c83bb10fc0f981dd06590abe15f8af50f5a4354383813301e90a9e0de8412853b04546c7429b879612c41e44299857e43ec3d687250f5e1c1c2d3852701f10a5e20e8a7e852b16941e781e10be617b2149c1630ac109fe1a2809a84f7112c01c4279875e397213bc0131d1d09ce009899484db100c179425994fe1c9412bc40f065e0caa12ac3a907563992129c1692151093e0098b8a849b0b0c3e94247857e468a115c0130e6508a626e8516844b137c3c842238606172a110c77f0651033613d80cc838b0afc0e241818b0a469a045c181011504061068100843f005c52a41ff8a3607fa102c4d7048d00f6272803c8077139401d412b8b260e8a094c12b056204a2101c51b147d08061878a9083fb122418d41f38a3e088a0f5c589224d071e2c484c281130a1c044418784da2ad20c2c407156505fe149849a82db102c15e411f850e2622085c473057103462c981b68193137c16e40c78b2606d2062c477166102c62c391d0815f0bdc16640ad84de11bc330409d84be077a04ac2dd05b6136c1e3409388a2129c2274091875a29fa047c2650c52197a045c5370ad90226319848d0d01021e27190ea80ff188c87540778b160f8c1d140738cce175a02cc78d0dd5010622b8619084900f626a86010a1d) (ReplayFast.packedGroup 6 0x4bc03780710106330465e8cc517b631442b281bf00d625ea041c2b70982454460c80e901d603b40de81fb047e351464e8be718be01ac4ab897d12f6251441d85230106433a11fc1bd01d203ac08e8bd917d62fbc2b288b1142e270404290f683f7306407480ed12ca0d4c02d89f880e30acc15b812f0982454460c80ed17c232d46788cf519f2315408e85650abd01be15b84c100da135c8a882ad096e136c33184bd0566184426f8c1901d603b46648d5d1ad235345f88565023a25ac4d68a8b151201bc038879283e30a94156823f007224ac0fd84c700da135c25e82b309b6184426582a503e217b425784b707ae0f8c22541fb8d32090c2c5854509d207ea2a2c2430d320acc15281f10b1612bc15284ed07c617c42a28680848713b412146998d7a0a9425782ad096e08fc01c869907c64562495c9ab187d1a6615682a5047e00e44d4858b056607c434c84ed0be218c4269491798be31a42fa8c6c8e1707a462346f98a3a1f0a036c06d136630a2376c01117f91216506805b12e901b60368c2884fb03a4075916a80db01b413e85ff04e6307219bd0b302d21a6c10e870a86670184088427d857e03bc07581590066295c86a41498c22179a0a1c2ad054a03fe12289d4819f0f543be406d9852276407f8337185a26a40ac8011057e0ccc3b3806d0dda24d2036c33301020afc00890c1178e306407780e901be03b40a18149182e033c00d891700da24aa067cc1901d2037c07580ed1336252c036c27d090a033c03686f8926b03bc0758935155e006c4f046ed80221bb24f3c01113bf05148df8abc866f276407f89df01fe006425782ad056e0a944f383290a3a1a0461f815d1876053419b8aaf0a722ae24f3c35f187e05a461049df80220afc86040ff81fe2fda4edc51d06be0ca24ecc21d01d203ac04f89d9192208cc68d49d9843a00e4120899493af05a465249d5807212bc07480eb096e027c22549d3848a00e2376c3510dd9274612280c6939f11044df49839306017459c49cd907a341a4e5c2b301d20ab407681df036631c467e8cb518aa070c20f49c983ce3392396c4e30e5924de26f89369367130425b80ff069d1e464d9879119b126ce08a811b197926be3be8c32928326bc4a08051136503fe53980ff14e9271e0ac8a728a8b0ab4152843f0a89270e0b78560937f03a407580a0937b06f463445458072151411f424384861d0435e49bb860e450a121c4af048526e619a90e6936b13a42f485418a82143a4d8c4af01d203ac25b89a9088e02824d1cbe300d631624c2cc1913462f524bfc98312fe17244c249a3a136305a4aac1e303d2340215ac5f50569127610e8138843f017c030895482b3056424e82ad056e057410f89a9134629ec26f8c3f134313ac396449d843e26a435e858f093a13ac28d89a0893b087c53489a3028234ac67c8ca5058212724d4c4af055a12dc15289a8843f0ab415b815d028212f425780ef01d203ac260802d035e027c616832f081e087410f46e983ce1c7a35ec4af055a12dc15286bc8a8b03a407582ad054a1ba42a249ab9842309460e8701183126a6122844d0071268e0a08a6f185a308416090ae82db0acc15b8989147a05b24d0c159055a0adc269815d09be29ea2edc4af096e11342ed424983860474124499f85860b0468f46bd847e1af2230c58908c11e4608e811b1961178e49184ed0f8503fe0ac82c514f6268419780e901d60ab415289a301fe0cb401c85db0dd208fc176812a8bb700e425e84af01d20ab426082a5133d03fe1628a7b028212f415682a5088210fc12285db0b26031c07f81cf09a60bc420b45db858a29ec21f844104820afc3c88bff0bc6176c6564791991a34145ff8790934730cc15f89a90482268a4d4c2bf097a12bc07484c1035e29c44d1c0030eb22edc60b49a1897a12bc07482ad09820a94190851f0072267e0d78244933308fc01c49918b1a06ca261c197025905b649d816d060e130c4d24989860e04b210cc21900f5261e204807892f311b41e3497789ae1452431c593050a218a4aec48d02551e3e32e8663085211bc4924749835647ea1fbc3c523520f1a07ec3f7001213dc07e803e897708dc25d44258e921e3c212495989be040a012c025008d11de23b86629293065c904494784d21ada499c5f505ee0ad2498c27d019d1bbe377813a925b46dc08d91690dcd114627384d2883f107c228492988ca123404d49258b260e82404c34b1011248e0688ac7018d024e06384bb0125219e04f8863851606da42cc5930365214e238915e90930aac8af42298b0e073c0d982290369204e2c2839f09b62012408c5850741203e205860a8b87160c2e185bb0816085c307480d805a0df40ed41eb838e07fc0f5821109ae1842405c4cf099a0cac1d083a308da20261fe847c88c3146c230480788ca0ff4244809a900b0b7c17085d107411a5616f82dd07fa1a5205ec0bd05951ece1a182dc844f1354113475d857e04da3a1c4e50eb90de61bc87428efb0b0c3be41dd8a3e07723cec7b30fe91b9626a86e48a1313543ce408b86d2022a206c50908761ad2136c40d04d9200e15f877d048e0f3c17a82f290030c2c0b545098d6a10bc284426f832e09bc0ae47fd89da1d023f8c38523b1095e3c0875904ad1fbe1d583a91e991fb63228eba8fcb1c0476146e58b02))))) (q (q (q (ReplayFast.packedGroup 6 0x3a407580df006e027a06fc06d09820adc15284eb06be1474179830702de154201bc21d0072273c03680eb01de1cf40768081183203a406f82b7054a05d40a18445011206a44198951127a243c4a1868708fe000c5ea8c33189624c45fb87810ff600dc1e8861f0dea0e4422d87468353022415b82a502ea087403680eb01de1cf415682bb02ba06a40d741f1803614d460641af89820adc2bd80ef01da24744898921122a247c29a85231ab106a6156806d01d603bc39e82b702ba03b40d4801b106e1d9a0d4c06d01d603bc39e8bf6828701b407580ef0e7a0ab415b80ed1236253c0ae809512e503fe26b84e7060e0bcc18e82dc8127024c01c89cf00da03bc075873d14f226ba049c159012600e40a182c1133e110c07f41438126050c537803918322614612877d03ce30cc623816d87c647b207fcc19134603fa0a1c09304fa00e2049c09302b229cc5fc8c59058229bc4dc8c628127024c61640ff807212f425780ef01d203ac26080ed035e253c48d897300363022049cc1914de0b04001876902b2024c035909b1362056453780ef0582000c3b48c1901d64364197803301fe0f8c3858c2081ff03bc07580ed129a24644b8809580362fda049c0ef01d64364197803317a60cd45f54087937e00e2041c765138901c60dc8c8e80df163c1cd403980720ab41528999054a03fc159803903ea03b403684bd095e03ac15684b7056e01c4043844d0892163c04a860f00de13ac4f284d303b2137c09783d7012607f40418143134e298c4b38a59009a245a0a1cc1912aa2722049c09306a502560a4806c80df12bc25b8087089a11242c7806d00e2090407f8095079e07f403784c705ce0b7a037c2a5095e03fc3418613056600e40fa80ed00da30644f284d30286137c0378639010608740f381a9139a1cd44d182c10d4d050e03682ad096e27943314095856e03fc159816c810f01c407f84bd095e0acc15b8087087e0f9c0a1809509ce05b609681fa812b01c404384af097a03fc21f83e7028601b404a84cb0b0605b41838a77063a0bca0b6c4af097a03fc21f83e7054a0acc01c81f509820adc2be81f102ea04b410f816d049102560388087095e12f407f843f07ce01b411f831d00da12f425b82e5012908fe17991310651050e03684c1056e13ac1af82f3060e0ca48a882d30aae134a043c071054a03fc25782b70cfe021c275835f1385021e01c892a80e300e4038851d125501c626884c9054a03fc159803903ea01b460c84af01d20ab426084b701da1134224851b02b2271c55382e105ba46cc0fe830703b2041c20f89cb00e206ec4de403981fe01b4043814305660a9426f846103f200e20a1c06d010e137c230814309a603fc25e82b3098212dc15b823f020e040c0e7860d0485050e2c8859302851186036808709be0acc15b84e7025a040c0ac806d01d603bc39e808709be0acc15b84e7025a040c156815c8487262409680c90a1e1e341a6857b1342176a11fc4cd055a0a94122872902b100e625784b700720344224872913a9024e11f8c18810f12bc25e80ff01260f9c03682b3056e0a940a1859103f204940fd851b010e05bc121835307af1e445ea4353983203a407684be84870adc1598125183205b4121823f847e018402f9132848704243c88bdc847f306407480ed12d2016c4fe41fb85660a940fc806d095e0adc3418171048629f40f88249047e07ec29a816c849312f4159860f054a12bc3418c190492263456c8b3914be14d42798d48849312f4159860f054a12bc34180e9049228245108a1f0a6a17246b64249897a0acc3078c1901da01744c1897f12ce13cc6a841f1983203a407681f11302262a121c4c1056e15ea0b6cc1901d203b40b6848483f730640fd8cde847f306407480ed131a018402f8960843f0a9425780ff0d060acc0fc84bd07ce306461f8535188e30cc1ea898c83f707a46b641f1983203a4076898b00c2017c4af416d983203a4076821e812703fc15682a501260914491409380da03fc15982ad054a024c49283bd03e1024e2c9806d01fe12f415982ad087e05b426486350c56024c0ef83bd0b7626ec307416d80da03fc15982ad054a05b44f281f183be07ae0fc885882db12f4159806d0b26052430782ad054a131c2f181f90c5a216487e81de8293139c87540ff80da12f415982ad03e2163407f81fb09da0f8c095818102da077c06386350c662a0c0a4416d897a01b41f1818103d604ac27681ff0b1a12bc26084df0f8618c42f3816d06ca0bca0ffc3e30c9107ee07f81f10b1a01b407780eb03fe326416181fb0e7a147c5fe8a83193a1bb42768bd90e52137c3538c8519421c140a78ba883f707fc07f84af096e11240fd803914d2087464c82c32182275c64441ff9866004c3cf41fb80da0ab425b81ff08c2136c33140ff855a0a9407f82ad054a274c15284af03e207ec25b844d047e1a041568245018e163403682a50bc613b41f183230a7e179c1798307030908fe27486f883f70ab415289d300da137c26d81f1095e0acc15684b7054a112c0ef89d081070acc15b812f055a075c07580ed17c232d46788cfd04923152038c2b70982454415980eb055a0a946608c85197a33146648c51180215940df80ab138101be15b84c100da135c8a882ad096e136c33182b309be075c60c82a501da) (q (ReplayFast.packedGroup 6 0x11322e5c4e90b950136026894086e7004c15640fd86e603f23a1c4d50e85152e15f854a8a2f147c28b47898472219a2afc58f0abd1d2614087488c5b099431644c1880a13020bcc30902f117b62f684930bd11b261c38788807b0b7427286c9007a180425587ab12ed247e0f38ff88adf12541214371802237ba17dc387008901963bb86cf0ef21b6488982c300d62cf41d6878b00c903661b884f50ade036417d4811902205140a38e02923b08b4860491b9cbe399c72a8e651ca20d14729491982d23b7248bc1691dfd24561ee809492271e441d683af203924460a38e228faf3d540f28f568e2b03a48d243d789261c521a9c3530fae0f5a2bec19b0af91d3e2338489012909ce743808384e63aca030c0830e9e018402f893c817b3c5c78f8f19017a3672487cdab1e8e3d4c05e8f2c83ab24bc0ea483b891610b41ac8094906713b41f182f287df0fbc0d348138df21ee621b80948ec7164c3b490a70ec643e40a387b88b5b16b48f448119bea0534753480b837a0fbc87a407f8c4a01fa404c35d06b2025420383da900f1c5c2b28c9a86c3162c1d14205869202543f18204851312ac28e836082e306441448170900b10ec5494801888248f419384d106ba0d641d083a30b760ff423880948ff7487485285d08ff3139c18384d70a1e1f8e20389ba8faf045408e8f308f3b1e747908f7d07563e523cec79d1e3a0ebc7bb479d875a0ea478c436186c21fa21a9cda706a6367a3c9ce9f022a3632226c793089a370a3c9c115022e37b23c8cf371e760ea4799478d9c7e051c710462d8c5a265a2d2c1c3215a045c2d287d68ecf0cf404a4765901e182c1db82de8e8f180426484cd007a14540cf81248e7b0b0c38b4723877a2042023c359008d1c2e15890ed099a132423f819f0a291be61d183a10deb0f7c376c3bb01291b860168abf005d1b7e28e84eb05e6130419446c985be00f41c0816a8d8b0e0412146bd89b646e235acc4f06861324194438f8226269215ec363057901a61ea838f00d1106e1be841a8d531b7c3f146a388e216ea34cc58f09c6449234ac58b07c6105a343c40b0c19193e24882428c6b0c1c27384d707c6162c17989bb056e0e8a315c60109aa1604272869105c61d0a07fc281020e041410680fe8c3f101c0e341a5834a193c375461d853e0aac0b743db8b160e841cf842707b60252307c49509322a82131c0a70142098c35f42238882088c2b4860f05a20ba41ce460f867a0d0416f83b7012a0f7c1ae82f28bc7064409282a102dd176e0c8816f054204b22e8c16917d1010e0ce80428b9719e428d82030fd215d48ee45bb81420a1405245b78ab60a444c7425183ca0ad205ec2f7023a02f2059c251016515a626584410ad20e8a2dac3e31f1915a626584c9088209041d0455f887e0e820d5c4cb099206ac2da43578326278a0c6c51f031902ce04280b281cb039422e804f0d91022e1b4853701161dbc1ab4175853e0aac0ba455789160d92148c2910cfd15461dd82e10776151626583a08a2f13ac2694505833e142c35443f7872a0fda026c04d12da013c54d404d80a601344b744ff89921b12142c28501b91306236837f0129009e1c18026897f12fc260896900c2259a260c05b00ba297a25fc9fd12a6017c4fd44bd8bb243b201fc375007d0f862c583e1074512de24c8692895f1074879448f8b960b82242c3b7012911fe26484cd226d11f6194809b0655118628e80ed868603b209dc0170222429409d4225877a089222dc5b723d1113680a811d1f8911266dd8dc5037a36d2206cf8b1ebe06f47b843d79e4a046c7954353822e368215ec35b01290aee07c917f05990636216832a807f063401f42b7891611941db809501364612159c48f092a04aa156c667046605a439142a5854a37240e18da2854b06f40dd8da884ff0e7c28b83a2806b135c16e8347006909f67df822f1f510926124839e845310b404a402b805608a2124c02b1009090e0158694848300ac404423f805611f2112c02b1025088e015880a844300ac494421f8056201a107c02b100107f6015840c83f700ac37041f180561ad20eec02b03b906be015827e835b00ac27f417980560af20b5c02b156105660158ac882a700ac0a94157805617420a5c02b0f3904c6015822481ff00ac2b440ef8056088a076c02b044100d6015803481d700ac0d640e9805605e206fc02b02d5027e015814a813700ac0984099805626da04ac02b0135024e0158098811300ac23284c7013624a424585f102860bcc10885051595021e263864521f61ebc3fc85a10d461872036c02b008e0ca419682d1100e0bca01cc02b008e00e40d44047867a0ca201cc8070659009e0138046806f083c896402b810e103c0158241010d00ae0498c19006e017401c806d01de0acc07480eb056e05640d7812d12b200ac1eb8927132602544fa4039879e037c03680eb183201741e7803901d20adc1528177011203fc0504089856e0acc096806d01d603bc39e803901d20ab4050809f011224dc26082b70afa0acc09680ef01d203ac15683d702ae249c4fb8a03132628040f889f4806f00dc0ac81af02b203b20d7c06d01de03ac26084b709ae0c1c015834d05b903b6076806d01de0acc07582b7025a00ac4ac83d7127e244404a89628353139c865414389da179a01bc3cf0072) (ReplayFast.packedGroup 6 0x404c7b48fe7202208bc2d645df9cee1b7c77d45cb95ea3ada2dbc35f0a3a0ca42338151058a13ac283843b0b52083c1a782f30702177c4c7450786be1474194846700ca13ac281844b05e612342b0898f0ae6141c35985ea8b530d7c275851d087607f410789208ad713ac28e843900da05441af8329065e089c13c87248a2f09e43718ef4889f15ac165443982a210e47794289891a0a2205ec06506be13ac28e826d070202f221cc1511b2201b428e84eb06be0ca419782f70d5a1d4485187a10696054475b434b8ab22e641a5438d8952122418882f284db01941af84eb0a3a156c4c789510521080e33f89c2832710cc494406d80da05461af851d065201941af84eb0a3a0544179837f150e10cc10784c107b602f605e87e882a301941af84eb0a3a0f8c1ef83d9150e1d3c1c085b6823f1794119822f1f4d01b61af8a8713b601941af84eb0a3a119c036843b1dae011c4a780ef012a1fa417983dd017b0a4433f855b05464772036c9db08ce0194275844b091a0a244a78ed680d30474350406583ba019477a806506be1d14216843903ba14741948203012a103c29e80bd032601b41d5811f1b2a3a4475d8f0b00d60f540a8806880db019476d835f0a3a0ca43a2842d087207741018095023e064c05e806509d609b4207853d089e01b491c920105a6380c17983cf071a033c0078e908327019473040bd9cf60196275835f0e8a10b421c81dd0a3a0ca41018095017a047c03283cf05e6083c07781930a2e0f543658e728a2f39dc76b8eb71b223bcc0f4892c83273bec7408d991d82064c781868f1dc101961af851d06521d14216843903ba080c04a811f017a13ac136840f0a7a113c03680651df63a041c6c53d1b3201ac74b819302a2256a0c9c3ab075a3b848cc8f1282a30b0c1c687770f021b3c3c58002823f13ac2e5867907ba18148a34065817a0d7c28e81dd00ca047c3658e76823f01940ee8e7700ca171c05e835f0e8a10b421c81dd0a3a0ca41018095081e01b427583930ef21ddc39c90f91ce6253c8cc92392402137c3f484cb0cca047c0a88f591ed6194470841518bae07840f281b71eb63dcc3288e1280cb02f4275835f0e8a10e40ee851d0652080c20780650b2e24c418b85830fd2134c332815103ba0d7c28e86cb1b223adc0f486df125a04543354065817a0d7c0ee851d06520cbc03286cb1d6e36440f487850dae439413c82ce80cb02f41af874503ba103c29e8193129e019476b81e907261de436c87851b1901967fb8fa11b7a3fc40328392832702f42e3835f03ba147419487450872080c20784eb0fd21994317811f09a6054426f819307261de439c85d703c2079c0f481b71f823fa47f685a91b75064e275851d06be1d140ee83290872080c3f480bd0cca064a270c1e90a2e460a0c9ceb703d2175c3f086dd0f0a36420a8cc231dad02f61af87450872147419481dd09d602f40c982f3041e03bc2e58f191e7e3d1c0a883d509c1064e1af8745085a10e40ee851d0652080c04a806d09d60f3c17483dd0326253c72c419382a2064a36fc1e923e6145e8ea85d689c33cbc78c8da51e823d1c7a2840b82360c6a0c9c91b125e39620a8c9311cb102f61af8745085a10e40ee851d0652080c04a832f081e01b4275819308160bcc1e783dd0802054418b8583017a134a0a8ce5d04f20ae205ec0f1058a1fa41a984e10c4e05440dc80f7017a243c37f870521461d5c8f982cb1b420bdc798440b81e20b1419784eb05ea083c20582cb0fd20d4c3ac862f0c4e1c1c26980f7233613820c9c35f0a7a147419481dd0e8a10e410182c5085a0d3c275819307121b7c2b1832f1ca6136428b87290c5e09cc2b081630c3a151c0a086ee8dbf477432682ab0a8d064e1af851d0a7a13ac2ad898f0cf618740c9816e840713ac25c838106fe080c63746cd812a0d3c2448324810b1b340428a9489fb004c13b85671d2909ce00982731d121d7473543c380263a121a5c11b09f901b6275835f240a14740ee874500da0ca41a5843907861b7c1f383170b95254e0a681471c3d25461af848d150d253e18384d705be1d4e28e835f0071074e0e98092893f0b3c24f8753037242fc60d80c6851b0b7c4bc82dc835713242c8823b01a2031c14681ab23cd253616182c1206d19a6265866892970d2c2028094928b051c3504943a45e03da0efc4cb036a06dc491820b053e077a4a0c433084e121429f45ef83d217ba2a0c4c90a811e3e2c881b70c7e18ec28d8a2e89771e3c13584ba927f24940638947014904d615f81348de71a2434585a0894b1d648dd445d868e0b6a059c45d01c60fc402984a50de602ca10ac215225924f6106821310b124de0a686ee926b132c26491c69263147c4f247e7858615b214ac2c30996131c0df83ad0fce0a548c7492b86860b6a2d3c6d30dd5166e2d3859b1586167c569459b8b3a166c56245a7953e2a742cc8a9a889312fc20f811d022e112223bc34905b50e4626584c90b4e0e42138c27108ed247e7e484dd207d1f2e0f1891e8a1f14543e5850e8f8b1f14287491992323aca494c4270129249e0f0899092430f741794913880a08820c9c18f0326151a1f7c22f0c8a0fba1fac1b501fe2642072c3f501c90226265808890cf13244da45bd89aa16f23ebc59712251c2638487d68dbf0d7c36f444d81e2))) (q (q (ReplayFast.packedGroup 6 0x1a34059c4870165075616082bf207240f481f9041058e40ea0e7c1d5238d03d606882c30a3e054407a81cf0b1e0f7c1f1843f0b7207561eb91ac839f03d428f813f008e073c07a813f0696147c02382f10586054406881d504520ffc1fe8403125615dc161804507260de446c88411056001c6f585f51bd10e4e1618ef286f30bac1a7835f8aca17d4847434fa12a17d4842434b8a3e03d409f81d50586054402382290aee240c1a580950922124c475890b0a663bda1a5c2c302a204fc28f804701a203d40ea82290aee240c17882eb079e0ffc1fe8403125e236c421834f06960564022882d000e37942b28de2869f0b0c84a90851f263f841a2900e86970afc1618ef30aca13d432f8f9106364032178c3e512290bae84890970aca4222114c4e7060e135c3e241d5808e10040e7c1cf01290636413859d0b32207c8e2882e81eb03d42c7818c81eb147c21680f50c6e0b0c31f8179031b06341a0813e81eb11cc0c640d185d608a407a866505820afc1e783e301a2135434c82f1060e1af2068c58301ea08a417580d107c6165c16082bf03aa40e433983bd13ca18942e186bc83ab160c07a822905d603441f184930cca0f3c1a586830a360754269434b8b0603d411482eb01a20f8c33282c1057e0f3c150867b074e0754269862509fe0ef4178d0411eea3fbc81e82e782d213820eac59705820afc26d891f20823dd47f781170dbd03461f1849305820afc26382e709ce13ac517868307ae0a7c15082a301a20e9c2bc81d5207640e4178903c83ab0ef40ea85c085e3159446c890309ee04b443c42eb836208a60ee822882f305440bc422985860afc11484db1dad08a628f858305e2134a07ac0f503ba08a2165c06b107908a611482c985820afc76a4229844a03d607a8065057e25342759198839f122411f40f581ea480c09f40f581ea122425381b10a3e08fa07ac58301ea04fc0e781b083f70c0c16e41cf8a3e19040238228827f0afc1618ed681eb0afc161813f065e073c0fd8289209238c47f882bf0586411c28f82b9208a159400080f51f961f04175853d1f5a053429687bb0d86433479f40f5829e045c07a42b989ce4632144c3410ecd073e197821d05820afc00082c320c625348328ffd039e3f3c0b481470d421bbc91881130ac629f483041cf843a0afc4a684db05820b0c0b481830f9a073c812413f843a0b04161828920ca37547fe82bf129a0b0400082c302d204fc38d90a3243a156408a90611f9e0c1c06442898b06147c14483250c6e0d6432c80948513147c15f82c3085a02540238ed684e7408c333901e84db025c44d42478cce211a113c7851e79083e1608db71bbe37746eb81c30bea23cc42188b3009e01f442e846b124907f62fa806b108506267a480ab1f6903f67068e211c7a38a472185a51c810076425885510ba062407e401b83fa006c00e888883fb215c00f884c83630b041618ee482f30f8c1eb415f8aa20252067c0670d52175205ec769094901960a882c306be13ac28e826d24722a1c194806503fa10ec067815f02f202f41ee82f305ea39647598d8d1db2046c34284c482f3057c0a884eb06be1474543843b081e0ca491c820f0b520bcc1e78e591d66363477081e907261ea43c2415f82a213ac1af851d03fa2a1c21d8329065e103c0af820f05e60f3c3e882b90756399472a82270eba395a0afc151065e0d7c27580bd07ba0bcc17a815f0a3a0b2c3a890a30f4239546c0834b1cbd057e1d587550591033e136835f0a3a48e40a88e730d963942032c35f0a3a09b4194832f150e103c91c81b102a20e2c03284eb0a06112c179828905ea141c0bc8451019e091c27e858704e5033e7718e730b56057c0678fb082bf057c1ea8ee084db0d7c543835f0a3a0f141a7804709b609b4244824301de0ca2136cc5306be13ac28e82f304da11f421d83e6869f0d7c27589db08ce0de4179837f069d0de61e7840f06f205446fd80110ef90f161e2842104db0d7c275851d04da253c194828906820f9a210c3c502a20e2c032851d06be140a1e2c37902a20d7c28e843b085e0ca41f383c488273d946d7811b1ef10f9e1af84eb0a3a011c4a780ef012a0bcc1ee80bc878b103c1618edf1bf63964008856c86f30d7c28e8329065e2a1c207815106f20f142b380111bee37c4703875d005637e21e2c15106be1474194832f150e103c275880286f305441af8a870a3a0ca416184eb06f200446be8df71bea0454099caf50e2e04cc5a14379865e103c401415f8842057a136c151071601941af84eb0a3a0bcc1bc8a870652119c1a7415f8466057c34e877b0cca42fc2b081630a3105461af8151150d080e90283c482a301b421c850b04060d7c28e832908ce054416284eb0a0e10ec2d4820f069e0bcc1c0855b131e178c2ec84128407142c21c835f0a3a0ca4197806d02a20194275826d0ac615cc22782f309120f9c20082030542049477a851509aa15ac28b444f86be1474194806d04da158c0a88ef50a160cbc17a844f0ad7051c751450b80ca01b40a8843906be1474194832f09d6136426985b704da158c77a856b0a060bcc17a850b02060504227456b80da01940a8851d06be15ac19482c508ce10e427584d909a616dc1368381069e165420782bf087607f4107860705e614541e781130b96058c2b086650bbe) (ReplayFast.packedGroup 6 0xce16481b107b202cc37a8303043200741de83bb0cb60e5c03480330582010c0b0814902fe06340d5817d00d6062450280e3108617d4841864520f1062618181888357211400388dc831b0c0c05f818989ae114423f838105b902fe160801d1bc237643228ddf140a02fc6eb417f858220bc40a817d00d637843228dd882fb3e1c3228f8e82c30b0477641498582396a059c2e9016504be26d85850e2211a439140e58582034407180e5108620fc278884081cb0b0409380e511b620b44718903000e14846ec40e58b320392093cf8b1bba01ac7a640e591e213c446a40e3a0ea41b4322907081a30b044228909105e2374482800709e2375a059c92f228604a2034c3e3036100ce0d883e300d200ca01ac3bb0a8a02ca019c1b105820afc6e683d907be00cc07180d1012a0d1c064403387be00d4364803281a30f7c01a812880d306c403483d907be0ba406880e3012a0d1c064812881c70eec23b40d1858201a415f9039003a410c7ba904102260f3c0948fef063607a48f9903f0e1a00ac52786d5203500ce1ef83d90606025437a83490166300c26583a108d600cc0cb90e3025d02fe2fa890881670eec5e04069857e0b040d883df006a3dd48208113079e3fbc0f491f30e1e1b741134067800e20c201ac3070069013625984b90099007616082c3003a03d4772404d878e016a00ec0f505820afc2c783d907be0f8c00e851b09d6134c026809506b6019c8fe83a100d202fc7ba901b1fde1f2c059821d0c660a4c5a040bf879e034407a83e3003a0f641ef804d012a019c1ad851b0b1e13ac26982c10606052426f8a0502520b6c1c0898f0db619940b180db017e3e1206dc0db1206236c27a887a81b7036c43884f110f1036e27b84f311b102fe160907309c23ffa059c1f705820afc7ba901b0f963eac11688b480d306ac491835b09d6146c319898f0ac215d40b7406781a20e5403384bb00d21e3a033c3e303ee02cc00e851b0b1e13ac26980d1009a0e5449a866507b20f7c04a835b07c603d416082bf079e019c502850102921b6c8208fef02c61382033c0b3072a0f641ef804d012a007428d83e30b1e03d406883cf00d218fc138851b09d6134c49a86650c2618fc033824b0cc502ce1d2801d0a36163c27584d301ea0b0415f8f750292137c05f406789d6134c16082bf00ce410483f902d0292137c8398fd9054e401a033c35b06ce14c405980db03ce019c22d40db85823f92033c2c10bae22f446088b910a21f8423d868b01c6116404686dd084a0fec03340b3858207a427086df117a22d446088b910a209d40be847b0d16081c1aa80e30e7d01a600e851b0b1e13ac26980d1009a0e5449a8665074a0f8c07a83cf0166052426f8069017f03d406882c10b6a3e2c7c28f1b1ebe16947b34069843a0b040349079017e4002034c2c1000201a405f90731fb2377c08d8944817f0b0436f829d1d4101a616080011ffe3f0c6df814700d102ce06883cd009b163c1ec80f5096610a437c82c8803b03d4164858f003a10a425983d90df1007600e84c9009a0f641ef809506060f8c07a80d105820f3c16e838108fe39d404ec2c11dda3bbc75a8ee70816363a03dc5bb04c609c4142817f0c75016e18182de809b03d4164401d87be0f8c2c780f501a20b0415f81cf072a007451783d70d06189c89f829f054212f402681d7029640fc8208f752036079c072404d803a0f7c1f180d10b1e073c3138395088603d416082bf009a13bc0a484510ce640f403d8faa809b00741ef83e30d06034415084bd05460a7c2c781cf0c4e0e5422183d9012a03d4160857903aa0c0c0a5845d024e44b405f816103ea013483b8fd71c82053c129401d81a2163c1ef83e3039e0e5422183d9012a03d416083cf00b618e405981490606052c502845d03d6027400e8261046e07d481590771f6e3f5c7c5907f03ce1d7a00ec3d9079e034407a83e3072a052c50283df012a0c0c22e81eb0886027416080bf05b604a46fe8eed0706036c0c6820903120072104c0bf058207d406d818d02c2065c2fa801d1bfa3ee40558f4e83d70b0415882a90af2058410481f50416084c1638f8520e607ac7ff81e911050b1e1608253058e3f647e18f5f081636da163c2c7029e41e480083451f0d0b1e70b8e43068a38a2129c88f112213cc436420985520ac40b08579058241dc838907b1fae39042b2814f111d07d6160859b01b607ac2fa90791fb2053c72141eba0da3f440a78e3c81b723cc459859f121102ce2c7863905820afc81e903f1f5641047ba80db016607ac03dc2bf05823dd4820858f1fde07a403d825303ed07ae16082bf042e082c0f540b3857e0b047ba9041207e163c31c860d01661d240f5cfef03d2039646088c30b3222ea06dc2c1057e08ec80d822b1fdd02ce0f582bf05823dd4820901b03ea079c03dc8c31176167c457405b81a2163c1ef83e3039e110c1ec809501ea0b0415f91c5174e198c25d829f05560aa406d81f500b60524228903f20823dd480d84d903ce3f240de88ae80b703441f183d90c1a18b4138839506ce03d4160857903aa0c0c0a5845d00f60b1c345804d00b613c4478890710d2232c45880b310b5016e34588df107e23544328855116e121c104805b01c901368368fd11c7a3d240a7804c858f240c43588cd121623cc459885d11b6)) (q (ReplayFast.packedGroup 6 0xddc1bf838107060234085808b03d641748278ffb07c6417c05a852d11d21edc29c90a3230502d615f8533104a21d446980091ba5023609882c110da223c4458887010a120c05a408b867e0e041bb82c3057e01b401386650356022c0468085009614cc29a8617118e2dec45040b586aa1dbc3fb408d84120b0c15f806d1db9022e19f838307020dfc1bb82c3057e01b401381ab041204c4482888f10f22364474882b0c2e00244658b7b114e14e46e74085911e081c44540598c2a062447e404b846e2412020c38123b61d3c04a888d08e61854449403f940a036a013c027092600740d58209057e0b0c036873b082a188414f82a307ba0f8c0d790491fe205740b48880804f06ac15f82c3112a009c483806d23b5009e0d58895026221fc020831d02ae23bc46f84f506d20afc013883100120bf43b0804b007d0106020801d03562254085890d026221fc10f8209057e0b0c480802708ae20c41ba832d05c6237c120800909ea23d417e83f10eb61c9c1d886451ba5010616182bf00da04c443f818b003a06ac44a810b121a1a2410f82090582132418f832111de240423d8369008205fc4568ff520ba344c1aa808b02ce192c3ba81190f7d0106480810b121a0b04551818f10be021400c804111a20a0c0bb404184ba115c046804100b202d210fc2bf04123b6a0d5c2c3057e050410481310356132410f81470486040c7e5424384120afc0d5821f0992050409883df07b206bc0818952843f06ac26482c3057e05041048131208e0f7c1ec81af1c6605140818fcc835706ac176832c835708240d582c3057e01b400e83cf08ce090c824904f1fe2411c0b4814d1c620cfc7bb82f1043e4132121c157063a103c16182bf00da082400e883307b211040d78243029a415482b8ff320a20dcc7d74243857e000471b8e1b1c7238d41568e26843f199c2704209867a00e2093c2c1024e02fc08d900703ee3d9c7f285f503ce2302093c2c11bba046c80240cf858221dc43e887b106a1664093408598ea056a033c959041100e6174800784860ff400383430dea06c2003c24308da0d3400382c302a215dc1fe86f5058604c477980db030a26940ad820910da221c27a888e800f090c23683fd012a125424982d70c9e087c1978131003a0b0c1e786f509ce29f417889770ac60e242f9800706861d4c01c826102b615ec26882a305560ac438581f90b62098c35b81b3048a08244268885010a09f2003c2c1058641ac8318ffd1baa41a47c181e9019e175400380670fb6185429442618262099c081810502ba0ac40cd8513060213942d890ec8487450c130892f026209c455386fb04860b041618fcf20c641847fe8e3b022e053c0ad886c84e30984497801d05820b0c1e7834905be0bc426584db04e20e847e790611ffa41a48338f830aaa0c6a138c489088e0f643a7426183f60982137c4d1074109868a18341125e09843a7823f09920b7a130c40102620074161815105e218842bb80db2116378c7ee90852112402c333811510fd094e1608fdb1ebe36dc7eb8f2700d621143228fd284870e84265824284970ff4376424789920b7211bc90d0a6623b20c4c6150a66239a003c829000e235a033c06711bd05fe2998188826305fc09881fb0065089e290888e83f70f641ef8289044e086426481fa844f0f7c1ec828906b20b8c37a82da83f70f7c1ec828903f60f7c1ec828903260c9a10cc04703260c92098c17f006604c40eac2ed05d248e426487b2826304c40ad82c30412075401982c302a20b0c0b98881041705a475b42098412391c0a28fde8413053448841d58066052e16181511ded04c60ea8033058605440a581311ded052e019817f03e2052c26f821d003a0b0c84982331f76029c24a82e9048504c60bf803303e204c40a581d5043a00741618209028205346478e4d045e08cc7168e1d039a029435f8326841305fc01981f1058605443d5814b09be075410e801d041208cc10585650432391470e83070ade029a10cc2c302261fec75b420b911e23f413786191209082608982c3041239320eac03305860544089801d03aa42648498e4d029a08263fd9012840f00742998537112a1f1c44041f186060cf406441d582fe00cc0898001058608240f8814b040e0754105814d1c45052e244814b07fa087c14483030191082e08981d5041207c4244817f0066082c1fe8465043e0a2418183f6841705fc161814b02b63d846dc82191e5201ac41b420980660b0c0bf811300020d64098820703aa3a8a103ce4713be3f7a0f8c033064e00cc161815102fe044c00e83cf065e0d0419e82f10f5618841048207041607c40a68e191c96392433386df1c5507c684690911f2207c436f900c8417000409e90bd0586223c44a888d11161854299852f2119082616188c91196231c46885330c2a423472488cf029a042c4424207832e24e20fac09f0f6507c68488667212507ae00e82bf1f01075e15f8f7a83ab00044a2417f82fe0f8c09f417f82fe0afc770417f82fe007415f8ee28357129c25584a9091212440f886cc831314dc456417f82fe05cc00e8621057e06220c6c2bf1db9062648c88ad0cce3b720bfc065006502ce16080b2829319140d540b3824e0b0483f801d21021884123907a80d301a4322908306364022034d07906364002021c17d1f15) (ReplayFast.packedGroup 6 0x77c093809d008621f2013c2c10586052c7724007a36a000616082c300023b94003818b00020b0401380391dda136c1de805a804f001c0c58001058206047764007800e062c01480ab004d00a60988040804f009c0d18597000e062c00082c123da052402c83a505ae0edc0198189102610dc1f084cf05e607dc4c38499014e0284131821d011e00a4045825300fa06f4405841f02f900ce0c5800700b20b5c2cb8377035220cc0d640278b2e001c0c5800100c200cc0558059076e009c1bb81a910660f2490381a4804f062c000800700b2052416080271fca3cd40c4843707c240b40fb8dc7130e3dc403581e9107902ae0a4837f05a20c143dc839c80c3062c160800100c2001c02081490b2e02ac01390268157062c00082c109720ddc1bf8381035220cc30580db20d901062cb818b00020b0400e83e3007201041bf838114fa281406d80e280c3165c0c5800105820184066801d07c600e41bf838114fa281405540cd800e062c00082c123da052402c902f05ae0b440958027056e0e040d488330eca02ae06d907480c3165c003818b0002184c32280410292196c02c82d705a201841bb8381070606a44198765130e0342030c18b0002001c02c814905820624013843707c23f9481681f71ee207a4461405982920e741cf84370996016c90080948083165c0c5800107c600e4259837f07020e0c32d88dd14fa20bc02080be807300e40c5400783160164003837f0071001e000818b00b20f8c09882c1000e0e0453e86bd140a036c773405983160004066837700b201dc077855680b300040c580cd06ee0b0402c84d7060e139c0c080ef0aae12dc8a182010256261c0fb81670c1a0ac4154821b0092214c28991db0a8e37f472d8e8d1cea02ac03041678452062a02cc001031603341bb805901de0d94254807880b300040c580cd058239d402c80ef0d25016616080011dde3b9c0c584a90932122c02c860b1dda17d40b340a585823e340eb80a482af0b040f581570bea06aa0abc15711f107ae6eb806b1e91075e7c68f850bea3e2a077c37706c606240a49144819b062c0d480cd030220cc17980ef098e06b61db876500f206920d5cddf00d63d3a0d2c0010582396c6c78ee71dde39d40fe8eec819b062c0d482f506fe0b4c168830500de14fc0c58001030205241cf839d228a133c268858b091a07dc3b282c10cb61fa42bb80cd20fe41f484190790c8a012a066c2c1031a012c06680e3205e402484082511bc106368378ddb205241ec128900283170004164418988da12120b3c8f91086055e02e886a80df03a4037414988ce0522046c0db011902ee0358834811b038c0684041801221f2013c12b0a7e10dc242400180020afc16180bb02ae009c020808d025610cc29f84c102161924000815d857e0b0c771806d10663b7433e8ee10cce22b20abc10b0082009c04686491542000415f811f012e0afc16180bb1135042e16182bf00da05ca046c2bf05863b5c000c041004e0cbc1a1833d011a0b4417984cd065a02d416182bf00da06a400040b5876e064a046c041004e02d40468433073902360138041068606a416182bf00da0cbc000c2c31de6023400082c31dea37fc75b856502d224da077c2f3098e0b7a05ac28901de0bcc263920080b30ef42c2839a80830c74013835d016a010402c828880830c7405a802702560104309835d05860afc03681570962046433e810b1ef63dbc7bf866703ee3d940f288c4823313b42c588090d21042e09582bf073a101c204810b203e04646e74157863a02d41ae8377004e02540a4c46d0739046615f83a5077241647a18ff5037e078c0d2410b8c260afc33e81f7019a3fe46e88f472042078c16540cd8cce029447d85cd118902ee0368918816b0d7416182bf016a0a2476b40b585860afc76b84b10082184c1ae82c3057e01b41bb834301de01ec4ee8045010a24bc49d8409077e196c1c980b51df23bd40a48d90816b20ac41084f1105901ee3f1822880830d7416182bf00da0c74013804101de0a2402c807b125e450c042c2c313ba3bcc04682c30252021477a408d85863bda042c2c31d4615942aa887880f7009c18e804106ba0a2402c82c31dfa0b0c15f806d00820ddc1ae8289080e08a44ee82ef077e0b5c013831d01de01641a0834300f61ca43a080d7017607dc042808d05d602941a7835f1de5029648588f90b9e2302046c2c311fa21a447b88bf019a216a045cc8f0d62097a042c2c30d060a84151812d01b63bca02cc3b70739010615f8027027e19247714027857e00741048ee30412087c16182bf00da022c02c835d063a063417180270356199c042904d07ba0bc402081ad08e6023430a864511fa412c2b2874320890236449890511fe14d430d88ab16f6233a042c2bf07c63b8202cc08b05860afc03680270356082400e805903ae417482483df07c60f640d7809520b61d3c71a846d124a1ba4139405981160b0c15f806d004e19940d58209003a02342b18085014a413c333904d07ba042c3a78059046d0296013808d0a6614d445081ab05860afc0368563010a022c104801d07be0f640d780950e9e2dec23a846d118e2494052811e811b0b0c15f806d004e06ac04685391116476c474408d8356087c19780010ddd022e16182bf00da009c10f81ab041204c400e832f06ce)))) (q (q (ReplayFast.packedGroup 6 0x11e000802507761fd40218059004e01e4023800710de20e44518353009e0144427889708d62494391807c808f00941dd84b3094e000402c8047236a01bc148848e808f00941dd84b3094e000400e8291236a123a021c001236a04a4012800100b204c48da8181079203243fa8303008a19bc0028027058205842ed88a5115220e40eb805f008607dc44c404589da162c2f3891306c1010e00080c90606009402c87f5077602543378131236a06041e48005004e24f4159898902ae064441c4041800a0b040eb80431211009600281b08037000400d4009a39e0322002c00101ae00dc00280450092067401284c7099a11f451940058012000406b803705860afc03680270082001409881a902e604a444c80c90fea0c1401382c3057e01b428288a70262229445080750002481c19388391226017c0bf8f92800b010406b82c3057e01b401380d902e62074437800500ea056c0334005804e0b0c15f806d02e6035c03a81d50d6a06a40708987000a20e2020c00101ae0b0c15f806d00ea0b948da80c9010900de18180468013035c00080370192137c00484cd02b20bec06880d8806f0b0c15f806d02e601d401382c30012139c094804110dd002616182bf00da05cc05d8027103a034443780d901ae0b0c03a8001236a03840048005113a20e4182803681c337046f181171b71036606b82c3057e01b403a802700021fd44ac81f1134a46d40b9857d030a2aec437881d114e22a441c84f3000a378a068c0d701a20b0c15f806d004e00040b8820d113e20741b791b5025a04a40bd819701e21fd46478881140e007c19d88aa8177035c0008025041a1b240ce80c90249009606b82c3057e01b40008173004a011417d8047848e011a012c0d703aa0e2400091b505860afc0368075004e21bc453802511420c9c35a82f3080a0c0c4f18221033205fc4ac844d1fc100961c48027114e035c0ea88a501a2000415f835905ca203444e8025018a0fb405d80d880cf009c16180671101035e03a813e81a3000428f832901a2000403a82e505b604fa068c2c3057e01b40b9851f00020cac194883b0812009c41c80f5114a0d742ff80750586035c430805d1ced01d600081f3024e0b0c15f806d00ea11bc06881750cc103460938a07000220040198149018e21641328281048901d600088010066042c0a4802702160b0c15f806d0002200409388ab01a20d641ae82ed114a227c22f86890256168c21383230326218408c894b07d2101c20480e1090219f444e88a9107201d44564149804e0afc08f826c81a3049c00080d1072a0c9a068c001004e042c455880100660b0c15f806d01a210cc19340d18002009c44f88a1057e034445381491102149c76d40d18002009c44f82bf0a42415c7d7905102fe08cc068889a82931fc40cd82f309ce15e2093c2c3057e01b40b982c3057e01b40008033100207cc09384330292057c191814b004e227c45585270a42220445391d9070a05720afc027057e18b44cb817504d6226c063811e829300040a4832882970afc76d41498002049c40081f300660afc1ac819307b214fc08f800103e6049c16182bf00da0d640c9880107b214fc013809702e6226a093c00104de0caa077c58b07b610cc1d040d1850e1a02066ca97247901d62e4805d06da01d204fc4db077a060404f82d88177000405d80cd0a46149c47040cd8002239429289048177000444982271111023e1608fff1e923f446eb8f85022a02ea020ceb71b22046c779402185c2132c1cf401b8036208c40b80211035009e01382c1008205a475a40418082009c00082c3041600ce02c803280830104164402785820afc013808f1da902d6255838c811f009c020c041057e2462020c2c3057e01b201fc4a709520f1a01cc1bf07dd009e01382c105863b9416182bf00da3bdc013c02702c6001c00082c100b200cc01f83030072131c26484cb09be136c16a839f074203ac09883df07c60b8c1fc80950c16156c045906e807300fc18182f500020164019802702c6001c1608041030202ac05a87f5077602540478221056e0e642ae814320de41ec83e8ddb200600e47c4408f85820d8404740b58002058c003803f0606010405580590066009c160809d1dcd02ae0c0830300b2203c30884ed0b16084417085f104420d8204ec001000e0bd418180410302016401982c1013a0eec04a80ab09da162c2f3848d06c102ae1dd8095074a023c11082b70aba3f5483d907d1e961694801408f8256023c1b18a970db5027600082e0811f063483e408b80f2094c0678353023a083a020c00107be092c170403f80020b7400080c900b200cc0138163000e0b0426384c90996136c16d812900c201042ad82f3106600fc837404186b60102030c3bb0dea1c54409827f05e501661db830505b500ce01980470432064c1ae815e806707ec268839f048e0c0c05a83a2804f001c15f82c3004e00cc03681fb00b2277429d82f280b3133402385768067009c00382c100663baa020c2c11dd500e60f482b480670b0401c819f006500e600082c10afe032409480339dce0e240b18001058200a40cd81a112b200cc6c7811d02363f0a019c001058221cc40c886d003e1e32014c22509d60004160857f22a20b7406484b3095612e41bd84c90ac20bcc41983cf003a182c32d867f050e) (q (ReplayFast.packedGroup 6 0x3dc75140d185ee034209ac1dd01ee054477b820b02e903de07b81a1034a17fc1a18e9f01ee04d43ae8e6c826b03dc0d2819f1d3904c608a8001000903de0d081a50bfe0d0c0cf80f71d8a39643c9813081ef067c2ff8343065e147c07b82b9026a04540d6875d038a39420d6ce711cae154c76441359b161d746c140f7826a045407b413587160a946c5875d026a1e7412b40d1823603420d2c177034a3a120d5c1bb026a096a0d2c177034a3a440a38d85022a461c858921c834b019474941a3829a17420d0c145033a067c6fc80751be106760bb819d0085067e222853d0a3e164411e819f092e19020cfd171047a2ef4053419d800606660088df2832f05340ac400f801e00120cac0651d51003e0078df4832305a40288a8101fd063e08d802c831b00b47bd404983b62124024417f9da21b1c787417d837205f207bc38b07e609e40bf80f683170b6c20785c481370d0c91c832b09ae026c16e417f8e0e095a0bec1e1095905ee00980fc825f05a409741798296043a0bbc013000905c62af86490b1e10fc28f807707be05c20bac12f1b2105c60e7846f0c7e05e431b416f810a1c820b3c60d2386085c0d9416383ce012a0b0c39f0b5e071a0aec22507c605740afc22507c6162c03b839f076e482c246800682bb1634010853e82b30c54021406d860e01b20abc1e300b1055600180bc816b0f8c2c5807704fe02d41cf414b810a1c3a05ac0b52415052605d90f909f503260a380c8826706e44934001800204ca0a2c0010ca504fe00082fe826f000486941318002188a097c00121b904b60008b7c824f000448e41258002201a085c0010b6503fe00090c0810f000404340fd80020cda07ac0010de103ae00085d281d300043a640e580021a92071c001049d038600090b281b7000438e40d980021c4a06bc0011559034e000843481a300043d840cf800247fa065c00115ed03260008696818f000434d40c180021a7a05fc001167902ee00087168167000485c40ab80021312052c0010f49000e0008002813f000437e409d8002325a04cc001181d023e2579173052d023608d805c811729f43e487f9235d022600087ad0e0e04544a1805880b7016c075408580021a9a03fc7a71d1901f61988017028e1d8c24f8319074a103c49240798372264203ac001026d01be0de85f680db13942c0860114ca1d1c4bb82a1041a084c2f685e910ce1b9403f868080d307a402e40678002079465786a703721c3c2f085be80bf000402e863d09f101760008b8c80b3000408a8b8c80a7136452440518002459a027c1130fa5012e00090ee808f000426e8712808b02bc5998558808700043d6404190b203fc063402f89aa1142016c00123f100a600090ae804f000487d40258f8618c4003402189d219e40e38407000d007e0008af4803b0304053401b828a1c7a002d0d500030afc1608001000a3b52004c1e50c860442003c5e70cea17c2000c025000a009c00082c100b2010c003863507c6060403c801d09560c0c41980c905b60d6c0048611030a084415082b1132203740bb801b081a225a00ec025000e162c1f1800100b2007403b8089073d0076012800707c618d400082e105ba02ac02240078002009402c802100521bd41708001004a016401080290dea1fd41ef8095000e0074310801f000a010c03c82c10996136c26b86f90166182c2bb8469017e033c129811d20de038c0254029804200741e78001004a0164002804300f2001c16084b30606032401684db09ae00a2016c30300020b72014c0b30cb6182c04780bf04a6010408e806910f9008600f800100420c0c5a282f280430004012804300b201e48da81810c16001c2bb8173000a009c160886f1152229c41c81d709e607aa00fc007000a0554000802500b2001402180790582027c00f801d07be0b8c32d809506fa0dec53e860b0119007e0008025013e01640028007236a182c00480950132155c3348499025600040128059236a182c002804300f2001c01381f7014a006c4d2826723d607641508177114a20e402e8860803712fc00282c100fa023c1a98449083e3f5c0df8fc6801300048da802500b20014021807906060dec06480db011d001e000802500b2001c15e8029004200a4000802500b213ac17983030e2a46d40c0860b000e010c00280270582196c00d8009003e21bc45588a9114e13cc071401f8052010c27582f305aa006c13389590002009402c8303000e02541ab818f22ae00b40b788530506034c21b80a68037000401491b5004a060402c860b09d60bcc18182d5074a001402180790a62023c00f809d0c3a00a427582f30002001401280430a6201648da81810c1601e404782d5074a0c0c00f809d06ae006c35b9191005d007e002802700020b041c4857f032a19340d0889f103a220400f80fc805300040128059000a010c03c800707be0254181835b019208948da82db07ee0b74305808f074a0a3c06d83890aea00a40b7829f0506006c05388528037001400082c1005a2aac00d80fc800f000401283bb0fea12cc002804300b2011c2a880e908d2032c003841b0a9a29f403c808f009e0604305808a809f010c53e8001004a154423484b300b203a41dd800505c604bc30580e4800f00043fa802500860164013800710de228c427835300a6013c44b82151071) (ReplayFast.packedGroup 6 0xf8c03b81350a7e109c21983a50252143408c8833240a0bd4188838701be1b84408815b143a246452540f980ca164c787817b1d2d03a6065808901d2110403b8ec081d3022402c80e907c604d429f8eb31d0e3ae41d280130a963622074cec10197016404480cb032a03a407c808901963a7c0b1805881f3164c1e1819081d33a6c065c089019603a407c808900ca032c02c84411002059c492832f074a1c940d28e7281f3019407c81771d2503e605990bf01b60ecc73540e98196057c02c808900ca3c4477180e91d3211044008925065e0e940b48e83059e2ccc8c140e982be0224065805900ca3c442c9817a81970164044815f0b8e032c22088010296055a065cec300ca3af42c980430e0e05c4065840f02560f3c07481e1036606e407c81471d7505c61198e8681bb168c431860f01b9059e09a84e700ca164c22088010ad2249409583d907be16ec26081af0a1e251c49f81670c1206cc11c81f882af0164044806502e21104400812b02e624647fa8ffb1ff20f641ef8667035e3fcc0ad8147153104d609a84e707c601dc29f8427023220cc902815682e318844ae867c82c71104400814b924a0cbc0a5415f83ba02263d38ea10f4e01642c98eb50112363a02cc7a700b20194763805900ca1e9c00a8ef100ca1e9c75a80650f4e39d40f1804a824f012c7784059824e3b34093818502be3b4c74e8eb11ce20164768807708823a2411980e082af0c240c94127830a057c093819502a33a6c0b88eae824f049c73e80751d79049e0c2815f0376055c0b180a52146049c2208801065e1c941d283a1073a13441768a6c824f05440b481271cd505460a881e306d5058e737816309da0f8c2c58077073e109c22083a502323a1c17980d705ea114a0abceb31ce6055c6c6416382c63b020ddcec31d06366c0f181150c5239a20d6c6870a2106163d38ec70f4e39d40af87a71d6a3bc413d8eea82ff1e9c00a415f8f4e077400aceb5002a3a820a8cd971b121c046c240b58086429c0138a4f045a47a40bf8ec0800f13b431a80b509da0f8c11286350b1601dc1cf842b086e0edc0a88007060620cc15e86810d220a8430840f583ca017a030c11300b9016e04280538e1e1c84399402587c613b42c7812b0a7e00ac029805b09be0edc0124053805606ac03040218b1e146c029802081a7034c0d680f4828704142618106827b06ac05a81ab00560f8c29f85930f8606c4231815f030a04f40a141ad83720e3a0d4d2050d2905860828949020d008627587030b1e0f8c0b08020834b07a4052805d2146045c48b918280b307a402c8d8a82e309ec736415d82e2022c03d81a906f605720aac08b137605542b881ac82ab022c2b8815480df3b447898d9900de3ab2030c06109da164c0d2406182da01820afc593025614fc1798465086e481404a8303082d02d60af80b4820304040fc413d892e153c1b240218b1600841cf40718e6a1c84117813d034e0504038407da3da1ffc221807c8357162c02983e309ce00ac34a81a50c0a0c2c0d58142836b405c11890188233019408c417d8b0205f207ec2c501f900862c4802080f712e403d41b18b1a0fd2045c4e7011506b61db86f48357138c2a04135871604d2066c441019906261118800806f0cf401b418181e20052043c4cb010d05f626c872a807b135401e4175868e0812093c013024d05c631a84e7044a022c1ef830709ae1b148da415d89ce022c114919f056218320aac1a9236a0d8c0c489ba82a3025421586a30739052e1d28724826f164409b406d802e01b209fc1170001043e009807e807705f43f8803a81fb1e443eb83ab206903260c88de6818f01446ed40bd8f3e0454000406d8b22064200ac7a701ee05c405e8015018e1e9c07b8eef1b1e01b473a806f1dd9031e00a80f70f4e07946c781150c52396a05ec0f7002a1e9c76a81ab1cb5027e1d48390802b1e9c00a40818f3602ea03ec23d09761e3a00ac0f7002a01fc76387dd03723ba40a3809e802b04fc07b81ad022a01f404080bd002a0214382870f019217ec0428705022a2dc406386bb1d9e052c7388ec907c61b9c0c08ec48193394472b85dd1cbd02f672d8e751dce195c7634081810204542c78151002a043c0428e790e1e47cc781806101fa3bfa03ec1150b1e016c03e80bd002a021438280c902aa17ec7624155810a1c140aa85fb1d95032672c81551cc102f672d8e750bf23b1a03ec58f00b60454064801500fa000c0428175017a1c145b8815d1e1101f672c807d1cc106b609f80f71b1e00546c081b11b1606b46c986571b0506b66c7858f035906c66c7858f021e364c0d6c05b1b1a05546ca414b9da23b247388117029647ca0bac58f02e9057600a858f062e03f478340c9802603220a8c1511dcd03262c780c880c32684275858f02ba0f8c0b081ac80b7139c2c784d70c6a0c1c02d83bd076e022c0308381236906b62c783e30d2a187c1cf41a587c601dc34a839f0972155c90241a18c7211a4331417d89ca29420a8c013021d03260648ee8827f054407b813e821f0214087413f9dea1aac0a3813f1b21043e387810e82e33b9c08b81491dd1054607b817102a105d60648eda82e300543cf41519dd2004c0a3813f1b1d043e08b810e826f479c0da410f821e05f409b40f783ba03da09ac51f02a20ae40b840f7826a))) (q (q (ReplayFast.packedGroup 6 0x35f400880d31b05014e03a8dae8013042c00484df01ce0012004c1170012033c032808500a63b32004c11700ce042c032808100e21ff404e80111bde38140048e06813b0194074407180ca01c40088e0b045e0272040c06501ce2464042870f0222079407f87fd1dc1018e061806280b3020402c409d830605a4727809d1c1d01c604280d300a601c47ce40f5a0a6128c82b40b5a09e412c2518f3e80cf019c5468597000a004405a81191c0a063c70040678216019c08e40cf802237e201ec3070079019e07a812700ca033c0088066824f051405a812681d3034c0744127810a049a07ac0f501ff019407f8e391c6a09ec70a40ff802205bc07f40cf819e382a033c0d3010a019c03880531f3e1e8c7ce40f581ea001207fc0ff20ae068c82e40ff802208bc03e80ff02d24142093c0711c1504760a28df8801338240df81690011046628f82b91c0d045e05a8004821705146fc875d01d6001207ac017002238ba077c0f501dd03e6032903281c319ec07040f7a06e019482440ed8a3e0ae200fc043176a03b400f40ef9f2e36c47cd80d11f3103b6535841281d700446f840e9810a014c73e40e7802237ea072c153020503860d0864081bf05a477b40dd8a3e03b206ac017002238ea067ce05019b08bc3e7407389ca01ca026c007009900a62c08028816f039c3c14051816e3a6c028808f81ee05fa028ceaf011e3a7c0288e53032a0eac14b8ea0811f3abc0288e53032a3a8400b841d0fce3aac26d808e819708f409b40bf8686021c2648247189e0b941d291cd1525021e1a19239010e0caa05bc0071d45004e0098198809301241e981da8137147404d4035868611042b480cd006a07d454940b5802e1dfa053c3d50ced028608e82f70156010c05d87570e0e1e642a44097837e1fca041c21d021e0562020c3d50081018e0358063017d01fe0d6851280e712e4302806d861e1f1202ac0a7016e0282028c0070106014474d806d1d42025c028cea300aa020c74d801700a23abc74d80731cd9015605a8eaf1d36394c0418e6d004a3ab4276858d032201fc6c38e9f00d60eac055824d09421b4c3ab83cf05ea015416782f301520cbc40640b59d5e3a6c7368ea1004a020c756858d032201fc1a18d87236a063c752402587aa0092041c7a701063a8404bc0f71d3502261d583ea810f0b940c5408382a23a7203fc0111be901460288eac808308bc020407d845e004433640778022065a037c773008501661d68718802b004400a402983da00a2028c58d0321013e0dc85bc808b036c7c1403382ee3a32014c1cb0365009633382e68043046c00f4015829a00a2007c17700fd001e0078177000e019400a8e92801f05dc00780151d0e39ac06d8e96802b00940038441004204aa007c015000e009406e800f09da0f8c03b853f0056109c08c81a8804b001c032804503fe00940198e991d0e3a24735827b1d2500ce003806500663af473e80e51d9900ce022858b09da0f8c0038025006607fc04b806502e6013c7588e711da60ecc11981690e36282c57190a30665013e0228025009e39bc21180e0809f001c0ff87e504f6001c0678082808b01140038065004a3a4c02280251d1201140128e870e120142022c0451da23ac48d8800700ca01447664045800e01940228ebd01ca39f2022c0451d0208ac7374045800e019405a40418cce116a019c99d01aa0a2c2f84025800e003c22088010ad2008455083a306ba16142dd81870d62041c13481d88043001c2b488010882003c1ec83df035e16ec23a823f09a20e844a38160802b0774003c00f0f4e00842c9801509be001c1248225008239d472d8eef00b20e9477681b91dce42b43ea85a71b1d00563d38ed50042003c00a8ef1004a139c26c81ab1d6a3bbc73a8e5b03d200ac7748eed017619141d7805d21ca1e6c2d0804f059900963d38ed5002a00cc77780251ce900ce3d38ef10042003c27683e300ee04f429f802b081e0e9477680871dd100963d38ee700862ed475a81e9236e363a00ac7a70042164c0078eb5004a3b9c26c869900fa00547754025801e008401287a71d6a39d4777803301b63baa019c7a7001e00840128eef1cea3ad40f48a8d1dda24cc6c740218f4e3b1c0108ef1045e1e9c7638e7501d63ad2010c7a700663bbc73a8ec7001e00840b68eeb1d1a1c0475a40338f4e39d43d38ec703ce049c3d38ec703ce003c02284eb151a1c0c77684d91dce04b404c83cf045a00ca022c7a71dd6036c75a4007801e00940034033a3da3a3200ac17b1d19003e0228015031201940fd8033019e037419783430c92032c1128089001e037c8d8806f1d01003e0078e8481bf143402e40899d823a6c0448ebc802b01143d38ea1002a18d41128eef1b1e3bb473a8e5b03863ad408a85ee802b1e9c75080451dce005475a8007022e01a677780691ce9037601b81fb128204aa02cc0590195033e0fd80330c920d0401b811910660b4407740cb844a0572044c027149e02247f48e251fd6053c067408981123db47aa810b1ed502262e390e9036a3e8a02cc22502a9011602c8089019603740ca8ead1d3e0f8c09a853f1d36472c75283a5008a361a06ec0e90196016404480dd01be11044008167025601dc0538f0307b20f7c10e8117035e279c70440df81d20224032817300b2057c06580f909da) (ReplayFast.packedGroup 6 0x50a00ec4dd0076040a00cc1d109ba054c07281070242074a009c0470011004630180ac801f01cc183828c8013001c0078009002a0044264807504f2096473b400f8012137c008800f09b203c405d80270f36444c009400f8006004400484df002a03c40ee8569023e009c04c8a4f03c6003c32a40118012136426f800300223ccc79c800701fa0fac6d140118012136426480150006004400380fd014a009c39284a121461ef4889832f06560ca42078351151e40c408680f88023137c0018ec48013002400880d91ca1002600a80110012006428f81dd01c609e43928259065e17fc747401980ea009c5278e7f037e069c1178e828013000c00a80190022002406e80d91ce5006600a80110006002400e8019004e293c05a80f51dc6016476f401d802a077400180110012005400e80e300463b740668ee28047313c01a83a51d323a5401c8e90803b000c0088009002a14742308a5b00be07947704011802a000c00e800701fa004428f800300450046003801d002a000c07e80651da600447658ecd00ae014a011c0430e4a035c19782590bfe3ea200ec0031d8a0054012800c802b1e9c00a80751ce900560018ec68027191c76b8e591dbe025c14a8ee08023000c767400f9d16126c72c400d80060022005c1bf075e0fba001c02b00220034001800b0a3e067c003800f00090046003800b0006067c13b8004801f00542d5400d8006002c0cf80dd0339000e001800b0ffe043c02e400380220034007800b00e2000c3d38013008602ac5da911d000a043c8b881e103f20a2c08882a300aa05a42078f4b151e40f2009c7a70016004400780070066003403884d90b2201dc8b8823d00d207e414584cd00260204042801d0145004e1519171051600342c8878900aa02e421e8012801f003c005801122e207b42c88077007e024c09084d90206054c08b401d8862004a001c02b001e002c008801d00e2001c0228007001600440068ca7003a01c403484cd00b6024c8b8828b0b22008c3c48055017210f4001801389b2004c04a893b00d9000e00b800303223d4202dc4d90242040c0cd807e8047005c005917103c2004400e84d9020245040338102803b002c0088071003a043c006800b00e216440038ca7007e024c09080230322419201fc23b03de44fa011c10f001a002c03884d90b22001c081803f227e016c0f78153032242340118e48807f0504041401d801a13640058591000e01dc8b8823d03c207bc0498121020605040a980d5019200fc09d81691ea23e4c031801c80bb02c40f0806714790046015805d0016004465384c900c201a40074061801e002c2c8805d194e45c43ee823d039201840fc40698b2245c411e87d90195017600780070016004426f806900d61e9c6c791710fba08f40f081b90156009c02e8ed5223a1ebc08d809f20e101ae035906120c6375483280d1206d01ae2c8806b00063c8c0bd8f508007005c00181910eb2423484a87eb209101ae00b859122e2078406481790322046c84240698016004426486790196003a022d069008a4192008c00b00221f7400740618a360382008c00f001645c40f0806900221e9c030805d014a046c8518c5d20dd01a6007800b22e207840348005002e031a034c01100c3002c8b881e10392146c065867b02a601840814011801e002c3d3806922e207840028011011a38f2034c1451afd016e02d8fbc807f419406a8190802b09e412c401389720c34146400b8056005401f800b00ca004c0128e591cc609540b482590992134403440578c7a00b201fc0150016004c01f80650756009c53f872504b21b44207832f099213441938069101a05a40548d97076a39f201fc00b00ca004c00a80251232009c05286d1214636347398edf0222460c03583ad03c23b8403c8056804b001c01f40138056004c1b880048027004c3c380048027004c00a800b000a01940088e051c12009407540138122163400280111c0e00541d68011000e0a6c005806502e6004c7028e0300ee05a4322865d15fd024600a8091037200140088e071c060eb4029409189be06c2034c0a50086428c853811123be07840a0849d036d0056015800b002a001c72e806500d202ec1d786cf00862ed40038ef701be364473b80db02221bac0998efa802b002c00a8007007e001c76b403f89be0066627803706861ecc3a59152802b002c0038d91062600647189047002a03da00cc00700ca00dc06f8019137646d4114893b12f10066003814500423912005c02b0f4e3bb43d38e5b0016045c01f87a70fde0064055802714fe19c439284a10da61ebc22a847906da0fb439886f31de21e5c3ca876b0eda0ce432280531cea16840e08d8f0d1e0f542fe400b8f4e002c76a403f800e00fc00b8ee4807f002c4ca803e80d3001c77c403f800e1e9c81b400d89b207240918104801700ac04e81170f4e3bc400384df0016139c18389bb236a0a3401f8175240a1fe403d81130a861f0c034400b8032396c39e80ab0d7244747768d8f1dce39d46178091231e01ac08d8021083210441e8800d0016059417c80b6813b001c3d38ee48103137c0b082690101021601f86fb05c1020635b86bf05c101de0e6823480470cd40a6800300ee03043b486c1004501c626c872c80cf044c0bc40538c8a12d401340098012362c004810b00a6)) (q (ReplayFast.packedGroup 5 0x3af475880a71cdd00760038eb7004e444c8fa8e6e8027001c75b80191d861cf43cd85c70022004c72a8eb9075a17d43f685a08033006400e800b1d66001c75b851f010d00760cf81771d0d006e75d87a71d6a3624015805109b601940168df7029e006c75c86f70175006e0038eb7137600f473783a50d5e3b0200cc1451bed004e26b8597009a1e9c75a806500250036006801b1d81003675d801d00a23624005801900190076015800a8037001c75b8e550ee239ba00cc019000e00a41628587005e3aec01580510e8e051c17a830b009e0aea00cc0071d6e0eac72a400b8032006c72a80ab1d62001c75b851f1d863aec0058011075601943ab911d059e2a3c197840f1b120c9c057862b1d71006e28f8ec300ca3af475880071d6e3b040208e6e8033001c75b8e550756001c12c8eb680231e9c77680111e2a005475f40119cfe004402880031d7d004600c8ebf001200440f1827b1e02006c786809b1c0d006676f8ebf1cfe1d74004401780ea002200ac003011d004e04582290af60ac403d860c802304fc002400d81423ae2004c009002a00340328011025e3b32008c0151b1500360048011001a00540c080131b96371c3978da2802b0024008801500862ed4383801300ca365c0b4811103c2005c6cc80db1b05005e4c890d71b29005600280171b1e004e08a82ae8023002400680110026000c00287930001004e00280170156000488e8115017e363a008c009001a02f40a28d7c801b0024003800d022a052477a400d800e3642004c0510007000c0048015002203b403284dd0026007a001c003002a0194004800d002200647668ed101b639c200cc4e700ca001c00c82a309ba00743fe803d0c5605f407d8031018a142423882028027004c0668e82803f002426e80d91cf90046004801f0042004426e80a5004a010a00fc0150042007c03280110012137406c80ee803f008c00a800d01ba019448c801f0041008e006801500ca002426e802d00450096851873723423c0a011c021006a046c019402180063b2400a800300ca029476690a302d215646c54011802a002426e80250ffa00440dc8e5f007200dc010806f004500e60018e56806f01bc6d64025802a002426e87fd002206e4012803700de3c1201bc0031d91009600484dd002a1ff400881b90f4600940038037023600e4044800909ba0054006802d006900e606f8020806f01bc6cd402d8686313c3d9803707820b940b5880500910096004801509ba1e8c01c811b005a009201cc0031b1500d600484dd01b20632019cdd31b5e09ec6e7402580063b32011c00902d239a45468e628023160426e81070022) (ReplayFast.packedGroup 3 0x90006001c0218005000204c48538017001a08bc037800b009500360068db2801703cc005400d802a001a004c009000d000e0288003000d002e0848138800f001c3d38eb4800f001c75b800f1d6600647618ebb0016003400883a900a606e472a829904b2014426481b1003a3b02007c01b0022006476180071d6e395475d83ad001e137c1e58050801f0064761801b00223aec32280071d6e39541d680651d7a004c760800f1d7202ec2b2812500a61ed43cd852b038647bc028401b80323b0c26d80b3217e00b400d8df71d6201f475d40138026009c3ef80191d86001c75b80650036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27873 : (runProg 6 (evenMask 217) (s27873,get4 s27873 0) p27873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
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
  have Z4495 := (m.poolC true [26, 44] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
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
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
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
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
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
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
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
  intro h2 h3 h7 h9 h21 h35 h50 h51 h53 h57 h67 h74 h85 h99 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s27873 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R (R Z7607 u83 83) u118 118),(R u1 Z14 1)⟩,⟨(R u32 Z1425 32),Z5204,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z6046,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3080,(R (R Z6895 u7 7) u71 71),Z3080,Z3080⟩⟩,⟨⟨Z618,Z4315,Z7816,Z618⟩,⟨(R u96 Z1599 96),Z5404,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R Z6290 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3261,(R (R (R Z7066 u7 7) u71 71) u75 75),Z3261,Z3261⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4707,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1844,Z5571,Z1844,Z1844⟩,⟨Z2665,Z6526,Z2665,Z2665⟩,⟨Z3491,(R (R Z7160 u7 7) u71 71),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1210 32),Z4998,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z5792,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),(R (R (R (R Z6731 u7 7) u68 68) u71 71) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3706,(R Z7361 u75 75),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z267,Z4011,Z7695,Z267⟩,⟨(R u21 Z1474 21),Z5257,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2314,(R (R (R Z6118 u7 7) u71 71) u83 83),Z2314,Z2314⟩,⟨(R (R Z3131 u53 53) u57 57),Z6951,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4391,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z5452,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),(R Z6330 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3322,(R (R Z7087 u7 7) u71 71),Z3322,Z3322⟩⟩,⟨⟨Z1028,Z4750,Z1028,Z1028⟩,⟨Z1905,Z5634,Z1905,Z1905⟩,⟨Z2748,Z6604,Z2748,Z2748⟩,⟨Z3524,(R (R Z7185 u74 74) u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u96 Z1247 96),Z5071,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5831,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z6751 u68 68) u74 74) u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3764,(R Z7413 u83 83),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z379,Z4107,Z7746,Z379⟩,⟨(R Z1514 u85 85),Z5303,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2339,(R (R Z6156 u7 7) u71 71),Z2339,Z2339⟩,⟨Z3157,Z7013,Z3157,Z3157⟩⟩,⟨⟨(R Z723 u74 74),Z4503,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5490,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2485 112),(R Z6382 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3375,(R (R (R Z7105 u7 7) u71 71) u83 83),Z3375,Z3375⟩⟩,⟨⟨Z1095,Z4906,Z1095,Z1095⟩,⟨Z1955,Z5705,Z1955,Z1955⟩,⟨Z2815,Z6648,Z2815,Z2815⟩,⟨Z3614,(R Z7251 u74 74),Z3614,Z3614⟩⟩,⟨⟨Z1323,Z5123,Z1323,Z1323⟩,⟨Z2179,Z5867,Z2179,Z2179⟩,⟨Z2996,(R (R Z6811 u68 68) u83 83),Z2996,Z2996⟩,⟨Z3823,(R Z7490 u83 83),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z531,Z4199,Z7797,Z531⟩,⟨(R u96 Z1547 96),Z5359,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),(R Z6212 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3208 u118 118),(R (R (R (R Z7048 u7 7) u71 71) u74 74) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4607,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5534,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2574 u118 118),(R Z6436 u83 83),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3434,(R (R Z7135 u7 7) u71 71),Z3434,Z3434⟩⟩,⟨⟨(R Z1147 u118 118),Z4936,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2017,Z5748,Z2017,Z2017⟩,⟨Z2839,(R Z6682 u118 118),Z2839,Z2839⟩,⟨Z3660,(R Z7313 u75 75),Z3660,Z3660⟩⟩,⟨⟨Z1360,Z5157,Z1360,Z1360⟩,⟨Z2227,(R Z5986 u68 68),Z2227,Z2227⟩,⟨Z3042,(R Z6862 u68 68),Z3042,Z3042⟩,⟨Z3856,Z7548,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3881,(R Z7611 u83 83),Z160⟩,⟨(R u32 Z1432 32),Z5223,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z6070,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3093,(R (R Z6899 u7 7) u71 71),Z3093,Z3093⟩⟩,⟨⟨Z626,Z4335,Z7821,Z626⟩,⟨(R u96 Z1603 96),Z5412,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R Z6298 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7071 u7 7) u71 71),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z941,Z4723,Z941,Z941⟩,⟨(R u99 Z1850 99),Z5580,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2672,Z6538,Z2672,Z2672⟩,⟨Z3498,(R (R (R Z7164 u7 7) u71 71) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u32 Z1218 32),Z5028,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z5807,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),(R (R (R (R Z6735 u7 7) u68 68) u71 71) u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3719,(R Z7373 u75 75),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z293,Z4031,Z7708,Z293⟩,⟨(R u21 Z1480 21),Z5264,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2327,(R (R Z6130 u7 7) u71 71),Z2327,Z2327⟩,⟨Z3138,(R Z6963 u83 83),Z3138,Z3138⟩⟩,⟨⟨Z671,Z4411,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5469,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),Z6340,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3326,(R (R Z7091 u7 7) u71 71),Z3326,Z3326⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z4773,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5661,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6612 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3536,(R Z7208 u74 74),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5077,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2144,Z5837,Z2144,Z2144⟩,⟨Z2978,(R (R Z6761 u68 68) u74 74),Z2978,Z2978⟩,⟨Z3771,Z7437,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z4123,Z7750,(R (R Z404 u68 68) u71 71)⟩,⟨(R Z1518 u85 85),Z5309,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2343,(R (R Z6164 u7 7) u71 71),Z2343,Z2343⟩,⟨Z3166,Z7018,Z3166,Z3166⟩⟩,⟨⟨Z740,Z4535,Z740,Z740⟩,⟨(R Z1734 u2 2),Z5497,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u113 Z2507 113),Z6390,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,(R (R Z7122 u7 7) u71 71),Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1103 21),Z4910,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1968,Z5720,Z1968,Z1968⟩,⟨Z2821,Z6658,Z2821,Z2821⟩,⟨Z3618,(R Z7266 u74 74),Z3618,Z3618⟩⟩,⟨⟨Z1335,Z5137,Z1335,Z1335⟩,⟨(R Z2186 u74 74),(R Z5887 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3005,(R Z6836 u68 68),Z3005,Z3005⟩,⟨Z3829,Z7523,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z4239,Z7801,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5374,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),(R Z6222 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3225,(R (R (R Z7052 u7 7) u71 71) u74 74),Z3225,Z3225⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4635,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 (R u67 Z1800 67) 99),Z5540,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u113 Z2612 113),(R Z6446 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3446,(R (R (R Z7147 u7 7) u71 71) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u21 Z1161 21),Z4946,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2038 48),Z5759,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2844,Z6690,Z2844,Z2844⟩,⟨Z3670,(R (R Z7325 u75 75) u83 83),Z3670,Z3670⟩⟩,⟨⟨Z1380,Z5173,Z1380,Z1380⟩,⟨Z2242,(R Z6008 u68 68),Z2242,Z2242⟩,⟨Z3047,(R Z6866 u68 68),Z3047,Z3047⟩,⟨Z3860,(R Z7582 u83 83),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3885,(R Z7616 u83 83),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1446 96),Z5235,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2301,Z6090,Z2301,Z2301⟩,⟨Z3104,(R (R Z6919 u75 75) u83 83),Z3104,Z3104⟩⟩,⟨⟨Z633,Z4359,(R Z7825 u118 118),Z633⟩,⟨(R u96 Z1607 96),Z5422,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),Z6310,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7077 u7 7) u71 71) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4735,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1870 u68 68),Z5585,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2676,(R Z6552 u118 118),Z2676,Z2676⟩,⟨Z3506,(R (R Z7169 u7 7) u71 71),Z3506,Z3506⟩⟩,⟨⟨(R u96 Z1232 96),Z5056,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5812,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2937 113),(R (R (R Z6741 u7 7) u68 68) u71 71),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3741,(R (R Z7378 u75 75) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4047,Z7712,(R (R Z298 u66 66) u69 69)⟩,⟨Z1485,Z5272,Z1485,Z1485⟩,⟨Z2331,(R (R Z6140 u7 7) u71 71),Z2331,Z2331⟩,⟨Z3145,Z6994,Z3145,Z3145⟩⟩,⟨⟨Z680,Z4455,Z680,Z680⟩,⟨(R u96 Z1652 96),Z5475,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),(R Z6350 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3333,(R (R (R Z7096 u7 7) u71 71) u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u21 Z1044 21),Z4854,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1930,Z5679,Z1930,Z1930⟩,⟨Z2787,Z6620,Z2787,Z2787⟩,⟨Z3557,(R (R Z7221 u74 74) u83 83),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5091,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2157,Z5850,Z2157,Z2157⟩,⟨Z2988,(R (R Z6777 u68 68) u75 75),Z2988,Z2988⟩,⟨Z3794,Z7451,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z475,Z4143,(R Z7759 u118 118),Z475⟩,⟨(R u32 Z1522 32),Z5325,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2347,(R Z6178 u74 74),Z2347,Z2347⟩,⟨Z3180,(R (R (R (R Z7037 u7 7) u71 71) u74 74) u75 75),Z3180,Z3180⟩⟩,⟨⟨(R Z749 u7 7),Z4551,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1749,Z5504,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z6400,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3417,(R (R Z7126 u7 7) u71 71),Z3417,Z3417⟩⟩,⟨⟨Z1121,Z4920,Z1121,Z1121⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨Z2828,Z6666,Z2828,Z2828⟩,⟨Z3633,(R Z7274 u74 74),Z3633,Z3633⟩⟩,⟨⟨Z1348,Z5141,Z1348,Z1348⟩,⟨Z2193,Z5951,Z2193,Z2193⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6846 u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3842,Z7540,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z574,Z4275,Z7805,Z574⟩,⟨(R u96 Z1561 96),Z5386,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2387 112),(R Z6250 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3233,(R (R (R Z7057 u7 7) u71 71) u75 75),Z3233,Z3233⟩⟩,⟨⟨Z883,Z4659,Z883,Z883⟩,⟨(R u99 (R u67 Z1811 67) 99),Z5550,(R u99 (R u67 Z1811 67) 99),(R u99 (R u67 Z1811 67) 99)⟩,⟨Z2645,Z6510,Z2645,Z2645⟩,⟨Z3456,(R (R Z7151 u7 7) u71 71),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4960,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2047 48),Z5771,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2872,Z6698,Z2872,Z2872⟩,⟨Z3684,(R Z7345 u75 75),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1407 u75 75) u83 83),Z5185,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u48 Z2253 48),(R Z6018 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3051,(R (R (R Z6885 u7 7) u71 71) u75 75),Z3051,Z3051⟩,⟨Z3864,(R Z7590 u83 83),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z3987,(R Z7631 u83 83),Z247⟩,⟨(R u96 Z1456 96),Z5247,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2307,(R (R (R Z6106 u7 7) u71 71) u75 75),Z2307,Z2307⟩,⟨Z3115,(R Z6925 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R Z644 u9 9),Z4375,Z7829,(R Z644 u9 9)⟩,⟨(R u32 Z1631 32),Z5430,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2436 112),Z6322,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3318,(R (R Z7081 u7 7) u71 71),Z3318,Z3318⟩⟩,⟨⟨Z998,Z4745,Z998,Z998⟩,⟨(R Z1896 u53 53),Z5603,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2680,Z6564,Z2680,Z2680⟩,⟨Z3517,(R (R Z7178 u74 74) u75 75),Z3517,Z3517⟩⟩,⟨⟨(R u96 Z1241 96),Z5062,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2115,Z5816,Z2115,Z2115⟩,⟨Z2958,(R (R (R Z6746 u7 7) u68 68) u71 71),Z2958,Z2958⟩,⟨Z3760,(R (R Z7390 u75 75) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z372,Z4067,Z7742,Z372⟩,⟨Z1504,Z5293,Z1504,Z1504⟩,⟨Z2335,(R (R Z6148 u7 7) u71 71),Z2335,Z2335⟩,⟨Z3153,Z7000,Z3153,Z3153⟩⟩,⟨⟨Z706,Z4483,Z706,Z706⟩,⟨(R u96 Z1656 96),Z5480,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),Z6372,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3351,(R (R (R Z7101 u7 7) u71 71) u83 83),Z3351,Z3351⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4900,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1948,Z5695,Z1948,Z1948⟩,⟨Z2807,Z6632,Z2807,Z2807⟩,⟨Z3564,(R Z7242 u74 74),Z3564,Z3564⟩⟩,⟨⟨Z1307,Z5104,Z1307,Z1307⟩,⟨Z2165,Z5860,Z2165,Z2165⟩,⟨Z2992,(R Z6799 u68 68),Z2992,Z2992⟩,⟨Z3813,Z7466,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4171,Z7763,(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z5340,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R Z6202 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3190,(R (R (R Z7043 u7 7) u71 71) u74 74),Z3190,Z3190⟩⟩,⟨⟨(R Z773 u75 75),Z4575,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1759 u97 97),Z5526,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2552 113),(R Z6426 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3424,(R (R Z7131 u7 7) u71 71),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4926,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u99 Z2004 99),Z5743,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2835,(R Z6674 u118 118),Z2835,Z2835⟩,⟨Z3641,(R (R Z7307 u75 75) u83 83),Z3641,Z3641⟩⟩,⟨⟨(R Z1356 u74 74),Z5145,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u99 Z2217 99),(R Z5970 u68 68),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3031,(R (R Z6858 u68 68) u118 118),Z3031,Z3031⟩,⟨Z3852,Z7544,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R (R (R Z613 u68 68) u74 74) u75 75),Z4299,(R Z7810 u118 118),(R (R (R Z613 u68 68) u74 74) u75 75)⟩,⟨(R u32 Z1576 32),Z5394,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),(R (R Z6276 u75 75) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3248,(R (R (R Z7062 u7 7) u71 71) u75 75),Z3248,Z3248⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4683,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1837,Z5564,Z1837,Z1837⟩,⟨(R (R Z2649 u50 50) u51 51),Z6518,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3465,(R (R Z7155 u7 7) u71 71),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z4985,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2061 112),Z5779,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2888 u118 118),Z6710,(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3699,(R Z7356 u75 75),Z3699,Z3699⟩⟩,⟨⟨(R (R Z1411 u75 75) u83 83),Z5195,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u48 Z2260 48),(R Z6034 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3056,(R (R Z6890 u7 7) u71 71),Z3056,Z3056⟩,⟨Z3870,(R Z7595 u83 83),Z3870,Z3870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3878,(R Z7608 u83 83),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1426 32),Z5207,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z6048,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3082,(R (R (R Z6896 u7 7) u71 71) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z620,Z4323,Z7817,Z620⟩,⟨(R u96 Z1600 96),Z5405,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),(R Z6292 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3262,(R (R (R Z7067 u7 7) u71 71) u75 75),Z3262,Z3262⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4711,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u99 Z1845 99),Z5574,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2666,Z6528,Z2666,Z2666⟩,⟨Z3493,(R (R Z7161 u7 7) u71 71),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1212 32),Z4999,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z5794,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),(R (R (R (R Z6732 u7 7) u68 68) u71 71) u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3708,(R Z7370 u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4015,Z7696,(R Z272 u2 2)⟩,⟨(R u21 Z1475 21),Z5260,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2318,(R (R (R Z6120 u7 7) u71 71) u83 83),Z2318,Z2318⟩,⟨Z3132,Z6952,Z3132,Z3132⟩⟩,⟨⟨(R Z668 u69 69),Z4395,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1645 96),Z5453,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R Z6332 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3323,(R (R Z7088 u7 7) u71 71),Z3323,Z3323⟩⟩,⟨⟨Z1030,Z4757,Z1030,Z1030⟩,⟨Z1911,Z5647,Z1911,Z1911⟩,⟨Z2749,Z6606,Z2749,Z2749⟩,⟨Z3525,(R Z7195 u74 74),Z3525,Z3525⟩⟩,⟨⟨Z1254,Z5072,Z1254,Z1254⟩,⟨(R (R Z2135 u73 73) u97 97),Z5832,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6753 u68 68) u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3765,(R Z7420 u83 83),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z4111,Z7747,(R (R Z400 u68 68) u71 71)⟩,⟨Z1515,Z5304,Z1515,Z1515⟩,⟨Z2340,(R (R Z6158 u7 7) u71 71),Z2340,Z2340⟩,⟨Z3158,Z7014,Z3158,Z3158⟩⟩,⟨⟨Z724,Z4507,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5491,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2487 112),(R Z6384 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3378,(R (R (R Z7106 u7 7) u71 71) u83 83),Z3378,Z3378⟩⟩,⟨⟨(R u21 Z1098 21),Z4907,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1957,Z5706,Z1957,Z1957⟩,⟨Z2816,Z6652,Z2816,Z2816⟩,⟨Z3615,(R Z7253 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z1327,Z5127,Z1327,Z1327⟩,⟨Z2183,Z5869,Z2183,Z2183⟩,⟨Z2997,(R (R Z6814 u68 68) u83 83),Z2997,Z2997⟩,⟨Z3826,(R Z7493 u83 83),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z4211,(R Z7798 u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5360,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3210 u118 118),(R (R (R Z7049 u7 7) u71 71) u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4611,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u99 Z1796 99),Z5536,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2602 113),(R Z6440 u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3436,(R (R Z7136 u7 7) u71 71),Z3436,Z3436⟩⟩,⟨⟨Z1148,Z4937,Z1148,Z1148⟩,⟨(R u99 Z2020 99),Z5750,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2840,(R Z6684 u118 118),Z2840,Z2840⟩,⟨Z3661,(R Z7317 u75 75),Z3661,Z3661⟩⟩,⟨⟨Z1374,Z5160,Z1374,Z1374⟩,⟨(R u99 Z2229 99),(R Z5998 u68 68),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3043,(R Z6863 u68 68),Z3043,Z3043⟩,⟨Z3857,Z7549,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3882,(R Z7612 u83 83),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1440 96),Z5224,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),(R Z6084 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3099,(R (R Z6900 u7 7) u71 71),Z3099,Z3099⟩⟩,⟨⟨Z627,Z4339,Z7822,Z627⟩,⟨(R u96 Z1604 96),Z5413,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R Z6300 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7072 u7 7) u71 71),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4727,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u99 Z1852 99),Z5581,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2673,Z6540,Z2673,Z2673⟩,⟨Z3500,(R (R (R Z7165 u7 7) u71 71) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u32 Z1219 32),Z5043,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R (R (R Z6737 u7 7) u68 68) u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3724,(R Z7374 u75 75),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4035,Z7709,(R (R Z294 u66 66) u69 69)⟩,⟨Z1482,Z5265,Z1482,Z1482⟩,⟨Z2328,(R (R Z6132 u7 7) u71 71),Z2328,Z2328⟩,⟨Z3139,(R Z6964 u83 83),Z3139,Z3139⟩⟩,⟨⟨Z676,Z4415,Z676,Z676⟩,⟨(R u96 Z1649 96),Z5470,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),Z6344,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3327,(R (R Z7092 u7 7) u71 71),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z4775,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5668,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6614,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3542,(R Z7209 u74 74),Z3542,Z3542⟩⟩,⟨⟨Z1281,Z5083,Z1281,Z1281⟩,⟨Z2145,Z5846,Z2145,Z2145⟩,⟨Z2984,(R (R Z6762 u68 68) u74 74),Z2984,Z2984⟩,⟨Z3773,Z7445,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z4127,Z7751,(R Z405 u68 68)⟩,⟨Z1519,Z5313,Z1519,Z1519⟩,⟨Z2344,(R (R Z6166 u7 7) u71 71),Z2344,Z2344⟩,⟨Z3167,Z7020,Z3167,Z3167⟩⟩,⟨⟨Z743,Z4539,Z743,Z743⟩,⟨(R (R Z1735 u2 2) u50 50),Z5499,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u113 Z2508 113),Z6392,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3397,(R (R (R Z7123 u7 7) u71 71) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1104 21),Z4912,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1971 u118 118),Z5724,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2822,Z6660,Z2822,Z2822⟩,⟨Z3619,(R Z7268 u74 74),Z3619,Z3619⟩⟩,⟨⟨Z1337,Z5138,Z1337,Z1337⟩,⟨(R Z2187 u74 74),Z5930,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3006,(R Z6838 u68 68),Z3006,Z3006⟩,⟨Z3830,Z7524,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z567,Z4243,Z7802,Z567⟩,⟨(R u96 Z1558 96),Z5375,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),(R Z6224 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3226,(R (R (R Z7053 u7 7) u71 71) u75 75),Z3226,Z3226⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4639,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 Z1808 99),Z5541,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6496,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3451,(R (R Z7148 u7 7) u71 71),Z3451,Z3451⟩⟩,⟨⟨(R u21 Z1163 21),Z4948,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2039 48),Z5764,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,Z6692,Z2864,Z2864⟩,⟨Z3675,(R (R Z7329 u75 75) u83 83),Z3675,Z3675⟩⟩,⟨⟨Z1383,Z5178,Z1383,Z1383⟩,⟨(R u48 Z2243 48),(R (R Z6010 u68 68) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3048,(R Z6867 u68 68),Z3048,Z3048⟩,⟨Z3861,(R (R Z7583 u83 83) u118 118),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3886,(R Z7617 u83 83),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1450 96),Z5241,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2303,Z6092,Z2303,Z2303⟩,⟨Z3105,(R Z6921 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z634,Z4363,(R Z7826 u118 118),Z634⟩,⟨(R u96 Z1608 96),Z5423,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),Z6312,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7078 u7 7) u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z989,Z4736,Z989,Z989⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨Z2677,Z6553,Z2677,Z2677⟩,⟨Z3510,(R (R Z7170 u7 7) u71 71),Z3510,Z3510⟩⟩,⟨⟨(R u96 Z1235 96),Z5057,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5813,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 Z2939 113),(R (R (R Z6742 u7 7) u68 68) u71 71),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3756,(R Z7379 u75 75),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4051,Z7714,(R Z299 u66 66)⟩,⟨(R u21 Z1486 21),Z5280,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2332,(R (R Z6142 u7 7) u71 71),Z2332,Z2332⟩,⟨Z3147,(R Z6996 u118 118),Z3147,Z3147⟩⟩,⟨⟨Z694,Z4459,Z694,Z694⟩,⟨(R u96 Z1653 96),Z5476,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R Z6352 u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3335,(R (R (R Z7097 u7 7) u71 71) u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1045 21),Z4858,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1931,Z5684,Z1931,Z1931⟩,⟨Z2795,Z6624,Z2795,Z2795⟩,⟨Z3559,(R Z7238 u74 74),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5095,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2159,Z5851,Z2159,Z2159⟩,⟨Z2989,(R (R Z6778 u68 68) u75 75),Z2989,Z2989⟩,⟨Z3800,Z7452,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z478,Z4147,(R Z7760 u118 118),Z478⟩,⟨(R u32 Z1523 32),Z5330,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),(R Z6180 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3181,(R (R (R Z7039 u7 7) u71 71) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z766,Z4559,Z766,Z766⟩,⟨Z1750,Z5506,Z1750,Z1750⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6408 u83 83),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3418,(R (R Z7127 u7 7) u71 71),Z3418,Z3418⟩⟩,⟨⟨Z1133,Z4921,Z1133,Z1133⟩,⟨Z1980,Z5733,Z1980,Z1980⟩,⟨Z2831,Z6668,Z2831,Z2831⟩,⟨Z3635,(R Z7281 u74 74),Z3635,Z3635⟩⟩,⟨⟨Z1351,Z5142,Z1351,Z1351⟩,⟨Z2201,(R Z5954 u68 68),Z2201,Z2201⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6847 u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3847,(R Z7541 u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z588,Z4279,Z7806,Z588⟩,⟨(R u32 Z1573 32),Z5388,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),(R Z6270 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3234,(R (R (R Z7058 u7 7) u71 71) u75 75),Z3234,Z3234⟩⟩,⟨⟨Z894,Z4663,Z894,Z894⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5555,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2646,Z6512,Z2646,Z2646⟩,⟨Z3458,(R (R Z7152 u7 7) u71 71),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z4961,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u48 Z2048 48),Z5772,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2873,Z6700,Z2873,Z2873⟩,⟨Z3686,(R Z7350 u75 75),Z3686,Z3686⟩⟩,⟨⟨(R Z1408 u83 83),Z5186,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u48 Z2254 48),(R Z6020 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,(R (R Z6886 u7 7) u71 71),Z3052,Z3052⟩,⟨Z3866,(R (R Z7592 u83 83) u118 118),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z3991,Z7689,Z261⟩,⟨(R u96 Z1457 96),Z5253,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2311,(R (R (R Z6108 u7 7) u71 71) u75 75),Z2311,Z2311⟩,⟨Z3121,Z6936,Z3121,Z3121⟩⟩,⟨⟨Z647,Z4379,Z647,Z647⟩,⟨(R u32 Z1636 32),Z5436,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),Z6324,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3319,(R (R (R Z7082 u7 7) u71 71) u83 83),Z3319,Z3319⟩⟩,⟨⟨Z999,Z4746,Z999,Z999⟩,⟨(R Z1897 u53 53),Z5605,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u113 Z2718 113),Z6566,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3519,(R (R Z7180 u74 74) u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u96 Z1242 96),Z5064,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2130 u97 97),Z5819,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2959,(R (R (R Z6747 u7 7) u68 68) u71 71),Z2959,Z2959⟩,⟨Z3761,(R Z7393 u75 75),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z375 u7 7),Z4071,(R Z7743 u118 118),(R Z375 u7 7)⟩,⟨Z1505,Z5298,Z1505,Z1505⟩,⟨Z2336,(R (R (R Z6150 u7 7) u71 71) u118 118),Z2336,Z2336⟩,⟨Z3154,Z7009,Z3154,Z3154⟩⟩,⟨⟨(R Z719 u74 74),Z4487,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1657 96),Z5484,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),Z6376,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3352,(R (R (R (R Z7102 u7 7) u71 71) u83 83) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4903,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1950,Z5697,Z1950,Z1950⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6636 u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3566,(R Z7245 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z1315,Z5110,Z1315,Z1315⟩,⟨Z2167,Z5861,Z2167,Z2167⟩,⟨Z2993,(R (R Z6807 u68 68) u83 83),Z2993,Z2993⟩,⟨Z3816,(R Z7469 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z518,Z4175,Z7764,Z518⟩,⟨(R u32 Z1534 32),Z5345,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),(R Z6204 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3205 u118 118),(R (R (R Z7045 u7 7) u71 71) u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z774 u71 71),Z4579,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5529,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2556 113),(R Z6428 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3427,(R (R (R Z7132 u7 7) u71 71) u118 118),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4930,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u99 Z2009 99),Z5744,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2836,(R Z6676 u118 118),Z2836,Z2836⟩,⟨Z3653,(R Z7309 u75 75),Z3653,Z3653⟩⟩,⟨⟨(R Z1357 u74 74),Z5146,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2218,(R Z5974 u68 68),Z2218,Z2218⟩,⟨Z3032,(R Z6859 u68 68),Z3032,Z3032⟩,⟨Z3853,Z7545,Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u75 75),Z4303,Z7812,(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1578 32),Z5399,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R Z6278 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3252,(R (R (R (R Z7063 u7 7) u71 71) u75 75) u118 118),Z3252,Z3252⟩⟩,⟨⟨Z920,Z4691,Z920,Z920⟩,⟨(R Z1839 u35 35),Z5568,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6520,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3467,(R (R Z7156 u7 7) u71 71),Z3467,Z3467⟩⟩,⟨⟨Z1201,Z4987,Z1201,Z1201⟩,⟨(R u112 Z2064 112),Z5785,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2890 u118 118),Z6712,(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3701,(R Z7358 u75 75),Z3701,Z3701⟩⟩,⟨⟨(R (R Z1412 u75 75) u83 83),Z5196,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R u48 Z2261 48),(R Z6036 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3075,(R (R Z6891 u7 7) u71 71),Z3075,Z3075⟩,⟨Z3872,(R Z7596 u83 83),Z3872,Z3872⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3879,(R Z7609 u83 83),Z158⟩,⟨(R u32 Z1430 32),Z5211,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z6060,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3086,(R (R Z6897 u7 7) u71 71),Z3086,Z3086⟩⟩,⟨⟨Z621,Z4327,Z7819,Z621⟩,⟨(R u96 Z1601 96),Z5408,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),Z6294,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3264,(R (R Z7068 u7 7) u71 71),Z3264,Z3264⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4715,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u99 Z1846 99),Z5576,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2668,Z6530,Z2668,Z2668⟩,⟨Z3495,(R (R Z7162 u7 7) u71 71),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1215 32),Z5001,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),Z5798,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),(R (R (R Z6733 u7 7) u68 68) u71 71),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3715,(R Z7371 u75 75),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z287,Z4019,Z7705,Z287⟩,⟨Z1476,Z5262,Z1476,Z1476⟩,⟨Z2319,(R (R Z6126 u7 7) u71 71),Z2319,Z2319⟩,⟨Z3133,(R Z6960 u83 83),Z3133,Z3133⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4399,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z5459,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),Z6334,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3324,(R (R Z7089 u7 7) u71 71),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z4763,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R Z1918 u97 97),Z5648,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2750,Z6608,Z2750,Z2750⟩,⟨Z3528,(R (R Z7202 u74 74) u83 83),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5075,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z5833,Z2136,Z2136⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6754 u68 68) u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3767,(R Z7421 u83 83),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z4115,Z7748,(R (R Z401 u68 68) u71 71)⟩,⟨(R Z1516 u85 85),Z5305,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2341,(R (R Z6160 u7 7) u71 71),Z2341,Z2341⟩,⟨Z3163,Z7016,Z3163,Z3163⟩⟩,⟨⟨Z736,Z4511,Z736,Z736⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6386,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3393,(R (R Z7118 u7 7) u71 71),Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1101 21),Z4908,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1959,Z5707,Z1959,Z1959⟩,⟨Z2817,(R Z6654 u118 118),Z2817,Z2817⟩,⟨Z3616,(R Z7254 u74 74),Z3616,Z3616⟩⟩,⟨⟨Z1329,Z5132,Z1329,Z1329⟩,⟨(R Z2184 u74 74),Z5872,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2998,(R (R Z6815 u68 68) u83 83),Z2998,Z2998⟩,⟨Z3827,(R Z7497 u83 83),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z4215,Z7799,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5362,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3211,(R (R (R Z7050 u7 7) u71 71) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4615,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 (R u67 Z1798 67) 99),Z5537,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u113 Z2603 113),(R Z6442 u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3437,(R (R Z7145 u7 7) u71 71),Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1149 21),Z4939,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2027 u71 71),Z5751,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2841,(R Z6686 u118 118),Z2841,Z2841⟩,⟨Z3665,(R (R Z7322 u75 75) u83 83),Z3665,Z3665⟩⟩,⟨⟨Z1375,Z5164,Z1375,Z1375⟩,⟨(R u99 Z2232 99),(R Z6000 u68 68),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3044,(R (R Z6864 u68 68) u118 118),Z3044,Z3044⟩,⟨Z3858,(R Z7580 u83 83),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3883,(R (R Z7613 u83 83) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1444 96),Z5229,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z6086,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3101,(R Z6909 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z628,Z4351,(R Z7823 u118 118),Z628⟩,⟨(R u96 Z1605 96),Z5414,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),Z6306,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7074 u7 7) u71 71),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4731,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z5582,Z1856,Z1856⟩,⟨Z2674,Z6544,Z2674,Z2674⟩,⟨Z3503,(R (R Z7167 u7 7) u71 71),Z3503,Z3503⟩⟩,⟨⟨(R u32 Z1221 32),Z5046,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2105 u9 9),Z5810,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u113 Z2934 113),(R (R (R Z6738 u7 7) u68 68) u71 71),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3733,(R Z7375 u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4039,Z7710,(R (R Z295 u66 66) u69 69)⟩,⟨(R u21 Z1483 21),Z5266,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2329,(R (R Z6138 u7 7) u71 71),Z2329,Z2329⟩,⟨Z3141,Z6985,Z3141,Z3141⟩⟩,⟨⟨Z677,Z4419,Z677,Z677⟩,⟨(R u96 Z1650 96),Z5471,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),Z6346,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3328,(R (R Z7093 u7 7) u71 71),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4779,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5669,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6616,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3553,(R Z7213 u74 74),Z3553,Z3553⟩⟩,⟨⟨Z1284,Z5084,Z1284,Z1284⟩,⟨Z2146,Z5847,Z2146,Z2146⟩,⟨Z2985,(R (R Z6763 u68 68) u74 74),Z2985,Z2985⟩,⟨Z3774,Z7446,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z471,Z4131,Z7752,Z471⟩,⟨(R u32 Z1520 32),Z5323,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2345,(R (R Z6168 u7 7) u71 71),Z2345,Z2345⟩,⟨Z3175,Z7021,Z3175,Z3175⟩⟩,⟨⟨Z747,Z4543,Z747,Z747⟩,⟨(R (R Z1736 u2 2) u50 50),Z5501,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u113 Z2511 113),Z6396,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3399,(R (R Z7124 u7 7) u71 71),Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1105 21),Z4915,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1974 u118 118),Z5727,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2823,Z6662,Z2823,Z2823⟩,⟨Z3620,(R Z7269 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z1338,Z5139,Z1338,Z1338⟩,⟨(R Z2188 u74 74),Z5942,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3009,(R Z6840 u68 68),Z3009,Z3009⟩,⟨Z3831,(R Z7526 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z568,Z4255,(R Z7803 u118 118),Z568⟩,⟨(R u96 Z1559 96),Z5376,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2385 112),(R Z6226 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3228,(R (R (R Z7054 u7 7) u71 71) u75 75),Z3228,Z3228⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4643,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 (R u67 Z1809 67) 99),Z5547,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6504,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3452,(R (R Z7149 u7 7) u71 71),Z3452,Z3452⟩⟩,⟨⟨(R Z1173 u7 7),Z4953,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u48 Z2041 48),Z5765,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,Z6694,Z2865,Z2865⟩,⟨Z3677,(R (R Z7331 u75 75) u83 83),Z3677,Z3677⟩⟩,⟨⟨Z1390,Z5183,Z1390,Z1390⟩,⟨(R u48 Z2247 48),(R (R Z6012 u68 68) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3049,(R Z6870 u68 68),Z3049,Z3049⟩,⟨Z3862,(R Z7585 u83 83),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z3975,(R Z7619 u83 83),(R u1 Z212 1)⟩,⟨(R u96 Z1451 96),Z5242,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2304,Z6096,Z2304,Z2304⟩,⟨Z3108,(R Z6922 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z638,Z4367,Z7827,Z638⟩,⟨(R u32 Z1628 32),Z5427,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),Z6318,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7079 u7 7) u71 71),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z992,Z4737,Z992,Z992⟩,⟨(R Z1892 u53 53),Z5592,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2678,Z6556,Z2678,Z2678⟩,⟨Z3512,(R (R Z7171 u7 7) u71 71),Z3512,Z3512⟩⟩,⟨⟨(R u96 Z1236 96),Z5058,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z5814,Z2110,Z2110⟩,⟨Z2942,(R (R (R (R Z6743 u7 7) u68 68) u71 71) u118 118),Z2942,Z2942⟩,⟨Z3758,(R Z7380 u75 75),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z353,Z4059,Z7715,Z353⟩,⟨Z1498,Z5284,Z1498,Z1498⟩,⟨Z2333,(R (R Z6144 u7 7) u71 71),Z2333,Z2333⟩,⟨Z3151,Z6997,Z3151,Z3151⟩⟩,⟨⟨Z695,Z4471,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5477,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),Z6358,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3337,(R (R (R Z7099 u7 7) u71 71) u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1050 21),Z4868,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1934,Z5692,Z1934,Z1934⟩,⟨Z2796,Z6626,Z2796,Z2796⟩,⟨Z3560,(R Z7240 u74 74),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5097,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2162,Z5857,Z2162,Z2162⟩,⟨Z2990,(R (R Z6793 u68 68) u83 83),Z2990,Z2990⟩,⟨Z3810,Z7462,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z4151,(R Z7761 u118 118),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5336,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z6190 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3182,(R (R (R (R Z7040 u7 7) u71 71) u74 74) u83 83),Z3182,Z3182⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4563,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨Z1752,Z5514,Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R Z6412 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3420,(R (R Z7129 u7 7) u71 71),Z3420,Z3420⟩⟩,⟨⟨Z1138,Z4923,Z1138,Z1138⟩,⟨(R Z1998 u35 35),Z5737,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2833,Z6670,Z2833,Z2833⟩,⟨Z3637,(R (R Z7294 u75 75) u83 83),Z3637,Z3637⟩⟩,⟨⟨(R Z1354 u74 74),Z5143,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2205,(R (R (R Z5958 u7 7) u68 68) u71 71),Z2205,Z2205⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6856 u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3848,Z7542,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z590,Z4283,Z7807,Z590⟩,⟨(R u32 Z1574 32),Z5389,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),(R Z6272 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3235,(R (R (R Z7060 u7 7) u71 71) u75 75),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4671,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨Z2647,(R Z6514 u118 118),Z2647,Z2647⟩,⟨Z3460,(R (R (R Z7153 u7 7) u71 71) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4973,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u48 Z2050 48),Z5775,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2876,Z6704,Z2876,Z2876⟩,⟨Z3688,(R Z7354 u75 75),Z3688,Z3688⟩⟩,⟨⟨(R Z1409 u75 75),Z5193,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u48 Z2255 48),(R Z6026 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,(R (R Z6887 u7 7) u71 71),Z3054,Z3054⟩,⟨Z3868,(R Z7593 u83 83),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z3995,Z7690,Z262⟩,⟨Z1466,Z5254,Z1466,Z1466⟩,⟨Z2312,(R (R Z6110 u7 7) u71 71),Z2312,Z2312⟩,⟨(R (R Z3126 u53 53) u57 57),Z6939,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z648,Z4383,Z648,Z648⟩,⟨(R u32 Z1642 32),Z5440,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),Z6326,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3320,(R (R Z7084 u7 7) u71 71),Z3320,Z3320⟩⟩,⟨⟨Z1005,Z4747,Z1005,Z1005⟩,⟨Z1899,Z5615,Z1899,Z1899⟩,⟨(R u113 Z2719 113),Z6568,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3521,(R (R Z7181 u74 74) u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u96 Z1244 96),Z5067,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5820,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2962,(R (R (R Z6748 u68 68) u74 74) u75 75),Z2962,Z2962⟩,⟨Z3762,(R Z7394 u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z377 u7 7),Z4075,Z7744,(R Z377 u7 7)⟩,⟨Z1511,Z5299,Z1511,Z1511⟩,⟨Z2337,(R (R (R Z6152 u7 7) u71 71) u118 118),Z2337,Z2337⟩,⟨Z3155,Z7010,Z3155,Z3155⟩⟩,⟨⟨(R Z720 u74 74),Z4495,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1658 96),Z5486,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z6378,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3357,(R (R (R Z7103 u7 7) u71 71) u83 83),Z3357,Z3357⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4904,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1951,Z5702,Z1951,Z1951⟩,⟨(R (R Z2810 u51 51) u53 53),Z6640,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3572,(R Z7249 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z1316,Z5116,Z1316,Z1316⟩,⟨Z2170,Z5863,Z2170,Z2170⟩,⟨Z2994,(R (R Z6808 u68 68) u83 83),Z2994,Z2994⟩,⟨Z3820,Z7470,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z519,Z4179,Z7765,Z519⟩,⟨(R u32 Z1535 32),Z5353,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),(R Z6208 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3206 u118 118),(R (R (R Z7046 u7 7) u71 71) u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4583,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5530,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),(R (R Z6432 u83 83) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3428,(R (R Z7133 u7 7) u71 71),Z3428,Z3428⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4932,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u99 Z2014 99),Z5745,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2837,(R Z6678 u118 118),Z2837,Z2837⟩,⟨Z3654,(R Z7310 u75 75),Z3654,Z3654⟩⟩,⟨⟨(R Z1358 u74 74),Z5147,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u99 Z2223 99),(R (R Z5978 u68 68) u83 83),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3035,(R Z6860 u68 68),Z3035,Z3035⟩,⟨Z3854,Z7546,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u75 75),Z4307,Z7813,(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1580 32),Z5400,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R Z6280 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3258,(R (R (R Z7064 u7 7) u71 71) u75 75),Z3258,Z3258⟩⟩,⟨⟨Z922,Z4695,Z922,Z922⟩,⟨(R Z1841 u35 35),Z5569,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6522,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3488,(R (R Z7157 u7 7) u71 71),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1206 32),Z4989,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),Z5787,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,(R (R (R Z6713 u7 7) u68 68) u71 71),Z2891,Z2891⟩,⟨Z3703,(R Z7359 u75 75),Z3703,Z3703⟩⟩,⟨⟨(R u32 Z1419 32),Z5202,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z6042,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3077,(R (R Z6893 u7 7) u71 71),Z3077,Z3077⟩,⟨Z3874,(R Z7605 u83 83),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3880,(R Z7610 u83 83),Z159⟩,⟨(R u32 Z1431 32),Z5217,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z6062,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3092,(R (R Z6898 u7 7) u71 71),Z3092,Z3092⟩⟩,⟨⟨Z622,Z4331,Z7820,Z622⟩,⟨(R u96 Z1602 96),Z5411,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),Z6296,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7069 u7 7) u71 71) u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4719,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u99 Z1847 99),Z5579,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2671,Z6532,Z2671,Z2671⟩,⟨Z3496,(R (R (R Z7163 u7 7) u71 71) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1216 32),Z5007,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),Z5803,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2928 113),(R (R (R Z6734 u7 7) u68 68) u71 71),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3716,(R (R Z7372 u75 75) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z289,Z4023,(R Z7707 u118 118),Z289⟩,⟨Z1479,Z5263,Z1479,Z1479⟩,⟨Z2326,(R (R Z6128 u7 7) u71 71),Z2326,Z2326⟩,⟨Z3134,(R Z6961 u83 83),Z3134,Z3134⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4407,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),Z5463,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),Z6336,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3325,(R (R (R Z7090 u7 7) u71 71) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z1037 u83 83),Z4768,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5658,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2754,(R Z6610 u118 118),Z2754,Z2754⟩,⟨Z3533,(R Z7207 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5076,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2142,Z5836,Z2142,Z2142⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6758 u68 68) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3769,Z7434,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4119,(R Z7749 u118 118),(R Z403 u71 71)⟩,⟨(R Z1517 u85 85),Z5306,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2342,(R (R Z6162 u7 7) u71 71),Z2342,Z2342⟩,⟨Z3165,(R Z7017 u118 118),Z3165,Z3165⟩⟩,⟨⟨Z737,Z4523,Z737,Z737⟩,⟨Z1723,Z5495,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6388,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3394,(R (R Z7120 u7 7) u71 71),Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1102 21),Z4909,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1963,Z5712,Z1963,Z1963⟩,⟨Z2818,(R Z6656 u118 118),Z2818,Z2818⟩,⟨Z3617,(R Z7255 u74 74),Z3617,Z3617⟩⟩,⟨⟨Z1333,Z5133,Z1333,Z1333⟩,⟨(R Z2185 u74 74),(R (R Z5883 u7 7) u71 71),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2999,(R Z6831 u68 68),Z2999,Z2999⟩,⟨Z3828,Z7514,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z4235,Z7800,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5368,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),(R Z6220 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3222,(R (R (R Z7051 u7 7) u71 71) u74 74),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4631,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 Z1799 99),Z5538,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6444 u83 83),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3439,(R (R Z7146 u7 7) u71 71),Z3439,Z3439⟩⟩,⟨⟨(R u21 Z1159 21),Z4940,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2030,Z5757,Z2030,Z2030⟩,⟨Z2843,(R Z6688 u118 118),Z2843,Z2843⟩,⟨Z3668,(R (R Z7324 u75 75) u83 83),Z3668,Z3668⟩⟩,⟨⟨Z1376,Z5167,Z1376,Z1376⟩,⟨(R Z2238 u75 75),(R Z6006 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3046,(R Z6865 u68 68),Z3046,Z3046⟩,⟨Z3859,(R Z7581 u83 83),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3884,(R Z7614 u83 83),(R u1 Z199 1)⟩,⟨(R u96 Z1445 96),Z5230,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,Z6088,Z2295,Z2295⟩,⟨Z3103,(R Z6913 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z632,Z4355,(R Z7824 u118 118),Z632⟩,⟨(R u96 Z1606 96),Z5416,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),Z6308,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7075 u7 7) u71 71),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4733,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1858,Z5584,Z1858,Z1858⟩,⟨Z2675,Z6548,Z2675,Z2675⟩,⟨Z3505,(R (R Z7168 u7 7) u71 71),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z1229 96),Z5053,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5811,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2936 113),(R (R (R Z6740 u7 7) u68 68) u71 71),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3735,(R Z7376 u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4043,Z7711,(R (R Z296 u66 66) u69 69)⟩,⟨(R u21 Z1484 21),Z5267,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2330,(R (R Z6139 u7 7) u71 71),Z2330,Z2330⟩,⟨Z3143,Z6993,Z3143,Z3143⟩⟩,⟨⟨Z679,Z4423,Z679,Z679⟩,⟨(R u96 Z1651 96),Z5473,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),Z6348,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3331,(R (R Z7094 u7 7) u71 71),Z3331,Z3331⟩⟩,⟨⟨(R Z1041 u68 68),Z4848,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨(R (R Z2759 u50 50) u53 53),Z6618,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3555,(R (R Z7217 u74 74) u83 83),Z3555,Z3555⟩⟩,⟨⟨Z1287,Z5089,Z1287,Z1287⟩,⟨Z2156,Z5848,Z2156,Z2156⟩,⟨Z2986,(R (R Z6769 u68 68) u75 75),Z2986,Z2986⟩,⟨Z3793,(R Z7448 u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z472,Z4135,Z7753,Z472⟩,⟨(R u32 Z1521 32),Z5324,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2346,(R Z6176 u74 74),Z2346,Z2346⟩,⟨Z3176,Z7031,Z3176,Z3176⟩⟩,⟨⟨(R Z748 u7 7),Z4547,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5503,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u113 Z2512 113),Z6398,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3412,(R (R Z7125 u7 7) u71 71),Z3412,Z3412⟩⟩,⟨⟨Z1114,Z4916,Z1114,Z1114⟩,⟨(R Z1976 u118 118),Z5728,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2827,Z6664,Z2827,Z2827⟩,⟨Z3632,(R Z7270 u74 74),Z3632,Z3632⟩⟩,⟨⟨Z1342,Z5140,Z1342,Z1342⟩,⟨Z2189,Z5946,Z2189,Z2189⟩,⟨Z3018,(R Z6844 u68 68),Z3018,Z3018⟩,⟨Z3832,Z7539,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z573,Z4259,Z7804,Z573⟩,⟨(R u96 Z1560 96),Z5381,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2386 112),(R Z6228 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3229,(R (R (R (R Z7055 u7 7) u71 71) u75 75) u83 83),Z3229,Z3229⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4647,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 (R u67 Z1810 67) 99),Z5548,(R u99 (R u67 Z1810 67) 99),(R u99 (R u67 Z1810 67) 99)⟩,⟨Z2628,Z6508,Z2628,Z2628⟩,⟨Z3455,(R (R Z7150 u7 7) u71 71),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z4959,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u48 Z2045 48),Z5770,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,Z6696,Z2866,Z2866⟩,⟨Z3680,(R Z7343 u75 75),Z3680,Z3680⟩⟩,⟨⟨Z1399,Z5184,Z1399,Z1399⟩,⟨(R u48 Z2249 48),(R Z6014 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3050,(R (R (R Z6884 u7 7) u71 71) u74 74),Z3050,Z3050⟩,⟨Z3863,(R Z7589 u83 83),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3979,(R Z7630 u83 83),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1452 96),Z5243,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,(R (R (R Z6102 u7 7) u71 71) u74 74),Z2305,Z2305⟩,⟨Z3109,(R Z6924 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R Z643 u9 9),Z4371,Z7828,(R Z643 u9 9)⟩,⟨(R u32 Z1629 32),Z5429,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),Z6320,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3317,(R (R Z7080 u7 7) u71 71),Z3317,Z3317⟩⟩,⟨⟨Z993,Z4742,Z993,Z993⟩,⟨(R Z1894 u53 53),Z5597,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2679,Z6560,Z2679,Z2679⟩,⟨Z3515,(R (R Z7174 u74 74) u75 75),Z3515,Z3515⟩⟩,⟨⟨(R u96 Z1238 96),Z5061,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2112,Z5815,Z2112,Z2112⟩,⟨Z2946,(R (R (R Z6744 u7 7) u68 68) u71 71),Z2946,Z2946⟩,⟨Z3759,(R Z7386 u75 75),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z366,Z4063,Z7741,Z366⟩,⟨Z1499,Z5287,Z1499,Z1499⟩,⟨Z2334,(R (R Z6146 u7 7) u71 71),Z2334,Z2334⟩,⟨Z3152,Z6999,Z3152,Z3152⟩⟩,⟨⟨Z697,Z4475,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5478,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),Z6364,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3339,(R (R (R Z7100 u7 7) u71 71) u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1056 21),Z4875,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1943,Z5694,Z1943,Z1943⟩,⟨Z2797,Z6628,Z2797,Z2797⟩,⟨Z3561,(R Z7241 u74 74),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5100,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2164,Z5859,Z2164,Z2164⟩,⟨Z2991,(R Z6798 u68 68),Z2991,Z2991⟩,⟨Z3811,Z7465,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z4155,(R Z7762 u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z5337,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z6196 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3184,(R (R (R Z7042 u7 7) u71 71) u74 74),Z3184,Z3184⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4571,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨Z1755,Z5519,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6424 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3422,(R (R Z7130 u7 7) u71 71),Z3422,Z3422⟩⟩,⟨⟨(R Z1142 u85 85),Z4924,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2002 u7 7) u35 35),Z5738,(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨Z2834,Z6672,Z2834,Z2834⟩,⟨Z3639,(R Z7305 u75 75),Z3639,Z3639⟩⟩,⟨⟨Z1355,Z5144,Z1355,Z1355⟩,⟨Z2212,(R (R (R Z5960 u7 7) u68 68) u71 71),Z2212,Z2212⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6857 u68 68),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3849,Z7543,Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z591,Z4287,(R Z7809 u118 118),Z591⟩,⟨(R u32 Z1575 32),Z5393,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),(R (R Z6274 u75 75) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3236,(R (R (R Z7061 u7 7) u71 71) u75 75),Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4679,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5563,Z1834,Z1834⟩,⟨Z2648,(R Z6516 u118 118),Z2648,Z2648⟩,⟨Z3462,(R (R Z7154 u7 7) u71 71),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z4979,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u112 Z2058 112),Z5776,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2887 u118 118),Z6708,(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3697,(R Z7355 u75 75),Z3697,Z3697⟩⟩,⟨⟨(R (R Z1410 u75 75) u83 83),Z5194,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨(R u48 Z2259 48),(R (R Z6030 u7 7) u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,(R (R (R Z6888 u7 7) u71 71) u83 83),Z3055,Z3055⟩,⟨Z3869,(R Z7594 u83 83),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z3999,Z7693,Z263⟩,⟨Z1472,Z5255,Z1472,Z1472⟩,⟨Z2313,(R (R Z6116 u7 7) u71 71),Z2313,Z2313⟩,⟨(R (R Z3130 u53 53) u57 57),Z6949,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4387,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z5441,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),Z6328,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3321,(R (R Z7085 u7 7) u71 71),Z3321,Z3321⟩⟩,⟨⟨Z1015,Z4749,Z1015,Z1015⟩,⟨Z1900,Z5624,Z1900,Z1900⟩,⟨(R u113 Z2724 113),Z6602,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3522,(R (R Z7182 u74 74) u75 75),Z3522,Z3522⟩⟩,⟨⟨(R u96 Z1245 96),Z5068,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5828,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2965,(R (R Z6750 u68 68) u74 74),Z2965,Z2965⟩,⟨Z3763,(R Z7397 u75 75),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z378 u7 7),Z4083,Z7745,(R Z378 u7 7)⟩,⟨(R Z1513 u85 85),Z5302,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2338,(R (R Z6154 u7 7) u71 71),Z2338,Z2338⟩,⟨Z3156,(R Z7011 u118 118),Z3156,Z3156⟩⟩,⟨⟨Z721,Z4499,Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5487,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2484 112),Z6380,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3359,(R (R (R Z7104 u7 7) u71 71) u83 83),Z3359,Z3359⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4905,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1954,Z5704,Z1954,Z1954⟩,⟨(R (R Z2813 u51 51) u53 53),Z6644,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3613,(R Z7250 u74 74),Z3613,Z3613⟩⟩,⟨⟨Z1317,Z5122,Z1317,Z1317⟩,⟨Z2176,Z5864,Z2176,Z2176⟩,⟨Z2995,(R (R Z6810 u68 68) u83 83),Z2995,Z2995⟩,⟨Z3821,Z7473,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z522,Z4187,Z7768,Z522⟩,⟨(R u96 Z1546 96),Z5357,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),(R Z6210 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3207,(R (R (R Z7047 u7 7) u71 71) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z777,Z4587,Z777,Z777⟩,⟨(R (R Z1762 u66 66) u97 97),Z5531,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),(R Z6434 u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3430,(R (R Z7134 u7 7) u71 71),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4933,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u99 Z2015 99),Z5746,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2838,(R Z6680 u118 118),Z2838,Z2838⟩,⟨Z3656,(R Z7312 u75 75),Z3656,Z3656⟩⟩,⟨⟨(R Z1359 u74 74),Z5152,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u99 Z2226 99),(R (R Z5980 u68 68) u83 83),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3037,(R Z6861 u68 68),Z3037,Z3037⟩,⟨Z3855,(R Z7547 u118 118),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),Z4311,Z7815,(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1582 32),Z5401,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),(R Z6282 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3260,(R (R (R Z7065 u7 7) u71 71) u75 75),Z3260,Z3260⟩⟩,⟨⟨Z927,Z4703,Z927,Z927⟩,⟨(R Z1843 u35 35),Z5570,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6524,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3489,(R (R Z7159 u7 7) u71 71),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1209 32),Z4996,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),Z5788,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u118 118),(R Z6723 u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3704,(R Z7360 u75 75),Z3704,Z3704⟩⟩,⟨⟨(R u32 Z1420 32),Z5203,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),Z6044,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3078,(R (R Z6894 u7 7) u71 71),Z3078,Z3078⟩,⟨Z3875,(R Z7606 u83 83),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27873 ok27873)
