import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 1998898) (lf 57349)) (node (lf 100617059377319) (lf 8043735265026314502172) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323595) (lf 1318938) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399170220) (lf 1098959682468478990) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 42334217707533) (lf 878288799225069596) (lf 16510779510) (lf 42334217707533)) (node (lf 16174686383) (lf 9371900848231422787630) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 134154512121889) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371822294) (lf 1062931985363812372) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14161207443) (lf 837753103238496272) (lf 14161207443) (lf 14161207443)) (node (lf 137451705696443) (lf 981897980947415118) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 74770146344968) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 747680004871340054) (lf 2105473) (lf 2105473))) (node (node (lf 7969822190145161576596) (lf 954865385785163800) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630403) (lf 10805673996) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 8781316788803793485836) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 1933338) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3408241) (lf 115462009143366) (lf 1006706695)) (node (lf 12416524425) (lf 7600878300367170224158) (lf 12416524425) (lf 12416524425)) (node (lf 61028197556239) (lf 17248337958) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317913600174) (lf 9529671694) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 918828892453732493) (lf 954870334661230632) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443187381) (lf 7822320306140008218676) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731860) (lf 1157560360137310318) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 207816020156506) (lf 7305658332095684329492) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 117110136283283) (lf 7526983229984559317008) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058205) (lf 1144046259230720112) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278171) (lf 9127215112) (lf 51133398278171) (lf 51133398278171)) (node (lf 3318163) (lf 8781541974282720559126) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736230924) (lf 9298122867041077215256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 43435608825863) (lf 909805195020738574) (lf 43435608825863) (lf 43435608825863)) (node (lf 14966972575) (lf 134149814042636) (lf 14966972575) (lf 14966972575)) (node (lf 3457325) (lf 7748524314949199642662) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3244411) (lf 1062964974337015882) (lf 13355835527)) (node (lf 130304812884109) (lf 9371765736944066543656) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 141303216980018) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 1071934784022134798) (lf 16577880275) (lf 16577880275))) (node (node (lf 113810124972175) (lf 119859855179866) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107859607) (lf 9371900851529957670964) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470535) (lf 5460875831733246869512) (lf 52232641470535) (lf 52232641470535)) (node (lf 1711438235534573660) (lf 7453376399873705295892) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 47832447049751) (lf 981886983012565008) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 9298140914424935563348) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 115457848393736) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375377) (lf 16375791638) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550765582) (lf 837764099160244252) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5436416071) (lf 88520618360852) (lf 5436416071) (lf 5436416071)) (node (lf 1810649) (lf 108861046964236) (lf 1810649) (lf 1810649)) (node (lf 3473729) (lf 9224317884044176670758) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 16376283218) (lf 92919001391241)) (node (lf 1071961176731410598) (lf 954865387261558830) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965201) (lf 1157540566511796298) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 130851414065166) (lf 2023543) (lf 2023543))) (node (node (lf 82208726765350394861289480) (lf 1117005970372755534) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639449) (lf 9371846809433940754486) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 7453151213295266594824) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243729007) (lf 137448886583316) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7896026202252887867526) (lf 7600770210677578252312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 9127862280) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 5460875833932270125068) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 108856349179930) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 981886983817871388) (lf 1319069) (lf 1319069)) (node (lf 181425459019851) (lf 909815645481811990) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726091) (lf 130851279847436) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 1071965570347876402) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 16376496178) (lf 1597575)) (node (lf 100067236446375) (lf 6715398556030482104350) (lf 100067236446375) (lf 100067236446375)) (node (lf 130305886871693) (lf 16375881754) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 675618012786769934) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797121271134789636) (lf 981891931620196380) (lf 1108016366055506030) (lf 9887797121271134789636)) (node (lf 11879653521) (lf 9371927869829187059758) (lf 11879653521) (lf 11879653521)) (node (lf 120410819158163) (lf 2105580) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144050111280234678) (lf 747678904554307604) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 29139004497941) (lf 837755302261784592) (lf 29139004497941) (lf 29139004497941)) (node (lf 16778772667) (lf 963886880972783700) (lf 16778772667) (lf 16778772667)) (node (lf 8120901657) (lf 129751499096072) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 8781397859094644441110) (lf 1056881) (lf 1056881))) (node (node (lf 155033153011739) (lf 7896107267041817853976) (lf 155033153011739) (lf 155033153011739)) (node (lf 630857) (lf 1125988426924900364) (lf 630857) (lf 630857)) (node (lf 8523604055) (lf 6124994649384040972300) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 16778215450) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3506545) (lf 15839313990) (lf 1543626759)) (node (lf 2441260) (lf 927843788423544862) (lf 2441260) (lf 2441260)) (node (lf 131405666967755) (lf 1157555957258895398) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657395039200477232) (lf 747675606824828942) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 43432789811215) (lf 981891932828155950) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925844) (lf 9298059832039456702516) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785941) (lf 5534653800828964536328) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067163867) (lf 8781397857995132813332) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 117110136348821) (lf 6420241635954756255760) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091037) (lf 9371873840927309676616) (lf 16980091037) (lf 16980091037)) (node (lf 52232909840411) (lf 7453376393276635529224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 111060741341206) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413179532) (lf 6420178592157042720796) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1468216364308684806) (lf 10805690382) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 761945) (lf 91268860657676) (lf 761945) (lf 761945)) (node (lf 3522863) (lf 1098987171870195750) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 130855440597066) (lf 7305658333200028598407)) (node (lf 3154436111) (lf 1135009372222488620) (lf 3154436111) (lf 3154436111)) (node (lf 8781587041621250719886) (lf 909835981346619425) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905641320661) (lf 7453376396575170412558) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113811198697611) (lf 963880284506996808) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802505322647) (lf 9150566944242804670516) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 639585917232857096) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067245805) (lf 7748542319452104507412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84023517546408279848181766) (lf 7600977371862391160848) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 17114325167) (lf 9298276037806919712880) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 9224317867551502254088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522833) (lf 1108015260772515862) (lf 3522833) (lf 3522833))) (node (node (lf 122608365592719) (lf 7600842270470639566876) (lf 122608365592719) (lf 122608365592719)) (node (lf 114912455614601) (lf 10805739540) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 7748542315054057996300) (lf 1777873) (lf 1777873)) (node (lf 3227973) (lf 135251071254566) (lf 3227973) (lf 3227973)))) (node (node (node (lf 756688309946753158) (lf 107214867136528) (lf 134156258000978) (lf 756688309946753158)) (node (lf 1071961176664227982) (lf 1116994973847191598) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448465) (lf 129755929124938) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 134156257443854) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 79724190736521) (lf 1117009268907638868) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 9371900852629469298742) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 9076464691784659927048) (lf 135804653068439) (lf 135804653068439)) (node (lf 115457138711701987074490430) (lf 1126029659147812884) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 84626873552489231146975240) (lf 7379481339386699038744) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2105535) (lf 725157614727577612) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 78074720927756) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 16374972442) (lf 3244315) (lf 3244315))) (node (node (lf 12081004712) (lf 1144016570403504156) (lf 12081004712) (lf 12081004712)) (node (lf 129207314800843) (lf 17248206870) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126030764565946570) (lf 1071986463082397708) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3391821) (lf 13556596786) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 106662426919046) (lf 3440993) (lf 135256305745970) (lf 106662426919046)) (node (lf 1384489) (lf 8855220868584682405918) (lf 1384489) (lf 1384489)) (node (lf 990906280989769868) (lf 141298384650278) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735727) (lf 82472901722126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293049483) (lf 878297595452440606) (lf 9224480053213180903534) (lf 95118293049483)) (node (lf 168228903354419) (lf 7822239241346715402292) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929206034056162730178) (lf 2105588) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693423836756377656) (lf 945837291111399444) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 46732801187861) (lf 7895909104260166680592) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 981902378993926230) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 7748380183268449107976) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 909809593067388950) (lf 2105585) (lf 2105585))) (node (node (lf 1286173) (lf 8043699234030272217112) (lf 1286173) (lf 1286173)) (node (lf 598021) (lf 78067540377614) (lf 598021) (lf 598021)) (node (lf 14967070935) (lf 1062931984826941452) (lf 14967070935) (lf 14967070935)) (node (lf 3506473) (lf 891803990382493734) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 137452242026566) (lf 4764917767)) (node (lf 4094009357) (lf 1080966175754420254) (lf 4094009357) (lf 4094009357)) (node (lf 122609439695047) (lf 108862456250418) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731837136) (lf 1062940781054312462) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9961448981879765196806) (lf 1144021519816441908) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 34638307680295) (lf 8043699249423435006004) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269854716114) (lf 7305541231908302716936) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204578791611) (lf 891794094777843732) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 954862087519248530) (lf 7527055287578597376016) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341879) (lf 9298113888429124780108) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 9076689871766028861448) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178761) (lf 9076707893861119770646) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 7600770212876601507868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118210990497927) (lf 1071945231530573838) (lf 118210990497927) (lf 118210990497927)) (node (lf 729121) (lf 891789696731332620) (lf 729121) (lf 729121)) (node (lf 3309875) (lf 1062960573874520102) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666164741) (lf 3473789) (lf 1071986467243147338) (lf 22541666164741)) (node (lf 91277957943850287122137102) (lf 7600878309163263246382) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465229) (lf 13288874054) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 9224263827654508593166) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600770206283894702214) (lf 954875284275494988) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1107989974287310998) (lf 9372080995515052818484) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415315) (lf 78074452492296) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067180221) (lf 115458653700116) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 118208171548823) (lf 7526974227183351070744) (lf 118208171548823) (lf 118208171548823)) (node (lf 499769) (lf 725160912994074632) (lf 499769) (lf 499769)) (node (lf 1126020867820241098) (lf 135249057988616) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326229) (lf 91262820859930) (lf 3326229) (lf 3326229))) (node (node (lf 999903581619609742) (lf 7822230220953321111580) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 118760746303624) (lf 141303619944468) (lf 118760746303624) (lf 118760746303624)) (node (lf 1712289) (lf 1098989369148653580) (lf 1712289) (lf 1712289)) (node (lf 3227975) (lf 1108015261846257702) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900812294652559497) (lf 981891930814890000) (lf 1126034061355073618) (lf 900812294652559497)) (node (lf 7583703087) (lf 8855337970971087274030) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 134153975898186) (lf 16174948553) (lf 16174948553)) (node (lf 136905775538359) (lf 1126034056791670798) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 114908697059465) (lf 1135024766928781398) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 9372062982216054931510) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 7453160220494521352200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578824415) (lf 1126034057194323988) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 84122774184073) (lf 7822230218754297856024) (lf 84122774184073) (lf 84122774184073)) (node (lf 2105533) (lf 747686058225090572) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 5534689831825006821388) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 13288128538) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 9298059818845317169180) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1107974029086474262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 1126034056657453068) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195219) (lf 1107996566926999602) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1409392645) (lf 3539297) (lf 111063962566726) (lf 1409392645)) (node (lf 11879653543) (lf 9150395795362336374814) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 909818394999078950) (lf 1695823) (lf 1695823)) (node (lf 131407411798191) (lf 9224047654872394416142) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 774704907479523466) (lf 927848736225869854) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339638579221) (lf 927843789899939892) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 17249026170) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315055288) (lf 134150350913556) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86321931657363) (lf 6420178585559972954128) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107373) (lf 1117012566838542426) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 9076545756577952743432) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 134150485327894) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 8043735262827291246616) (lf 33537051025421) (lf 33537051025421)) (node (lf 696325) (lf 88520215904270) (lf 696325) (lf 696325)) (node (lf 14967038159) (lf 76969169600524) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 1071947978161668134) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 1099009164250562630) (lf 11208302727)) (node (lf 130304007577741) (lf 7600959365160463040542) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439694991) (lf 115459526115378) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 909805195020877838) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387275) (lf 1135014320695902262) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258007) (lf 7896161325630509187124) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653364884) (lf 1062926487000285192) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372081034554964132026) (lf 129752304599060) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 47830836387863) (lf 8855247882485865283600) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325111) (lf 9372081008709192351820) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 1062960571861254152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 1098993767866318870) (lf 3326221) (lf 3326221))) (node (node (lf 52228882915351) (lf 8855148809891132719132) (lf 52228882915351) (lf 52228882915351)) (node (lf 927851487757353094) (lf 1157560353694859278) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1827033) (lf 1071933684510507020) (lf 1827033) (lf 1827033)) (node (lf 3522871) (lf 1062964971921096742) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 1108019662308687946) (lf 79791760605869319544422404)) (node (lf 131404458746023) (lf 9150404811357684154414) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448841) (lf 1071965573770756166) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982863540) (lf 115458251046926) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7600842271574514024582) (lf 954876383787122766) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515577) (lf 981886985562701878) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 9076437670186895654920) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445872513900345000124) (lf 15838904340) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782210711) (lf 8043483061248158040088) (lf 118209782210711) (lf 118209782210711)) (node (lf 466977) (lf 891801246032773128) (lf 466977) (lf 466977)) (node (lf 8389369947) (lf 1108015259832991752) (lf 8389369947) (lf 8389369947)) (node (lf 3326231) (lf 129753512460314) (lf 3326231) (lf 3326231))) (node (node (lf 270365) (lf 900822190525055004) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 1157516373765963798) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990851) (lf 8781596011980690964492) (lf 1990851) (lf 1990851)) (node (lf 3457353) (lf 1108019659892768806) (lf 3457353) (lf 3457353)))) (node (node (node (lf 111060205011083) (lf 107214867202072) (lf 16779149434) (lf 111060205011083)) (node (lf 7583703057) (lf 9371873826633658515502) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 14094180434) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310421719) (lf 7305586274501646270484) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7674638256168252850312) (lf 1144052856904466556) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416524441) (lf 954875283671515212) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 8781325793804024987656) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106334) (lf 129752438620182) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 119307280507017) (lf 8855256894083166552088) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450145) (lf 945832893064945676) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 7305577262904345001996) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 14093533210) (lf 3490077) (lf 3490077))) (node (node (lf 1324087980348211239) (lf 8043699236229295472668) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5167996941) (lf 108862456250394) (lf 5167996941) (lf 5167996941)) (node (lf 1135039063399416012) (lf 7305577264003856629774) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342675) (lf 134154512121906) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 17314136068) (lf 3539287) (lf 16509747250) (lf 17314136068)) (node (lf 96218610196615) (lf 9298113862040845713436) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082829) (lf 2105370) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 9224038647673139658766) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 107214867234844) (lf 16779214970) (lf 42334217805837)) (node (lf 11879686313) (lf 9150548926545760272430) (lf 11879686313) (lf 11879686313)) (node (lf 133605092925651) (lf 134154512769106) (lf 133605092925651) (lf 133605092925651)) (node (lf 1144050661371822262) (lf 8781325800401094754324) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 115458788458643) (lf 7822104113566684741648) (lf 115458788458643) (lf 115458788458643)) (node (lf 137451705696443) (lf 1117005969768775758) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901717) (lf 891787497707880456) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 7305658333195195957270) (lf 1056895) (lf 1056895))) (node (node (lf 7969822190145161576584) (lf 963872585039921176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 17248124940) (lf 1663171) (lf 1663171)) (node (lf 8523604059) (lf 1098959682334261260) (lf 8523604059) (lf 8523604059)) (node (lf 3227943) (lf 15972810778) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3441009) (lf 1062964974068580422) (lf 1543577607)) (node (lf 828759099802173576) (lf 7896026205547059920926) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 61028197523471) (lf 129753513467942) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788145326) (lf 129751901749262) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1171471) (lf 927848737299611694) (lf 1171471) (lf 1171471)) (node (lf 12685058197) (lf 7896107282434980642868) (lf 12685058197) (lf 12685058197)) (node (lf 134704738771155) (lf 1157562559697469558) (lf 134704738771155) (lf 134704738771155)) (node (lf 207816154374234) (lf 7748380189865518874644) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 99516339658901) (lf 7822131135164449013776) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091061) (lf 1135043458022473848) (lf 16980091061) (lf 16980091061)) (node (lf 51133398212635) (lf 134149545803784) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 1098987170796453910) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 9372080980121890029592) (lf 103914386137229) (lf 103914386137229)) (node (lf 47833655336967) (lf 909815644944941070) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114587295) (lf 747674507313201164) (lf 17114587295) (lf 17114587295)) (node (lf 3506477) (lf 108862791794726) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208417415) (lf 3277179) (lf 1098993771355979850) (lf 11208417415)) (node (lf 1062952877965025420) (lf 981886984623177768) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131406606491791) (lf 16375881778) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846315731) (lf 134149948456974) (lf 16846315731) (lf 16846315731))) (node (node (lf 113811198713999) (lf 918844288233209928) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669479) (lf 8043744285419708792884) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 5534662808028219293704) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227422780) (lf 7748524305053594992660) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 47832446984199) (lf 7527172381168909221904) (lf 47832446984199) (lf 47832446984199)) (node (lf 12819292319) (lf 9371927890719907987540) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 1062964969907830792) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440913) (lf 135249997512726) (lf 3440913) (lf 3440913))) (node (node (lf 105014031999119) (lf 7379472334386467536924) (lf 105014031999119) (lf 105014031999119)) (node (lf 5973286983) (lf 88520618557460) (lf 5973286983) (lf 5973286983)) (node (lf 1810641) (lf 1098987170125365260) (lf 1810641) (lf 1810641)) (node (lf 3506497) (lf 15839051814) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110511187435657) (lf 878285499884830736) (lf 135254024044626) (lf 110511187435657)) (node (lf 1071953480082833550) (lf 963872586516316206) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448525) (lf 13557309514) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 16375726094) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072140) (lf 1144027568137027662) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 9298077847537477845046) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 7748299118475156291592) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186634747966) (lf 1071986463619268628) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7896026205551489900678) (lf 7822131139562495524888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564857) (lf 17248092168) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 5534662810227242549260) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 409626) (lf 3490073) (lf 3490073))) (node (node (lf 1319065) (lf 1080966175620202524) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 945838390623084566) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846282987) (lf 16375709708) (lf 16846282987) (lf 16846282987)) (node (lf 3260747) (lf 134153706717234) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 137454792163378) (lf 1204363)) (node (lf 95668787273862) (lf 837765198806106142) (lf 95668787273862) (lf 95668787273862)) (node (lf 130306155323533) (lf 135250735710234) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 7305586271203111387150) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86321394720907) (lf 1135014318951071772) (lf 1126030764565020782) (lf 86321394720907)) (node (lf 16174686377) (lf 9372062977818008420398) (lf 16174686377) (lf 16174686377)) (node (lf 133605361377491) (lf 15973228654) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 81367216111636) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 7379400270195359711248) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 981901279482298452) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 134149545607176) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 9076545764274534137878) (lf 2105599) (lf 2105599))) (node (node (lf 1270064574955225115) (lf 8043681219631762702360) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 5167980549) (lf 725160913396727822) (lf 5167980549) (lf 5167980549)) (node (lf 6376054815) (lf 7453160222693544607756) (lf 6376054815) (lf 6376054815)) (node (lf 3375401) (lf 16376496154) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617368583) (lf 3211639) (lf 130855172161606) (lf 2617368583)) (node (lf 2441262) (lf 954865386187816990) (lf 2441262) (lf 2441262)) (node (lf 114912858300559) (lf 134151559979046) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 7453232281387094294542) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 43433863553039) (lf 900827139937992756) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 9371846808334429126708) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 630578716367486984) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204578857179) (lf 1098969578475929620) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 810733705035423890) (lf 7379472327789397770256) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564735) (lf 9371927884122838220872) (lf 1564735) (lf 1564735)) (node (lf 67626341195803) (lf 7748524298456525225992) (lf 67626341195803) (lf 67626341195803)) (node (lf 3482023) (lf 1062960572800778262) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489035404) (lf 837756402578735132) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1468220762355195910) (lf 129753177767950) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 761937) (lf 8781397853597086302220) (lf 761937) (lf 761937)) (node (lf 3195187) (lf 9076689888258703278118) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1122313) (lf 3391869) (lf 16376217674) (lf 1122313)) (node (lf 7449468967) (lf 7527172396562072010796) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297806) (lf 909835987185123398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576213) (lf 7748524301755060109326) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113810124955783) (lf 1135017070347386952) (lf 113810124955783) (lf 113810124955783)) (node (lf 135801968320663) (lf 9371927873127721943092) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 7305550239107557474312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245789) (lf 111060607123476) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10256777044239291965446) (lf 5829873772398985314328) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325151) (lf 137449759055994) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253867210) (lf 15838806024) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 9076870023447705403414) (lf 3178773) (lf 3178773))) (node (node (lf 855771900802154638) (lf 837768497206820892) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 119310502125705) (lf 17248190484) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105561) (lf 111060070252556) (lf 2105561) (lf 2105561)) (node (lf 3293509) (lf 137450094542886) (lf 3293509) (lf 3293509)))) (node (node (node (lf 900803498022609030) (lf 900827137522073616) (lf 1108015264799047762) (lf 900803498022609030)) (node (lf 3288719405) (lf 1135009372356706350) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 141303083515978) (lf 14027432137) (lf 14027432137)) (node (lf 1684412239320891446) (lf 1108015260235644942) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 97316511015053) (lf 1135023667417153620) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 8855401025763917086774) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 6124994647185017716744) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578889967) (lf 9076870022348193775636) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 84628054252200188107210772) (lf 7600842268271616311320) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548473) (lf 725160913262510092) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 8781289767206029213708) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 137447141163034) (lf 3277083) (lf 3277083))) (node (node (lf 1409192) (lf 7527172387765978988572) (lf 1409192) (lf 1409192)) (node (lf 129207314768011) (lf 129753177833494) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104396091627) (lf 1126029658610941964) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440975) (lf 129755928674354) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 872488965) (lf 3473761) (lf 137455329034290) (lf 872488965)) (node (lf 10920724719606218145800) (lf 837768497341038622) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1062963875027697804) (lf 891803990382395425) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507191861423) (lf 1062931984961159182) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 95118293082253) (lf 107214867251230) (lf 95118293082253) (lf 95118293082253)) (node (lf 20535738419) (lf 7896026217641687826484) (lf 20535738419) (lf 20535738419)) (node (lf 8043744303020015894674) (lf 16510099574) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554777) (lf 9932324884) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10182836931263069331460) (lf 8043483056850111528976) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8389107757) (lf 1135024766324801622) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 91268592222216) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 945838390623223830) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 9298077831044803428376) (lf 15944730714125) (lf 15944730714125)) (node (lf 696397) (lf 88520215707662) (lf 696397) (lf 696397)) (node (lf 14967070927) (lf 1098960781845905420) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 909818389160411174) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 1071986466974711878) (lf 4765048839)) (node (lf 1351112876781576204) (lf 1116994972773449758) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 131405532717255) (lf 141300532297778) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818464107209818288) (lf 8781397854696597929998) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9961593105863934074886) (lf 927848737836482614) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34638307680279) (lf 9298077846437966217268) (lf 34638307680279) (lf 34638307680279)) (node (lf 990910679573217428) (lf 7453115184498247565320) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9372081034555501134042) (lf 909808493555761172) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 954862087519273109) (lf 7600842263873569800208) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243487) (lf 9371900864724097204300) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 9224263824355973709832) (lf 67626072629275) (lf 67626072629275)) (node (lf 3211529) (lf 115458787917846) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 7822131141761518780444) (lf 1302559) (lf 1302559)) (node (lf 118211393151111) (lf 1157555955648282638) (lf 118211393151111) (lf 118211393151111)) (node (lf 663585) (lf 909804095509250060) (lf 663585) (lf 663585)) (node (lf 3326259) (lf 8781559997477323096102) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 134156257935434) (lf 22541666230281)) (node (lf 97318524477583) (lf 7896026214343152943150) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465225) (lf 17248600134) (lf 5436465225) (lf 5436465225)) (node (lf 136905641074869) (lf 111060204470286) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7600842263877932630150) (lf 963882483530252364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107986675685179542) (lf 927843790034157622) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441748119) (lf 1062927586511929352) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664527069) (lf 1062964970713137172) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 118209782161559) (lf 7600761203478323494936) (lf 118209782161559) (lf 118209782161559)) (node (lf 499761) (lf 725162012505718792) (lf 499761) (lf 499761)) (node (lf 1126021967331868874) (lf 137448081276936) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211543) (lf 909818389160312858) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843072142) (lf 837769596718465052) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 972891882211819656) (lf 1107974028952256532) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9445732885817342951584) (lf 9076707888363561631756) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260743) (lf 1126029660355772454) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597722763) (lf 1135014318145765392) (lf 15973843054) (lf 9597722763)) (node (lf 3288702993) (lf 9371846805035894243374) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 134153975636042) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 675621309711040532) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97316510998665) (lf 1144031966183538774) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622761) (lf 9372080996614564446262) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 7748308125674411048968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578824383) (lf 747680004065935382) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101715094462613) (lf 7896017195049270280216) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515697) (lf 88520081686540) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 666609712409772044) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 1126008766681628698) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 9371846795140289593372) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 1157560354231730198) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091565) (lf 9224479999337111142412) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227987) (lf 14093533234) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 106501) (lf 3211631) (lf 1062960576022003782) (lf 106501)) (node (lf 12416524455) (lf 837769596852682782) (lf 12416524455) (lf 12416524455)) (node (lf 44535523139655) (lf 11140382753) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773255855) (lf 747675606019424270) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 918820095555379338) (lf 954870333990141982) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 33538661834773) (lf 963872586918969396) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 130857722716270) (lf 1744981) (lf 1744981)) (node (lf 1153058410180837560) (lf 1107966880112656404) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 99516071190675) (lf 6641539514444890226704) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685107357) (lf 1135026965348057178) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 9224119709167897591816) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 7453376400973216923670) (lf 3260675) (lf 3260675))) (node (node (lf 51129237069837) (lf 9298113859841822457880) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857270788) (lf 141296774037518) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 17114587351) (lf 891789696731136012) (lf 17114587351) (lf 17114587351)) (node (lf 3309867) (lf 1107976775717503014) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 1108019662040252486) (lf 13355786375)) (node (lf 12684992653) (lf 7600977379558972555294) (lf 12684992653) (lf 12684992653)) (node (lf 131405532717199) (lf 141301337702450) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 945833992576712718) (lf 16846332147) (lf 16846332147))) (node (node (lf 113809185431691) (lf 112163273785420) (lf 113809185431691) (lf 113809185431691)) (node (lf 65424633159703) (lf 8043735278220454035508) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716052) (lf 8781280757807751200776) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9298289549712696230074) (lf 1071938082557018132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 47832447000599) (lf 9371756716550672252944) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325103) (lf 8043744303011894837332) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 8781559980984648679432) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211535) (lf 9224317875248083648534) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870927) (lf 9150296715071022415900) (lf 34636696870927) (lf 34636696870927)) (node (lf 963880284776317062) (lf 1125988427059118094) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1827025) (lf 1107962482066341900) (lf 1827025) (lf 1827025)) (node (lf 3350935) (lf 8781596026274342125606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 1126034060818202698) (lf 84122371432583)) (node (lf 131403384938639) (lf 9297978763947629002798) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 134153707462726) (lf 5436448785) (lf 5436448785)) (node (lf 1117027414004367540) (lf 1062964970310483982) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1187857) (lf 963883583041880142) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 1116994974384062518) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 666607513386516488) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445872513899808129212) (lf 130851816718356) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6715326495144419672198) (lf 6346391613663047041048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1056825) (lf 909815644542287880) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 1126029658342506504) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 134151558971418) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 918836589034569756) (lf 270361) (lf 270361)) (node (lf 1486237360290627659) (lf 88520752775190) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16242262210) (lf 1098993767195230220) (lf 16242262210) (lf 16242262210)) (node (lf 3490121) (lf 909835981346619442) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1155085) (lf 927848735823216664) (lf 16376512622) (lf 1155085)) (node (lf 11879702701) (lf 8043735274921919152174) (lf 11879702701) (lf 11879702701)) (node (lf 185823237144659) (lf 14093918290) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310421687) (lf 7453160227091591118868) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7674638256168252833928) (lf 5756068777307456864272) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622825) (lf 981896881435787340) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 1098960781577469960) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099733975230) (lf 1071939182068449302) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101715094446217) (lf 9371765728147973521432) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105521) (lf 945844441829752844) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 7453151215494289850380) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 129756465610778) (lf 3359007) (lf 3359007))) (node (node (lf 1324083581899038726) (lf 9298077833243826683932) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 5436448781) (lf 141300800765978) (lf 5436448781) (lf 5436448781)) (node (lf 1135039063399415980) (lf 81373390077966) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3391829) (lf 1126015363751493682) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1138823) (lf 3359067) (lf 16778215474) (lf 1138823)) (node (lf 100617059360903) (lf 9371900838335818137628) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306960629963) (lf 15839010842) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826572574799) (lf 675618011176157198) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797112474236461060) (lf 900827138327379996) (lf 137455463252086) (lf 9887797112474236461060)) (node (lf 11879686289) (lf 9371909855430677545006) (lf 11879686289) (lf 11879686289)) (node (lf 118211795902611) (lf 141303620452434) (lf 118211795902611) (lf 118211795902611)) (node (lf 1117028513516011702) (lf 9076473705580984451092) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1220629) (lf 5829873768000938803216) (lf 1220629) (lf 1220629)) (node (lf 137451705696443) (lf 1135020368278290510) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385241) (lf 945830694041632776) (lf 5973385241) (lf 5973385241)) (node (lf 1056893) (lf 7748380190965030502422) (lf 1056893) (lf 1056893))) (node (node (lf 7969822190145161560200) (lf 981886983549435928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1728707) (lf 1071945231396356108) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 9076464693983683182604) (lf 6376087583) (lf 6376087583)) (node (lf 3260711) (lf 1998874) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 1098993771087544390) (lf 2617319431)) (node (lf 19998818348) (lf 8855256897381701435422) (lf 19998818348) (lf 19998818348)) (node (lf 100949364644900102929432590) (lf 1071947978161569825) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696787118) (lf 1071934784021938190) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 17043571204103) (lf 954870335063883822) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443220149) (lf 8043681235024925491252) (lf 16443220149) (lf 16443220149)) (node (lf 119311307530389) (lf 5239505895649074839560) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204713140467) (lf 91269397528596) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 117108525703317) (lf 9297870661063897497616) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992669) (lf 8855365006862502707272) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 1107960283043086344) (lf 67626206978075) (lf 67626206978075)) (node (lf 3350935) (lf 9076689879462610255894) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 6198817663272125448220) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 945844441963970574) (lf 47834057990151) (lf 47834057990151)) (node (lf 778321) (lf 7305658327697637818380) (lf 778321) (lf 778321)) (node (lf 3359023) (lf 1062958374851231782) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3309947) (lf 9076743951245441122378) (lf 13355901063)) (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 135250735710258) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126035163149394130) (lf 1107963581577969678) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 96217938911371) (lf 927851487487967304) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 9298122882434240004148) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 639585915622244360) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227422780) (lf 108861583835156) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10256632915856673923078) (lf 7600959357463881646096) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17114325175) (lf 9372081013107238862932) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 8781596009781667708936) (lf 138003676356811) (lf 138003676356811)) (node (lf 3457297) (lf 137449020801046) (lf 3457297) (lf 3457297))) (node (node (lf 122606218043535) (lf 837765198671888412) (lf 122606218043535) (lf 122606218043535)) (node (lf 4899528713) (lf 909815645347594260) (lf 4899528713) (lf 4899528713)) (node (lf 2105565) (lf 9076689873965052117004) (lf 2105565) (lf 2105565)) (node (lf 3522881) (lf 130853024677926) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261177481) (lf 878287698908119056) (lf 137453047332946) (lf 110512261177481)) (node (lf 1071961176731410574) (lf 981886985025830958) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448521) (lf 17248632906) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 135249460641806) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072136) (lf 963886881576763476) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 7896134305132256542774) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 81372987424776) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186634616894) (lf 134156257493012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7896026205551422750854) (lf 6715371531134182948888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564849) (lf 129753177718792) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 639588116256112652) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 15838101530) (lf 3522841) (lf 3522841))) (node (node (lf 1319057) (lf 1116994972639232028) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 945844442500841494) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 135249326424076) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 1126008766681628722) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 134156391399474) (lf 1597579)) (node (lf 100066833784966) (lf 7379481342685233922078) (lf 100066833784966) (lf 100066833784966)) (node (lf 130306960629901) (lf 137449758998554) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648386740299874350) (lf 7453160223793056235534) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 95117487743115) (lf 1144021518205829148) (lf 137455329968250) (lf 95117487743115)) (node (lf 16174686353) (lf 7379517383576880857140) (lf 16174686353) (lf 16174686353)) (node (lf 120410953375891) (lf 17248927854) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259286072) (lf 891794094777647124) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 29138736029701) (lf 7600761199080276983824) (lf 29138736029701) (lf 29138736029701)) (node (lf 4094074909) (lf 1135023666813173844) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 747672308289945608) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 9224119716864478986262) (lf 2105597) (lf 2105597))) (node (node (lf 155037179543579) (lf 9298059816646293913624) (lf 155037179543579) (lf 155037179543579)) (node (lf 696393) (lf 675618011645919246) (lf 696393) (lf 696393)) (node (lf 6375989279) (lf 7748308127873434304524) (lf 6375989279) (lf 6375989279)) (node (lf 3424553) (lf 1108016358136594458) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 16376184902) (lf 4764852231)) (node (lf 1417261) (lf 963872585442574366) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 1157560355305472038) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107185) (lf 7748380186566983991310) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 25840603750407) (lf 918841538447507508) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796967) (lf 7822338320538517733428) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 6124949611188743929864) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204578857147) (lf 9076545763175022510100) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 954848893111279762) (lf 7600833256674315042832) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228309039) (lf 9372081006510169096264) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 108860778528776) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 8781559988681230073878) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853224596) (lf 7379409283991684235292) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1468220762757849094) (lf 141303083024398) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 761889) (lf 1098969577939058700) (lf 761889) (lf 761889)) (node (lf 3227955) (lf 7748542329347709157414) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 135253487173706) (lf 13745036271621)) (node (lf 7449468943) (lf 837768498414780462) (lf 7449468943) (lf 7449468943)) (node (lf 8781650092566125265038) (lf 945864778902454305) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576181) (lf 108861181181966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 113811198828687) (lf 1144024269602144328) (lf 113811198828687) (lf 113811198828687)) (node (lf 855785096552431766) (lf 9150666023434607001652) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103367511432038389123694614) (lf 7453124191697502322696) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067245757) (lf 1062960572666560532) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100615582834835) (lf 837755302798655512) (lf 100615582834835) (lf 100615582834835)) (node (lf 9371806279240076607646) (lf 725156514947497992) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1126021967399051474) (lf 130851011411976) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3277077) (lf 1108019658819026966) (lf 3277077) (lf 3277077))) (node (node (lf 999887088878010510) (lf 7379508363183486566428) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 118761216090310) (lf 129753177817108) (lf 118761216090310) (lf 118761216090310)) (node (lf 1777825) (lf 1062960572129689612) (lf 1777825) (lf 1777825)) (node (lf 3342661) (lf 1071986464827228198) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900812294115631238) (lf 927848735286345744) (lf 1099009165055869010) (lf 900812294115631238)) (node (lf 3288719401) (lf 1144016571611463726) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 1071967772794011722) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537855774774) (lf 1126029658745159694) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 114908697059469) (lf 1144030866671910996) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639145) (lf 9371909859828724056118) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 675614714251886600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889951) (lf 9224443974938138624020) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 84628054252200188107210760) (lf 7379508360984463310872) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 725162012774154252) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 1098956383799328780) (lf 16980353243) (lf 16980353243)) (node (lf 3293467) (lf 909835981346619418) (lf 3293467) (lf 3293467))) (node (node (lf 1474728) (lf 7822320292945868685340) (lf 1474728) (lf 1474728)) (node (lf 8634058124478226456770) (lf 141303083089942) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104127639725) (lf 9076870017950147264524) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539279) (lf 1071967769371164722) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1409359877) (lf 3490145) (lf 1126035154961088562) (lf 1409359877)) (node (lf 10920724719606218145800) (lf 7822230222052832739358) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1062970472097464460) (lf 891803996489564198) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773485263) (lf 8781325797102559870990) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112711552868493) (lf 900827138461597726) (lf 112711552868493) (lf 112711552868493)) (node (lf 20535754803) (lf 9371765743541136310324) (lf 20535754803) (lf 20535754803)) (node (lf 8929188018558074372242) (lf 17248993398) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410315284664) (lf 129752304402452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981046451145187332) (lf 9371648630159615164432) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8389107741) (lf 1144031965579558998) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 1062940780651659272) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 10066739222) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 9371864807339775852568) (lf 33537051025429) (lf 33537051025429)) (node (lf 5704884229) (lf 747686058359308302) (lf 5704884229) (lf 5704884229)) (node (lf 17114587355) (lf 9076473701182937939980) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 945847186716246054) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 134156257902662) (lf 9597689991)) (node (lf 11879686285) (lf 1135009371282964510) (lf 11879686285) (lf 11879686285)) (node (lf 113813078204559) (lf 111055640870945) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731607728) (lf 1098969578073276430) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 9961593105864873598982) (lf 954870335600754742) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 30239992635415) (lf 9371864822732938641460) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 7748263089678137262088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372081034555501134010) (lf 945837291111596052) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1237015) (lf 8855220860888101011472) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 9298122895628379537484) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961290) (lf 7748542312855034740744) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 1062964970847354902) (lf 3178765) (lf 3178765))) (node (node (lf 17044242358287) (lf 7895918118056491204636) (lf 17044242358287) (lf 17044242358287)) (node (lf 963883583378350274) (lf 134151224279054) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 106390194915959185433296928) (lf 945832893065084940) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424565) (lf 9224281855247157641254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 1099009164518998090) (lf 40133852274697)) (node (lf 131403519221927) (lf 8043600166933097791534) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965263) (lf 129755660951622) (lf 7583965263) (lf 7583965263)) (node (lf 139104664330421) (lf 8781559984283183562766) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7600842271574581174410) (lf 1135019269370642508) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9076653869361651826838) (lf 954865387798429750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 8781289765007005958152) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664527037) (lf 8781596016378737475604) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100615985488019) (lf 7822122132363240767512) (lf 100615985488019) (lf 100615985488019)) (node (lf 499745) (lf 88519813054472) (lf 499745) (lf 499745)) (node (lf 6241869909) (lf 1071986462813962248) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 945847186716147738) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 7527091322972686172188) (lf 1318945) (lf 1318945)) (node (lf 118761216090248) (lf 1125988427461771284) (lf 118761216090248) (lf 118761216090248)) (node (lf 1990891) (lf 115458116829196) (lf 1990891) (lf 1990891)) (node (lf 3293511) (lf 1099009162103078950) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624254603) (lf 878287699444989976) (lf 1999084) (lf 13624254603)) (node (lf 7583703085) (lf 7822347324439237607470) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 1107996569813041226) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672183) (lf 6124994653782087483412) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114908697043081) (lf 1135026965952036954) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622745) (lf 954873084648259656) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 82472499068936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310388959) (lf 945838390623027222) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 119307280507029) (lf 9371756720948718764056) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515681) (lf 891801246301208588) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 6124985642184786214924) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 13556596762) (lf 3440925) (lf 3440925))) (node (node (lf 25841275035655) (lf 7822338307344378200092) (lf 25841275035655) (lf 25841275035655)) (node (lf 8634058124478159274122) (lf 1125988427595989014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057627309) (lf 5534689832924518449166) (lf 132507057627309) (lf 132507057627309)) (node (lf 3277139) (lf 129756465610802) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 172037) (lf 3285391) (lf 1098989373040967750) (lf 172037)) (node (lf 11342766217) (lf 7379517371482252951582) (lf 11342766217) (lf 11342766217)) (node (lf 61028197556295) (lf 11141390374) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374734) (lf 78068681228302) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 918828891648401546) (lf 963877533244899358) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1387141674337476628) (lf 981886985428484148) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 6241820755) (lf 141303218012270) (lf 6241820755) (lf 6241820755)) (node (lf 2056315) (lf 1125981278890573844) (lf 2056315) (lf 2056315))) (node (node (lf 117108257235091) (lf 837756401773428752) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980091067) (lf 1144034164602814554) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 891787497708077064) (lf 16711884953) (lf 16711884953)) (node (lf 3285391) (lf 108861718052886) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 9371900836136794882072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 891790796242821134) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 9395453964) (lf 14967038111) (lf 14967038111)) (node (lf 3326251) (lf 1125991174495420454) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 1126034060549767238) (lf 10134610055)) (node (lf 15906349229) (lf 7896134291938117009438) (lf 15906349229) (lf 15906349229)) (node (lf 131406606491847) (lf 1318962) (lf 131406606491847) (lf 131406606491847)) (node (lf 16443662547) (lf 9529868302) (lf 16443662547) (lf 16443662547))) (node (node (lf 113809185431687) (lf 113262785413198) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407855638) (lf 9150539922645040398388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1098955284019249160) (lf 1761367) (lf 1761367)) (node (lf 9372076526007534436538) (lf 1107966880112853012) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 30238650327047) (lf 7896026197850478526480) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819325087) (lf 9298122900026426048596) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 1098989368880218120) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244303) (lf 15838920726) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915343) (lf 9297870667660967264284) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583311200390) (lf 1157562552718147598) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2105567) (lf 1125976880844259340) (lf 2105567) (lf 2105567)) (node (lf 3375425) (lf 1098993768940060710) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92918464454791) (lf 3441023) (lf 15839412306) (lf 92918464454791)) (node (lf 131404458745999) (lf 9371765740242601426990) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965257) (lf 1107994370789785670) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513849524) (lf 1098993767329447950) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 9346855575561) (lf 981897981551394894) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655849) (lf 1135009372893577270) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 666607514997129224) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445872510601273245884) (lf 16375775252) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7895918115861830975622) (lf 6420178589958019465240) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 401441) (lf 945844441561317384) (lf 401441) (lf 401441)) (node (lf 6241820749) (lf 1108019657879502856) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 1107976775717404698) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 927843788289327132) (lf 270353) (lf 270353)) (node (lf 181424653697099) (lf 141297310908438) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040960235) (lf 9224317869750525509644) (lf 16040960235) (lf 16040960235)) (node (lf 3539273) (lf 945864778902454322) (lf 3539273) (lf 3539273)))) (node (node (node (lf 24740957921293) (lf 954870333587488792) (lf 135255903092846) (lf 24740957921293)) (node (lf 11879702697) (lf 8855392014166615818286) (lf 11879702697) (lf 11879702697)) (node (lf 185823505580115) (lf 17248698450) (lf 185823505580115) (lf 185823505580115)) (node (lf 135805995245751) (lf 7748308132271480815636) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10134659219) (lf 5829855753602429288464) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1135019268766662732) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 9076473698983914684424) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099197104318) (lf 134150485131286) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6789122479188201341064) (lf 900822190256619544) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2105505) (lf 945832896219463692) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 7748299120674179547148) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 1071972167417741338) (lf 3490079) (lf 3490079))) (node (node (lf 1324087979945549830) (lf 9371864809538799108124) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 6241755149) (lf 115459526115354) (lf 6241755149) (lf 6241755149)) (node (lf 1080994218401956012) (lf 1062930885449515022) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3424597) (lf 1933362) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1204359) (lf 3391835) (lf 130857722298418) (lf 1204359)) (node (lf 819750800968704134) (lf 837764099294461982) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 121509793849485) (lf 16374833178) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 6124994650483552600078) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797121270329483268) (lf 954870333855924252) (lf 134156392431726) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 8855419035764380090414) (lf 16174686381) (lf 16174686381)) (node (lf 133605361361107) (lf 1933473) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144050661371592886) (lf 9224047658170929299476) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 15944596496389) (lf 6420169578360718196752) (lf 15944596496389) (lf 15944596496389)) (node (lf 16778756283) (lf 1144027567533047886) (lf 16778756283) (lf 16778756283)) (node (lf 8120901705) (lf 9127018504) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 91269531746326) (lf 1056889) (lf 1056889))) (node (node (lf 50029859676187) (lf 7822320290746845429784) (lf 50029859676187) (lf 50029859676187)) (node (lf 5704884297) (lf 134151224262668) (lf 5704884297) (lf 5704884297)) (node (lf 6376054863) (lf 9224038646573628030988) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 16509747226) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 9224317901636362715206) (lf 4764803079)) (node (lf 19998818348) (lf 918836589168787486) (lf 19998818348) (lf 19998818348)) (node (lf 114912858300615) (lf 1071947981584711718) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323012656) (lf 134149948260366) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 25840603766799) (lf 963877534318641198) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443154581) (lf 8855337974269622157364) (lf 16443154581) (lf 16443154581)) (node (lf 134705007206611) (lf 5460866824533992112136) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204713140459) (lf 1062940781456965652) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 117110136316053) (lf 6715371526736136437776) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091053) (lf 9298086864632337252424) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 1125974681821003784) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 7748542320551616135190) (lf 3416479) (lf 3416479))) (node (node (lf 121508719730837) (lf 6346391615862070296604) (lf 121508719730837) (lf 121508719730837)) (node (lf 1468220762757857351) (lf 9529729038) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778273) (lf 7748380185467472363532) (lf 778273) (lf 778273)) (node (lf 3457327) (lf 8781541983078813581350) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3342715) (lf 15839346762) (lf 13356032135)) (node (lf 4228243495) (lf 981886984891613228) (lf 4228243495) (lf 4228243495)) (node (lf 8191291231262545068174) (lf 141303753916466) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028083) (lf 1125977980355887118) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113810124955787) (lf 954873085252239432) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505322663) (lf 9371909858729212428340) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 6124958618387998687240) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711438235534327868) (lf 9224263830953043476500) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 10256777044238889312262) (lf 7822320286348798918672) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819226783) (lf 9298140915524447191126) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 1098993766926794760) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490065) (lf 1071986463753486358) (lf 3490065) (lf 3490065))) (node (node (lf 122608365592727) (lf 7527055294175667142684) (lf 122608365592727) (lf 122608365592727)) (node (lf 12101460473106039095304) (lf 945844442366623764) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810593) (lf 9224263826554996965388) (lf 1810593) (lf 1810593)) (node (lf 3547567) (lf 16375922726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 878288798419763216) (lf 1071986467780018258) (lf 110512261243017)) (node (lf 8781505959783715618958) (lf 1080966176828162094) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948559) (lf 129755929387082) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 137448483930126) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849055752) (lf 981901280086278228) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 8855364996966898057270) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 8781316786604770230280) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711704186097745982) (lf 1108015260638298132) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 13745439023113) (lf 837765198403452952) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564833) (lf 1107974028146950152) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 7748272099076415275020) (lf 8389369885) (lf 8389369885)) (node (lf 3195163) (lf 130849266090010) (lf 3195163) (lf 3195163))) (node (node (lf 12148121769) (lf 1135009371148746780) (lf 12148121769) (lf 12148121769)) (node (lf 120410282221707) (lf 10805755926) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250187) (lf 137448349712396) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 945866977925742642) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 1108016358136594482) (lf 1597587)) (node (lf 100067236438150) (lf 7600842271570151194654) (lf 100067236438150) (lf 100067236438150)) (node (lf 1062970472298815690) (lf 91270270042150) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203907735759) (lf 7748308128972945932302) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112709673787531) (lf 878296495940796446) (lf 1126034063234121838) (lf 112709673787531)) (node (lf 168228903354419) (lf 7527091336166825705524) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605092909203) (lf 1999009) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259286072) (lf 909808493555564564) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 46732801155093) (lf 7822122127965194256400) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107765) (lf 1144030866067931220) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 7305658325498614562824) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 891795194289471510) (lf 2105593) (lf 2105593))) (node (node (lf 155037179559963) (lf 9371846792941266337816) (lf 155037179559963) (lf 155037179559963)) (node (lf 5704851461) (lf 725162012908371982) (lf 5704851461) (lf 5704851461)) (node (lf 8523603999) (lf 82472767504396) (lf 8523603999) (lf 8523603999)) (node (lf 3457321) (lf 137455329034266) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617434119) (lf 3342711) (lf 135253218738246) (lf 2617434119)) (node (lf 3288702989) (lf 981886983952089118) (lf 3288702989) (lf 3288702989)) (node (lf 114912858267791) (lf 108856349179937) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191877809) (lf 91268994875406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 43433863667727) (lf 1135014320561684532) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796951) (lf 7896125296833490157620) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206549) (lf 630578717978099720) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204578791643) (lf 9224119715764967358484) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 954862087250813074) (lf 7379481334988652527632) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228309023) (lf 8043735291414593568844) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 1062958372837965832) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 1098989369819742230) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853224588) (lf 7526983236581629083676) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118211393167559) (lf 1071934784021995534) (lf 118211393167559) (lf 118211393167559)) (node (lf 729169) (lf 9076545758776975998988) (lf 729169) (lf 729169)) (node (lf 3277107) (lf 111061815083046) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293829) (lf 3441021) (lf 137452510462026) (lf 22541129293829)) (node (lf 61026049777679) (lf 837769597926424622) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092016033906830) (lf 945864784204152902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028053) (lf 1062958373240619022) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6420178585566483398790) (lf 927853686511222860) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974287311014) (lf 9298276004821570879540) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 7748272096877392019464) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067180253) (lf 1098989369685524500) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 100615985504407) (lf 7379400274593406222360) (lf 100615985504407) (lf 100615985504407)) (node (lf 516129) (lf 725157614459142152) (lf 516129) (lf 516129)) (node (lf 1126021967399051466) (lf 16375676936) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293461) (lf 1126034057328541718) (lf 3293461) (lf 3293461))) (node (node (lf 999903581619609750) (lf 7527082315773431414812) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 114362699792520) (lf 134150350970900) (lf 114362699792520) (lf 114362699792520)) (node (lf 2105553) (lf 8781559983183671934988) (lf 2105553) (lf 2105553)) (node (lf 3211591) (lf 134156257640486) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900812294652502150) (lf 963877532305375248) (lf 1108019662845558866) (lf 900812294652502150)) (node (lf 3288719377) (lf 7600959373956556062766) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 134153975185441) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672243) (lf 1108019658282156046) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 97316511015049) (lf 981902379597906006) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639129) (lf 9372026953419035902006) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 7305586267904576503816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578889919) (lf 1108019658684809236) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 84628054252200188107194376) (lf 7527082313574408159256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 88520081489932) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 9224011624975863758860) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 945864778902454298) (lf 3326235) (lf 3326235))) (node (node (lf 1474732) (lf 7896107269240841109532) (lf 1474732) (lf 1474732)) (node (lf 8043708269824413548682) (lf 1157555956185153558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307900154029) (lf 1108019658147938316) (lf 130307900154029) (lf 130307900154029)) (node (lf 3162451) (lf 134153975185458) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 73733) (lf 3514795) (lf 7748542346939895201862) (lf 73733)) (node (lf 1333096279248805896) (lf 8043591150937750011934) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1062970472298815628) (lf 909818389160312865) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203773485231) (lf 9076473702282449567758) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552966797) (lf 918841536971112478) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 918836590645182516) (lf 1482805) (lf 1482805)) (node (lf 8929206032956583854226) (lf 16778535034) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445854497302812229816) (lf 1071938082556821524) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182981059645553156100) (lf 6346391609265000529936) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685107381) (lf 1080983769819512922) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 8781397851398063046664) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 1071939182068645910) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069845) (lf 7896161310237346398232) (lf 51129237069845) (lf 51129237069845)) (node (lf 630789) (lf 1157516373229092878) (lf 630789) (lf 630789)) (node (lf 14967070879) (lf 747674506507796492) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 11140481062) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 1108015263993741382) (lf 10134560903)) (node (lf 15906250925) (lf 1144016570537721886) (lf 15906250925) (lf 15906250925)) (node (lf 131406606491851) (lf 111061479538738) (lf 131406606491851) (lf 131406606491851)) (node (lf 1153054011597390000) (lf 891790796242960398) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 87420906365067) (lf 963877534855512118) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633258023) (lf 7822347327737772490804) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098997070630109332) (lf 76974940848136) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9372081034555501002938) (lf 9932521492) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 30238650343447) (lf 7379508356586416799760) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341855) (lf 9298140910026889052236) (lf 8523341855) (lf 8523341855)) (node (lf 104575551798932480008470554) (lf 111059801817096) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3244301) (lf 8781596017478249103382) (lf 3244301) (lf 3244301))) (node (node (lf 34636696870935) (lf 8043492070646436053020) (lf 34636696870935) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 1107974028549603342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827037) (lf 9395650572) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 115459861659686) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 9076870052035007725642) (lf 79791760605864921497911300)) (node (lf 105015105872015) (lf 8855256906177794457646) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 141303083483206) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863572) (lf 1098989369282871310) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7600842271574581174406) (lf 1144026468625399884) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1107989974220062870) (lf 963872587053187126) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441649815) (lf 1098956383530893320) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 9224317874148572020756) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782145171) (lf 7895909108658213191704) (lf 118209782145171) (lf 118209782145171)) (node (lf 466993) (lf 88519813251080) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 134156257394696) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 11140382746) (lf 3277079) (lf 3277079))) (node (node (lf 270367) (lf 9371765730346996776988) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 747686058896179222) (lf 1663051) (lf 1663051)) (node (lf 1925315) (lf 1062964970176266252) (lf 1925315) (lf 1925315)) (node (lf 3342663) (lf 9076870032243798425638) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624270987) (lf 878288798956634136) (lf 16510713974) (lf 13624270987)) (node (lf 7583703081) (lf 9298086850338686091310) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 14093533217) (lf 1728595) (lf 1728595)) (node (lf 136905775308983) (lf 675621311321653268) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252850316) (lf 1144034165206794330) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 1135017069743407176) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 1062931984558505992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388927) (lf 10066542614) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715094462601) (lf 7896026202248525037592) (lf 101715094462601) (lf 101715094462601)) (node (lf 2105529) (lf 909815644810723340) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 666609714020384780) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 134153975185434) (lf 3473693) (lf 3473693))) (node (node (lf 30239724199943) (lf 7896125283639350624284) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679437) (lf 91270269943834) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 666610813532012558) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293523) (lf 1071972167417741362) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1105927) (lf 3309935) (lf 9224281872839343685702) (lf 1105927)) (node (lf 11879653513) (lf 7527091324072197799966) (lf 11879653513) (lf 11879653513)) (node (lf 43435743043599) (lf 11141128230) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788374702) (lf 945833992576516110) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 918828892453707914) (lf 981891931754414110) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622741) (lf 1135009372759359540) (lf 12416622741) (lf 12416622741)) (node (lf 5704933397) (lf 141303754883190) (lf 5704933397) (lf 5704933397)) (node (lf 69827377979483) (lf 747678905359712276) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 99516339626131) (lf 7379409277394614468624) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058221) (lf 1135039059975962736) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 909801896485994504) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 1062958373777489942) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 8043744270026546003992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 891801246435426318) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 1071933684510310412) (lf 17114587343) (lf 17114587343)) (node (lf 3391789) (lf 7453376409769309945894) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 115462277578826) (lf 11208351879)) (node (lf 15906218125) (lf 7896026211044618059816) (lf 15906218125) (lf 15906218125)) (node (lf 122609439662223) (lf 2105394) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846348531) (lf 129751901945870) (lf 16846348531) (lf 16846348531))) (node (node (lf 96217938927759) (lf 116561320296532) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407757334) (lf 9298113875234985246772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 9076428662987640897544) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 1125981278890770452) (lf 2072701) (lf 2072701))) (node (node (lf 47830836371463) (lf 9371765723749927010320) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114325179) (lf 9371909876321398472788) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 9076707886164538376200) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293455) (lf 130851950936086) (lf 3293455) (lf 3293455))) (node (node (lf 52231030431771) (lf 9371657643955939688476) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 725162013311025172) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 7748524300655548481548) (lf 1826977) (lf 1826977)) (node (lf 3408193) (lf 9076743931454231822374) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001325703) (lf 3506559) (lf 130855977467986) (lf 92919001325703)) (node (lf 855780697969049742) (lf 927843789497286702) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436416017) (lf 945866983227408458) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 15838855182) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 44531361882121) (lf 1080977173353726030) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 1144016572148334646) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 7305577260705321746440) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 135249863294996) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551489900690) (lf 837756402310299672) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 96718788214909369626001440) (lf 10805641224) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 1126034056389017608) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 1125991174495322138) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 954865386053599260) (lf 1319071) (lf 1319071)) (node (lf 181425459003467) (lf 891801246972297238) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846266603) (lf 15838838796) (lf 16846266603) (lf 16846266603)) (node (lf 3195211) (lf 13288128562) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42333143965709) (lf 1144021517937393688) (lf 137454926381166) (lf 42333143965709)) (node (lf 11879702673) (lf 9298113871936450363438) (lf 11879702673) (lf 11879702673)) (node (lf 185823505596499) (lf 1157555960211685458) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310192311) (lf 82473304375316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161191059) (lf 6715299469142098378768) (lf 14161191059) (lf 14161191059)) (node (lf 12752224443) (lf 954876383183142990) (lf 12752224443) (lf 12752224443)) (node (lf 8120901719) (lf 747672307484540936) (lf 8120901719) (lf 8120901719)) (node (lf 9445881518900173848766) (lf 1107967979624284182) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7969714099905612644488) (lf 918836588766134296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9445588753034933305504) (lf 1157540562351046668) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 81373255860236) (lf 6376087639) (lf 6376087639)) (node (lf 3522847) (lf 134154512121882) (lf 3522847) (lf 3522847))) (node (node (lf 1324087980348203014) (lf 7896161312436369653788) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12249052440094493458444) (lf 141301337702426) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135037413930401964) (lf 8781316789903305113614) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3539285) (lf 15972810802) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p30308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c04092812315d22a542af830f0d8d465e17482e312f6048c54a40978e221c348c985f90bf61c2c2e2837d06e2465c4eb80970361465e385870f15e21c44577870d15e61c042e5837d06ee159c18a86c7232a212c1ab82e705d21c9c520897b10420614314806708ba2b828cac3150ace1a4436385ab9062141e426884a84ef1c4438691930bf217ec385870f15e22bbc57987010b8a0df41b8919714820b9c13b9199020a141c348883110661c9c394884b104618a42d584610d8e24fc18a80952329141e8cc81050e161c3c57885cf0b960df41bb84ff0a0e14245768ae112f6060427083cca337173c1be837b23394666380870d0e162bcc3878af108ee465c52082e7233646628cec09501f5466e281855f0d2212843fd8830a3331c2c5748bcb095632428cbc7110e1a464c2fd870f192218f40f386588f97202c3e547658e5e1d928cac1b113ad464e2ef870b06d20dc41808adea3231754387870d054e19628c7c5c506fa0dc40d7518d8e221c342ee85f8a31711fc3fac0030fea207438d5189845620f63cb87f28e6320f4398518786f60da4023804104bd461627083bca30701141de51818a5a11f28bfc70b0b3e174a8bec56f035d270619e81d08627270418989e6877b0e041de5171a2e2088a347c5b510221ca4419868ea2f316d48bc86e4a2f716d48849179a2a220320d6c32103c2047c0d65177870a13ba8bac27d0402088a42bc85710b221228b9c1e1035945c614181eea2df078418d833906fd43161a090c4a2db0bd40f6495d815602a44ae516b8c76176a8b4c27b0485459e3e783aaa27b1c4489e4da385720aec6d151658b7a16fc1bf46378e2218da8b1c961014e25aa3dfc7bf06bd458611d81eea2bf124c24a86430a9d28e651c80ab0152283251cca39014e29ba0e6c1df0399457615a8eac8ee345443b8515b8e5e2062862c20105991d4e8628752a2b31ca441951578b6a1dcc426880e8f3f21343cf515583c215e404b81ae8ff721343fd48158e5a20542da51538a661c72428c5b9088d1d9e3d0882710a11c5e3a987170ece06228a8c85910ad453e41f8752a29b146434c514b808e083a8a4c47d228f063c8a2c7f30ed320b43b451438b820f52897c2f5225d45062ed863b096144fe1b283610bbe090a89ec4710c6d44ee2ef85fea273177c2fe477583420a743ba87b5906a1ed289bc63f0bb505f60f1817ca26b0c5c0f741cb83be072a899c5df0bb544c62cb854aa25f0be40f6512d86720bfa895c5e70bb544a61c080470021449e14f9125843607b2890c12b224204c2891c81d0f31448628b911e98af0f7462b82288307078c28d8182a23f078c0c1511d83be0cf40e5473b8e7620fc3ef511b8fc21fca88cc80b10891f4688887d0a22f0c548835115816a444e3c19111905a1cf2374c7030b121ba2887c6eb0d11443607f8010a217178c2ed43b587020ed2884c7030dd1441e382856706be06843df884d0ee51c760c7876b0e3a1f8c1f051058fe621064168840a207315c1ef5101844e43fe64e8794a1fb0a9c0f750fb8f0a1d5e40e8756a1f317142de837d06d2153408081cea1ef173c1be837b012a03da860d0c107511f5640587d4a1eb092411550f3a1ba000c878d0a90ed11c96392879ca1df1e6c390c0030e3f1c8438f50ed87c2434662b822aa16342c41d447898e4a1e22544c789075a1c943eb4a5794ae178c386870b06e20da4544863f21a143a641f873a8f031e040ff50e389c201140b24a8994ae178c388870b0c3a0da452b85e30e1a1c2c1b88a8921c543063ea880b0f0d2a2620c8a8914ae43a42a3843318a6325415b90c100661f3c1d690eb898631f2874c36914ae178c386870b0b8a16f41b890e90a952a2652b85e30e1a1c2c1b88369151230ec874c64321a130ce08080109513311c52b90e9151211dc2e285bd0a3e30cc2a550e98bc6439e388870b0c3930ce20c843b08662e6c619802b09860eb423f90e58f9e20fc3f84a8994ae178c386870b1511438e17f86b88fc320b43f04a8995121ae2870c2b70529437e0c9801901111d2e41e874aa1bb064c0c64ae78c16181c57350db806e004286cc293219611f23fbc80b0fed435e40e87f494af295c31d8c90a1ab00cc0fe50d38496089a863c0fd0021295e52b870d0e16431a868c2ff0d69433e23f90cd852a432e3fb880b0f614326015824f03fd431e54486b4a18b20fc3d550c38326006408b47818f02430638b87ab052942fe3d5883f005e1e040fe4bf3856a2fca85ec11f00211cd641e8734a17720743d750b987be42de00187e1215320b438c4c9f81d200d403980d2993b426c0fd4a8b8cd22a2a635c0731759315e3cd8bed90161f925d6c0410021295e386870b0baa177c2f38a890d6e31ac2e285bd0a96147c0f8836906f609842eb85d5193a092c52b83e10fca1c843cd90a894af07c4388870b06ee0da420c8421083a2eb462b8041215e0ef464f84e117da0b5415d8a570c0a297285ac41d21670f841d690b1a1461f7a857c70f0e16137c3404a8986d20dc417f4a878e221c2c5438a890c0a0f82856c03d002142ae0398035002142a684c8c9ca14f01cc00850a58f3608aa851c83f0f9d1e5e4168796a143138424c509f849642640ff909d8f2a426e41f8780a133092c11550978496323284ac03303fd424e22e82770c4d) (ReplayFast.packedGroup 6 0x270207dc1e501f503e60f280f881ef079407b41ab83c206aa0d4c1e1035106be0f081ae87e30e0c1f841d383be074a0e7c1df039d18d638886348c671c4431946318e2218c224ac3850929124e1c2849289230e1424850938e12424a1ddc38107750ede1c083b687730e041dc4497870a125a24cc38509310fb61c183ec87eb0e0c1fa418583c606120bfc1e302fd06060f1818087df0e0c1f743f387060fca36ec70d0db91a6e387869a8dff1c2c37f46998e1e1a6234bc70f0d2d1a56387869483a3077c0e846fd8e161bf237dc70b0df51be638586f88db71c3436d46d98e1a1b6236bc70d0dad0f460f283d0a35f078c8d751eb8ade06b28aac32522a9208601b88208f1b20d43c6515b852a1ebc11447c586be16d48ad87c48f7b1ef41af51e986be1f1c3e25123852a08ac3d7d1230f5d479e22091e580820ef2227c07301d20272224c3e1223611fa134c44f0b761122131c26306ca09a246fc8a311c6181c46f51e38b8a16f41b883690a9e28461818a10a3c318f42ed47a590b21e9288cc6430bb542ce01690b28fcb1a8c88c87e48e371c6c00151df80860592650cc41056e32828eed0a30f55476e298847c8e7f202c39f51d98a6211fa511ca23015224f28ebc03b00211c6638c8002a1d700e40084843903a210a860c66719292ef662990eb19292bb68518794927f24f40538a22901324fc64c42e795da0b9c5ff47018e022ef229ac5350dca202440b885e94df1c443858a6e962b00cc860909496271c343858b11162a1a7c58951d5a16e0f828e9c6e10d45304629983e097df30a462082b517dd2ee60ff871f80061c7c3c34bb3898a29e60188a668e5b29e45ec872d057230425cdc6a3220a11fa380c36906ee0b3c5d98b9717722e6c3708700927f24fc64a51678992299a87cc3f501b243e4008479d8f3a1a8c3dd884697bb08b41144a67875a1f3e00187cf107e1c5252fc7110e1e1c2c52f8a6d14d2299c52786650c0a3282572c83f22cd29e639682b705762f7253bc70d0e1629e453b8a858d3e43b252cc6e10c19294e26482b915c9199e387870b0ccd24fe6468be9187e1b8449f466794b2199c332866314a5199e385870f14b2025c3338a84903720fc40d51d188320f828e7c4bd07592c1e386809715b21a7c56e4a118e1a1c2c5808b070d3e2c1249ac605126a02a450849499292297a8e6c3f718ad472e3cd8228a2070aac0ff50a9843a07aa592d103045125264a48b218c16182459049498e2246843028a6692630f5c03c492192622524057892094df29bc59486071649251651c89448e7b06d401480b5000642a439e51c983b2042c172816ea38f192c2ed51c5850a03da545c5950dfd2a0e2cd84ec94b329645458a82a38707fc84e822482f705ec09743d188ea0a3407c43cf879e17241e851c188d615ac2e946278e12189a8dfc47301ed06c60f081b0a37b0a1412151bb82ca057c01b82f5030946be0a982ef235d46e62ee8624a36f00f4067480d83ae114405785b5101a07028dac7050abe1b1a878c00321e206228d9c63d070a03fc2558496a36301d41f751af8a220602857c641215d46b6085856115c11d1e40b8746a35709e423080e28ef3159c57987790d8d46a6270815ca34f159c18a86c7033a1de642988170ef1469631c85da963b27a451b8187163942861c081010c7a42823bfc70d0e1617142de854f0a96177c32186b48e5f1cbc3bf51a3843a0f528d0c70b14d9467e6108c95056e30fa361c1d902de16bc0ce45ab862a159c36185ab0d19466e2e785c508211d8610987610f1f209c3c74ae183b62b828ccc66105a1465e31e86568ebf20d43af519382aa0042073c1db02de039c8abc75f106a1d0a3dcc72f0f711ede42c87b696431c2c388837106d20bfc590419fa2ae067a84bc2e90d1a05bc41c8763902e1d8a630d09718410d5e03b8356988f1c44385825b0c3d30b6090801097f7314c632841d19192fce0a9911e95e70c540d04af181fe1252577c7110e1a17ea406c77b10191d162da875f106a2042395c72b0e891dee42c877a95db14c42968bfa95c305bc2d781a0948319b44ebc7ab105720fc415497b843a07b249fc2b9012d212e387870b0d0520ce387870b06ee0da416682cf0c7213ac340482580661e160fe878521760a42410c17101fa05823ecc52d219d1e4e29890ce8eeb175432b4773854e07b202fc007054e017c095475d854e04c202fc05f03d91d265b183c518a51cb66238bf318591ca639787488e4f07643ba437d8b9e0df41bd806501f51c0615b80968b5f1dcc426875c8b531cac41244ff904e1f6222ec23f0bf5017602e801086af00fc00842778e5e1e4a04bcc8923261c2c3878af10e222bbc3868af30e02172c2e285bd0bf617e413b80970b5216bc27f85030a122bb4574897b096212cc092812713ae196418a86390d8e13c442581710e4e466c410893f04f218a2173c53318c1025e04b81050e161c3c578871115de1c3457987010b9e0df41bd872913ae07642b38315232a1b1c1ab82e705d2212c4298a4112f61c9c39688210ef218a40d0845d08c201ec570893f00ce03ea394c097020a1c4438691930bf217ec385870f15e22bbc38091970d2220c441988390e4e1ca4396884b10461d8c8cc897b03b605bc025919b127e467613c84610c514666386870b15e6)) (q (ReplayFast.packedGroup 6 0xe0453b8077086a43e2650c70d0e2217542fc85cf0b8a11742084c8d81fa31861f2801098531c3438885d50c7217ec11680cb18520aac8a5919e9853456c61f4bef8e221c342ea85fb045a4afc5f7915b18812fbe95f80cb0556452c61482ab0e1e1c2c6508bef09d61a1a1edc41907b5314e1bb836905a12e5e8cd85f894ef09341258b9694e30fdc30048df843a29ca3a4c7970455032e62980cb0b9e4afc2de844516c63194388870b083a237c3a48c99192229be2ef916a8e93172c2e783cd257e16f4065844516c629bc3a4841d14ee318410e8a7096c74afc6464b158bc201d420483f094e31d245398c608197032c2e585cf079a17841c192bf0e221c342fd822d0bb629c46468a6f0e9229cc6308c2118a6089c3ca8c91213618e48cf909494e700e41054a71845a172c2e783cd162a1d246468a6f8e221c2c5378b2114e218145394b15843a08446298c2118c225a601991008197178438687110bf210245c1801b18a6032c20c8969043a1d245b18a0d804e4a8a4b4d2bf141a3082065c5e1257e032c58a820b12d2314c506cc6114192c56388870d0bf1283601984091706006c2f087110e1a17ec116927a92d3032c1058c208197172c2e783cd0b7a4afc2268419007e032c01e80350e9230842e58377223e0dec1b8836918a64a3c6308a0d162a04dc4b452bf8e221c2c2ee861ea57b177430e461b8c361bfa95dc2f10d314ae60d581af064204ba95bc575063606ba95ac5690a9d4ace06692aaa56301dc00852af864a090a956c26304ca011c13e820ca5570d1c0e852a980ce0be40c252a78a26142c1da52a5845a456a951c7cf07514a8613f80faa53f1a2c335529d81b6021a695c0251a5548161229204a5370f542dd84f0a53310741ee5297841a07b412b82eb05a14a560f581ed252708b414b82d6a523167c222528f97d22f9c1bf528d898e48aa945ce7f002a33d2944d0ef04514a1e011920aa50b0a5c4bd52838c860e142ed528185720a5293fc5a103a148ce1169232a4fb4724114418b8e361dac0c54bff839e03625bfc31f04f60dfa5bdcb7f16f60dfa5fecbff17fa0dfa93dd0ef044d07e615b81f8a41b08449065279856e0a4293bc46d0c6d49d614b81eca4e71444276527182e204ba937c02f03f949b623383b8a43f009490f526b85e6088a35cc6b90fcd49a6107926785560a52336c4bd0cd9499600b80230e31498e85d871aa4c31aec35a83451515497e35e86b3063a1b723d7c3230db90b5e11487af05250b4e16b836305a549761fb83de895303fc2548496a4b711c428983cca4b314f42a185d2a4af190c24c51fba3f611fa92ac0270e41494e01180150e3549461f0924fa23611f2926c6df0cd9492e01383aaa3fb14bc8fe473f8e7e1e6a924c7f508f5491e15d802f03fd1ae639282268d6f1ae42ea86b6a48b09341135243883a0e9a920c47b107b20f4113523fa29e052a91ec2b722451df63be835ea4770adc0ff5239849200ac0ff523780321c8291ac249044d48ce10881eaa46308740f4522f848a1e6c113522d92f60874152820b041a0d041bf522b82ce0054011814724531d5c38d5227802e008439052258e421ec414852238e4648863f383dca43f005439151258542449290ec291021e11ea90dc7e30fce42ec392915ea43314740975217854607ba90ac6f10c39484e41885070d89484612a920f8432082a906c29703d1482e00a8720a41300c41d5520788ce0a2c31b52058556083a901c3e1240312f420c83bca3ff14bc1dc83bb083212f48fec3e122362bca8fdd11b07bd47e60118720a3ef096c10551f58a5e2bcc3f990cf0f2e0aac1158245041d47ce31d86cb0d7547c601080dd00261c6439b8086a3df008467a51ed9c7a478e0108d20a3bb0844122820aa39308b40f751ad8bc60e048b5480d866620328d3c1710259465640a885ea2c71fdc23d515f84520a4c88bc22d220f0a5c0f750c5a3ba0eaa572cae50e292576016895c8ea70a443a98146a12f14bc1f082950f661f9a579c52f08fd257620f83ac926b16a440748598ad61532426c60b126916ae38285aa8ef307643bc4727861a1c9a41fc705232920d63839096905b0bb48624827870a457a40ec1d9220d206634e91e2902f14148d6481383b2469a408c95d22c5202e0ec91168fb714148e447c783b22bca348c7070d2106760ec819c834307640d046e58e061b92373c7030dcd1b8e38186e281c30774070468d8e0e1a32071c1dd01c518a6384862882df076c0b7416b83b605aa0b4c1db02d105b60ed816c8d8f1c1436346c18e0a1b02362c7050d891ea63e387a88f77205c3ed477d902e1df2391c7bb0e451ece3dd87b28edf1eec3b747598f761d623a8c7bb0ea11ce63dd87388edb202c3b6474f90161d3a3d3c8270f4d1e8641387a0900320d440047fd906a1ff2403c84d100d1fa642687e8900b2164402476b903a1daa3a6c81d0e991cde41687368e6720fc39945b5903216d2407c8130b691f0e40885b48f83203c2da435f8f860d7a389c7c106bd000e38980028e471c8c00147158e2a000a29ac7050b061a7c2ac853481cb077407241c183ae0702545c70b15154536387914ca38b07948e251bf83ca46fa8d8c383236146d618791b4a35707748d5519d8e1246728c2c04523092bc61c28af0a2fb07848be49c183be) (ReplayFast.packedGroup 6 0x43a48a780b52402052a52bc2c30419025e04b8b7e94ab025c9164a4d812e4962512c0972381174e04b916e86ff025c2e94309812e0dfa183c30706c20c22508c4c3074d271601683a8927f147c20c83f49097061c4f3483394d629b434f8a64903310d41fa48098b1e0cdc8bc47c98eae05123cec0e900d51cfe122926887cb0ad41f24711a3a20ef204bc09719111c3e15a82908e1b13ac167470b89c21262380c53321d9173e8ac87c28b7b011c10645038086082a247c73f016911765168a1b0276257a1bec41f005a0dee85883dc86e3011c1dd43698c7e13c20cfc07f033d0b9e01c821d00dd025e3808c6505ce17741b483710832025c12287110e1a463452685fa85cf0da424783bf012e20cc1dd837b09c20dc43808419048a0df417390ec86fb140c22e437b88ba17542ef8369127e025c1bd82010e1e1c2c341880886f71c0404b8369091e0efc419884b18a642bc1be4371891e0efc04b89c510660ee21b4c37b0b7a27143808bfb012e0914388870d14aa0dec04b83690b7a09141b885df0b9e08b4113879b19322fb41f0851f1421173e04b82450e221c3430083f721a20f722dec7010b9e16f422284470bba311a1bdc097048a1c44386837b06d209842ee89c5231a17ec20c8a4c8b972fb41ef45c5a2c61e6a247c0970b9e172c5128381230e24fc2478419138a0ef41dc83d519221e7400885c50baa11722e2c70f0e1a172c2e286590cae30b424284b28f3b025c1bd836904ca01cc05c879d043a464442591af00d1123e04b870118ca0dec1b48a5704ca324452d848f0bbe032440c8c98891f1c04632848f0f92025c512918707021c44387870d14b6175432c8657093630b45e5801d07360fdc1fc8601047e2e0a52dc7110e1a2bbc2fc822d2399295e2ee845c891f025c12287110e1a1e5c3f08227091e0f72512ca250e0210644e28bfa944b1c046328097048a1c443868a2514ab17ec2fc8a4d845a0fdc35c4a258b96173c1e6870118ca025c122870d0e1616f42ee85df088a32645948a85164d117622e879c938b1c4438592bc92f3084493a49498bba176a35cc6b907b924fe04b87110e160dec1b4826104be1774220861c90970dec1b4826504c200fc106445d8e221c3422e479d8e021c443868b96844b08b4112477f836a02d2396c79d04551c063808c910bc21cb4065863d0d3a1dfc2e285bd00ee15341fa483386f60da4020804704cd1dfe2f090e7012e0dec1b482648e5b025c1bd83690e5a10cc21a82648e5b178438687110bf20f8c34e837106d2032c18086390c7a172c2de84ed177a2c4a380c5e1070632448b58c98819717841c185da812f025c2f080ca8ccf093c01581fa86fb319460191ff18f9032e1be80cb0b570e042ed4097812e032c1c0837d0bb6140e2ef8c98812f025c5b1448f845a29c2243c45506ef141c3e04097812e325434e80cb0b8a16f48578549090e319204bc69d06e20da418086610dc232441be80cb07021c3c386865706ee20cc04b872d091e176a1bbc70f06fa1c3432b80cb07020ddc1b4914b0bb60b44247c5cb0b8a46443bf90a10965121e1be80cb10961c2c3878681097a0aac85792bf0e221c342438c7f1876448c8ad8295164208b43d8860117da0fdc1ee44878a5a433c620847f0fe61f841f08b21150d0f96017878086fb2fbc388870d0baa17ec2fc80cb257e173c2e585bd06ee0da41be80070082011401d804721ee074c88f83e50c8642bc168872d0e02025c4268487091e294422583e30766124a247c097008a172c1bb803b223e01042de836903a6011c388824f15ce181c5ec83b30a062baa243c36906ee0b4439680970c861c442418487091e24fc127860717b2140e4bc81391449123e04b870d14b62954333869f19450f96065837d008e01046148bef0e221c342ea85f9257e1c2c2e785cb0b8a16f425883e50a0629dc53f848f1502112c1f18a7b0d3e3262281c5c50b9630a425880cb06fa01141bb803b223e001c388870d0baa17ec2fc850322aa04b21f2c5cb01960df40228377008e01045f785bd06d218fc16884f114ee43021bec7110e1a17542fc870b06e20da465083e506fa0f8c17f86b68a07321424f8bd086fb0df45f7837106d20bfc4a4448f8e221c2c5408a7d0c0a29d21f2c37d0e1a1c442ea85f9194210246148bef0bf6032c95f85cb0b8a0dc41b4830114ae079c1f28661215e12c44a4837106d20c04387870d07c6463c8d08a65149a29845358a69138a0b8c281869f0b550f961c0864507ca0eec1dc848f18c10f962e785cb23460dc41b4830107020ddc1678a5f07c60f941d780110cce0404651872d160d297e1b883690602297a52bc37106d20c041be870d0e2217542fc8ca118522fbc0658381257e0ddc1058a570c8a0b3c0f682a901fe00441f28a5e94af082c52b83bb077219f427583e31842326461f8be9056a2c1a52bc20b07021c3c385837706e20da40f682a914ae1a1c1de8c8d0599295e1d7894886fb1c3438885d50bf232842048c2917de032c52b837d212a173c2e58a77043a452c1ea83bb0cfa314c2708644a12b032c650870d0e2217542fc840914ae0df41c085cf0b960ddc1b4863f212a452c168821d07aa0eec1dc815718c1425653b8bee86fb01dc21a80d306fa0ee252bc20b212a295c6105095841632845f785d50196))) (q (q (ReplayFast.packedGroup 6 0x250458d89e1130a2c4456c87050ace0c54280858b05be0cbc31b8b1704f211843e2483b8d3a16fc1b386fb0cc21bf42e3836f0db6077c0ea81e30a4a14c429591e910961c1441d818726121174516850110031f0c265c801099520ee0ef81e302be07844d589d3026e2faa347c63310761a742df83670df6198437e81e503c227943479309030e2424230845713c6183c4ee468fa3d2142417485c706de1a7436d884b0e0a14ac29281d50d1d4c2e0f281df123a09e451849e583be0784519818713c9212e0ef81e110954c260f281df123a118422b8a310c1e28a28f4c1df03c2078c4a6818712bd20ee34e85bf06ce18cc37d86610b8e0dbc36d81e503be07542e8837903c618dc8ca8a2f12822c6c4c28b19162e1c1418a82e90a1209e441d87290eca47a40dd81b7260f46ac0c9816aa32b07844f0483b90761a32419c70705d2142434746338b8e0dbc34e86db03ca077c0f085d106f22c7498189410c6620cc13c9304906707844f085c706de1a7436d8b1b0ace0c540ef8a2f0b1e0cdc38181d50ba20de441991e910c244243309195260b18dc58b519583aa078c4c281e5128217341ba84610f8a142434c8b189067077c517858f066e078c4c281e512821c0c2e6837503aa0b7c17482e115b22c6454e877d162e118434c92fb0cc219dc5859109162213ec8ca477d8ba20de431b46338b8e0dbc34e86db03be078458e930313c22c6c18a8a2f0b1e0cdc0f289410e0617441bc86030c662c5c303827908c220cc0f1898503ca25040ef8a2f03aa0de41b3826104ca028c3be8ad90402290c02982e501ca1cac389477d826e0b7c3be81c0a607077c0f0869f1097212c51a411d823a0602614c6eb0d0630a48875301849648f23f2c53318221b843f252ffa5f200cc3eb83a8a3e715ac8f95143a5ea450a4d6c1d903ba075c482806313594bf62c884eea5f70bdc329869aa5f300cc39152f7804e0eb205ac421049e02d297ac3bb08ca0ef2247c48f0455451e8ec8531228d4bce1f9846307e94bc62ef863b0d921aea8f0c38523c14bbe38d90bb05254bb6010842123a94bae3f383e0a5d31eb43f9829308fa0a5c24d8130a5cf168c37d52e58baa126292fc5b90b760f541db4b278bce497a39dc33903de1cec0f64a6988c6190c534864324ae2c9c24b52e3893e11f2970c5e507e9441623e91050d414b7e2e885c7081e4b1a96ec3bf00e14b6e0f281e101362dd2386c37503be0d9c0f1804502b61c340ae52d98dd6187296bc1e503be0de41b380d501a200fc13052d5898e433a51ec15b02be0114276496183be078c4b0813b14794b4e26184c517e14b4626282b5219d4b3e1e6806aa59b07940ef92cb808210d406852c983ca078404c52c783ca078404d51a983be078c08091a8a58b0024961c6410bb54b0618a86c4a57f498c14a407183ca078c108805300e22d3295ec2ef0419030e23480c2a4db0bcc175820ca4d3175418f83230bfd035e11f81ee81ab035400280d6a4b301a403784732389494660c82bb17c148b6016841f14cd481e17581eca2af0e041c1860f08ce111227bc2e90a1205b48ab80e489e713dc2dc84f2a3fb0e141c083830b32111c2e484eca2eb0bb48ba51f78b46074a88ec03702c9137688e833d03a213742cb8498a3a3144c28583baa39b16dc2e1844aa3830fcc2138431050a15bc2a651bf847a08dc1844235846a08ec18451af94fe0ef28d1c3210131468603b843507e129ee1de86210c46178c53d519f98fe49b431a519ba27a49b431b5191808e32241de918f8a1a0f525b1c28116c631fc644518d807e47da8c3cc7f0c6a11d403651798bca10ec1f8516f80860b14107516d898a11ea8b1c4690b2611328acc409047e02728aac03922da01a48df82e6a2870f541dd50f98696168c0e850f78ada1b6a874c46b2286105a061c27f018603da30dc3490c35439e35b86bd0c761b72868c3450df5430630e862521630a0431b50af87720ef45f7c59117dd425617782cc994714b49284ca186ee1b120d8c579036132662ba81b0992b07bc17981ea992308840f54c8d844207b23b7c76f0fcd322602383b8990b037402b4c7f88e218d263ec21d18a5319601f825b041d31861e28fde94db0a8c5364c5383d60c7c0f64c4789d60582620c04707791056296847e882710542e18412987f0c840f74c3b80c20612616c6830d1230a6287869a9843167c37e461b8b3e186a601c16700b12fee26191fc97df14345124be988420f825ecd2bb0ce2176a39dc2ed17a105661a181590b3a074a05ac3e10e7602d25e8c28306320c225e5c5330d451d463a887f8875f0ebc2234bbd96a62e5e0f281e3007208740344b83896243f42594b7f8bf617f419185770db12d8e2338613050218d2594c59d03991d660a583ad0eb21f5a593c50b164316641bf4b138c3e1894903820a960f151c1f94aef80e603a4227809b15d70c948b94ae78a1e1a62543c10109c6190424a4a8585f61a6a540c1090a0205aa53dc59b14f529fe06b8a7d8b3a05641a181ce94f70d1433f86fa9387147417e81849257270c03f80831255270e4e18081121529de286851b02c129d628e818094e345ac36e4a6d834604aa535c04509d60ef20b1c51d0d35057e0af800702c529a62b58571092d0a1604f809b050a03e252fc5e500ea101c1f84a5b8052) (ReplayFast.packedGroup 6 0x212c2ac86c08627077c0f089ab0b0a079448491e905d2142438381d508b6155c189429d83be078413c89ab0b0a07944848c0123d2037c4f282e90a121c1c0ea8525053a276c22d8313902a20e4348429d980214940ef81e104f226ac2c281e5121247a406f89e50a121c1c07381d5053a20c441c8507102a11844f185f10bea212c18986c6853b30048f480df13ca0ba4284869084f330048f480df13ca0ba4284870701ce07940ef81d5030e156c48e827910960a74299852b07fe289c2f88a3108c224d48ce43ff88b601fc3e087e907fd0a760ef81e5123a039c64792f103c21a4441b85a9233a28c42f885f30142289c5038081171109e660091e901be27941748509107d037e0738c8f25e230040ef81e103c620748f48279030e156c44987db163a037c4259303062a1b0442787b5053a28ac0858bd5054e04ca14ec1df0ca6284c08482e10539037e0ef81e11802039c9788279030e224c3ed8b1d0b061c0c0f2891d0ab647a40ea81e30c9e19440998a2b1426141408582e101bd09e660091e901ce4bc40f281df03aa07840f18883121226ac3ed8585163a1c0c372864f0ca204cc4ef89cb0aaa1414170810f01bf2f542998531178a12842f082790ffe1fec5b587650f82037c0b746e583be07844d583370b0a17341ba884b26061564360884922a21b943308698903b039c64788c1103a2c5c41489dc903b17341ba869903be078460080e7191e4bc446087db163a18e44a488c11802039c2ed85e1103920a62e883790c72252431a481d992e322c63186070c0a1c023edc5bf06ce1bf437d877d8bba4692353c52f231518ce03a83f28b17190426f849886bf07940ef835e89ef17ac2ed435f801a002406843338bc209e603a840907e506fe872847a8373108412686b881cf30140f281df0ba20de40dc891d06be039c8f4827913ca14240ea81df03c206e44d5855b066606fc58e8583102a20e41748690837f039c8f4827913ca077c0f081b91356156c2df81d506ce06fc27b86ff0cc220ca27bc5d106f218dc0ef81b90c060ccc07391e904f2279428481e11356156c0ea81bf102a20a4518930b0c4d06fe07381df0372224c2df83670afe14a42938581145a28a427b86150b1606fc37d85cf8cf2176a0dfc6eb037d162e2198c62837f17342df836f0b8e13b427a864302021aec0df849689ef077c44985bf06ce1bfc37e8679225616fc2e8844509be317a13cc33303be06e407381e109ee162c13c857f0b0628b45f58b1c8667077c0dc85d106f21c24199458b83be06e40f089ab01ce47a42e683750a0a14045158a2d17d62c743be930b0b161a6434d92fb0cee193c5098a1b10960c3c08482e1066220722c5c1df03ca24740f089ab0ba2171c03d807f082e289a27bc1df03ca24742e8837906bf1184199427981ce077c0f081b91356156c0ea881510a609e2199c637146109e607381df03c206e44d5855b23d2162c0ef81e113560dbc2e381e3258228d436e864f0ca228ac099810b179906e607391e903ca077c0ea81e106de171c0f181870b0a24240dc8b1d0e061df44f1846104f21b6c36e90e70bce0ccc4f2864f0ca2277c4e581330aaa141408787c1178a1fec29784a08667078407381870efa278c2c281df03722c7438181e5121211842e3836f04f21b6c87385e723d20ba428481d518c61a4429185ce84f306e42c586328373078407381870ba20de40dc863713c506e60f080e7030e47a42c585cd06ea077c0f1835f0372279441d8beb13a6057c09b8bf50dd61a620dcc60303ca07840c3890908c209e4384858523d2075428481b903c20dbc2e3855913ce0ccc36d435f81ce061c0f085bf06ce1bfc37e866106be279427b855913ce0cce353833289ef039c8f481e503c2061c48484610b0a0754419435f86ce07840c391e906ea077c1b7837903c620ec5f589d302be04dc947433383c2220c1b785c70ab215544f389df037f471c36e41b9902a20a431340e78ba20de407393048333484c34840e783c626143ed8b190a120ba453881e113c207944a081df145e075413c84610372066c1868311032a066454e8a4701ce014c0f38a428373078c4c281e51282077c51781bb036e0ccc19784f714ca2b64025805322ea290a0cdc1b908c209e43e2835f032e066c3a38763235606d40b541b984f206fc0de81b906be1d1c3b193068fb729c40f1898503c207944a081df145e162c2e68b110fb60b9416f82e114862b6454e877d10762c5c58e84610b1e2a140f1898503c227840ea86530ca22c2c58d85610a0a3282538c8c103be162c0f0836f0b8e1c0c3828b4b163a2c6c3538a708fb74c44588930903c626140f089e103ca25042c585cd06ea07541af87bf0ec6141c9878a4300a61f6c585930d0d354c3e9888b11261207944a0858b0efa4c3c2308b16a623077c51781e1066e0cbc58e883b15b12c460f089e106de171c1868315153a2c4458d530f83c626140f089e103be28bc2e681d506be1efc3b18507150a4c3458585610a0a042c3e281b902d54c363278b1b0ace1b12984c1e5128209e43be8b1697d717341ba86730d312c4632886dc93bb17341ba8698907717341ba86750d311a3e3da829c8c671adc64b458b8b7e0d9c34e86330df61a3c33a86731076077c0f185c706de1a7436d81e503aa07842e88379145e)) (q (ReplayFast.packedGroup 6 0x8b490681fca72f0eec3948684a72b0aac8a552a988164aa29c9c37f149a129c248539181d24b029c7c4df077910be21f842f06fd1396272843f07794e361ef876f031d4cce9998294a71714bc3fc87e724062bca9c4c52f270f0f8488d92e2a70b139421e83bca64f1c849935365800e002c9b251f781d2026a8f4d1e90a8a14fc8fb5383805249ee126927aa70300a439147a78f4e1dda9bfc69d0aa20c1c14a8141145d29fe8f3844104b631948c68a7f00ca0ee29bec18f02820a529bdc76b031d47a61fa91e907e50f2e26a83cb07754de60118cd0a6ef0d0412f5365a34210d43da9364a6eb1ed49b153738ba22e5c8c85371800e002c8f3825b18ca110453e80d8a6df0ad4864536d87ea2fbc1f8536b84961e029b4c68526cf0d146104bef87c632245f78c40a6cb42bc1fa5363a34210d464489dd18813fd62e085c9081e2bba75ccff501fe3ae29b0c54b0d793c6678c81011ff14d7e20f932125d50bc6178869aa6bb0cf40e7535b9fe603fc75b4ef59dea040407f8e76a167107c8594ea39f0214bc8234e759cea040407e8ea29ceb3c1407f8e749e4f3c9c08080ff1cfd4d6676580fd1e514d5e77980fd1d114d567bf81011df94d4e2628af2a69b1b7435a4f279e6603f476847a58f4a0942764cf7902023bda748d34d01fe3a4273dce7b01fe03f47934e7b9d92040473d5317a62e3bda9a8c3a515e53a0674080ff01fa3cd2740ced302023a0274acf7b01fe3a529a7cf7b02023be29a6ce91020239ca9a5c7fd094131ee01887cf241131de63b8c7b0f854d263f39298a68f3a4c07f8f789deb3c4c07e8eb49d233a4407e8ef49ae335c46c680fd1af935c608080ff1ae14d162d081cea39f10648e753438dd61af2306c60d0d114d0690490e522d9472e8ca91caa67f06d40a5533d803600746b8533b893e3b9299cc49f1db94cde1438636a66b127c6c148558eca2152999c18f0eda1ec2998c4c905721d62997c8df043a091410682ab22454cb6013803119f54cae0188423049a06d4247530f804e4c3a994c4a309214c9e3cd9234a64b083c176820a8c1b1b7c306523fa47e1eaa991c0e900d14c860168722a63f03a404c531d843a463298dc221053e07a298ccf4101fa3b7274cc0fd1d3124fe3eb87f9127d4c5e07e8e92a6274c4c79e53159e2a03f475b531381fa3b62988c4c307554c3e0188ceca61b009c1e283a8a61704f48674a4185722902984c7b3108d4c1e3fc847c926b14bc49a46558caa01b2982c5b70b861112981c17d00d14bee013803119e54b9e13f8308a5b30d1c0e75209898a48220bec17d0302146c03652cd8a1612ca965c5b70b8213ba960c099013a15e48b95165861245942e684eea55310341bf524b8b264ad2909c4bd1881481e27083baa3ef01d4201837f084e0fc28f5c3f507e2164442c51e98862100a8e3c2f70d3546be17a8511223d46ae0c8818ca3530954104519d8a1612ea8cac0310e4145d6237840ea197432c23d5159a3d6027a0d2c40d034a027a8abc03115c945561638259041d44ae1a48682a21f103c04f4a2d86720c22201c4031459439e21884d924bd436e1e2924a953b272c54e8187142542e62e191cd23212c861fa92f31641325e2db85b90975322e37586b298bf165c0e64bf585de06025f5c09b064a0272120c495048212625eac42d0c5629ea5c4c1e303c204aa120c569097508e6120823906112d2e1e28cd0962314bc23e4b078a5e0f7a57dc43307ea42bc1f84a818ad215c41f94a758a2204ba214c0750852100c1f844d389a6125249fc3ad127e11fa534c5470ffe29a41fa4a718a5e42e252ac4eb097301141dd44b78972170425b4a43852a1a8c15586df0d1128b6203837e944f153406f49e58a6243624eecbef07e9276e88f8183135714441da49418062131492449358fea11f23acc0310eb120260eb8808921300e452a484b843a455241ac041235d1de618a877887ff076c41a427184e20ffa41fc2ed240d20ee07e90da9073178c89b483385c22a02409c705102516d632885b48a4b0bec292411d8a2e0472418c5e325b120a603b92ca8e170404385481d80ea45623ffc5e7160d1fee31f910e8fd300cc0fd47c78ace1f1a2fbc0430bed1f6e28a92fa8f6f01148d447b580ee4b323d0c59f22ad1d6e1a592e68e8b0d2c8fb47298a322a120b1c2fd02c51c4e17e8a748dcb146c95446918a3e12f424c465585f20602313c3270ae61b6a304c2a503d1154e1b28373059915462a985b70aa117de165820e8b6b0c8c17b86d90b821a6a2d4c56d0db114ae13d825e8a4b145434d4461847e07aa1ffc6090c4d0dde7268e61083a394a15fc27d0682080412f429d82da0afc3db875a84f316d439480e484e71d140b6419b8c7e44ca073c5670d8d037e0738c8f04f20a7406f8311061a0c545238a9d163619542fb8b0b07262bea06fc27903be28bc0f08c0101ce323c97888c10fb62c7419b80df1632078c4c282e903ca250414e870703aa066c523827300fa1c4c189c7a10465066e13c81d51802077c51781e512820a740f1898501be2c6438382e903c2039c64792f111821f6c58e83370a12066c58b858f0be617d458d8afb0ace1b1c22d8376853b465413cc0df01ce30040f281e123d2279428482e904f2242414e831313b61a4441888370a0e16a48ce89e30be2) (ReplayFast.packedGroup 6 0x183400e800f1b5a176c31c8e989b5b183400e801b262e36b470080fd073237f47704e01803a006c1cc8f451bfb14c48ed91050fe61c143bc8769031936b6306801d262e003c8d08839280a177c79e80fd14d61064a0a460d9b5a003c8c48a6b083237f430685db0c7e18e49aa90711c624d949d08e5c8c1b37f48c48a6b1b5a18342f084352742396a306cdad231213ac53584191bfa38043068e6920c938c671890429cd34e7c718cc1128221f9a711ce7b1d06092c380460d8baa4d3c2ee93a3049608ac89187950556206c3064e019bfa177c82e4dfda31229ac20c80fd1b5a003c6fe85db0c7e18e47119365086638c47348e6d0a62380424f92e313ca1fcc3fc82970ed24e7486e80d71ad938069d08e009cdb423c9758e709cd34cec84691db0ff24e747344e31a6ca4e847134e2381fa388c7368e8f0a6238c424f92e313ca1fcc14b87690fc2437460880d71ba138c67188ece9d1f3bc49c4905a9cdb3e3c74c93871eed388e99d8f8b211a476c3f987e11822414a6fed18914d603f46d6941b1d1e17842f284351c4637f424f8e6d23b61fe49ce8e5e9cdb422c73692eb80564f626fed3a11bf9388e9d08e229d1f36b48c4941b14d6106407e8e8f25d61774a0c849f2712413c8ed87f30f2e426482454199d9614bc90dd21b07c14bae20c94191db13a3e20c8e8f1f124e1c7ba4e8f9d3a3a3ca08852d25d550463929410a83729ac20c80fd001e468441c85df1f025054a0cd389208d50567668ee30a5e092c8765189944e3cca795c00f0335289e0078f2b2312040c0828a2728321784a0a5419a832041498c54199e8a14c4a0a82a721fa3ca406b822d1b1e505e1fc8b24a82b04149895189801e46242ed863928294e8601593a0a82b3a64a09c105020546267958dad001e17547c089490bc23d148c49316a8231ecc391829503ef07dc11551899eea3cfc296824b23124b8a795cdad001e001c8d088390c7e176c2ef8f2b1e8e092ca04822b0e4a4e2aa04c00f26af18fc2ed8fcd8bbe3e0279dcf350bbe3cea6d6c00f280a5024a088a6b08324d5c6d68fb91f823f348d28fbc9f9b17847d68e31a43630426d6ca6b01fa003ca098e310bb618e4755849f1f9614c48ed89e50fe60a5c3b48fcf21ba035c6d64e31886610d42f083e91fa63f34718830704c609342988a64a8271064a0993891f5d504e07e8ea4a6af50445358419281250140078f591eaa4d5c7af93871ea617848d28f5aa70f14b49c35411a8123c1aa07c22b0d46182c1f054098dca502408181051e4e1b9479e8103020a003ca0785e1144f469498c430386ce171c1b78303144d503e3728103020a001ca06d1f526b11b9600386e4a8133b240079409281746947a054099f021784a0293171e8a501c3fc92e30a5a3dd2a03c0070e4a1ecc39f4fb58a5e3ed26c8c3f91b215016007863f0bb6177c0038f3d0dca3f0a7e6c0071e8e1b947e651198a2a12ca372c0fd0dc93d7615c8f5c9efb178c88c4ed58a62476409f818e9d2f3df407f8e969d073a0c76a53f5805206d49fa871a9e6f001c0058f369d333a6477e49dd877227741de54038a624dee01481b526f61c6a9b4d3690d0150060b793ff8eca21829fec7f10ff2426c3d9926f27f725e493c53f980361c829fbcf4301fa3b7a9fac75702954fce12681b50052123a9f8c5e707e94fbe00b93b6a7db3a9407e8f06a7d71e5c5ee53e999ea03f467253e79c2203f46fd53b780464eda9f2c7b526c7001c005843526c60ee48c885e727c7170c2dd846b0a9a0fba9f0c52d16494eee38d872127754f7e26390cb25014f765cb8c7ca7b7178c8b5472f83821cbc43053d984961c843c3879b03f54f5e21985e515f60ef42ed836706f216fc2e687b504be13c433c8624a343179c89b49dd8f6a10d44ee91a086d310cc2f28afb077a176c8f585bf0b9a0da29e7c2a7279e43f29eac41914d54f4e8ed93b18fe64ec43fc53d1801e3fc441c8fec87b714b41ed53cf83da44061168211220148ce12581fb844e48cc0fd4f37a3d60ef21edc007052a433c3d884bd17da0f6c1de4ed59daa03f479b53cd8a660f7a9e5c0071f6e4f0c9b880211cb14f26003800b20be31e457d53c78f361ec48af53c58cb6189e31386588d97196c32c86cb09654f0e63c8fb718fa350239fc73f045531f663e88df043a42a410681ed04f60d049368308a783412482591ad209d4efe2359190a77b0aec0fe4097a4da025a9ddd0bb0f36457a883d10705254ee67cb8909987a40044848d20a6cf1a14340936707794ede932871b0f2e42ec8af471d836a1c729dac33f0dfd08960f7824504494dce003800b15f610cc9b94c038046300a53dc44104b629ec63253b3854a07ba9d2c65d0cae0bdc57351e98bce47a2372c6e50bee4e9453585a125552bee2f28afaa7631e5c9d7c7b322bd3d7677f82b51eb94eae35f93aaa53f4a7c32d53ad8bce44629d5c2970cb9427e017909ea7531e5c932509f856a427a9d3c02f056a2ee2906c7212419242689290a911be09ec48450efa13200bc87753a594d61b9406685f6a64f00ac99353a39df604047be51f58a5e47d425e83bd0832425c90290eca74343bc87a539f9e52040481f4e8381fe040474146e5859613ac52a820d0dca057a9cec02b0e454e6e15a9224a73312f40a5520d8f621e6c3c38229051e)))) (q (q (q (ReplayFast.packedGroup 6 0x451a68ac00f14dd2ee6017936a944f00ac38f90c88c1b451486e43698d9219720fcc60d0236003c003800b03f204d41b481f127ae2ee4513436983f234540058007001e04d4306836902060ae49f7912322b608b487e8d830bc24d941748e309b07001c7e793dd1aad352612691229a2b07e408d800727de35449ee8fc883f318346a48d151b0607e471285e11ce21ecc8704e25893e4c0487087b10f661fdc73891db0bca179c84541f9856e3e042f093651ce21e243d99279052e07b410881f903fa00ac740824b1c493a06003800b17522bea73ec5e722d5360e6a48d150c1a4c4c2f09365247a09249f34d158c1a046c83b85e11cfa34526a4c60d1a92360c7e185e11cfb39c473ac725275d360e3068d491b061784a038e71893e0074003800b0ff21f34971847b0a3e12f41f983bb07ee0efc1cd4d83800e4f7400e860d27ca352c39f87210042397a6a4d3ed262617849b2800727ba1cfc9f4922727cd35168408a6f2109345608d93f69a23145434c4a27a13e41f242cc4c71a2a11ea306c8590c1a046c513904d1773131c68a847b073239a2513c60d10b2046c51382b51772131c68a8af31a21345615a93fc9a231f640078f8919e729bc7c24bb9856a001c40b8f86944f00bc7c08a27130b0e641cb83fe8c1b18347d788590c1a04d408d80071eae040c4c28007177214bc7ec82a721fa035c11694171b5d2ee67e889858572205a42cc859130a183408d8faf1eea127c82690e126021ec43fb91db278121664c28859148f14bc9d892e290b3261442c8f80930b183408d9359000e4c5c9fb93ed056e205e29790972402433a306c60d000e4f744c2860d026a001c9ee8103102e449c8fa800f1a0e30047c2801700460a9c87e8cf301ae46fc7c4913f22d526169f78d368c1b183424f8007102e261442c49e1854a08fc9604985801e001c8fa873f20961fdc8ed8a6f209d21660078f751f0a0f6c5378f88902f3e048fa90468e23152c06f460d800e503498b45538bc2469208dc60d026a504c08d43db893e14b497190d90fe60a5c3cb927c85d3001c9ee8d4e824300bc15a824b1771047e00b91f88237003c08d8d150bc246841ed860d026a001c005811f27ae4fbc79b8307084e10c409083cb197a21642a6856d0bfe17e411b919e8243344484f8d44823f003c08d8d150bc24d948d083db0c1a04d4003800b27ba047c9f783691e6e333c6a2841927e5047e00393dd023634542f0936507b6183470f8d0524ca1e5c1159373049a3a5a08dc7110c1a0f6c40b801b002e34547958d83026a040c6a490430c1a0f6c09a87110206205c00d8d15002e3cac6c18d49060e15440038553079641942998ddb047e035c523811f023604848e389e1130a0ba45854e6d847e4aa42274d49854e43f406b822d1b4e0ad48ad45539e560c1c09a8d111a9232d415a8533047e118456c8c950aa6088a6c1c1351b06040a71ac1b5031d360e003800b27ba352465a8d350a6608fc06b873f023e2fb492e809e9a2b0f6c82e4b198e421cfa40bc3db0c1a205c7348fbd0c1a4edc1ed800727ba351a40bc60d026a040c00390fd045a08a43cd87970e42499401793c28e234d1c1edc00f000e1c4400d801707320e5c1ed91a1102e17848d293651e6e2c642138431079617840058307197a21642a6856915f1205e0058007001e183409a83691a96360c84f907287b7205c3888397002e006c306813502063454795855107b50ffe297924f160d0f6e79583ff1c6a001c9ee904b1f8e420c15a83da9c6b38d46add0fd056a4a921ffcf2b060e0ffc15380d7196d345683a90fd045a411c7518b248e23183409a88170206003c003800b1a2a176c31f86390e224d941b48d5a8e23183409a8711020534560078711234217842f28d151cd2360e00393dd1f851c463888d83000e39a49ee8fc71c6b001c9ee82a721fa3ebc06b822d0a5e505c6d44d83800e39a49f78d3723ea344a388c711000e411c51393dd005e3f0a388d0470e22352a65ec3f301be10141bf4b199b0632f21ffc661000e34f465e852f23fe118406b872902362c644c2850907fd356e7348d5b0f361cfc1158e319c6a09347ea4d5b8eda1fdc3908ed5005239c268acd5b1cda43bc68a8e311fa539b68458e311aa9356e39f876d0fee1c840118ed51ab539a601782b5257d1cfe3d8879b000e1cfa718c5311c47008c932871b231638063b490bb26f91c4629787109bfb0a5409e818e944f14bc5134dad801608fc23080650139205e00788170bb618e47c24d83801610248e04d71849a08aa679c52d144f001c3918a26902f183440b8f810bba001c7c18d07213e4f747ab4a27a3161f9c90147118046001c8c59265097a1f843884817902e3e042ee85e10c1a3e0c7ba852d24ca1e5c3f08841281d279630586a2902f3f347c4460d801e002c306801b003a005c4f28d711d0208fc23080d7192a205c8d28f3901fa295467182a900ca468a40bc60d003a27947408f2b1d22005c00d85e10bba0c1c40b80fd14d61b9476b84191c4639d240bce811e5617842a88e7b1ae2035c11f8e91000e39f46798f3b21fa047c08d8121079614cc8e389e1130a2c2c52382e996320c44174881693cb183400e801b001e36b42ed86391bfa289c07e8e01073227946c18ee5052e035a700c00f0bb618e431f8ef09bfb) (ReplayFast.packedGroup 6 0x1d443e58103181e007456c893500663e5a56ccf9300664f6492484c327a11d46607849f020a003c08185e7226e291c3e5800b08ee40048018ffd15b2130c79b829708f61d446db4f3780163cda792d3d91ffd303e3e582252629291e60787cb1fbd275e0158e0a8f971f2c08189d70bbe291c82349d78f96275c24f8103181e003c89b8a4720323c948264a47948e275a792c4c3276211ea3e5cf250206179c4eb849f003a002c3e547518ea2430a3e5d3b125c611ec28f83f307ee4f1c3e5872107460e6a56cc5e715b13c9600781030bce303c8b5902c95b318ec56c4f0f8a3e4b8a747c2a11919275e112810313ae177c9894bfb883a2fea4ebc103001e45ac11293188eef00cc23d90e507550da631d83688e7f20ac92642258622040c11285df181e40a2112c31104491a2e15d9238832b00c40ca466ba47e4a02112c103181e19ac345849b205e131c81690291fbe18ec15c86c904491a2e607866b1fbe4f7c817466b801e1dda1edc2972185089632e8657052e1a2c14889d70cd5040e11281031f1108960818f63044a040c39f8e8f07b53b56019824b03f53a3e2f08f809c4707640ed811487b70f6c7ba473f8e7e089424f8103001e388c7ab8f85234a3e1c261847b0fe21fe485187b321b60a4c9428d069c47003c3d38f85234a3e1a0fdcda5052e0a4c3d587ad21361e5c0fd4da583da44040f74d5b8a161a124a0c1ed03de086c11a480b858e095c107414583ae076c0a24777a34a40b2112c103262e040c7b1873f0eee1ec43cd8103052a0a4c15582b5052e001c7ab8225041d1dde3ea87f724120e348b6473f82060abe6078f708207040c3bb82af003a3a3a157c103200a0abc08180071016250439f925527ba354a4a0c1031f95202e15787c780664eea3d3c4c3219643823bbc2af06230c44189c39907224d02188c941071a31ea157c103181e40c20cbc297022d06563fa93528207065c1578103032a4c52159c5e52349040e2988477026a1314018810323b204143f987f90ed21e5c420849d031a08ac11486a104d60c443e383130eed0abe0cb82b3055e065429893b108fa0e6439f8721004e001c9ee93e8855f0abc0cb42b3832e0abc15993ed032b127c0ca42b3832e00cc15947718fea4b8a159c531276211f41cc93ba855f14c423b8135098a00c4081847f219e462c08287f3055e0acc00d87690f2e21040c6822b04521a84135880a893b006c39141a18ee244220cbcc0f000e065c0d08eb101fa3c3c24e8f911fc643f49ee822d1fa5127660780fd1e1e14c40178fe321fa08b4114879b0fee3c8c39041a19b4a180c60781971ab607c439f81a11c463c720d0c5310fee11f424e91d90eda063c0c68ed5036a06dc0a093f92246456c135831104a21e9c0d04d5b9b4a303c0cb8fcf1c46303c29884770206356c78190fd045a08a48ad879b0f320adc3fb8f251f9a11f26adc531181e003c7bb8d5b1f561df47d24da5981e065c6d28eb11fc203f47878fd11f223f8c87e82a7045a25ec7e9c229275234727e8c53121de42643cd87f71e470e6423e4da5981e065c6d28e2381fa3b126d2cc0f0a6211dc0818da51f9e3c7479180171c453f3e607902c9e470a9c4bd8d2c9b4b303c7918f1d1f52006c6ad8da51f493ea67348fa29b4b3b946d24f23a0723c8c84f8fa89f9b126c31c90bb10860a4c9d586a09eef0ae496a47678b8618d20cbc53125c61fe43d987f30f2e303c8af8fde832b14c48ed87f3220a1da43cb90dd031a08ac1148197032a09ac363876704653cee298901e981f11dc6074ee5847e43f2751c5c315dd36b629783e0981f303c6d6811b1d463b947fe4f378666102411f915901ad03e614480f89e4f166c37c4ef1898e492274bc725213136b608d8e97181f303c09a811b000e3d8c081938b0e4a40045ee90fc94ff11048f38c6504b629fc1dc850d17aa0f52607c11b1a22303c6d68ea31dcb003c8008fe91ffe34542f09365200a469471e8531200609347404ea382363d8a740c6e10e5936b608d8e81093e007468880071ec624d49c483ff23fe10641fb83f9077a143475180251b593b26122822a9d47001c0058f971b6e4f7411f809d1d3311cc1ea4c0f8236303c74bc007001630f457d8fe8981f303c08d8e81093e007468880071ec624d48ff83ff004a0fdc1fc8dad9a4236b46db4c0f82363a5c74c80070016303c57d8f929d334dcc7f44e979d02046c24f801d1ec624d47cb800726e24f748f64e91845a4a22740c11b2629344608d8ffc96334c24351411b9d2e0414748811a95b31b2474041f98cb232346884157a4c6438208dcb1903f2046c74c930120bd046e3018b191d2e00740fc811b20c6418482e8ec91e664f2415b8d15241a4e7c83283070aa200ac2998e5915b2055c8f34b199d2e041474881f91f6e2c647518e97003a07e408d800727ba41748318c792786417ca0388470e7e41843908d150042419472c86e126c61a8c299903e963307e474b801d27962c62751c1f91d913a5e74c8ea31d2e0ae4870915b0f5608b484d81eb042249ba76bc0d708c20a5c10890bf05213a8e74b81f9000e4fbc9e14e9983f2046c8314e9783f23c9a748c13502053a3e7a280fd1dc13a0e1a586fe9d03197432c8a81223139c638d90bb250138c615c84c70f25389636a865e9b07003c9ed413d827a)) (q (ReplayFast.packedGroup 6 0x451c48d81ab0232425c433c1dd03ae219a48dd147227e069c84b891aa27f17048a382ef1246452401a81dd03ae06040a6909710cf219c0085097845a01840f4495b91360042492d2310599248e8a481db03aa07740eb800b00e6248c47e80ef12be0c6c516913e9247256c116914900e6248c030892522b206a2492c95b12460184116916c9247452403981dd03ae468448dc35906aa07740eb81a9035e041409181250af6246c49189250d1e46d24adc1dd03ae256c8af891692b745240ed81d701de256c84b883f0ba6257c030812303d9256e0ed81d712b601840f55149a28e45248c4806122da451c8c4806100b6452417781d72346022c07985d323820d848b985c103020534449c8930021470617781d522b20c22448c2ef03aa075c8b983090b820d040c088912201468e0d481ab06da170c07b51a1863624728c4c1dd03ae432448e516d824607a28acc32103d14526192914922b1457e8af81dd03ae24728afc325225945660ee81d7225a2472347c68f109d45261928093228a170c0d7514783ae076c864895ea28b024c8e2513f83524adc097513b806a00dc1a181caa2330bac646510584160b327f0c4751fc144060a68010979f320424f8bcea19f087c0f550cb85064aba864c31b225942fe9148144a12f0c9404881a8a11f01d441d508d894e3f625f9c2ef17e5422e00c8714945b0bac5164fc1807e3f02842c5dd0c5a2dfa7e0c253241d3ef612c916e9f6b0b2c021820c8f0b07bc0f5829704221e127d6c12b025e15d40d74bf38a222fca7afc04302b53d4e7a98fc11eaa14cc7d64f539ebe14c42968f529ebf3ed47af4b2195022c8240dc81b14b13aae755849f1f7940ee17a815aa07313cc278850d077140de0679035a68a034a819c4750c69407e2bd81ae9fc7048c8b948618f5221827f0c28d01ed3f6631e84969fab0d0414083089fa710f490a4fd1808a135c0c2815a9643142c5904c8b8bc6322a7e7c5690a163eee2c8837e9b8b486432d4da187f20f7a699c4710bf134c61a182ce90b3147417e8698862709241268fba844b040c09e8e69044a17942f088590626427c8194859802e007400d82b5005e0e0c7bb8d3100ea3682112cd331cd20e0c189801b073221641124d339cd2005c15a802f02060e0c7bb8d3300ea3b5c6d0c0110076334c3c0c2490f0134ce734801b027a3672698c02f1b3e35cc12593cf1b41089669891a5044934c681b8ed71b89089681d8225206931f63219392901b16344064c6b88ca4f8a404c7031011300e1c193ac94d300e49ee49ab802a300a425c5e714d1205e1b9884a8ef31c143bc44e580821392138c45504e11e7601a879c8853179421447478a3626aa0a1c4bd077e0ed2071c74701c504f6188813d002e050c40b804723ea31ac6318c7d1a6d31ae0a18381027a040c40b80470022005c00d8075196e2e0463e4a5b870231aa40bcd3302860e0409e80170206205c68990ab1a2a38bc03a81b51a623eba40bcd3302860e0409e801702060ad47e7801100ea01cc14a87ab102e394c0da824914b53f3e01d804114fe3342699c143027a005c00d8d33007601046568793194934ce0a18381027a006c0008103002236a415a909f052a37843d5914f102e372c7878077097a4cfc6b44b0780ea2bea0a1c13d028640642978b069a6314bc6984b07a78e4ec45f6847d072a2c1a698d38d072a45220a1c13d002e006c0a18d31000a01d49978cb09a63040c09e801702860ba41c18001002200e466581b51f9e34cc6e18d31098e0ae43354fcf836a14c40c78fcd8eda4f1a6e1c3832341050e081813d0036005c1c18fa31b8234b415a90ab028529fe12491228f2709241f24225a34a3b5c6e14143a2460924726413d844a1e4c0a1804723ea04f253dc04714f6463453f8fa98516466a579c63b15e504f609e904b0c763e968238af38bbe16aa09ec13d15e53e461c08838827b04f4718ce31208d0c9e1418327048538c61c085df234a412a09ec143060e11dc2a88047026a413c2989403027a394c272880b039e4dfc517813f8f6204fc3904af3a09a38c4827414382862bca700c5b90a95351618c82fe95e739a47d747938286089480c46a78d921aca0a1c52f02861a9c38c8e010e35050e2978793031e1da43d687f3052a050c5794793827e4c2a112c3831f223e947d482250052500c7388d4520ed089623b8103026a08941c18e5f1cca398c2f084c705721e4c8b58e66844b0e0c1128077086a0abc2f385e1191214349f184f107aa16dc2c890ab082e0fba7d4cfa5205e131c15c93f51f22040c1748e4c9f4b3e441c18fa528064684841855320f13e9608182e90706397c2a98e629f233e947348fa91f223f2426382b927ea38ba7d2ce691f520e0c8d08f911c5e500c7e54f9182063dde03b838317593c3e21983bc827b14c43c9813d23153b5e15a8ed69a2b0e048eb4ad9a23e17040d749dd805e4e6a3a8cdfd09390d5e03b843500822772174c38306ad0abe21a91e4844b01dc9ba41038ea23d8c3a8822502060abc56c93171f0e3e0424f84c30f4e11ec7ab87f12146436c68a82e8981f1074921838907b92b663a894090205291e364913a926b1fe478742af8ea20aba3e5c2b724711d46607849f181e007456c81f1148e1d443e58fe9126a009c9dc4ad995b2127c6074ad9948e) (ReplayFast.packedGroup 6 0x409c2998f6e811f14bc2968f7281170f642ab87c1100e14e202dc0b90686023c177814f059a023c05c814f0686016c01a82ef011601840d1408b811e02e40a782ef03ba0764045834300b600d405d80b700220474155890f01de05f488280ff048a033453e81cf121a04644888597122611e46268be3074a05143a4875481df023c05c814f0686016c01a80b7040240d205bc1f1011e02e40a7834300b600d405182ef011616cc1ae834f0b4e07640ee80c5018e02dc4839105121a29f40e7891100ce168c4858915073e182c061c42504a21ea43f640bb806a219403080bf041502e602d8035011e0bbc04581d903ba075c0258905110226b403080e901de03c405d8341018602e44d88011029a03cc0f8918d05a207640eb89a5024618d44dc41238cc207640eb85b106ba0d64091821510461e3c84988370c0a1a344df8675137503ce0a68341212902ee0ec808b03ae023c0ee890500c2269402d80f101de26b444080350b6616c41ae8359009605544dc81d50cc203cc0fa81d3136202ec008814d05a507d68c6863481e70f1c07987dc83ab07d442781d703b2022c025808f00b600d44d681dd120a03a40788061134a05544dc888105de16cc2d885ad06aa169c0ea89b1017600440a6811d1366040c1c389af042e03fc63b421797ea170420b85f10d8e26f20eac1f50fd6217404581d903ae26a404781dd120a01844d2805b135a028c2d985b106ba0d641a785a7009629cc10b88370d1a26ec0ea87dd04ee08541259109084a26fc33a81d283ab0f1c0ea839f0cee26d210bc78f09fe08541e381d504960e7c88489b50cfe26fa0fac1d703b2022c025808f03ba241403089a502471e3409141d5878e074e1cf89b502a60b4a0aac1d903ae26a42d985b106ba0d6410b87910f1a1eec41183c704e2424c1ce89b10c06181c4df83450b3e1bf494881499b861bfa02dc08f011616cc1ae81d903ba075c025805b02aa24140308fe1134a26e4091878d104618a2091c35d06b2085a079c277042d016e047850300b60d0c0a785a103a5016e0ec808b03ae023c0ee890500c203cc07a805b135a048c281804b029207c49bb89a904922e9a0acc075002105260ec81d7134a220417785b30b6216b41ae83590b4e08543c587910f1a20143dd8823078e0e741d1814904d211341eb80750b2600444db814d023a040c29b89b3071e43c20a4c1d903ae269430190931372184c1058c1a8247140c20c808f011616cc2d8835d06b207640ea81dd03ae012c0ac805b00c203d40798123135a26944da81530a2216641bf8149042a1e443dd83c7073a111c22684ef0a7617942038632829307640eb81db03aa0aac0f89377135207d4124824b171a2ebc0a48759217e1d545ce838b0fc22c1c1ee8ba08a07023c04581d903ba075c416815900b6048c03189ad077220b428181d903ae022c04781dd02b2048c4d889b50a22054c03089a501e603d4177835d06b20d3c2d3804b07421c5c0f88a73042a0d04132860306821e2c3c691511046424c4dc8611137e4664884471783ae07644da81db05564ddc4d4886317222e3438b814890c7075420f84230492309460b807514be3eec9704503811e048c2814159920a0564488482d897a0464047808b03b2075c0aa89ad13620e7c281cb9d011e077404581d703b2241403085030556448c6174503848a09245398c1282ab023c091c343029e072a08cc03b0779023e04581db03b2075c4a583430232072c0ed81d9011604640ee88fb024611cc04780f706da44b44a6408f83b2076c0ee808b11f6048c032803710ea075c4a58155023200441a182ab011e01d40e889510b2e16844ac895307b22e8428191231869140e12282490a06305a091c03703b60764045887503ae252c0aa811902b2255c00881dd11f6253c0378289129a27042dd85970b4203dc4ac8953076e023c03a839f12a20f64624411983b2076c04581dd11f6075c4a58875006a02dc8c9911903b2076c04581d712960d0c0ee88fb017e00d441682cc8117022c08c8123068605540e785b7035e0c84192836b1249048e04581190686075443182eb06420c2409180ef03a216dc0d74123a192048c0ed81dd1201218e091808b035221e409181db03ba0c6c48088770246218c08c48798246022c08c834303b6077443c836d0636240407b85bb03a121e6091808b03533eb40d44863816e076c43c41238232022c1a182ef029e073c2db81ab035e048c1928924905b087488241a3817e4412045c1190116053c1a181cf0232022c0a782ef068607542dc85a117ea048c0d181cb0612327c13d81ee811721dc08c834303b6077404580e900e6218c034801102aa073c2d0882d193d022e08c888f2192022c43b834303b6072c0aa887990f20042447c1db03ba43244804877a2760462433c34125cd174e31e865c823307740eb9149006a248c43b85d30232219c07480cf122e091413d83251121219e8a48035124621dc2e9811905de075c0d481ab064a170444791010301046608c812310ce01840f645d3a292076c0ee81d711fa03bc41f85d312bd21de4919149006a076c0ee81d7045a246c1908fe310ee23f407490bd03513f8e19081231fc606a42bc844e9237248c8a4803503b607740eb891b01d223f4067886705de053408c882d02f9246e4919149006a))) (q (q (ReplayFast.packedGroup 6 0xdd41b7837906ce4a3c005800503be078c0ae84bd048a013c116871705ab428c5d48b97005a25741d583c516b5014e1ba8367026a0b4461e804f172e014c16a800b000a013c5cb822d16ce31748a5820d048a089c0f3879b17124a1c5e942d585724a9208cc01500e31ccc38a4053826a17342df81e503be17441ce844709ea014c038841f18ea0ae42648a2280e3173409a85bf073a13d43028a531815014e2e681350b7e0e7427a800b03ca078c5a78bb7057213244bb893d2456014c5c58a3f03ce2e2202ac2b922b5013e02a804f17ae306416a8c1502322e5420f835d17ee147c38e405580e2002c002837503be0d9c0f1815b02ba0b3c2718538809f01c416a822d0b7e17441b3804f17c22f7c01981190a56111c5c78249083e0152027c37506ce0b3416a8071000a17341ba81e50ba20de40f1804f03da4b3c111404f8e2208b414b81e7187a314415a81e3000a0794034804f16a21d545a78073169a00648e5404f856a013a388c00b045a2e2414b82d718790466038800d06de0de403985b10a721c44121404f809e2772028c1190bb5013e0f281e3009e249c0268964809f07940f18051009e23fa02ac00503ca077c0f1822712d624cc5078795214627141d683bf00aa04e40358b528eab48d4182d09d2471046600685bf06de171c1bc89490bc6090c08c830486b3178c941853880e30d641ae800900e216fc2e385b11efa152a1acc35900e207940ef836f06ce033c0688619069e16fc2e385b12506152a38bc795044d0d6663182d50b7e174422383670a560d6438b83f7258e0fe45b44717845a0d7428f8b2486b308b40f281df03c20d6420f8c15246a09243cd8bed0e2e2464483875507be061c5fc475587ee4b1c1fc8b748e2f48d43cd8bed0492107c0ef81e1015226a431983df07ee01fc96d46338a3e0d721acc22d06b2315c2d981e303be204411683f7258e01fc5b88b75006648d412487952146426c1d492dd0fd116ce0ef81e11392029c4d84359845a0794499824918ae0fdc96383f916e10a2601b806a80e318cc11f85bf0ba20b5422292d706f20d9c130822d03ca0784144835900e231646138bb1170a107c124871680e30d641bc836704c207940f085b300e22e545b4824b0e2f272403f893280e30de41b3826103ca07840f1824d044e27244b589330f2a01fc851909b16e22dd43f48071077e2712144c5bf0ba211146258c1918da2e8c211824f11460a22319c37906de18ca1acc359173e06e462c428983ca077c0f081e3189630645d18423049e4c9c4e4896b1266283c1448107009a04dc5e28b5b10762f8216ac5b1070214e4321910b0e2e0b5464d47178b620e0429c87118c8644ca358c5bf06de171c1b383010a92037a346c7d9177646b45da42d58a721edc1b3860305aa0de4130822d03ca077c1b7868d01aa0bfc20c80df0a3e307412582270f362fb41f08c628d1b2e545cc8b8f04960ad414493a68cff0dd41b7837906ce4a3a319d2df048518a601d83d485ab0b542d8460ba266090a16ac5bf0ba2180c051844b05aa29ac1ba8367059a182c26f85388c1718fc1c085cd06ea1a24342869b22d61ac435780de85ab174430183790c0e18d416a46078f6e14e62df836f0b8e0d9c29c42d586ce16fc30186ff049a1744051844b06f209841ba81df03c60b54303896b141e294409b8bf117ae0adc5ed460786ea0d9c16a81e503be10844268c7524a22972302c1b503be258451045ef83ca0784005809a8b6710742108b9e8b6316fc2e3854f060914e617f871089ff010c2e685bf03be078c1c0800f070a3d7c0ae82cb09d9109631f8c8a87c717442e383a5082210941f1835c884b13fc212836f06f20e9412185ef0b8e1744208822d07ee0dd40f281df06ce14e4005810307ea03442d8854716ba2e948f88b7a8b63147c2df85c70a9a03fc08083c70b622d3c5c793a9045116c62d891f116aa4dec5a945b196da4dec5b745ad854e2e2229cc4ff0b8e17441d28539082113fe1d285c70ba210441b78379048617bc27f8c8e874707940ef83a289ff0de41b784ff0485169e2a3834e89ff140c8f084fe8a070e0c53744ff800a17342df836f0ba2171c1b383010a9a32f2212c3a5045a2e5c27f8503084a00d460e93271751109664783a506de0de412185ef0b8e174420885cd03ca078c03583cd0a72040c8f084248a730e0c1b7836700220f9c1a745378706085a281c01d00362daa27fcc8f00bf17340f281e10ba2078c153805f171201ac08180ff079a109608d8c38860b037c1b783670609104e2e681e10b8e078c5c4812d054e12c2203cb5f078a31421e3c017003a2d421d2c23f190d0e8e51c83a3125e02bc48f43a383ca077c4a2438f8b7e07940ef85d1007e033c068825b08890d761b78367069d0d661ac8bb1172a092c20e86b886b3107c0dc86b90492309a1a7c2ff01bd0a2600091c284ef0114623427185f60a0c1114217806a4ac210ac59909e107d60be820f068e0c220eac51702bd074e03b80d883471a645738515092905f6106827d041d055636b90f7211a1b6a0a6c5110a2e12520a2c28901f5048e0f3865c823b18d43be8636823301d42a740f3868605840e640f186461b62077d197055102ee01b815a8173118c20884130aee17ea05bc5650ac22342047c08f1eda3cec80b408f811e) (ReplayFast.packedGroup 6 0x37c28f879b0eda047c71a8b4d042e2da20f1c05101be147c0f1822922b61e6c3cc876d2176063c6fe813702821c844bf8983072a12044c043058b622dcc086c0750219013e027836f06ce0c0402885b10c7a037c28f836f060a303400d834f0d7e055435085e1108a16ac8ca8bf8869f01ec31e838506de17441bc834f048625242f086350bf10d3e60285e10bfd0c162d883050bc24782182c0df0a3e014400d937b00f60dbc1bc824317561ed462a803121e643f45e6404f801616c41b783670602037c24685ef000e18f41c283790bb617942f083e904864b5c1de8265060a013c5d5430580a22dbc5c28b6926562dd2028c0510cfd01f6016872080e30034964405780e2015a027c1e503be07840278921060a291403e89c6860b029c0558a3a8607007439142d5860a43d2086c3a5259101460288c3c815f01d4963408386de0d9c2d34051810601443db8c5081070dd42e885cd00a21edc1e680af06f204340218223007a007c041840703be078c16a84bd02be0aac181927524490c0e1ba837904460c0c3d5927505210c0e85183a9002e2d6c20f8b4e85ab17442e680510f6e0f34057810d003e101c0ef81e307562b943e990bb05aa138c933815e85ab043402180510f6e17442e683cd015e0d74080837503be07841b381e3059e057c240812d078d04362e885cd00a21edc1e680af080e0d7408081df03c2078c0ae84bd090204b41e38ae500a20e1408080110ba217343db83cd015e020c20385c7004e0434039804d08220b545a6408380a20404181810d0f6e101c1ae81df03c2078c041815f097a12041d5812d0fae0f1c391408380a20404181834f00860d742e885cd0f6e0f3420383590bca0fa4041435980a20dd41a7804306ce4b14167434f80a204041ae838503be078c0ae848b00220fac2ed430383ca077c1bc8367007a0ba403b80d1236e10ec13042d583ca078449589eb128601f45254289849248f2133c04d01410436013802d169d02be0f281e30511029620e837a81070de41b3810c80a301441ce85cd0b7e077c0f18083015e029451e410d84ce0e8a057c0551b8614e2041c10318f10146028810301063142052c5cd0b7e0dd40ef836703c613b4167804302b9020e0418051014a01140ef81e302b6057425e82ab00aa2bcc5e6849f219a11ea052c0fd0b5a020e05280fd010502965e48c090b8e173425a805106de0d9c0f180af18b60294084811105fe2602052c5c70b9a12d40f0836f06ce078c24f8955021a029405bc51f069d02960f081df1366079448785bf0b8e280423e854b0ff21ed439180a5176902be1b783750552171c2e684b5093e077c0f089d1142a061c86c405183be078c6278051015e0aac08d8f5e815f02bc5e3811b0b5a320a057c051015e2e9414a801d0f621c840108b9716b902be3da8538810717342e384b103c2078c09640558b7e0c0a028c11b0e19013e0f281df009e014402a8083122e02bc494405583ca077c0f08907015e2412028c1df03c20204054807f134d013e027807f0b65013e0f281e1125a020c486404d809e013402a8359016e0e3c16a8050816f01542df85d1088e0d64026804f0b6217345cb85d107a619841ba81e503be07841b785c706f20d9c34e88390bc61bac418800f070a13fc31290b1082612cc20391650bea23144358885112a231c46688c9016e115c27d880886b30de41b385bf0ba20154222835904ca013c5cb85cd07a6181c2e880550b7e11145d48359809e01340f281df06de0de401f80d106be01cc2d8819b048501561b7836705fe037c02a804d05aa0e041b785c7129216c42f191ad0dd64d3202ac5bf0ba2013c026853909be310422584190a3e318c1f087e70e4a0b54023822d03ca077c2d880550016033c122822685ab190431f86b0809b16c429c8643070a01341b7837905aa01cc30542d58a72190c1c2804f009a00fc116837503ca077c0f0836f06f20d9c1c780cf01a20bfc3db8055048a106406f91330bb60b4424482430d52083404d812307ee1ae46384055807e0dbc1bc8381214e182a029c421049a2962026c04f00a6013427f8043186614e2026c5b1009e0dd41bc836705a201348a5835904c901361b3837505a216c4027822d0b9a16fc2e88379088e13d4302824504ca178c9418055009a2ef45c78be117ca107c11392d315da4bda026c04f172e00c40268c3716ae2e64622841f0992005c533404d809e2e5c116804d16ce089c3cd8017232901360188b9703ca077c0f182b90992294c16a8977127a288c38a804d169d01566188c5d00aa2f7a302c5bf0ba2111c0278b970d1a2ea4302841f18c518162df85d1088e173427a836706ea0b4461e8be714a6324a029c37506de0de41b38053251e14e402786050b7e17443db8447172e1edc2e685d107a6101c1d1c3a317511a362e685d107a62e7c303c4070745181630280530d1a312c3038be08d1b18141bc836704ca091461e805300160014027822d03be078c1138711173e2e3c3db8f5f02ba2e9415584bd0d191c463cd837906ce0994029800b000a013c1ba81df03c61c4416882bf02ba1c5c0f6837506de0aa4028863b0c7a1ac2028c00d00a11c5e25e879b0fee003400581e103c616b4096849b08f6320c24180508e23077c0f18f5f041a2ef40f380211712482c5df460580a6)) (q (ReplayFast.packedGroup 6 0x2be94380ae9187190424b84950a7613440ef4891894a134a418d24508462bb44e2473b88420fe41ee4205840a1cea317c6eb0bc620c4860862f24ed223e2bc812c910349a40f74755845a1d5243cc53f0d56077c238861c8973011425c84ff02ba05d41ea4877a556059243aca77228501be01b817100de01a423983cc90cf1884407861c90cb01141dc4863a57204b2430c3bd25ea0782426c547092d19b631283bd0dbe19b23e4c7c90e35073e1a581ce85db0a2c176811290970a2c08e8a84906f1bac2f1861e8fd7117c3f54251a2122184128482d81fa42b2226c5c90a1e0dc4226426586c20db41324823a2d209ec1b082649023164c225480f86921bea3a1c3650df51cae15b922486b71d0c395875f101e0d6c0b6480785f6044a402c63d09562bc2073c31501cd20061458c7e8ab707642ad88148fff00f407e90a68fdb165c0e847eb814e09bc07247dd8fba1fac4fa855513f11fae2ab855d14011f762b085650ab62cba09bc13705be05b23ecc4790afe20023e7c4e724bd1f0e17e851d223d073e2d181ce8f8315c43ddc46b03bd1ede28e82fd0d2d1ed63398ae68c0b0b8430247a9864a30fa3c7c4d9020242842cb815c8f1b1a6c111828321f90c4e1898e2c8f170c5c19d81128eb3011c10585bd03da07ac39dc34100991cb652092808e3b1a8c11586df048a46e238bc52d194611f43f987971082279411547118ab2076c08784fa8e1b146423281de8d7f0ae48ae46b98d7a3d4a358c2b9056a3462350c59d09d91a367618e791d6204f4746467f9e063c2c2618f048c67042c361442d885a077a305c463013903ce07981d08c0f1e6c3b6818c8c0b043c0b745ef84f609822e8cd7b1b0e14cc6b944fb8afe11e427d934b0f85022e2c084510115140628087c08b9b0db41b982a88b8f164c92f45bf98824bd42c981de8353002c0b8812b01220c940d445b38056491c0da91148a2f00141de418b8032064c0c540df82ba059428b80de8b63011490345ad805e07fc87d814a8b4f1eac3f8921c8a731b84125872c89ff03f40b8815c89eb15ec1949172896b18fc2f19342891312549258498885f0dac1798fac88270f149a0440f8a3e124a203ca890fd1100e23284711061025e46185da809b013404b43eb809a219a1f1c04d1fa90f6e0268b2087a701347e743c7809a28b20fac04d03e90e960268940874701347364395809a4aa21c7c04d17dd0dfe026936c86f7013463e4379809a10ba1bac04d23d10dbe026884a86cf0134201435f809a2c1a1acc04d15f508e60268238869f01348574235809a08d2184c04d237d0bbe026873a84cf01345e84217809a29320f2c04d1449078e02691ba83c301348bf41df809a0dfa089c04d0611043620f802d0f9e271206fc2ef030902de1a080d4815f1ec494040a1883e0f72041c643092101c6002806a80bf14b41ef405189be3102027cbed253101366008071009a017c20480510f6a2e045d4801b009e064c5e4804d07c643f4647405f80e201342e885c700bd0146038804d0ba2171c028805f821a105a02ad2530e9a044a028cc51180201440188071009a10241f1805f0036005c5a68b9716e601545b8405f80a200c403885e1009a10245c0808315ca1c6c3a6805e8107014426480831925017e203804d07c6323c1c6805f17920f6c0f7408380e20e0c8d28c8e80e3171c2e8804d0822103c2d885df07c601c48b58c8e80ab0ad43c2404f80a200a438d876b00a90136026801b009e2e040f281e104cd013e0278083009a007405080b717810286026801b06ea0dbc1bc8367015e078c209404d80a20dbc1b380a10052013438c876905fe037c28f8e34816f01445e1813d178d0136027804d0106013c0268051014200a41ba836f06f20d9c5fe81df0c6602da0efc0510bce0e0c2639137181502de1b3836f06ea0de48c58bfc8143013c026805106ea0dbc1bc836701422e4c03b87b506b20d3c3ff8bf908322ecc5fe40a1809e013402880b700ee020c0508ba4816f013c02687ff18f20134028813d016e1ed45cc40b780a204f405b84c5186105060a081fe816f013402785e707e6147c1f8841900a229e48c58023042e2e5c5ac40a1827a2e62026c04d180101560da8188809b0154050804f009a323c5238c67093a1f9c1b78367016e3682050c05503ca078402680a116ee07940f080a106de0d9c1af8b69016e077a1afc05106de0d9c05b937a80ab013c0268051005e17441bc8055042e0e0461185df0bfa18d429c8643129101560278055009a014401180310ba20de45cb8b5914f618d489c8b6480ab01440148023005e01545ca435d8a664dea1acc07722f10d3e03b92d683bf07940ef872306021f9c12283e108320352182c4c723150c0639090a4842f014401780311829062e01481b50315078e0818b7a80ab2e5c5a7404f860a078c02a838506de0d9c18085b1009e02bc5b780df042e08ac122834f278d013e18281e3009e16c4028836f06ce0c0406f851f003630249bd8e69176a0ba46154305809e310a0f1c04f06de0d9c18083750bde015407f82a918860c145e091c903c50c1606f851f18122e1c7e690dc809f01541b78367060216c4027830506b204345b7435983ca07840f1822d01422e021a7c51f00a207940ef876d023e38d45a68b69006a01dc067421780a2) (q (ReplayFast.packedGroup 6 0x2fc4fa8567166102fe2ae85630aca280a047c45908b6251a03fc1d703b62f3c4b1405b851618dc31a860305f604741c185d9070a07bc2fa805b0cba058c34a869b0e5204142e085b909f2143c2f5854b001e04bc5758661001e04bc2ec865d070a1f7405f807f179e023c47988cd11f222c446b88f710fe1c1422c8710811f0024007800d05ce023c884863110b6141c09291b51196116446a412591561164456408f86560cdc133889280ff0024007800d118e234447588ed11ce256c22c869f1011016e145863703de17d41c0863505f6047428a925b0a4a1a64092805b095e15a4082808f00fe0b24184407f85f61a6405f86770cc200243018713028a0cac04b8339044601ac03f82390e060b9c884885b10be141c44180e711e2232c46a88f508b213f42ad42e78b06163c44f423991622234084887e828b0bec18440bf86860c22047c28b0c6e18d400481ef05f6145434c81050a4a016c25785b7070a003c2ec83810bba1a24965808f1876056c07b8625068e02fc11c91c481ef0e041c180c1088d023e1c2805b07020bec28a86990bb20a2c31b8635001207bc0828689259612f408e8569084a149425785f524b6049400683830422026c07b8309012e088c0358151060e22ec1a6824511823d4c04780330fd2101c3c387d507560e0c1ec83a1246e372a082c2fb0dee0c2207bc2fb0a2a1a64092800d0136109418388bb01ee23d4444857d10e103de1c185d107f23b2a04bc00922a901fe17d8699084a0e141c082fb042208fc184814501ee1bdc03082e704ba46e40608307069a0aac164868d11820e141c185d11ea6006c019871f21a9016e17d828b0c6a07bc31b85150702496c34c8125070a003c08e81df09660414095805b00c2035c0a2405b8bea177417d8097047a0a2c089805b07c60cec45d85f3117221cc457888b05b601fc2b287268be721a4441857d80fe1de202dc32b0dea15f433085d90c0646e42cc868906720b1c111805b1176220c22c856510d201fc3bc88f111f213f431840978bb2025c44285f300fe21aa092c38500120c942ba811303be12cc0928443228a01ac8aa82228887002400684430392097406c45f3910a1de446545eb8bb230b434a411d8b6a04740f745b5850e17cc31b43738dda1bc434c83730c69047608e832305ee16d432885eb0d36170428787af0be607ac2dc85c1070a17642eb8383051618d408986eb0ff60ce49b046318e0645ea302c4372181141628286048bd70bdc328869489ef0d9417f411d8bd6047431f864706da0dcc318869b0b8213dc36e4631823a17ac36488390c61191e08e85eb107218d208ec5eb0b6a047431c86470be607ba0b5c9d912c227f44a889d5021e05aa4b0c55d08b227a44acc7030b1245ec19889d2909725c455689d115222b0455081db0aca0cc4374c7030b1211648bd46d7a7fe1b5a0b5c6d727fe05aa36bc3310dd1047608e84f70c8f18dc1b686d6823b16d42f58693023a212c14381e88bd7258434c86950b82191c2ed85eb0c6e18c41b685e312b125861b982f705f618dc2f981e892b31b6436d86471291255e2dd85c909dd1dd6354877492a7179c1f646a78c76177c353494b87da0f4c1de492b808a24aa138c2a721fa1dcc138865a928b17947878005076a1f041f8440b847e102c5234943801602648ba809e9283175432d493d89aa0dc210ac3bb042a0ee2499c171017510b621e842c925f15c40ef492d898611ea495c4eb1e1d24a629690d890ef13ac9c28876924f16f410582ab048a448a492c20d03da082c10281ea8f870c948be41898312002c20489250f860a9c25591b30c7a248c32e8131065245f2492c0171a9e005c00d8cb708120a9c1d291250312002c87e809122420b14098849b047608b4002916f03ea09140b284bd2482005c6a04923801643f415384ab012204c248cc51f2165202e0da915282fb00fc405817d02251f6e01f880a8373095c8b74189923210240c487c321fa06e411f80171a8506e620487c3054e246487e823f045a0e943ed8017020644a40dc804312463474677813d1a05248e00b8923062233b2491c01719ee20c609e8d068373040c00b80110706175c4908d2f1a9a005c418838b037234da490c25916260d1410747db8312005c6a789190812005c87e82a7074a08fc49087db22de095c6694921802e246e0818d408fb7246c15383a5224a43f489080930fb6095c0678343041d246e021803f0fb7330c6678cc9027a33120c4c409002e0e1407f8011008600fc0c4891b19ad0626204891903121f6c06b891f095618f432d491f802e355a3edc409054e1f0e00b8d4e83130e1420480ff0022010c00b87c3123e0a5c1538d2319f61f6c09681911a1606d40c487690f5a0a4a48fc0ff0f8604bc2558d4e92370a9c255863d0cb61f0c09749198036005c65b446f88de17f21e8c5dd07a1102600e801719c90f4658a8409047e207421d83d10bf9245e00e801b002e329a48ac01d002e338a428c5c910a1244e2cb92aa922300cc879490d836612f40b2481980ee2062485c4df0932241e24a8905877a4bd42c9856923a2077a419c5c90b8210420b5c2df027605aa280c1db0a010dd603a8374878f0c5c1e3419f88b6067a2d7c109061a20cc2d7819c920301d41b748ff8a2a356a47ec36106da097a47dc383211d) (ReplayFast.packedGroup 6 0xbb4353833f06110bb62b5854b0b761042139c89b112e0e1c44a423991a623941c388c883a318ec36485df148e29bc1c18385047209cc2d181d10d7647cc2a541d18472291c5378383070a09cc1a585a30bbe1b242fd87a10c76195c004800d06d20bdc18b811305020a3406981d084e71a9c2b59130847318ec3648657148e177c2fd846d14de0e041c2830d0012003c1b482f7047209cc17686b5068a19d416842ed862e0ce41f182ed220908e623685df0d9218ec0b2815d0a3a0c3c35a831704720f1a187c67525750c3628782e70d4e19cc54142e78ad616440ef42738c761b2432b8a6f04e60b0e1c2838109e6143c97e86730d4d09ce13982c285c314641e642c394de0e141c18a47058615ac2a542c3948e177c36485fb08da18ec32b836905ee1a9c9788317067e044c11cc62d047109ce52385df0d9217ec236863b0cae0da417b85b904e61a2434c42738b720dca133c2a706d108e627b863483fb137c1da41dd808a4bd20ecc52f25d9068616382c30225067e27a857b23661b720cecb19250105ae020938e82c7179c2a383ec828b137c218842703be1c3428a83bb000e230a09dc07700820d6209ccd71049a206c3ca41378c821262099c5310c1a476a02ec07508c23cdc02e881c824b009c1e2841d254504762dd85e50c09044601a807301d240da085c381008e046c0084109849248d401590fe80ab00540b38054820b011c10540e7804e004c39040bf856e07f2047c0d125b2034a03fc3850c82252202dc05b03dd01c617d808e80b7016c14586350c6e0bec03f807109f2023e542877d0d3101fe17d914d0efa1ca2038c28b0c6e17d402d863505f60474038807f01ce19741b486390d322b9c2e08859011e041405f8109157e2ab44b88aa11572274438283150d8e076c22c8853102a16242c38ac10c1e2ada084c28b0c6e17d431a810913020a2c31b85f5017e277c5878af916122c3457a830d0e06162436384590a0e1402084c0bf0c1e18443ad898115f22c245868a2b15fe298409c8705101904160738369060d039e324894880ff01c414586370bea0bec08e849b0cba0da431c863d10b21a6457385c10b72023c183849b017e049403f80e712fe01fc24d80bf01ce041457e40e781ce04141c38af681cf042408881d90e0a1de42a6838707f6262427d898a80ff01fc24d80bf021604cc54b8a9b026e039c409884f0ffa15342508a9d070e11e43ad8b2a8267126c05f8133156604de1c38aa882671c0c08580e70ef2213c28387fd0a9a12840998a9b07f616242804133956211e455741259396253408289fb070e27c2082c10f05c246d4187868e81832c7419b83351415023e19280d7035d01fe09b896e80e30a2c31b85f500b618d430182fb023a058c34a869b0a4a19842e085b90a1e252431f86410cde19c42a68125009601c41928113065601fc04785550abe157459b408f811e03040828133236a212442791510ebe1b8c88485050d3e16244cf4133826604de1c3896c8267076c09985a508b244245518a8d154a217423c813b099504ce381814522f6160c5614105820a442442e875f0212076c282863108b22aa2084c387131904162c18589168d030606083871659030638280c112ea2b2c5638aab152a076c22c813b0fb103068da884f0ebe14141c3898e811f023c55a899501822ce2047c08f15662cd44c98ae30dae1412047c08f15622644060c50510aa46d2047c5830d3e442442d885d0a0e1d7c36291b506a22abc4b78a8f027605b203fc32502260cac301807f165e2ccc5988aad0ab2160c34f9109061e215c362407f864a044c195804b0c0601fc060808f012606ba060c0c1167a2cec59f89970e0a160c0ed917a818303045a18b45133a2ba4560857f0e0a076c16d813b04e503062c481452212076c1aa885b1332266c283869f0d8901fe2ab8563168101c614586370c6a17d42e085b90a9a049402586030fba04cc03880c104ce0cf4195807f020a27d44ff8a050dd227b2082c3ab080e16240a2910910ba1d7c082845913aa254409b89ae820b253c28289cc818304cc0608bcf0756101c0b58959139e11644e640c1818225544fa89ff140a27b40ed86e880e30a2c31b807106560c22060cb0f06622b52038c28b0c6e17042dc854d0c6a01c406b91c5061209748dc80c1060e0d32038c1330bea1f741458125009616e4301807103ba01ac0ec87dd009600dc01a81cd060e2a7458e8b0907421624170810928024422038c5dd0bea0a2c092807107e6012c2dc822d0c060844082806b007600e401b80351d5621440e68625060e091454e811112d21a32092c5dd04460dc4632830904b246e41078851000a0fca082c45f020a0c340888239033a16240d04105833e0414092896e833f0764173814515962b4449d857f0e0a0c540cf423984720c34088845b13450b9e22c82e688bf117c5628a9312e60c5416f863288bf08e418681111342116e17086c2880f27dc1c389ee875727f41c389f283bb02fc0ee83ab13ea27fc502808f02890eae05f8407167a2ae44cb83150755101e0ee884b061a0e841d5c2e102121b0a1d0c99d1206261c22f814483bb07740ec890e85cf2aac49b845b028908e60888812828b162431841258216204a082cab313262cd44fd8ae3027616ba05fc0bf020a157c2b089fa820b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d413e83ed08d606bc20281df07aa116c1d0859b0be21adc53482e0835f10cc2f284f504fa06bc1f6427d88660ee4787850d0bca151443c41af88660ee41af85e5027611ac87481af266e096c53485ea835f07bc27a84330772057c08585e50276173489e86210c3a1bcc35581a704be0fb40f5821d277d057e005800706b1042e21985e50706042c1f883ed000a151429f83b91e1e14340ef847102be18720d3c04d0a55042e219810b162a10cc085807527e210a42f2838302be43020b1ccc904923432085c4330216058c0d3827d035e001414393f10a7e218a13ec2f513b506be0d38163021610cc787827d235e223c43141a782c610cc432846b10ca460c26b83d482c7042c21985e500760d7c1dc8f0f069e1434235827d08de058c0ef84050af218bc096817109e1058e2db845b0742166c43184170c5a17c435b82f50f15042e21981af06c20db41b58163025e04c43a3831b0652069c08582db223e00ec1dc834f08d61adc37881de85b721948c184e70f75042e21987470bca04ec1f883ed000a15141dc8f0f03be11c41e484030c42187488f8bf304be1aac08585bc82c70dac21985e5254e0dd414383b91e1e09f40b183ed129615a420184b1229a0612143c433254e179416d41af886617940d792a7050e0b6e002804506de4fc41f88a810a8a12c427f84f10aae18ba143c1af08664a9c1ba8f0f0bca0e0c13e816307da15a48a0427d87724a9c235834f08b215c426c859b082e1a9c25841af8866179409781310e8e0dd40d7917d0af20fb213ac4330bca0dcc2ca8f0f000a4b8212dd16904860a1c31042038432086c08941d58432086c1d282a5022506662e485bb0ac1042e1a48a8b04b61abc2ca810b040608042ed85ab070a244c7af927302c9042e007860502161abc0afc6ab0bb5042e2d186050d3a0404007827d0692044c185861b0402042c2dc84f90dfe185c12d86111b06176c35686a503aa057c13a8aff16022a645698b03160a155416d819884eb121c00593f108a613e434e830b080e115c2c6850b0822061c171845504ea1484291904285c71ea44f14275890e0c2c6508b2313ce2b7458f82e3064a0cbc3e28275149110465858b1b162e157c208450b83de08f47c544878e121c143838b4888af28ac5178a33146a28c42af85810e0e1042229c1d718de301c640852f145d101e2438707080e114c0eb8a1288a7142c54f85591941101e22a845308ae2a9c20389388ab3157c2ac8aba8a1716342c08a16890f2af45648a19159e2b342af858103ae1c14208c4870d89057e3da87b702bd075628581d48217168c30282010215061631d86cd0cb1042e07e81010016040c0c2859b0f6a13b4208810b1ff1168e2d1841304b64aaa302c0fd0692080437d875b0b72166c0c2c15f043a06122f9c283100d16b60da82490b590d6e023835a825304a464c45eb91fa18822e8c4c3127d15f625e891888bf093c9b791130af901be22f806e8b7f147c27d41ab835615bc84645af870245da030c061017505661c181588b4f092464e87148b4b108412690ec8b1f1b442fd43f3a5e60fcc20281de887310e40ef44d18946134424841478b4e051a2c4c01525dd15f6014877e8af715f4017857a8afb15f47038025198515f601580290af9161e59481cd0b420ef22c1d3791c2115fe17c92bc8afb0084675457b8052008c66345678052389a2b1c0190e3515861ca860080cb023c0328e988abb4e5414a455b8a76077a2abc3810c7625222a3c6590cba145495d4525807613ac535803702e216840794505808a3f440b245018b061b9a1d7c0c724fd09fe2cc83ae84f709ec13f92c089970b2c8ef435b8ad2474426542df90c21a220edc1db06b50a7616f829c89ef12b46e242ff89ee0bfa27fc4331289113628c844c89fb00c48b344fb8032244217dc2fb0f1913de09a8f5c89eb179c2d544cb808e16fa159c38305651286022878e816b00ac05a405d8706017207bc5a101ed11d601793bc88df190c426445f81fe224201bc03709fd116e2f18fd288b3144c3e044138b463a0a1e5c03b0795104631d86ca880f11cc03280f887f72d8c08243d392ae0f4a1f1c6890d064b2c4ab859d078f143c0ef43ab8c0e08aa1d0c5990b3618921b9c5990b3618721b4c4670c490d562cc81df09aa11121a8c47508dd0cfe286847303bd0cde2858a74866b143c288868302b640e2198c2b705723c2218bc2cd0d090a361469032862b127c209430f8cfe0c3c7d584c51f7d0c3e26384c91f410c36124824d1f890bfe77982b71dfd0bb628f90b485c30cec47e82fe8587427c71742738b2e2702133c59b276909469308339059d07462ef81d122d508e665b81931a0d07461b481d1063e18ec364865705ee177c1c18381070a09441338239097a09cc1b28d4484e70bdc31d8113078e0cfc35386890d32170470042678bbe1aec35a85950a9617042e1856b0d3217e437582870c690946170846b1a6508e60e88239067a351211cc63b0d920da432b82f703a2002418f85df0d3a099c11f81e705da17e41438113078e1e2c195833f0472270c42c8713230e01b433081350c063f84051825104e60b0c466838711ad0b0e2c7872f0dc5094647688b511362294450858f03e609b412842398012003c31d86c90cae056c161823885db0bdc11f83850706) (ReplayFast.packedGroup 6 0x1abc2ed44398b2e00da219c63d0202011448390a0885b1abc34040718c8201c2214c4eb14d614940638036882f00ec0ef842d07920ee2208c65500d5101e233805a880b118c49744038c862bc2200c48125990f9e270810109250dde1bb83e72092107c81543e78846108480c43c78b220f1a1daccb907f234e21bfc3f924450dd667a909f1a990dce2cc81de86df119c30f435f81e6057209dc59f02750d6e1a187ec86b30934180434fa23646020bfc14d02fd0bc634082f10d110cfe194901e865f13ac0b241e188ca0782192c42b087105261a2814918410c7e126824b1c550c2e301824b062509d62dd82748607040487142f58c8204dc340800710c10b8e10b8082833b1b840ce42e18b9a0c7c12142818932124c31e8c9684fb19040a2936884bf11ac1e641e580ee0b9c1f7836703c9023e03b8041011e0cfc1dc425ba35604c20f2c08f01f64a841b28bfe835f0aec2d6418b85b617841f983f1084e0b9a0afc63d1291042e24a835b093101c62c584df06b61252002c5e50866042c002804510ca24ac8c184e7035e11c4038919b0e864302038c433000a460c26b84e710ca24ac0d7847103be12f403885e5080a0fb428f856d08fe1fcc3cb8bdd0bfd047600d801719510016219800500ea4b8452f8b1500e211dc08e413b8cf64342077c01b002e3292002c15f02161794219807108ee062c8f580ef000a12f409d838304b6462c0f283ed0b2240e48d285671df9096e21985e50a3e0fb40f2c071031612f40af80ef0276097c12d81e51c0a00ac5348ef284bf10cc08585e500e211dc0c591eb000a0ee4235918e84b70794014802f14d2386a0f2d249093e29a47108f571f0a3a4c0d8c249279d057e077801b1b3903be219810b0bca01c40c584bd02be06c429880ee8363006c6f3415f80e2042c0af8531210610cc08585e500e211dc0c591eb000a0ee428f83ed08d61484298850d02762ca43018383234a06bc27883070b6e166c1d0827d050217d42f883d5215243f447e825f03620cac58e850110b6141c360818682bf10cc08585e500e2062c25e813b01de057c70c813d1c8d062e0388477021610cc2f28f0f076a001401d8c6b25c20fc42b582750a99057e21985e502be4b841f6800507723c3c235850d00e2042c1ea8a69231600a40158f0c82bf01c423b810b0866057c2a685bb0b72164478786290769057e0388477021610cc2f283830b6e15ac1f880051e1e40e48d28f4f027a404a077d1d917361fcc36f87971d921892038c43300e24b8403a80ef02be006c6ea415f8866179403883ed25c200141dc846b1e1e01d4085838302be105c86085b70b9e062a0afc4330bca01c41f692e1000a0ee4787850d03ca057c077813b05b60dcc2fa81eb04223ccc72c80290b4e3eda0f2c43300e24b8400283b91e1e14342f283ed00ea24ac27381af05b6096a0afc43300e24b8400283b91e1e14342f283ed08d60b82038c0ef0216057c21985e502760794002807507ce0ee478785910a1a15342e1856f0ad215b417a83d50bfe29a4116807103da0a5c17184f1234e0c0c00d801d1af90c0e16b8e3b264e3e52171c2f500e207b414b85e50216079407780051e1e16442a6856d07ce17fc11685c308660ee428683d514d201d428f813b12560b8c00d830305ae38ec9bd8f128607387c9d08f5480e30bd42f2810b03ca03bc0028f0f0b2215342b683e70bfe08b42e18433077214341ea8a69070625242b480750276084403881e70cbe191449586790c4a0914171801b06063c14716802906010c0e0848e0f1cd238ea17ac1e5000a10cc03a85e505ea096e7d481eb18a6096a17ac1e5000a3c3c21985e5070618742e781ae85c7359c6da8d8d0f26369a0f2c1e501de41720f2c4330bca0fc41ac803b0802079413ac5b90b220f541da41e5886617941f8856b01de042c2a641af821610cc2f286210c3a09d440740ef8216057c21985e5027606bc18185410a760bd41bf83f103ca17243a382e3118614640c58b1510c603ba17ac433000a145c1dc84cf05ea0b9a181c4330bca0fb40af81af0926136426782db1fb241d20f2c43325c215042f283f102160b9c0f2846d03fa219a0d7c433254e06bc00292e10a82120427f42f58b76042c21985e508d611c41f886210c3a145c26f880e830f28d44f3818716350b9e2a0855a85c710cc2f283b9076a001426792e105ce0fc2170ca6907a90b6e20282da81df0b84312861d0c5a17d42f8825f06c20d8c07742e1901e1bec310836106c617d42f880ef81de07ba16dc40103bd06be21985e507723c3c26c848108b20fb20c5d0c1101e1bec310836524ed0476085854d0b2a0472085c2db035e00140af836f008a042c79a85571e71042e16d8433035e00149f8851f02be0dbc01d810b02760b846678d051a86338c0c58b1519690b860d7803b02be042c20482db086600149f8836f0bca0fc428f813b008e007c1708b150aae3b7472c8ddb03163dfa170c62f1ef6396c8358ed31f7206d415d81670f910b6e16d81af0076057c085840905c210cc00293f10bca0fc428f801f060a0b8c3178ee685c7057c08585571db90b860af810b035e011473f82db886606bc00293f10a3e007c24f8303260d0a1e15d93f4835f17941c1916b035d09f60ef84170b220fb20d7c43307723c3c28685e50276)) (q (ReplayFast.packedGroup 6 0x5c67f93c717da19d460841b38492000489182ab060606cc247867588324612128c2511c2209443578a691c5e19d471e46bb803a37ea33ac0530cea3b5c72f46758cea006c6b246758d66000415a87850cea398a359c01d00363582357c25100a6005c66846ad802e335a346cbed279909461288f1504a21a3453486ab9e0e0a247a1468d84a2014c346868f8d1e1a9600b8cfc8d1f000415b87808d1b094402981891e0d094602982510d1a1a3c00e90010cf23ada347c2510d1e014a34fc01b1b751a5633a90fc8d1f006c6db468d84a2014c00b8d208cff005c692467b802e006c6574677802e3432128c67704a119e607f89231a2919de0298001056a1e0233ac0ff095646cc15387c3026119ce00d8de28ce318f425582708cdf006c6554633802e006c65f425184a215bc5348fca8adf014c00b81891a3509ce00b856e84a309cc1288a691f91094615c825114d23d5a139c0530c6609cc0c48d188c670ae4128827300a6062467f456f803606246564273802e014a128c1b50a664cca120c2b70f09014e029864108e209ca029c0530ade07c4319827304820942319c6330cde09cc73290a10a3e18cc2b780531cce14e473042738c6609cc708466f8c66398a2b7c63304a215bc31e8e628b471e1c3cd92328a8f08fc3c2427380a618cc7348e3c84a318cc72f42418c86138408080450e16150c1af814d024e09042ef86430d92094413941278202190c3858543008a13841af84950b46049a128c2510a8d09ce3218272824f049c0b9824fa2e207b205ac24f00562fa405a87df0366426c88183028caf18c40984655907e34c2324c72b12f202fa323c02b03623aea319d3a100a518c60f690cb03dd16be14f81ec8a370aec51344db9dba353c9158f408853096410143e78c7a47842559125054e068c4a0435b8a360d7a041d1430a3629dc8e8815d06b60f9a029c3d70702136c02380530c8616bc26f88390bb6020c2148a69228516be02985af0702190c30cd1331cbd16be1c0864322663ff431483810c8644cc29e85ae8c2b00a48f745afa0e63cf483b850b222e4e0a268c2b927e9020e321804718824bd4085844b102203fc64b808280a7136c1eb807100a50db62998c110fc642ec4218a4280e3011c26f92f506e229a403884d107a901c63208381008e176c03880ff09be4bd41b8805106da185430c86810e52082a1b6c44b10220db2219c4190e39014e02984db1c7a10cc5348cd0886716bc2198e628b5f012c02385830a2d156e2dc844a80a7014c26d80210052156c2198a6919e9156e0108a691a9d014e390881f09b616bc2ad900520063ff40af80531ffd16be800855b808e145a207c49b081d136e717855b09b60e040cd8fc289b7156c32084711e0e00a426d455b8ab6190c1eb83810b5e007c01480211e0e344c27081010e1600442a1842f1f8e0dec7e1840b00f116be39187e70c863f0c2b78fc50e7616bc6d483f7047e291c7e3455b8ab600a478384331f8d183e3f28f5689b71c8c3f384db1ead156e390881f1f963f247e3863d1f8615bc0298fc489b73f2c6088419230a183a139c70b060643e413986b4882f0ae435884171fad09f6002827c8973077425c442f8b72156a1b6c64109b50bd626f82f48293167c0a4427b86da09ea17cc2f9085d13fe02391f48853128c27f43f381fa10a2194c5e107e5067e194819e889b16e422645c78b22171a317c6411215153e31e854e880315a4200415f870a057a314c3851ef9119607e893287a712041e9427f88ca09fa1e8c05d07a104a6190812881ef11a407b43358b720cd2128c2eb04a112e607e84b88c43011c4934125802e049230dc53323a90676299819c8c2f20041fd461198221c043f1824521761572307cf071c5e0d747e5444397da3682147c4430a95051e3e990a30eae051a12fc25f1d460f320fbc1f7051d036e5bc8b7d0f7d035606d80d48c1b170428988628c0f36dc8558d20885310a468a4605907233a22fac381175917c62b884b284cf1acc13386ba8bd707cc11345cfa5e2099c35345af88420f722d6c6430e1613842a1855b048115f68d9857d1009037e06f849486d3178c3758369106d117e210845e8b4f0e1441c45a38076190c38584e102e2166c2a180f28b37138401b44a98c8612a22cbc5990b5d16560da93308b030b243fd457988ce111a0c8c1910f2e4ba22b7c381129115b624f8ece8acf130c3bb45619ec200147b3425b893611e412d455f893624b22adc03b09ae05e41af45599cca39849808e3c8aaf00ac2d34555804a055a2a7c4cf2651136e26d8c970921153601d81588a7f12ac0e842eda366201425e82ec865f17dc16580430dca29ac19785a1256514f632184708a4b14b48ea446da3aa11b48c5441588da105228bd2bf240a0c02229c4e308a512a629e84a88a170ae401492248a0f047c3d84501a136428c37585e3006643543f482ab048a1fec8e7862489a319042e085b90a9e134227fc64109a21a4c3ba44f58b2a0bc2273c7f5230109d626f86410b16122424a8905256a00ec13a4487a16e3682219c4e1086511c602284e10e160404483446f8342044c895914a88db1064909445b8986436a22bc4eb008a09dc8a1851d0d09114e320838502022a1c165813708a61a2222ac821006e0d0c167829f03524c6a229c595256a) (ReplayFast.packedGroup 6 0x2c4093812d0315052e12493a6825b005c00d812d0a9a052c3c98d00824f02c40148071000a049c094c7210f0e085c34583591f31049e0da812900e2001416f80b1026a0b4c1318307002e006c0938163007605646db41638cee058c15d8a4e824f04d4169830705720994093875b039a317c0e58ad715be16e414083630cc6201434b8ada84cb01c403a8a1b039a317c21892e507e904a61ce8071000a0b7c058813505a6098c25e84cf09b22ca4793826500760ec41d9812904e60ae410b8275029504a60da812906ce46c428f937b07160aec15c867684e73dac7a88561057609243708a5c84cb0b7c058813500e2056400282d3097a2ca4094812d00360e740c5c18b1ea2146c2b0418b8052142c39082970f0e07b410884751ead04b66cb87931b3104a601481b5024e006c9fc84d1050e1e6c6b88f98824f0c1c6d18a1a821704a431840b194d201c400280b1031200a408585e123c24202085c359211102c616f8071000a011c53490e70df204b420480b1228631042e0844d0832042c13285e123c23e12085c13514d210240238587060e06d4093873d048a452c99282d106c245cc9bd851f163a198c51940b18216002c534812d00e2011c20490e7097a133c246818b04ca049c058841906ce46c2132cd0906323d92085ca69025a01c400282df008e102413283bb2286042c30b85130baa18f4249851f071e4dec7c585fd0bf208f42d44265808e01c40ac8a69025a102425e80b104ca178410b8f6484cb29a409691e11ed204d415c84da816312f409a8a69025a01c400282df008e10242c38307005206d4093938109a24fd438c84190f9a0aac8888c892322083c1df846b0b8609140588265091e16ac24583ec84cb099431e91e10bc2208c36d93a509360e6c50380811bbd04b609a8a69008e01c407f8159025a0eec8a19127090104b609a80ff07ce011c038815914d2001425e84cf08aa117c13984a50baa120c492812d025e086419f81e7233e17ec7c544a58702176c2f08f8a84e707c41398047024e134420c8c89232211ac1f6848f8bc24022240c1830c19117e29d848110c511562bf911e87934f6483e42df980601c616f805300e20f2432084711e510f261e48053209901c602980710f263fa20a7c64322d643f43b984ab23661aa409140f3829e03ca20bc01d003635ea201c017003632ca1e4c0531fd20a2403843198052047c18087b105ff09142ae407185fe014c18c8faf00a601c482642ff85fe0f24029831b82be411a17fc053063613847d78a6905fd0c6e18d83c885ff011c17f8c408793014c825431b80a63ebc0298a69079212f47948f7506363fa21e4c0471882450c97a88110a9d0c6e0c484d08633190c0298fa485eb00ac0ab42df80a6394a09cc1392309085e0148e708273106409c41e18bce190c2d541af808a01e40084127a7ea481439e40b5803a3a22041c01d1d51014e05a8127010614f4029862901de0474139867b002e19bc22f8d4c816b02d426f80830c860f5c1c0803b079618bc1dd92f5077a20e407f821705c647340f082f509760b7c329864f05de1ada093c3d7010602d409381af0812014a17fd2f50ab6450a0d7c3d7010602d409384df00a60e04402819b123d052e00b8cfe824f137c321838100760f2c31783bb25ea0ef441c80ff1e56085c17191cd03c20bd425d82df0c9e1adc896831b0632250a05ac0830c86014c23b81270076052c17f801d1bee3af45348e9f1d1606bc77a8e770b5a1c2c8d6851f016a3aea0d7cdf7049206bc90085b285ff052c093808300a629a400e82ff0a7a3a146fa82891e0d0bfe0298083024e29a40a5862905fd0e2e50f838b14390bfe00e8dfb0d7e0bfc7758ead08be3a6a17fc2ff04ea3a2217fc28906da3aa20a5c05302961a54339414b8296049c2b78a69010618a407f867908aa098c73182d31e2a3e5c1249003057628240da8f628297049c0a580ff126234520a5c1270ade29a416980830cf2398c07f845500a619e40a582ff04ea3d6a0a5c00102963c1c0fdc24903f5052e31484a901fe012c00081b50792100c3ca879b229e1db471a851f24ae12f426784d902960ad41b68416880735c487a8fd6879306d425480ff00760ae424792570806150c25281df07920edc50e84630716287a247c2b9000212f433544559652317c92b436d88424fca093c0530812020c32183810c32020c0298189024e0db433b8017031200040b193cf1a450db607f836d0d1e062400b86b104e90db60c480170002346467f8f07057206d494093330f56147c8a7939924ad09d600087808107014c23b808309be19042388275007618bc1de80ff083229a422a86b300f600746fb836d1c051156041827500a629a432084df00760ef420c862f01fe11c400e801b08aa3a7c75f8e8b04921c0222ac0ff0c8211dc1b68eaf1d3a3a1c774845f00fe3bb21b6c36d1ae639cc7448ed71d2909d6029840907ae020c07f827484a3456c11687848107014c12884550ade020c35d44558106014c12884e108122014356408380a60944041848f14d20e0402281010022138400e845503663ada2b7ca6909c2166c32a8820891f29a41c0804502020044270801d08aa3a92041c251008a0404270848f01060dc2247c05304a213842478017081220140d98d22891f014c12886770ade))) (q (q (ReplayFast.packedGroup 6 0x450c8e88519085a1242032c0530c820e0402880410bb618bc07f816b0832137c15791e709ca0f2c1bc806526d217a403884a70da6124432e83a30a3e0a5c1f087e30fce42ec39280af01824cf48ea81f721323c5a060c3e10fce1c943f190bb0fbe426c01791d50e1e006c9198db8815f190402884df23ce13941e5816b06f24da40388419094e124428f83e117da29a49e38f9680e30bc4060869a80cb014c534805102d60f2c1bc8641070201042ed862f01fe002c26f92f509ca177c171837b0aea101417891f70dde019417091c719220c5a032cc8d03da0b349cb405583260152029c06500a640041c0863d12923ff2029c06500e2014c057805123ce12f42208f4d056e448c87082450f563cf439f91b8815f023c029c06500a63c1c02891e7097a11040208fc905724a043d5882b2246456c122822d0e5a19b40f586df0bba3ea4311407180a601941c0863d129201c479e808f856a023a038c3810c7a25240288f071f92479c25e844100820ae48ad9123045a091439686df0c463ea40f5406580e23c540388fff00e202bc0329081049600bc92387870e42014423b801d003636dc9ad8a5a80cb02bc038812921de00740328ebc8253092c92387490f05049e0399390815f014c0388f96815709ec130407180e23cfc0388f4300a64c04783407180a601c483e83311f8a023e017825080e301c4029909f1f920ae45dc8fc680e3014c038808f213e3d5c7e192810f5a21040558faf1f961b845e540ab81620142038c071011f427c7e4407185722ee41c08a6f1f85019602880ff14b61a52029c05300a229ec0328077086a0d5c15780b11912175426c808f0a760fbc22c8577274a421a032c05114f6014c7ff805114f6014c79f805114f6014c0208071015e415c7c690910c4218442998419015631046448ded099e13640398064815f014453d8053015e35342839280815f010410e929711bd01c60288a7b0702190c0389133210d01c60288a7b07022bcc0a78a6921123b8c0578d5480a701c40298ef680e3014c7b1805300e102c62f0835680e329a47c38d070572062401192be80a702c409380711e2a3d0c0288f291e8a18442998a6908323a046208c89048a133c74c8052824f02c40388643070244cc79e40b180a2010421a82af099e136404785c314d20792038c05100e202c40938ff1202a14cc534867f1a4a008c18091d5048a10648a58c41191220d42678e98824f01440208a690312145c0118d508163014403880410162049c7f486e10a661a8c5348845023e3482093c05100e2010480280b185720a5499787b1023e354c0ce8d36815736843f187e70ed642ec3a8407194d2190c1c091331ffa4f1c08f8d4a80a720d48a5405180e2001402980510202011431780b100e2011408080aa80a301c40288053000a049c7198e151c8239a400e8017003637fc66a8d6b01fe1532093c1290c82137c03881271b860c1c002805104c6014c09c8e291c1200bc84c824b0f2a282c531909b028104e6029805105863842094c05300a201c400280b18ab238ba028c0531c7a014c038800503c20144730805314d202c4023858702523844038800503c2011c87386f900a603bc09c413fa3c2398a09cc3071cca1b849408139027e28da09cc6e10e5904a603881e11ccd02c6731804700e2439c0ac91e1016231048a183e90a9d02c631e80711e6e01d4267848d090a0d9c9d291b1033e109c142405380e20e0402980b10252190423885db0bc23be2058c071000a02c4131805305be11dc1ce83070252198426f864108e2049c09c8f011e2e092484c8a6314160b543ca81bd0376426c266866710060b743dc82bc8273190423884df024e1984038800504c611dc1ce8f0700560924891830114c6282c15582ad003a005c0de8685099a200c3b2816912ce1c4c17e851d100a1a6a094c0b100e20514080804502b204a409c8f9b0d3e4e8209cc2df01620514094804500e204040ac8005029200ac124814b027208ac6dc879b246e191c806414b82520b7c80241499f3204e47ce4129828a0b7c058814902523f220a4c071000a0a247e581391f89051605880530d563c52096c02b03f504a60d993a08163014c0388005025203fc0808a69251602c2094c04700a601c40028159015629a408e80b19e7e47bc1ac40ab89c207748c285b114d20f54218835a80a70b7c03883810162190402880530156176c2f08f648157190423b83810156176c2f08e951eb2007473440ab825a052c7ab4053826a02c426f8641024e01c400282df00a2098c18381b500a6162c24a853b04fa07f495382e708e602aa060c3630df9014e09a84df0c82049c330830700e2001402984770702001c07f9367077a176c0a2871307d228bc248845d0aea15cc0a48b1d018214d40c340ab941628a4055891c824f43e40e583430d11014632084df00e20014023805106e24d9c97a8a69089a0f52058c0b1024e00a40388005025203fc0b1900f1f363af400e93d882c700a40c5801d02c5062e3c98eac825302c40938071000a04a48078f9b21de1a7c2a6867e825300a403880050252058e73483591fad04a6038801700361e4c68c854d1b5d049e0588071000a11dc09380ff005204a400e801b0812058c75c805d1aed058e15c816300ba29fc6ba416385123a9a093c39d00e2) (ReplayFast.packedGroup 6 0x43f413293cf20e6091421343ab80660eaa213c83706d24cda20bc01b25f10bc6375863f06d2189442884470b320bc220ad0991cc1103612e81c3019d10169d88b1087570adc3d384c30182126c417929e8753009400b93d88323092c297909903220eaa132c033083a168c3ea8bed04ca0ea21fdc033018217421f8c01b27b107f601984230b460c2c3ea81fc87df397c3c98f4087db0e4408643e98056009466943e7a60233521edc02b004a3362128c03304a10a2e1458222879718fc2db85450dda2c9a1dec3a10d0d0ede019802f13ad0ece01580251999039e07393c686b707bc0f6822d04220422166c03505990856028821485c700c41ad428580260b8a0a4c1c305090196032814885c300c417043b1806a4c8a1d1c385221901963728064872f0144688438f87ae014a08dc05102350df61c99180821b0df41cb810c871b00741ab419f805a4c3406e819e871701e4875437b8c56184c8c843798002061e0c3931080cf399c2c180671ca5077608081dc86b71324862928086af107c01681bc869b13142618f3086632fb43fb872126a236b210bc41f005a085a192ce91148d0c661c185e50bb50c5e211930c861700b41ac4303804e330a0a0c14105ff14b45f687f7082a0f820cec76b217606720e6c63d039a3f6217ec04305cd067686b853123b2067414a42e380420b8a0cec19d031d0b9e07e815884b7476c12d91d885c7037402b42e18052008c66542df8366114a075c0eb25810b7629781d109360ffc23e83f70fe64fac52342d5893607442b6418b83a212b425781690a8a062a169c3c514190b462a888c0859f15ac2a442cd81d24c0a161c3830aa50af62988e8085770f1469b4287854a1972142c2c504ae0d32140c03902b104de080813684fb011c1fd828b233d09ee2998da10ede437213bd1d1080909d6010835884e7092c012830082c30b2c0b042678a2a1a02132c389253102961fc80a4842f48b434891d483670e1408081b283fb0e441d441fb821a1c8c1c4934882c3010c26581610afe07d20fbc63d0946134a0f2c5df0c86495c24b85cf04ce15cc8ce41e187ee10641f741dd89c617dc09b8913099507361ed84988397130c23d87f10fe6428c3f08c0e838b1c8c3eb84c326220e3492441bda5460e2491141bb870606ce03b90ac835b127c496413789c604da0cfc7d101650676155890c831701dc19293f0828f00cc15a9209098a051a0c3d0e5125905a62f08077064a0b6c1f841498dca295427582cb10e905160818ff280a705140298f62828b014c7ba8053029205140b483f91f1214b46d0816b964a1f8c11690bb220d05a61c08cf31f01058e1538656828b014c0a2814902c6014408d803b1b3a15441838f8914b614b47108a7f0b4a0924144879305563e0c5328f8710ee3bda0b1c05102360e046ce8a5b1c420a249ab8f8682bb0e040cd414980a205220a7c0511ba9052e00d84868293014c7bc414594d2014c7ab41418f361ec417f822a80cf14b4236406594aa3ed4165806704ed014e02980651fd104e624f813280cb01940298381027204f40a0904d27623ca41f98ecb093e411c8ed819b209d050601d82b726020a24870923d0f5609144158e53208e412422085dd0cd904e60298faf00764cba032c05300a240fa029c04b07020194029814123ce12f409c852f020647ec1fc86068283014c03281391ffe29a4081852f00960e043038f971b423a5c3f3413980a60322057c00b01d208fc06b844f013210340d64053815e019402980510702046c52d906114de375483283f90d1a4f1a094d3d51e6901960328129007629a49c589851f2e4e7471e412980ca03260288ff281831ecc3c480c080cb0194057c03b015d03069fd80be816f06a441d40af9cea4e2a032c38100a229a403280af00a61df483040af87020144029819b0aa2014482f906504c60c1c185853314c901960288e59070200ec028811b002229a4029806500a2418415390631f6e3b4400e82f480cb035c03c4053a0ba014602984e100a20abc05780650182412a032c065015e02dc8254065816e014402984e10082040431780c900c902de02984e1055e0142057c0b7015e0f5c0609000815f0f5c05b80c1015d02de05b9001016e02be028805309c20104080862f015e479c83d9301210102de028805309c20104080862f015e07c41eb806580ca18f4850849509124ad41db81c509420c0c0bb8063016e0b3a057c0af1f2e01440298101015e296c7e390a11b52147c22193c6815f0f5c05780c980a6040402880410702004402984e106e2310408080510082031c064815d00ce0412060c06500a604042708051008218f485084950b8e4ad2057c0530202138402880411882450c21f85c123a2209a038c0170cdd019629e805380a2010402984df0c8213940b591e7077602bc9b480650a3201c2032c05100a6137c15780af0c820e0402085db23ce17a41dd84e502d64da4386851900ca3dd431780ff08ee1b4c25391430cba124453483a3052e147c0608f931e223fb4017841727b103067d780c11cf63cb46c5819304960eaa060c41713b902be0298641070201442ed85df09be0abc03291e7015e3fac794905114d2427c7d8406580a2010402984df0776479c0b5864100ca02bc9b48519228502be320838100a201042ed84df0776)) (q (ReplayFast.packedGroup 6 0x43f4116825b0a5a08a4592879b0fee0e4c23e428382e23eb212dc001200a056c12480011f1105ae081877321fa0a0c0b541918bba18e437b91b90c3e119c2da805b0cb1056e81f811d054e06447f4810302b50646000904e82b74f1c9d8876d04b63dd208ed0610322056c08e907501ae0a5c80082518a5a0a4c86c87b117da0e4c02f415b820604740d2800120a608fc06b8461192a0a5c1088fef05261eac3d6909b0f2e43d472b8a5b203a00cc4128ed5017e3b5c155905520b23cbc0ad9085022506460009071032200048098f8f049310149e3852f0726172a0d2c2a322c1056e03987ff007a070c0d285d702b6059436c817503fb13a41ca85fe836314cc59241918002416a0b5c1f103f90476800819120c204746f183f9036214b40b5805e8363000481e80531abe00940d7d3f9278d047680e8dd100a6006c08e8d3c833f00ac1d980531c910646830904b1bc6000420b83f90fce017c841418b95b2448205ec3331e6e056458a80bd103905ee1ad8e40809f00cc02785a280e340040968e62800300046018070827b147c09b410981fe12ac3ae407180e207c4000864302120e1441c813d024501c60848071000207c43218385107204f480040718002190c1c2883903e204f40389080827b03fc2558805054e196c138817b15cd04260008051021204f429f9028827b0004091c0512059042600081090a7e412c132907a82130004321907501fe0e140f884ab21fa1dcc153812304e20c9c1ad90ab1cbd01c615b8250800301c40008ffd02ba07c42139000818f005c9d08e4280e300047ef807102120f5c00081f104ca3ffc80080c701e504260008071027a0422063c0c7084d04f6800818b1fd1042600080f3a00203cc71e40fd8846067a079c2a706b5031e37588390c7e43f43b982a70d920744353823d0cb212bc14785f280e33ff4000c109000207c407e8071027a046c52d906920d6396c87e82b70ea901c607e8109018e0e3c00081f100e203cc213906f0aaa351a079c38f20d246b4079413d884e418207ec0c7021203f40848001018e05747c8838f01e7375c6a19067004a0fc2063c0f302120004063811b14b607c482e8427027903ce0008109018e046c0798f771b92014c8228d3500361552079c1f1018e03cc2138001027b04b472e40f380024172063c001021205746e1904080e3006c00b8cb480030424079838f03e2046c0388a5b01fa00040638461084e084409e855719ad04f62308211047e046c52d80250482155c73740c781fa046c52d838f027a03f408e8001871e07c40008017018e08fc21382411ab9031e1c7811b14b6031a09eccd30512356207ec38f02ba046c52d80c707d24eea063c001002e355c0d88cd280e30424079838f03e2031c07e842700e2353c08ec025277503f6079810902360e3c03893bb004a355c68491ad03223552038c98500e1031e08480f302ba03f47c880c7071e023c08e802519ed031e08d80c70be903f6084815d01e60e3c07e8f3d07ca39a412480ee823b023c08e8d910e4229c42d18efa81fb0f5c08d8381035d03ce084813d000a03cc08d82251eee03f42a68dc3067903f6002822502363ddc17783af003603f40158e17260238521d7cd6305123652177c2250bce0e04a05413d8212014c079811b027a296c71882ef002e0eba09ec053080638c47ba813d19e2155479843afa09a0bd47348e0c867b07c42bd80fd002e1a941448cc285df34fc1448ccc81fb1c843c385a31e961f2c70a40f382120e0407e8045002203cc52d807500a60ecc177904d0512055c00b8ccc85df03f431f8a6b09d6115c25c82c9075d06a611a81ea81e704241c080fd008a004419e8f77000a0f4407983f3085e06a414b82a721020adc93c87ab0f5a426c3cb9239082903ce07e8f7701e60bbc6f282f502ae009465243d18212011407e833d1eee0e04008801b07a20fcc21781a9054e420417a8e6287a3006c07e833d000a3ddc07983d105ea055c01283e687a3006c1ed83c88797426483e433d80a6100c1c080fd008a004419e80c7209a055c98080251a7646b469e40c794d613ac06384b8867b014c20183b30e421e1c7188e530f9641320d4c17101fa06a4097812b0aea2e0a177c633051203ba079c15d008a03f47bb85e7070218fc27591a50796115c07984b8856b03f4153927104e107f617c8222821307c408481fd084e0f420fec1fd204218fc0fe81090bbe07c41e890fd0ee60a9c36481d1045a08f432c849b095a17cc17d86ef0d4e1ad428f82ef067a11f423287f30ff20f4c3cb87b30ff6434c14a82b51e410f460fe902c857f0afc216433387a22c5440e9163066510b631f8c2883fb04240f881fd084e00cc840842d056e151a216d08120c219cc0e244278c761dcc15386c903a2196425681f905f507f6084842d052e0a9c14f803320c207f42138673042207ac3909225045a1e6c2f541fd8c7e00cc11f8ed70f0a3d0415581fd185241ea0fec10304ca07f482581bb1cc510b631f80330bbe07c40f681ef01ae084411e84270d92074432c84ad05f617cc37786a70d6a147c177833d1b4a119412592fd0ff6417c9688f3e884f00cc3398de307e21c54280907a821340a483a82a70c76042483b83ab20b9042682e810321fa08b43b982110212397c2139047044a06ec79e44278066) (q (ReplayFast.packedGroup 6 0x127c924841902860e6a071c02500a2000420487210e461e1c3f380e3022e01441c08109021e0adc0ff824b20ce29bc836410f80a20e048358a6f20dd042602883810336410483383dd024204a2071c051235a418206dc0570016000420480db004a000420480e327b240aa071c001081200941c1883902ae40ba06dc02501c611dc000902d01b640a2071c0250e421ec43cd800101c60424086d099205504261c2883921c240ba071d023204a036e0e88325011720cc2f840578016015c6db8025000210246e0808b000a036c9ec8d8081b7379c002802501b6127c39183010ff2092c8ed8d9e81b7001402893d91bb1022e0008d7f0002102406d8de700a2009404582731b9d036e0288381004a036c6ee849f1bd649242ee84bd1be246948f38df305ea35ba06dc051004a372c045d2bf25de4a2418082b1055a0a6c13582330f3e036c040c49f09cd015e00580010812020402b8fdf00a2009400087230fce022c75a8ebf03223aca045d005004a01447f9849f09ce3fa2040c0010812015c7ef80011d6e40140028051010209cc7fb4081804a1c8c3fc8005093e476c1398f6680b3092c91d4057804a0422005c057196e015c00580591a420004204803307e200cc390879b070a02046838e6903264a2418092ef21ea13ec8788231045e091c14c81d70b0a07043bd8b610f79020667381570c09002e02c8033000210240058057010232bc95f93d9056e32ec65c807f197d020620b87e71a6e0fe46a993cd1a0d015e0058001081202046db83c5006600046e58d7f037a0434390928906024bbc20d87b104d60a6c14a823303e61e8c071805681030f140058059000210243e384770066105c57287e70f9a12f47f483f91b4202041cd851f09361244320863d2022132478c408187f23684207839a8017002c1388d2080170004204800b0f8e36da005c001081201643e383c5006606c457284191d6e3d8c00590010c7a0202005c0330e42002c2d1808b0b7e0fd2045c5e10bca401a040c4bd0b7e126202cc08b1a8200040458059010232dc0008ce5093e00cc204841724921f34087814707360e7c9108d36828f0fdc1fc83251a79043e69c83b503c102066908cb7044a339424f80330812105c38d871924921fe43e6874d0e6e12fc26092e30a3e02041e083891a0e0c040c98521022a021487881db0fd5020697f839b08320202045c08b021d045e1fc903e821f09c47f941098002031e20493ba811700042048059018e022c084817b1b6d04261e280331aee3acc20b83f915ca1f9c3e681090735022e1e280330812043c24f808b243e06c43fc87cd25c60e6c1fb83d91b9a0c946e8408b878a127c3bb84bf028e1a7401984170e3606c43fc87cd0e9a4b8c1cd8e2307ee0f641fe811701160c040c9880d21e1045e634832518e5043e6bf83c50066105c0d88ae50ff21f9c3e6810908fa0e6c1fb83d91d9a0c94767410988f20e4c1ef82d51d99031e00087c71d6e055403b80c1a74238f2040c3f712a501660608ff30182000420481091a8237541e28033082e096c3e687210f62422c399829506024a240f9805900ae043c040839a818309c408b80330002102475b849f018e030420b87f902f64b8c693852d1a3d05ee24f83c5082e06c43fc87cd25c60e6c1ec8fe8818f127c00084091a420f140aa856700ee0d6c1d480c702f60acc722415582aa36da138c00108121f1a09ccd070272354a0f0c1bd073e0e6a0c8c3f900bd055624f8417126a00cc39187cd078a06c40f0839a822f0a5c0008409022e096c7f94117806610240aa87230e361fe43a68eb7093e045c7b1819323b636f20aac40904b504260008ed0818336cc2738dbc811f1d348614071821209c4147833e800301c400080c1011e0a3c800408f818201c434a900080e300040608155051e023c07f8385215601c20aac0c100a2055434a902c82ab03040aa86951e8219cc734415581821a54047803302aa030400081910ce6055c840429383d6314c8de8068851f069415391b304e2035c87b4191826e2a1c27184392569055604780c101fe14dc02880010322069405e88fb02aa0fbc138c4ab054e174a0c8c0c10d2a023c07f853700e105ae1c292c2811f07c40608671200207c4060867102d6023c7a0416b83e20304338819101fe01441c287ff02d6093c14b902d0ce6096e01992ee8363005c1e292fe832303040f8867100e1062e0c58fac82d70a7c17c81ec82b716e42c884f4823b064418440c181823fcc060811d0706056c03b882d011e3cca0adc0c102b60a9c1ad8e5882b7030483040f38036005c65840c182b6047408180c102d614dc079416b854e05ac06b8ffc8183040c0ad82a721fa047411280c1016e14dc1ad8e1081830474112810302b60a9c00081f104b605ac06b8159003e0d6c0d88e131eee3d2406087d719ee116c78f41b1854e1dcc87e863909ee06c4138425b8206056c153811d000207c40dd816b00ea0b9c06b804504b60d6c727835b1cd60fec2ea83aa84b70a9c3b990fd0c7213dc15a81b185f6189a05bc383016d056e800811d044a3d040d8810302b2011405e83830ffe056a0d8c2251e82040c0dd86732742398a0adc12d1cbd047612d811d21fa056c11f905c82b7047412d90fd045a056c1478dd507f206c47bc428f8002419412dc15b023a) (ReplayFast.packedGroup 6 0x9407580351dae39fa075c03b009f00040128eb6806b00940008ed8804b050c0008035004a049c027846100a607c420481c101ae0a841528297073a49ac1b280eb033e4bba0a1c127009e11841088001006a014c012840900a208cc52d85571c710096027803500a601440e0800103e2049c06b8155052e050c0c080250b1106066a082511aa5050e028800108123fcc6909005093e00942734127806a014c005404f9ffa00d40298d4b004a08c201ac035203200cc02781b1047e087c1208035209a013c10f8033036208fc0e0803500021e14155822301ae0a841528181024207f4093814283fb18e42ee86f70d061a24349865103f9060602781b1043e000401980d7052e102497741439daa050a0aac1550301088e76b8f28843f00d47f441f9868244aa0d8c035208d050e01a81431ca902be74782352766048201ac1c1009e00d40f880af0362060481441b1815e07040278035000207c481481558bc61b240e880d7047e055431485ff0ae20a9415084b3024216e4379854b0d4d06062ef86c901ae118411f81810bf60a8414541818bbe1b24230823f081617ec10f8634818308d48678260815f02bc06041558bc61b2406b8461047e17ec150862d044503067ef80c1071a38f2060c1c1009e060400081b11ff900d60aa80c1006a04b472641558182013c03981c10002055407481f9205105560e0800103e240a406b8461054a0a840aa926a83f3278406b41b181ae08fc1528126818300d4057c033003a4eea01ac0351fbd020611282cc806b00d400e8033200a02047f940358302013c0008035003a030201ac385044a03a401a80af1fea097c2084181809e070400e800103e24e847fe80d708c20a94150926b1c7a05561b280ea811f107c3eb87e712ba1a441f0404f8076013c7ef405786124ecc0aa404f80763fa401d805703620fe40278ffe80af070400582490bba00040198db7030218ec36481d10936015c0fc8297011e3d8a0c0c001022e36dc1fc8033200a06047b1424980763ff2123c39714b508961c282248467040c7f34231802a4eea112c10103c300f485341c18382000483a80d708c208fc17982a9064207840f98edd0286398a0ffc11b14b507ce039931e83c3035c00084610b9a07c493540af815e42aa0ebc5df2505070601d90008033064c00c83df21be0214291822f04f106c61328db8817b005400c8cb080bb017405e415d82ba000448a93d8832f1bbc61641818e321f849e640f98b92060205ecf37017a2074230823f0bc2296c1a880f8832300cc0158df882f700ac0128cc082d7337c0098d7882bb00cc695415784ba327a047c08f0ac505560898309219d053e19d8120828700749d0413d95da04f2075c07301d504f61bb83ac81d7044c11a80ea8243044c11a90ce821b00ec000810d022f006c00e8d76821b002c01d810d022e00ec7f98033001600ec9d081210206071429b8e44824300cc39085a3007640041598ffe822f3f7408193a10a6e38da086c03b000204346de8d771b6a36c46d9803301010436000803b021a00ec97c87e71fe63fa40c89004821b3f947588fdd01923f6a084c49f07fd00ee005810900a6000408d85370076370c086801b003a1acc1448d84821b370c08d80050a6e4e8473093011cc900ee005810900a6046c29b8005000200ec09686b2807700ec08d80511cd24e8471084151cce3964708819d0f31042608b810900361f1a084cdc10212002c0908143003639a40008f71278e04343b690e11d8a3c74817813d21b9050e1c288390c86006c0008f71278e1d3c816902902863b140e881930936065c0fc412180160424090802b027240b481490212032051e16e8f70821b1eb43cb810c828740b436490288273408408185371c9904861f8902b0036178c000902d205218ec0ab86c903a2015c81741098212045e6e08033000204e49dd41098212006c3e3800b2062006c73480011d8a3c740808f7104f60482084c0010212045c09cc01d1afd045e3e381168253040c29b4117800236fc6e38d79093e4f4c6cd41098036045c084410f87f2043a08bc1030016045c3e38121a742393429b9018822f00041fc8249021e105c3f3805f1f11043e81880591d8904263e3902080af05ac02b40e38e421e6c39188470a5a10cc29240d3800a010421a882901a60d1c2f740db80ee0fd202bc4250dd615a420082670965002e02b8d2101b6015c0058d2d01c6370c0028d4d26023542071c0e31a9e34dc6a582dd1a0d038e0288d4081b7015c69080010016015c69680510812036c00280e3196a32ec11293a1049632a4652843514d648f465f40e38002339402881391a81036e00580571a5a32dc02880011a82354c69b8ce501930fe402cc49f069e017a02bc00b0002102402b8fdf00b200140128f2480b3015c6db800b00ae3f7c06480250002102439187e71fd236842978f6280af015c000840901b601646e18005004a1c843c386490791016601280010812038c39187f90e421e6c3c3814f0212043c0ae8de100b23792087d0991bd104260008381235a20e499a8def08f60bd425e91e71ad9038e000840901c6042401287210f36043c0ab83ca821f0e040cd9047004a0fe4911841914d60fc47348f46821300940008409070246b441c87210f0e000432487230f9a416477783f92446))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc033406f83ea141202dc21b0bbe080c184858e809b398c037805b009a29a42ee815f01c60a5c15281390406064404b8cd11bf6399472c8e3d1c22059c0754097812e4692075c4c70299038e03780e301d6057c02d804d14d239346688dfb1cca396424f84c3032503ae10d811d03dd038e037821b04b20c240f7806f04b2080c1528e6280df01bc071820904aa314c0f681130542398a071c06f18a607ac41f8237022501be02d804d14d23ef412c819104120aac1638345237207b420c8297081248947268e4509fa382202dc0b90302177409f8a6901d608fc0f3825906c2449c0ab85dd00b6187c1a2813a80b70134893815701d6079c0788a69047e03bc12c819100de18ac2da805b02aa0d148dc8419033a067c7258e5101c639220cfc0ef16964a8a0cec0cb086e191432f84ad095e077a0aac0eb224e055c0f3823f04b20d84534813b841e001c0c540f184b2177416386f7041e46e430f8007080e0ef4343833709dd03ae87e8e628173449c18480eb03d50136731804d00de29a400281171dca3ef42048066809b011c90880050bba16ac028838100de29a4026810522962f548c8843d0276187c07880b9106609dc5ec91430cfa13c409c8645054a3892078ca692322011c028823d03ce03f42da81a1080e191432f91d107aa085205cc04d0bba01bc8a585ab14d2011c5ea9191087a17fc05c83710cfa17742ff85ab00a20e040aa81ef09e249a432685c10db102e6023804d22962f542ee85ab00de29a41ea85c103de1934078406780a2019c72c404d94d2177402680b906f617f205cc005033a184c05c419da77e3222093c21b24da07a2026c259008e01340ae406f80de39640938af31cc5049e0938e4d14d2067473241278bba44dc6e18009012e48440ae926d0612044c0f582a5024e0bc20ceccd1004e0f149888e630fa6074486b855e832706fc22d417b893e072a0bbc6e10a6206743518799275e211a046c05100de01c4046810102ee38f42048191277505de04680011c5e001c892810100de01c44bd90a9043a0a5c11680f908c20b5c71f408d80de01c40008e2f070a05dc0bd897b2152087401c82a1002203e4046930282f70144726806f00e205dc02883cf0c7a05fc0378b4b1c2237ec6688167060e25f20bbce3d1c42014472680011c5e014431e806f00e2010c6fd838502ee012c1e78b4b1cbe2524730817b024a394a0bdc06f00e205640d58d6903260c1c4ec4177800238bc668816992f64a4c854414d85721d4a06fc013276d01be0b48c0302f6007c06f821d215201bc0a6881701f201e41d1414d82f601bc06f821d08c2067c0188e1280df037c854822d12f60874314817b003e190c0288385020243ac03781b108c20234034806d029a05dc1df83cd046a16ec1628207048a4aac0f184bd044e01443ca90a3033e0ddc1d341b1870a04041c540df8c5205ec00f864300a2064408084531cc606c42ef81d10d9214fc0f2840101be104c26e86b4836301440bd8e4f0353009c668419f80a2393a0c8c2e10606382a0bdc17b00a239320bdc19102f618a4730841d1bf600740de41919cbe14fc73141818ee6398a0bdcc031ca505a60008e2e82bb07b40f7823d0405055e7de813901d6314a0aac139129208f4440414388621f3a09cc04324223ef408982c11f7a080c106412d82ea135c1af412985d640ea093c21b057d045e89281d50351043608081f681f34c0c92c80f9238903f641f82c5061103ae1018309242d034e12680fc817f0a94101409da78a07ba040c1c507220e641bc407f80023f1a03ac02d00523c0a020c445006b118c57740258bb20d8c1a08347069207e40688c2d0d121a4c2cb400b80ee05a429d8328800300d400080250016017472f4035825a00d2000c0250016017412380250706070473e80a3006a002c01283830382000402090ab00fe040c09c8ed520bd0106005802507060004020809d03c2040c0ae905e8083009400080350bca0104012800b00ea0174814907707f64172000c041004a002c03a805d0382000431e8225009e027474780e9015e02041b092c103ce4f1442c914d0f390276012800b00ba00d40208375205241dc79e83c505c501fe057843b02ad013e31e8318808300940058041009e01741cb854c8083009400580010082017476c4041804a002c0f8804f00820094005805d003a01fa020c075086a010427282af0772135474c836701a6027203fd3a11cbd013e01a802503820acc005805d20520094005805d1daa41ca01dcff31fbe348418a8f14806b002c012805d1ff9002e01d807f038200941c182490bc246940058503009e00ac8018025000a014401a824b017e391c71d82bd1c3902fe028802510323ddc28f81030a723fea027c07f00160004012811700a20014027407f83820924012838314de01fc08640579d1e015a03fc249004a17848f081c0809f00949d093d9006b3fdc0948e40804b009401a80011d9500d603f8053006a03ac11f8001004a07040278ed7023607fc204817b04821e140a182ab0c72115c9d08df480ff00d407580d7052e07c4000802503820554027807f1dc20944768407f809e000401280eb006a118410881270322060403f8143017e1e0c3cb90f51bf5060600080251d8a00041328eda828700040128ede824f03ac112804f0002) (ReplayFast.packedGroup 6 0xbc944400d80020e1453483810bae0e0c0078035004a13cc187800d1c5e00dc3a28347008209a42d0806080830e042eb838311b618940a64037870a29a4000800f1e0e00347178381004a13cc187889d036a3d5a006c381001e0e145348001004a0c3c27980350bb2175c1c1800d04ba0d2419d80ab006e164c0bb403787020e145348001006a003412e80ab07064c1419d83490a960302006c0e9006a03c40518381001e0e145348001004a0c3c2798009001a0e0c03d804b193e033c45381c901c2180c0c085c9088900960078037022200dc0748035001e00240068024806f00d41c28a690002003c2eb85d907020e0c01b80ad069207e41a0868912ae4b2c1e3806a806f00041c28a691c5e00d41c08383006e1bdc3778269029a05547a988dc806f29a40008035006e0e0c717800f1e0e0e04020814d01de0c440b7404180020e1453480350bae17641c083830c4a187c23384470742164c04f8688806f0e142ec85d7070600dc37b8625008216642c9868911520ce435c40379c5e0e041c18269006d010671783810bae0e0c020826900c30dbc22340418702175c1c18625006f0534451403580020e145348034801f00041c28a69001e00d60578235024204fc0f782a3096e3aac45f400f806a175c0008a6907020e0c025832b006e38bc00781c7068e0d0c1a58041013618940a688a311c622cc46d8669049a3f5a020ce2f026a0e141c085d7070647f40a886a10c4a13e4287814d11c2238c459887b0cca0a72007c035070a003c1c08193014e0104000838514d200d401b8e2f0bae002400785d907020e0c054911d00c202ec232833503d6018c27680950b6e164425980c1015a18940a688c5119e0e1c46c40c1870a17642eb838300d502a61c18e2f06c20e042eb83eb067218940a688bc814f010407a8035006e175c000838514d2003c2ec8381070647f4223911d0b26167c04fc33900d71ae4460404180020e145348035006e38bc00785d90702175c1c18041223a0d041a2833900d609a430f8467088e164c35c88a9113e029c438406b8702175c1c18625013d010601a8009008205e4286806a808347f4000838514d238bc2ec83810bae0e0c54184ed0b22010435c80ad0742027e0a688a310da029c44c404191ba227c0548870806f003c07481c301e2447409d8511017500d6004800d006e03a401a840d046a048408e81ee806b00dc0748009001a02ac01a80cf0082070c04f403587060e0401b80ab260a03a4534800f019a0304078911d08ca00d41aa40c194d20302055c0e90012003464f80d101560d1c04fc1a5024100de1c08383006e09a453482630002053c7174037806e0e142ec800d070606640ce80af046a04840f7832101ee056c167809e833b17641c085d707060b2437b86890c4a187c1d08578827f08d489a812081ef066401b8001070a29a41c180f7015e08d409081ef054604fa07bc5d90bae0b2437b868901ee18920ccc03700020e145348e2f0bae003c2ec838311fa04841b28349068e0b24344815501ee3d4c30e88dd113e02a443880f500c2118431b4155870a0e0c2a840378bb2175c0aa86eb033202b401b86bc8333055437583810bae0e0c0ce83690c4a12d42128447063a0e842c0812082ab00045348e2f07020e0c1348263029f053418688a2815b29a447e814e806f147c5348037015a067447e8347024102b61c180011c5e0e041348263029a228c077815502de0f8401691d50fc6435c79140378a3e0e0c53480011c5e0e040cc819d04d2053444c88a301de02b40aa844923aa12f400e8037049a3aa20cec3810bae0e0c37583690c4a164c22341998a3e0e1453485d700021764122826311fa1bac09086b503f20b2434484bd185a19447db81ef045a20f423f413f9ea604fa0c9c345032644740bc8a8283270d2c1a280ba813700240078381001a0e0c223835f0b8611a4231809a81ef00241c0800d070613a413f84470b8611a4231806b0137026c5f5817122e503861c2838109e60c3c43788b704de038419687a50e8103361c0800d07060d1c07b80cd0b4214ac305844680830e041c1826901d24c14004800d019e168402040ab94d2002400680e9193e03441a380aa830303a41c28a69001217641c0800d0bae0e0c64f80cf260a16842778111039e4d742a5830f02ef1af47a988ee82df09347d34155863e3eca0a6c14d1f3e10847d3414d8846107c7d9413f870a3aac25b88e682770e14004800f07020034068911d0b3213b2088c385001217641c0800d01d2044406780f1039e0f8a08ec32103e503c6004800d06820d0c06740ef870a0e041c182690626228a017c029005e38ba075c2e515c205bc1a9876081c7011c2bf8455030624f204bd14325360852032cae7229a0dc2026c09701d6398c0718065009a0d8408b40e39cc62bcc0718e66809b398c081804d04fa2bcc53481890eb20864892806500ce035c11f81991cce0474326865108dd019e85c80472322112c2dc806681c70174077406786e6450a032ce6315e6399c0758a691cc62bcc023804d01c6019403340e39cc2394c0718e6481df29a473182c301de03c408ece3d009a011c0758a69277639847108e6502ee160a078c10301d7014472c4097812e3932071c2ff0a5a21148e94097812e29a40c493bb1c79025e53481a880cf)) (q (ReplayFast.packedGroup 6 0xc1c7938148807b00f40f58c5303da03f4103804f018a04a203fc0e71bc501b6000807b1f5e01b47e391e11f8a3f247e185df083a183c7e5407b829e003a036c00100da003c16f81370a3e06cc7d7841d243501b600782df00023f12019c02d03f5007e036822d2539003e00f800f14d20622008c03f0021007e00f80e1006501263d49172803f007c534800e803f0124007803300a20e1403d8cb10056007c08882e080f7003c0c493b70065013e129825702250126007807b006601445348d2d01e64eda020c0512061003e000800f006603340208da8801715040054041806206ba007c00f0276010401980cd0062023c9dd400f82ee00047e38049006600c400793bb00623ebc00d801d009e0bb42048d75001238bc1b680b4809f006c68b80831b5615f4004808c809300cc054807f001e000400b80310c7a05947e24033818e3ca401980490312014404a806b2775012604a803300a201240618001028a38bc6758d8901a63c240278fc6812b040c04a4033818e00cc07c8f29009e3d0207ccf2d00023c24095821d007225ec854815520f60a8415380f88067014478e80011e0e00cc08c80c71e51046610e8155267a1dcc00d8d92806700cc0008e11005a49ec11690a91e0d00ce063812b02320a5c09c9289006625ec7d74139845a00049188fae82330b5c977822d006642a47d740c7812a05a406380c3001a04641eb8cf9001e33ea08cc0c3024a33d207fc03f0221031e07580948187014478e409d88a606cc0ee408f803a3a9201ac035000218f41c289491f8500d6007863d08a6057c09c862906d60a9401a40719f7a045a01ac119013900ae0c493ba801f0c6c007815f1f01003e01a802b070a003c0af8c65007e4c7431482ab022201c448b8f3d00624afc7fe400f806a00ac007801980023f0a007c001070a1df478380a300023f2426480191b5200247728d131f2e003c75240199836307c018801b07f2052c24e8003037a455c28f85290fce1cd420d83c3078a46cc00c8ea4806b00040288fa3011e00ac05180010c0601441c2815f007e4c74314811100e23dc478f9031006a030c0118cdf04f632c2061c53306021c6c38c861b25121dac3f0826b031e4f342c681b708a2030a047c05102be406a015c0010c7a014407f802b018e3ebc7ba8e491e3618a40da8a69060e01c46948159011e3b02063c02b0c7a03fc028817902be18a4534806b011a29a4038805103020c1c0b380c71ec1059e31e815900a2059c0bf418180a23c7a0b3c051036a257c0b38d2e82ff39e4763840906b905e6015817780a205ce0008fa2811f059c4af402b800200ac046802d011e3ebc3148a6900e2031a047c02d0c7a15f40b98a690812023a0b9c57d083e00040bb81731e0e16544058fcb0b4e00747564173805a05ca0bbc63d070a25247ac402b8056057c7b2402b8c7a03fc000802b1f5e18a4534830700e2347c0ac808d1e223acc0b381b512bd00ae015815f0c5229a40388409011a4d7c299900a80570004028802b1c5e15f474f801d02e718f4047c723011d00ae01583b71c5d05be82e8f3d208e3e0483b852f060905b616082c5022505ae1b58173023903fe5948c5f01fd059620e91d514ce12f428f80fe808301c47e34007800e0102096c007025904a6003812882c7001c0b1408f800e023a0b0c00703150576003828282b7001c10b4159800e05fa0aac0070501054600381cc829f001c0dd414d800e05820a2c00702b1050e0038504827f001c431413b800e240209ac007225104c600382f8825f001c536412b800e14da090c00721d504760038fac8237001c8904119800e068a088c007214d041e0038a5a8207001c1744009800e0022080c007025d03fe003849881f7001c0b240f7800e04aa07ac00702610046003801081d310ac07d40c1893e061a05dc0071eed01d605d911e806f0d8c01b4045808a050a017c363005d00ae0158074817b0e048d240a980023eba003c103000202f406080e9000e02a401880efa77603ae94a821d031103a605e80e901fe3a92074c007017a030400e80a901c300c49dd40079f2e4d6c48480bd00a23184054800700de084449240c1818203460288fde818303fc02880c11d42014407f80a9278e4a5410e811f19bd030606080cd80a23e8a060d295043a014405493c7250e34b205fc051205102f605e80011f6d02f605e80a9006229a40c493bb028902f6810811b1fe502ee0c1851106e102b60f3820d040a082a054c0010152040408180ad1f6d02be6838d2109fe34da056c0ad015204040a240ad82d2062405680a90202003448d40ad8236040c0548101204102ae05f815c8153040c0558f15012a3ccc07f80a881573c7408d8f1481534a5410e928b001a33d2053c2a50309027e2d0859d1881026e03e93c680d701ac0c8409580023c1a037c023023226aa035c0a3005a0b840108cee80d3449483a4063860e0b42030c01b1b51012e5378fc6808308f4534804701fa16f410d806e806f18fc1638196806b02f40b540138042004c642402f86c20d0c0fa40258612080c0f5400f803a003601393ba801342ac03d804b00120e145348001001a0d8c16c8221225e16bc6488e8f191a0ec4034822d0126025425b8eab05ee069c44388a510fa234445088e90aca09b4284821301d61e44083876302da) (ReplayFast.packedGroup 6 0xfc05685d700e6003c00f8c65041e013c19183210bf60a3404c401f801600fc07f80ad028a003c00485d714d2007c0128117064617fc1fb906126723e141ff904a803f00fc1558297020e0514162800b002210240158291244a1ec497d801b0662007a007c83f001d00ae005803b1d6d007e77b811f1a0d003e01f821b14ae002453485bd224a002c0088d4f20c242040479339004e061a004ca69001e02e41b091270012055c00f90fd045a00ac02680310bee0cbc0a682c3048a004425e8227005a04f2018c00f0012007c015804d1dca43f411682a7017206241b0811d10b200c419f85ed01ea192c2d58011045201f43cd40319dca02e41b082a7023a05d4015804d21fa08b4893815700860d9432c85d50bb245bc863824500f2089c3cd8031233e011416d85f8806301f4008402b837202e200fc00f017200240dc800f003e0024015805d00fe002c02e85df224e055c02180b906ca1d648cf8045025a0b6c89c85f903ce0cfc36784b101e900ae007804d0012449c0ab81890016353c830907b209607647c2401f803e003c004818900da0134014d001007a353a00fc00f01720024893815703120cbc3ed8011009a0c2c83d4009801e02e41b0912700120a9c800800f0056062489380b906c2002414b82a7003e0044083804d25de00a47a0402b8016003c89380b906c20024153829706ca00ac008804700ea02b402080970d3600c401b846f233e17545bf40418b82474409f402b8312007e99692ef2001003e00e800f003e00ac0c4907521fa058c116849b095a01040088d4b004e4a22020c02b008601048a18245097a490200fd075001e0bf4021801d0ee643f4153811700e2087411681b9058a007c008813500ce452c04892f5048a03d425e82270936171200fc773043a0624007811703720bf482383571cbd003e00f90750ee643f41539125022e069410e822d023606240078093026a00d40359288803f41d43b982a7224a087400f40418056010c082914b008208640b682a30202042c07b404182ea054c8a1402b808608740b88292801f43f41539125001d0076005905c8033065427f8010802b12f426283bb0021002606b8160800300040158fc300023ebc004800b00023f1c7db80151d4a127c00e83f707f236a411f80d71f2e291c14b89291f9500567728773054e04c41274009801600640008faf1f8e015c029836100223edc1888f0706ae38bc0048da907f2007400a8ea4803b002c7db81091ead00660008fc7003a018400c8ee51d4900ae000802b1f86002c0008fc700ba010402580111f6e3a9487e82a706223c1c0b580b7049d012e2f080bd001600140008fb71f8a3f2405d8e2f061a0af47ab4041801601740008fb71b52127c0998f56805700047e5801900020e0c02540178f362fb43fb837d00bd0056153815c802300546e0802b0022005c80c402b8016408200bd029002e051c8164017a05a0fe408790fd045a4f848184015801640840089019002a3b148148ee5205900560158015002d00ae814817308c2087469640179fbe002c0b980111ee214bc9dd80212052393481682dd00c603fa008cfdf00820004008801708124eec69680211c99005e00b808300d600aa00bcd0f1c5e00849e380170e41020e17e91271c9a40a40ab80f31a5a09d4815407b86121822008c077070600447d1404180023e8c854897b045a0a5c16b8fde806701440208d2100664c747ff8f631fd2400c5fd8fde80a3002c7f94041820604ac0008d0c80270374010804706e231041df841900264774059403d80424eea01ccd511a9a34dc2f28383234a353a01ac03f01fe013c078820e801b09640064031808e4844071803506c204bc0184035808e48440d0914b085216f2018c0b9008e00d40188112806b0dac121812680630a8c00fc6310235003e048811a8017003c005863d063200d200dc027006233c2006c2032352044a005c00d001602fa007c00b20e90036000800d00160e148398ffd1bbe3f0c00780ff0086397c0a2802d208e0fb41ac400d803e006c006800b1ff900360058169001a352a00fc0011f86002e005801f02ed002e005801f01a1002e0eb801f001e02740058051008205a41c2803901fe01b46e08f711d8a09ec80c400b82d2002c01cc01f00a2013407593bb004234b2005c5e1001e01dc0058123003f00e400f800f013a075c075803d00da026c026406d81720b1489381570086020c0e180fa807b007c01c80eb00da03bc0138385001e00f404d804d01fe32dc67281031a6e09ec683406d870a003c01e807b00da003c0eb907f1aa6049482790830bc201dc005c10d001501ee1c2800f007a075c02693210fae01b483f83171aa501b60eb815f210500f6021821d2152048401e822d01fa0134103807d245d00e600f803900f6000402e8e2f0136018600080608073007c05480011f8e18f401a806d1c5e0fb40ad401fa002007c0af8ffe806700047cb401f8002007c7cb400b8016054200fc385003e009c0168031009a348410e8121007a3c5200fc01f00ba00cc85490011b6e08b4081801b24f60232019c01f00ba040c0268db701a6348200fcfe9070a007c11f80ff215201340c48032803f36dc20e801b014a0fe41df83c524421ce46908039043a007c854408f9a9e0f14816407fa002353c03f902c8107))) (q (q (ReplayFast.packedGroup 5 0x13c7e08c65003e00240118ddf0036378a011c32f000e003c00c914b009e16f41088fc118ca00fc00f800914d2102400a801b2002037c7a04015870241d405e80251db2008c037849f077e005492440078016003c00c914b009e3f04632801f0012001c830801b20b9001e005906100160064632800f00ca007c6ea914b009e09f400482a51fe6037c799905d000e02c4017c6d51c4a022c30040278016000400c8c65003e00245348409002200bc6a0905f1baa3b4401383c5014a1c6c82e903f05a61dac2f0807708320fd40198f78805f00040048a69003e00640178c650022028c20480311aa2352c65b8ce51a9a130c24f817b08f60c4469b87f10fe61fbc85187370ed21d2c01a841914220f041e183890472341c01b811501120214290852703b608bc072403784720634683403580ee17841fa8d070067147c86e4031804e00c483e8edf20ee04941698771209a106428f85e101b500c60138080805f006401f820f048a003c0be8fc10022319400f800914d21024018801b005e352a018c019007e083c122800914d210246a7802f804e0c0200dc00b0c7208f436a80cb050e022c47f86010ece2e0a00cca6900120aac00d829700620a9400c802f1f820682017c011081200bc0138033244a0142019c3c5004e00cc75b80c1200500ce0139224805f002c008803305221ec43fb8d511a8206b467240198016006c01882a5052e0aac00f803f14d200247e0816d0342040c04b85c9232210640178409006a367400c800b1b16374c6bd928d1b9100d601a8f751e52008c02a92251d6500d61fc837f07ba008c5f693c71e2900c680080090036007c15582971bc600c4005933920c100c614887b11dba1d3c8618f84804b002c2ea8f3d1e6639fc4a4819b0bc2127c79f8f450e2e3ca200dc1ef0556007c007803f14d200240128309046e03f412b8343006a006c6e584091b3a00660058dd51b1e00646db401b94d200fc00f8237001e0c2412b80350fb6002411684090062004400d803722b64c3a01bc3f90e320dfc39b841901aa021a00dc00b00360aec572834d207d00d603b81d301d2033a018c00b14d2003c18487db045a00fc05880970b92464420c803107f2315a018d15b1fd100be00580af1a81009611682ab22b63ff200fc00b001e00fc0048a690812051407f8073020e175c2ec8011003e035c0f783a50476095c01789210fb606e401a80d901da4c1422285b90d3212cc32d932d02dd007e08380ff0bae00fc0398145001e002405681eb003e00941008031040600d4017892101da03649828049221d00c61529074804b007c01f820f04ae045c83a401f81fe) (ReplayFast.packedGroup 4 0x41746a580151e7a41dc30a8ef0802f002c007800920ba127c76c400d802e00641048c53001900660078e5f0b7a00440048a6908120c2c839401780d2003e0048a69009a003c10d9125002e07b2007c00914d2003c00c85bd003e004402684090616006a00fc20904b201ec006401b8016013400893210fae353482f82d308b60ddc161907c8033003c53480090032004400d800b22960e042ee8005234a096400680650612045c15286d51c4a022c2ff401ba29609140268409255a0d1c0a1861506010066108804d001229a4204839d00320c2c6a683c505a60a141bb805d1bc10066007804d005a0e740048a69081202ac7de93bb0055005e14b84091a9e400401092ee801f0024534804d081200a2003c001004e002c53480071a82003c1978d21106233d2007c00b003229a40038d410012339400f8cb7001e452c027825718ca09f42de8065004a352c6a980b1019234da003c00f0032452c0278257048a319413e85bd003e001c00d80650046377c01280b11bce372c00b822a80470064007801b00ca001c8a5804f04ae0914632827d0b7a007c004802500463b8476c80b11d6e05047654023893e00bc058802307f201641ff8f88805f41dc8399079057a3e02012c05b014e41d2011c00b2096411c1528309005d006e00780192296)) (q (ReplayFast.packedGroup 3 0x160028ce504ea3b6a007c0470812337474580210e421c8c3cd938b1d6600146b88eba800700240078a6908120054001849f23c61c8c3fc8fe916223d8a001c40900ba478c24f80030e321cc488892491a4236dc25e8012802b102400a800527760aac0108d491a9900569dd8021015d003e0048a6908123ff401e8d4a801b001c000800914d2003410d8015001e452c0a1809f2555003e006800f1cbe08440088a691a9600245348409078a41d4185828520e601c46ef40158002001c007800914d2102400a8011003a352c1e28c7b1e7900560008007001e397c0008007008e00340048211001e29a400b800b0812) (q (ReplayFast.packedGroup 2 0xec73f400f801600440048a6908120f141c493210fce02846a0800914d200441e28409005a0204185803880070004003800d0016000c82e800914d21024001800f009a00f4028400f80163502001c003000b013472f4003801229a42048003001e0014009802119c213fc66d4013808e1c8c749938b1d95) (ReplayFast.packedGroup 1 0x4003800d0006001400582ab001e0044016800914d2102403e87b100260a547f9401380220aac0048a69081231ec040829514d20024801800b0596)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30308 : (runProg 6 (evenMask 217) (s30308,get4 s30308 0) p30308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h29 h34 h50 h52 h66 h77 h82 h85 h89 h98 h115 h116
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s30308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R (R (R (R Z7720 u52 52) u58 58) u89 89) u116 116),(R u1 Z3 1)⟩,⟨Z967,Z5173,Z967,Z967⟩,⟨Z1953,(R (R (R Z6326 u52 52) u77 77) u116 116),Z1953,Z1953⟩,⟨(R Z2786 u114 114),(R Z7050 u58 58),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z263,Z4124,(R (R (R Z7840 u52 52) u58 58) u116 116),Z263⟩,⟨(R u96 Z1236 96),Z5571,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,(R Z6641 u58 58),Z2110,Z2110⟩,⟨(R Z3046 u115 115),(R Z7183 u54 54),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4740 u29 29),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5727 u29 29),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z6782 u77 77) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,(R Z7321 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z614,(R Z5005 u29 29),Z614,Z614⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6078 u52 52) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),Z6913,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3500,(R (R (R (R Z7474 u52 52) u54 54) u77 77) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R (R Z7776 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R u82 Z1029 82),Z5250,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1993,(R (R Z6428 u52 52) u116 116),Z1993,Z1993⟩,⟨(R Z2836 u115 115),(R (R (R Z7076 u52 52) u77 77) u116 116),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z299 u66 66),Z4288,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u82 Z1348 82),Z5610,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2159 u58 58),Z6696,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),Z7218,(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z495,Z4775,Z495,Z495⟩,⟨(R u96 Z1557 96),(R Z5749 u29 29),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2302,(R (R (R Z6833 u52 52) u89 89) u116 116),Z2302,Z2302⟩,⟨Z3326,Z7366,Z3326,Z3326⟩⟩,⟨⟨Z697,Z5045,Z697,Z697⟩,⟨Z1772,Z6137,Z1772,Z1772⟩,⟨(R u112 Z2436 112),(R (R Z6943 u58 58) u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3531,Z7598,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3869,(R Z7798 u54 54),(R u65 Z127 65)⟩,⟨Z1141,Z5362,Z1141,Z1141⟩,⟨Z2022,(R Z6520 u89 89),Z2022,Z2022⟩,⟨(R u113 Z2933 113),(R Z7124 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z335,(R Z4536 u29 29),Z335,Z335⟩,⟨Z1394,Z5637,Z1394,Z1394⟩,⟨Z2200,Z6731,Z2200,Z2200⟩,⟨(R (R Z3179 u54 54) u58 58),Z7257,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z531,(R Z4854 u29 29),Z531,Z531⟩,⟨(R u96 Z1603 96),Z5845,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,(R (R Z6863 u52 52) u116 116),Z2332,Z2332⟩,⟨Z3392,(R (R (R Z7385 u52 52) u58 58) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z749,(R Z5091 u29 29),Z749,Z749⟩,⟨(R u34 Z1819 34),(R Z6174 u77 77),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2477 112),(R (R Z7003 u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3617,Z7617,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z184,Z3886,(R (R (R Z7820 u52 52) u58 58) u116 116),Z184⟩,⟨(R Z1196 u85 85),(R Z5535 u29 29),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2050 48),Z6604,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R (R Z7159 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z374,Z4640,Z374,Z374⟩,⟨(R u32 Z1425 32),Z5671,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z6756,Z2230,Z2230⟩,⟨Z3222,(R (R Z7282 u52 52) u116 116),Z3222,Z3222⟩⟩,⟨⟨Z562,Z4929,Z562,Z562⟩,⟨(R u96 Z1643 96),(R (R Z6007 u52 52) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z6884,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,(R (R Z7435 u77 77) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5143 u29 29),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6262,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R (R Z7023 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3665,(R Z7701 u89 89),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R (R Z7724 u54 54) u58 58) u89 89),(R u65 Z27 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5223,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1960,(R (R Z6338 u58 58) u77 77),Z1960,Z1960⟩,⟨Z2797,(R Z7057 u89 89),Z2797,Z2797⟩⟩,⟨⟨(R Z272 u5 5),Z4172,(R Z7844 u54 54),(R Z272 u5 5)⟩,⟨(R u96 Z1244 96),Z5580,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2116,(R (R (R Z6656 u52 52) u54 54) u116 116),Z2116,Z2116⟩,⟨(R Z3051 u115 115),(R Z7189 u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z471,(R Z4757 u29 29),Z471,Z471⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z5732 u29 29),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z6788 u54 54) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7328,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u29 29),Z5015,(R (R (R Z639 u5 5) u9 9) u29 29),(R (R (R Z639 u5 5) u9 9) u29 29)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6098,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2407 48),Z6919,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3506,(R (R (R Z7478 u52 52) u77 77) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3831,(R (R (R Z7782 u52 52) u54 54) u116 116),(R u1 Z99 1)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R Z5260 u29 29),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z2006,Z6436,Z2006,Z2006⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7096 u89 89),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z309,Z4404,Z309,Z309⟩,⟨(R Z1356 u89 89),Z5615,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2169,Z6715,Z2169,Z2169⟩,⟨Z3139,Z7223,Z3139,Z3139⟩⟩,⟨⟨Z504,Z4799,Z504,Z504⟩,⟨(R u96 Z1561 96),Z5767,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2310,Z6848,Z2310,Z2310⟩,⟨Z3333,(R (R Z7371 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z718 u77 77),Z5059,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6146 u52 52) u116 116),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R (R Z6965 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3543,(R Z7602 u58 58),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3873,(R (R Z7804 u52 52) u116 116),Z139⟩,⟨(R u21 Z1160 21),(R Z5462 u29 29),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2026,Z6569,Z2026,Z2026⟩,⟨Z2975,Z7137,Z2975,Z2975⟩⟩,⟨⟨Z342,Z4568,Z342,Z342⟩,⟨Z1405,Z5644,Z1405,Z1405⟩,⟨Z2209,(R Z6737 u89 89),Z2209,Z2209⟩,⟨Z3189,Z7265,Z3189,Z3189⟩⟩,⟨⟨Z537,Z4868,Z537,Z537⟩,⟨(R u96 Z1607 96),Z5869,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,Z6868,Z2342,Z2342⟩,⟨Z3399,(R Z7390 u54 54),Z3399,Z3399⟩⟩,⟨⟨Z770,Z5107,Z770,Z770⟩,⟨Z1851,(R (R Z6210 u52 52) u116 116),Z1851,Z1851⟩,⟨(R u112 Z2481 112),Z7009,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3635,(R (R Z7621 u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4008 u29 29),(R (R Z7824 u54 54) u58 58),(R Z188 u66 66)⟩,⟨(R Z1200 u85 85),(R Z5539 u29 29),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2065 112),(R Z6611 u54 54),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R (R Z7164 u54 54) u58 58),Z3018,Z3018⟩⟩,⟨⟨Z380,Z4664,Z380,Z380⟩,⟨(R u32 Z1432 32),Z5692,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2234,Z6762,Z2234,Z2234⟩,⟨Z3236,(R Z7286 u54 54),Z3236,Z3236⟩⟩,⟨⟨Z586,Z4969,Z586,Z586⟩,⟨(R u96 Z1647 96),Z6030,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3445,(R (R (R Z7441 u58 58) u77 77) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R Z5147 u29 29),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1911,(R (R Z6272 u52 52) u116 116),Z1911,Z1911⟩,⟨(R Z2731 u85 85),(R Z7027 u54 54),(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3672,(R (R (R Z7706 u52 52) u89 89) u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3760,(R (R Z7730 u58 58) u89 89),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z989,Z5231,Z989,Z989⟩,⟨(R Z1972 u98 98),(R Z6408 u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2822,(R (R Z7062 u52 52) u116 116),Z2822,Z2822⟩⟩,⟨⟨Z281,Z4200,Z7851,Z281⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5591,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2130,(R (R (R Z6664 u52 52) u58 58) u116 116),Z2130,Z2130⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z7195 u77 77),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z478,Z4762,Z478,Z478⟩,⟨(R u32 Z1533 32),(R Z5738 u29 29),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6811,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7345 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z671,Z5024,Z671,Z671⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z6109 u77 77),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2428 112),(R Z6927 u54 54),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3514,(R Z7579 u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R (R Z7786 u52 52) u116 116),(R u1 Z103 1)⟩,⟨(R u21 Z1103 21),(R Z5264 u29 29),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2014,(R Z6498 u89 89),Z2014,Z2014⟩,⟨(R Z2887 u116 116),(R Z7102 u54 54),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R Z321 u5 5),Z4468,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1371,Z5620,Z1371,Z1371⟩,⟨(R Z2183 u98 98),Z6722,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3146,(R Z7239 u89 89),Z3146,Z3146⟩⟩,⟨⟨(R Z510 u66 66),Z4817,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1579 32),Z5800,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,Z6854,Z2314,Z2314⟩,⟨Z3351,Z7375,Z3351,Z3351⟩⟩,⟨⟨Z723,Z5065,Z723,Z723⟩,⟨Z1800,Z6154,Z1800,Z1800⟩,⟨(R u48 Z2467 48),(R Z6983 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3560,(R Z7607 u54 54),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z155,Z3877,(R Z7808 u54 54),Z155⟩,⟨Z1173,Z5524,Z1173,Z1173⟩,⟨(R u48 Z2032 48),(R (R Z6578 u52 52) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,Z7144,Z2985,Z2985⟩⟩,⟨⟨Z348,Z4596,Z348,Z348⟩,⟨(R Z1409 u89 89),Z5652,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2218,(R (R Z6742 u52 52) u116 116),Z2218,Z2218⟩,⟨Z3193,(R (R Z7272 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z545,Z4912,Z545,Z545⟩,⟨(R u32 Z1632 32),Z5962,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2346 u77 77),(R (R Z6872 u52 52) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3420,(R (R Z7412 u77 77) u89 89),Z3420,Z3420⟩⟩,⟨⟨(R Z774 u77 77),Z5120,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6224 u58 58),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2485 112),(R Z7013 u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3645,(R Z7625 u54 54),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4032,(R Z7831 u58 58),(R Z193 u66 66)⟩,⟨(R u32 Z1210 32),Z5547,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),(R Z6618 u58 58),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3029,(R Z7171 u58 58),Z3029,Z3029⟩⟩,⟨⟨Z386,Z4688,Z386,Z386⟩,⟨(R u96 Z1446 96),Z5706,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,Z6771,Z2238,Z2238⟩,⟨Z3251,(R Z7291 u58 58),Z3251,Z3251⟩⟩,⟨⟨Z593,Z4984,Z593,Z593⟩,⟨(R u96 Z1651 96),Z6050,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),Z6901,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R (R (R Z7455 u52 52) u77 77) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z936,Z5155,Z936,Z936⟩,⟨Z1920,Z6286,Z1920,Z1920⟩,⟨Z2774,(R Z7035 u58 58),Z2774,Z2774⟩,⟨Z3699,(R Z7710 u89 89),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3764,(R (R Z7770 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u82 Z1016 82),Z5244,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1977,Z6418,Z1977,Z1977⟩,⟨Z2829,Z7067,Z2829,Z2829⟩⟩,⟨⟨(R Z294 u66 66),Z4224,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1310,(R Z5600 u29 29),Z1310,Z1310⟩,⟨Z2135,(R (R Z6672 u52 52) u116 116),Z2135,Z2135⟩,⟨(R Z3103 u116 116),(R (R Z7199 u58 58) u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z486,Z4770,Z486,Z486⟩,⟨(R u96 Z1547 96),(R Z5744 u29 29),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6816,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,(R (R Z7350 u58 58) u89 89),Z3321,Z3321⟩⟩,⟨⟨Z679,Z5037,Z679,Z679⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z6126 u89 89),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2432 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3522,(R Z7584 u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R Z7791 u58 58),(R u65 Z117 65)⟩,⟨Z1137,Z5269,Z1137,Z1137⟩,⟨Z2018,(R Z6506 u89 89),Z2018,Z2018⟩,⟨(R u113 Z2921 113),(R Z7120 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z329,Z4508,Z329,Z329⟩,⟨Z1376,Z5632,Z1376,Z1376⟩,⟨(R Z2187 u98 98),(R Z6726 u54 54),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3155,(R (R Z7243 u54 54) u89 89),Z3155,Z3155⟩⟩,⟨⟨Z519,Z4834,Z519,Z519⟩,⟨(R u96 Z1599 96),Z5816,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,(R Z6858 u54 54),Z2319,Z2319⟩,⟨Z3380,(R Z7380 u58 58),Z3380,Z3380⟩⟩,⟨⟨Z737,Z5069,Z737,Z737⟩,⟨(R Z1814 u115 115),Z6164,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2473 112),(R Z6988 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3579,(R Z7613 u54 54),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z165,Z3881,(R Z7815 u58 58),Z165⟩,⟨Z1192,Z5529,Z1192,Z1192⟩,⟨(R u48 Z2041 48),Z6586,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2994 u114 114),(R (R Z7152 u52 52) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z352,Z4624,Z352,Z352⟩,⟨Z1413,(R Z5658 u29 29),Z1413,Z1413⟩,⟨Z2226,Z6746,Z2226,Z2226⟩,⟨Z3207,(R (R (R Z7278 u52 52) u54 54) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z557,Z4916,Z557,Z557⟩,⟨(R u32 Z1637 32),Z5994,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2351 48),(R Z6876 u54 54),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3430,(R (R Z7418 u54 54) u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5138 u29 29),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1873,Z6244,Z1873,Z1873⟩,⟨(R u113 Z2518 113),Z7018,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3656,(R Z7630 u58 58),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R Z4080 u29 29),(R (R (R Z7836 u52 52) u54 54) u116 116),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1221 32),Z5565,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,(R (R Z6630 u52 52) u116 116),Z2084,Z2084⟩,⟨Z3037,Z7179,Z3037,Z3037⟩⟩,⟨⟨Z404,Z4732,Z404,Z404⟩,⟨(R u96 Z1456 96),(R Z5718 u29 29),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z6775,Z2242,Z2242⟩,⟨Z3258,(R (R Z7302 u54 54) u77 77),Z3258,Z3258⟩⟩,⟨⟨Z600,Z4998,Z600,Z600⟩,⟨(R u96 Z1655 96),Z6073,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),Z6908,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,(R (R (R Z7468 u52 52) u77 77) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5160,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u34 Z1931 34),(R Z6314 u77 77),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2781 u114 114),Z7044,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3706,(R (R Z7715 u58 58) u89 89),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3724,(R (R (R Z7721 u52 52) u89 89) u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z968,Z5176,Z968,Z968⟩,⟨Z1954,(R (R (R Z6328 u52 52) u77 77) u116 116),Z1954,Z1954⟩,⟨Z2787,Z7052,Z2787,Z2787⟩⟩,⟨⟨Z267,(R Z4148 u29 29),(R (R (R Z7841 u52 52) u58 58) u116 116),Z267⟩,⟨(R u96 Z1238 96),Z5574,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2112,(R Z6642 u58 58),Z2112,Z2112⟩,⟨(R Z3047 u115 115),Z7184,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4744,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5729 u29 29),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6784 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7323,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z616,(R Z5006 u29 29),Z616,Z616⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6080 u52 52) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2404 48),(R Z6914 u58 58),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3501,(R (R (R Z7475 u52 52) u77 77) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3828,(R Z7777 u54 54),(R u1 Z90 1)⟩,⟨(R Z1040 u116 116),Z5252,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1996,(R Z6430 u54 54),Z1996,Z1996⟩,⟨(R Z2838 u115 115),(R (R Z7077 u54 54) u77 77),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z300,Z4392,Z300,Z300⟩,⟨(R u82 Z1350 82),Z5611,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2165,Z6712,Z2165,Z2165⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),Z7220,(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z497,Z4777,Z497,Z497⟩,⟨(R u96 Z1558 96),(R Z5750 u29 29),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2304,(R (R Z6836 u58 58) u89 89),Z2304,Z2304⟩,⟨Z3327,(R Z7367 u58 58),Z3327,Z3327⟩⟩,⟨⟨Z714,Z5056,Z714,Z714⟩,⟨Z1774,Z6138,Z1774,Z1774⟩,⟨(R u112 Z2437 112),(R Z6960 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3533,(R (R Z7599 u52 52) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3870,(R Z7800 u58 58),(R u65 Z128 65)⟩,⟨(R Z1145 u85 85),(R Z5368 u29 29),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2023,(R (R Z6522 u58 58) u89 89),Z2023,Z2023⟩,⟨(R u113 Z2936 113),(R (R Z7125 u58 58) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z336,Z4556,Z336,Z336⟩,⟨Z1395,Z5638,Z1395,Z1395⟩,⟨Z2203,Z6732,Z2203,Z2203⟩,⟨(R Z3181 u58 58),Z7258,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z532,Z4859,Z532,Z532⟩,⟨(R u96 Z1604 96),Z5846,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R Z6864 u54 54),Z2333,Z2333⟩,⟨Z3394,(R (R Z7386 u52 52) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z767,Z5092,Z767,Z767⟩,⟨(R u34 Z1820 34),(R Z6190 u89 89),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2478 112),(R Z7006 u58 58),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3618,(R (R (R Z7618 u52 52) u54 54) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z185,Z3976,(R (R Z7821 u52 52) u116 116),Z185⟩,⟨(R Z1197 u85 85),(R Z5536 u29 29),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2058 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R (R (R Z7160 u52 52) u58 58) u116 116),Z3005,Z3005⟩⟩,⟨⟨Z377,Z4648,Z377,Z377⟩,⟨(R u32 Z1426 32),Z5678,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z6757,Z2231,Z2231⟩,⟨Z3233,(R Z7283 u54 54),Z3233,Z3233⟩⟩,⟨⟨Z563,Z4930,Z563,Z563⟩,⟨(R u96 Z1644 96),(R (R Z6008 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),Z6885,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5144 u29 29),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,Z6265,Z1899,Z1899⟩,⟨(R u113 Z2718 113),(R (R (R Z7024 u52 52) u58 58) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3666,(R (R Z7702 u58 58) u89 89),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z7726 u54 54) u89 89),(R u65 Z28 65)⟩,⟨(R (R Z985 u81 81) u115 115),(R Z5224 u29 29),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1966,(R Z6342 u77 77),Z1966,Z1966⟩,⟨Z2807,Z7059,Z2807,Z2807⟩⟩,⟨⟨Z275,Z4184,(R Z7845 u54 54),Z275⟩,⟨(R u96 Z1245 96),Z5585,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2121,(R (R Z6658 u52 52) u116 116),Z2121,Z2121⟩,⟨Z3052,(R (R Z7191 u77 77) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z472,Z4758,Z472,Z472⟩,⟨Z1519,(R Z5733 u29 29),Z1519,Z1519⟩,⟨(R u112 Z2269 112),(R (R Z6790 u58 58) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7330,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5016,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u34 Z1725 34),Z6102,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u48 Z2408 48),Z6924,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3508,(R (R (R Z7480 u54 54) u58 58) u77 77),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3852,(R (R Z7783 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R Z5261 u29 29),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z2007,(R Z6438 u58 58),Z2007,Z2007⟩,⟨Z2869,Z7099,Z2869,Z2869⟩⟩,⟨⟨Z310,Z4432,Z310,Z310⟩,⟨Z1360,Z5616,Z1360,Z1360⟩,⟨Z2172,(R Z6716 u77 77),Z2172,Z2172⟩,⟨Z3143,(R Z7224 u58 58),Z3143,Z3143⟩⟩,⟨⟨(R Z506 u66 66),Z4803,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1572,Z5782,Z1572,Z1572⟩,⟨Z2311,Z6849,Z2311,Z2311⟩,⟨Z3335,(R Z7372 u54 54),Z3335,Z3335⟩⟩,⟨⟨(R Z719 u77 77),(R Z5062 u29 29),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6150 u54 54),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6967,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3555,Z7603,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R (R Z7805 u52 52) u58 58) u116 116),Z141⟩,⟨(R u21 Z1161 21),Z5464,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2027,Z6570,Z2027,Z2027⟩,⟨Z2978,Z7138,Z2978,Z2978⟩⟩,⟨⟨Z344,Z4584,Z344,Z344⟩,⟨Z1406,Z5646,Z1406,Z1406⟩,⟨Z2212,Z6739,Z2212,Z2212⟩,⟨Z3190,(R (R Z7266 u52 52) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R Z538 u9 9),Z4904,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1608 96),Z5951,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2343 u77 77),(R (R (R Z6869 u52 52) u54 54) u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3412,Z7393,Z3412,Z3412⟩⟩,⟨⟨(R Z771 u77 77),(R Z5116 u29 29),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1853,(R (R Z6212 u52 52) u116 116),Z1853,Z1853⟩,⟨(R u112 Z2482 112),(R (R Z7010 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3639,(R (R Z7622 u52 52) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4012,(R Z7825 u54 54),(R Z189 u66 66)⟩,⟨(R u32 Z1203 32),(R Z5540 u29 29),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R Z6612 u54 54),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7165 u54 54),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z382,Z4668,Z382,Z382⟩,⟨(R u96 Z1440 96),Z5694,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z6766,Z2235,Z2235⟩,⟨Z3248,Z7288,Z3248,Z3248⟩⟩,⟨⟨Z588,Z4971,Z588,Z588⟩,⟨(R u96 Z1648 96),Z6034,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),Z6897,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3446,(R (R Z7443 u77 77) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5148,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1917,(R Z6274 u54 54),Z1917,Z1917⟩,⟨Z2762,(R Z7030 u54 54),Z2762,Z2762⟩,⟨Z3683,(R (R Z7707 u54 54) u89 89),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R (R Z7731 u58 58) u89 89),(R u1 Z36 1)⟩,⟨(R Z1010 u18 18),(R Z5236 u29 29),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1973 u98 98),Z6413,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2823,(R Z7063 u54 54),Z2823,Z2823⟩⟩,⟨⟨Z287,(R Z4212 u29 29),Z287,Z287⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z5592,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2131,(R (R Z6666 u52 52) u116 116),Z2131,Z2131⟩,⟨Z3081,(R (R (R Z7196 u52 52) u77 77) u116 116),Z3081,Z3081⟩⟩,⟨⟨(R Z480 u9 9),Z4763,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1534 32),(R Z5741 u29 29),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R (R Z6812 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,(R Z7346 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z676,Z5027,Z676,Z676⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z6110 u77 77),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2429 112),(R Z6929 u58 58),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3515,(R Z7580 u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R Z7787 u54 54),(R u1 Z104 1)⟩,⟨(R (R Z1121 u18 18) u54 54),(R Z5265 u29 29),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2015,(R Z6500 u89 89),Z2015,Z2015⟩,⟨Z2890,Z7103,Z2890,Z2890⟩⟩,⟨⟨(R Z323 u5 5),Z4484,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1372,Z5623,Z1372,Z1372⟩,⟨(R Z2184 u98 98),Z6723,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3152,(R Z7240 u89 89),Z3152,Z3152⟩⟩,⟨⟨(R Z511 u66 66),Z4818,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1580 32),Z5801,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,Z6855,Z2315,Z2315⟩,⟨Z3352,(R (R Z7377 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z724,Z5066,Z724,Z724⟩,⟨Z1809,Z6156,Z1809,Z1809⟩,⟨(R u48 Z2469 48),(R Z6984 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3561,Z7608,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z158,Z3878,(R (R Z7809 u54 54) u58 58),Z158⟩,⟨Z1180,Z5526,Z1180,Z1180⟩,⟨(R u48 Z2035 48),(R (R Z6580 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2988,(R (R Z7146 u52 52) u116 116),Z2988,Z2988⟩⟩,⟨⟨Z349,Z4600,Z349,Z349⟩,⟨(R Z1410 u89 89),(R Z5655 u29 29),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2219,(R Z6743 u54 54),Z2219,Z2219⟩,⟨Z3201,(R Z7273 u54 54),Z3201,Z3201⟩⟩,⟨⟨Z548,Z4913,Z548,Z548⟩,⟨(R u32 Z1633 32),Z5966,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2347 u77 77),(R (R Z6873 u52 52) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3424,(R Z7415 u77 77),Z3424,Z3424⟩⟩,⟨⟨Z775,(R Z5127 u29 29),Z775,Z775⟩,⟨(R Z1869 u116 116),Z6226,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2487 112),Z7014,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3647,(R Z7626 u54 54),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4044,(R (R (R Z7833 u52 52) u54 54) u116 116),(R u65 Z221 65)⟩,⟨(R u32 Z1215 32),Z5550,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),(R Z6619 u58 58),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3031,(R Z7173 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z391,Z4692,Z391,Z391⟩,⟨(R u96 Z1450 96),Z5707,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,Z6772,Z2239,Z2239⟩,⟨Z3252,(R Z7294 u77 77),Z3252,Z3252⟩⟩,⟨⟨Z594,Z4985,Z594,Z594⟩,⟨(R u96 Z1652 96),(R Z6058 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),(R Z6902 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,(R Z7460 u77 77),Z3452,Z3452⟩⟩,⟨⟨Z941,Z5156,Z941,Z941⟩,⟨Z1922,Z6288,Z1922,Z1922⟩,⟨Z2775,Z7036,Z2775,Z2775⟩,⟨Z3701,(R (R (R Z7712 u52 52) u89 89) u116 116),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3820,(R Z7771 u54 54),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u82 Z1017 82),(R Z5247 u29 29),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1978,(R (R Z6425 u52 52) u116 116),Z1978,Z1978⟩,⟨Z2833,(R Z7069 u77 77),Z2833,Z2833⟩⟩,⟨⟨(R Z295 u66 66),Z4228,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1313,(R Z5602 u29 29),Z1313,Z1313⟩,⟨Z2136,(R Z6674 u54 54),Z2136,Z2136⟩,⟨(R Z3104 u116 116),(R Z7200 u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z488,Z4771,Z488,Z488⟩,⟨(R u96 Z1548 96),(R Z5745 u29 29),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z6817,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3323,Z7362,Z3323,Z3323⟩⟩,⟨⟨Z680,Z5040,Z680,Z680⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6128 u89 89),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2433 112),(R Z6937 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3524,(R Z7586 u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R Z7794 u58 58),(R u65 Z118 65)⟩,⟨(R u82 Z1138 82),Z5277,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2019,(R Z6508 u89 89),Z2019,Z2019⟩,⟨(R u113 Z2924 113),(R Z7121 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z330,(R Z4520 u29 29),Z330,Z330⟩,⟨Z1380,Z5633,Z1380,Z1380⟩,⟨(R Z2188 u98 98),Z6727,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3156,(R Z7244 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z522,Z4837,Z522,Z522⟩,⟨(R u96 Z1600 96),Z5838,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,Z6859,Z2326,Z2326⟩,⟨Z3384,Z7382,Z3384,Z3384⟩⟩,⟨⟨Z738,Z5070,Z738,Z738⟩,⟨(R Z1815 u115 115),Z6166,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u112 Z2474 112),(R Z6990 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3613,Z7614,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z172,Z3882,(R Z7816 u58 58),Z172⟩,⟨Z1193,Z5530,Z1193,Z1193⟩,⟨(R u48 Z2045 48),(R Z6590 u58 58),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2996 u114 114),(R Z7153 u54 54),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z353,Z4628,Z353,Z353⟩,⟨(R u32 Z1414 32),(R Z5660 u29 29),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,(R Z6749 u77 77),Z2227,Z2227⟩,⟨Z3208,(R (R Z7279 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z559,Z4922,Z559,Z559⟩,⟨(R u32 Z1638 32),Z5998,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),(R Z6877 u54 54),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3432,(R (R Z7420 u58 58) u77 77),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5139 u29 29),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6250 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7019 u58 58),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3658,(R Z7697 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z247,Z4092,(R (R (R Z7837 u52 52) u58 58) u116 116),Z247⟩,⟨(R u96 Z1229 96),Z5567,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6631 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3038,Z7180,Z3038,Z3038⟩⟩,⟨⟨Z405,Z4733,Z405,Z405⟩,⟨(R u96 Z1457 96),(R Z5720 u29 29),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R Z6776 u58 58),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3260,(R Z7303 u77 77),Z3260,Z3260⟩⟩,⟨⟨Z605,Z5001,Z605,Z605⟩,⟨(R u96 Z1656 96),Z6074,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),Z6909,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,(R (R Z7469 u54 54) u77 77),Z3460,Z3460⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5163,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u34 Z1937 34),(R Z6320 u77 77),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2782 u114 114),(R (R Z7047 u52 52) u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3708,(R Z7717 u89 89),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R (R Z7722 u52 52) u89 89) u116 116),(R u65 Z24 65)⟩,⟨Z979,Z5177,Z979,Z979⟩,⟨Z1958,(R (R Z6330 u54 54) u77 77),Z1958,Z1958⟩,⟨Z2795,(R Z7053 u77 77),Z2795,Z2795⟩⟩,⟨⟨(R Z269 u5 5),Z4152,(R (R Z7842 u52 52) u116 116),(R Z269 u5 5)⟩,⟨(R u96 Z1241 96),Z5576,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2113,(R Z6644 u58 58),Z2113,Z2113⟩,⟨(R Z3049 u115 115),Z7186,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z459,Z4751,Z459,Z459⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5730 u29 29),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2255 48),(R Z6786 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7325,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z617,(R Z5007 u29 29),Z617,Z617⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6086,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),Z6915,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3503,(R (R (R (R Z7476 u52 52) u58 58) u77 77) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R Z7779 u58 58),(R u1 Z91 1)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),Z5254,(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨Z2002,Z6433,Z2002,Z2002⟩,⟨(R Z2839 u115 115),(R Z7078 u77 77),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z305,Z4396,Z305,Z305⟩,⟨(R u82 Z1351 82),Z5612,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2166,Z6713,Z2166,Z2166⟩,⟨Z3132,(R (R Z7221 u52 52) u116 116),Z3132,Z3132⟩⟩,⟨⟨Z498,Z4782,Z498,Z498⟩,⟨(R u96 Z1559 96),Z5764,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,(R Z6837 u89 89),Z2305,Z2305⟩,⟨Z3328,Z7368,Z3328,Z3328⟩⟩,⟨⟨Z715,Z5057,Z715,Z715⟩,⟨Z1783,Z6142,Z1783,Z1783⟩,⟨(R u48 Z2458 48),Z6962,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3536,(R Z7600 u54 54),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3871,Z7801,(R u65 Z129 65)⟩,⟨Z1148,Z5422,Z1148,Z1148⟩,⟨Z2024,(R Z6526 u89 89),Z2024,Z2024⟩,⟨(R Z2942 u89 89),(R Z7126 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z340,Z4560,Z340,Z340⟩,⟨Z1403,Z5641,Z1403,Z1403⟩,⟨Z2204,(R Z6733 u77 77),Z2204,Z2204⟩,⟨(R Z3182 u54 54),(R (R Z7259 u52 52) u116 116),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z533 u9 9),Z4860,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1605 96),Z5852,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,Z6865,Z2335,Z2335⟩,⟨Z3395,(R (R Z7387 u52 52) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z768,(R Z5104 u29 29),Z768,Z768⟩,⟨(R u34 Z1822 34),Z6202,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2479 112),Z7007,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3619,(R (R Z7619 u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z186,Z3980,(R (R Z7822 u52 52) u116 116),Z186⟩,⟨(R Z1198 u85 85),(R Z5537 u29 29),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2061 112),(R (R Z6608 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,(R (R Z7161 u52 52) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z378,Z4652,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5681,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,(R (R Z6758 u52 52) u116 116),Z2232,Z2232⟩,⟨Z3234,(R (R Z7284 u54 54) u58 58),Z3234,Z3234⟩⟩,⟨⟨Z564,Z4940,Z564,Z564⟩,⟨(R u96 Z1645 96),(R Z6010 u54 54),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R Z6890 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3439,(R (R (R Z7439 u54 54) u77 77) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5145 u29 29),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1901,Z6266,Z1901,Z1901⟩,⟨(R u113 Z2719 113),(R (R Z7025 u52 52) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3668,(R Z7704 u89 89),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7727 u58 58) u89 89),(R u65 Z30 65)⟩,⟨(R (R Z986 u81 81) u115 115),Z5225,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1970,(R Z6346 u77 77),Z1970,Z1970⟩,⟨(R (R Z2813 u51 51) u53 53),Z7060,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z276,Z4188,(R (R Z7847 u54 54) u58 58),Z276⟩,⟨(R u96 Z1247 96),Z5588,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2122,(R (R Z6660 u52 52) u116 116),Z2122,Z2122⟩,⟨(R Z3075 u58 58),(R Z7193 u77 77),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z473,Z4760,Z473,Z473⟩,⟨(R u32 Z1531 32),(R Z5736 u29 29),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R Z6807 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7331,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u29 29),Z5019,(R (R (R Z643 u5 5) u9 9) u29 29),(R (R (R Z643 u5 5) u9 9) u29 29)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z6105,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u48 Z2410 48),Z6925,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3510,(R Z7484 u77 77),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R (R (R Z7784 u52 52) u58 58) u116 116),(R u1 Z101 1)⟩,⟨Z1095,(R Z5262 u29 29),Z1095,Z1095⟩,⟨Z2009,Z6444,Z2009,Z2009⟩,⟨Z2870,Z7100,Z2870,Z2870⟩⟩,⟨⟨Z317,Z4436,Z317,Z317⟩,⟨Z1362,Z5618,Z1362,Z1362⟩,⟨Z2178,Z6718,Z2178,Z2178⟩,⟨Z3144,Z7225,Z3144,Z3144⟩⟩,⟨⟨(R Z507 u66 66),Z4805,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1577 32),Z5788,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,(R (R Z6850 u52 52) u116 116),Z2312,Z2312⟩,⟨Z3337,Z7373,Z3337,Z3337⟩⟩,⟨⟨(R Z720 u77 77),Z5063,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6152 u54 54),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2464 48),(R Z6968 u58 58),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3557,Z7605,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z152,Z3875,(R (R Z7806 u52 52) u116 116),Z152⟩,⟨(R u21 Z1164 21),(R Z5510 u29 29),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2028,Z6573,Z2028,Z2028⟩,⟨Z2979,(R (R Z7139 u52 52) u116 116),Z2979,Z2979⟩⟩,⟨⟨Z346,Z4588,Z346,Z346⟩,⟨(R Z1407 u89 89),Z5647,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2215,Z6740,Z2215,Z2215⟩,⟨Z3191,(R Z7267 u54 54),Z3191,Z3191⟩⟩,⟨⟨Z541,(R Z4910 u29 29),Z541,Z541⟩,⟨Z1624,Z5954,Z1624,Z1624⟩,⟨(R Z2344 u77 77),(R (R Z6870 u52 52) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3417,(R Z7395 u58 58),Z3417,Z3417⟩⟩,⟨⟨(R Z772 u77 77),Z5117,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6214 u54 54),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2483 112),(R Z7011 u54 54),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3641,(R Z7623 u54 54),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4020,(R Z7827 u58 58),(R Z190 u66 66)⟩,⟨(R u32 Z1206 32),(R Z5541 u29 29),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),Z6614,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7166 u54 54),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z383,Z4672,Z383,Z383⟩,⟨(R u96 Z1444 96),Z5697,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R Z6768 u89 89),Z2236,Z2236⟩,⟨Z3249,Z7289,Z3249,Z3249⟩⟩,⟨⟨Z590,Z4981,Z590,Z590⟩,⟨(R u96 Z1649 96),Z6038,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),(R Z6898 u58 58),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3447,(R Z7453 u77 77),Z3447,Z3447⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5150,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1918,(R Z6276 u54 54),Z1918,Z1918⟩,⟨Z2769,Z7032,Z2769,Z2769⟩,⟨Z3688,(R Z7708 u89 89),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7732 u89 89),(R u1 Z37 1)⟩,⟨(R Z1014 u52 52),Z5240,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1975 u98 98),Z6414,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2827,Z7064,Z2827,Z2827⟩⟩,⟨⟨Z289,Z4216,Z289,Z289⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z5597,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2133,(R (R Z6668 u52 52) u116 116),Z2133,Z2133⟩,⟨(R Z3100 u116 116),(R (R Z7197 u54 54) u77 77),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z481 u9 9),Z4767,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1535 32),(R Z5742 u29 29),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R Z6813 u54 54),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3319,(R (R (R Z7347 u52 52) u89 89) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z677,Z5028,Z677,Z677⟩,⟨(R u34 Z1730 34),Z6118,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2430 112),Z6930,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3519,(R Z7581 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R (R Z7788 u54 54) u58 58),(R u65 Z115 65)⟩,⟨(R u82 Z1133 82),(R Z5266 u29 29),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2016,(R Z6501 u89 89),Z2016,Z2016⟩,⟨(R Z2891 u116 116),(R Z7104 u58 58),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R Z326 u5 5),Z4488,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1374,Z5624,Z1374,Z1374⟩,⟨Z2185,Z6724,Z2185,Z2185⟩,⟨Z3153,(R Z7241 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z512,Z4822,Z512,Z512⟩,⟨(R u32 Z1581 32),Z5805,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2316,Z6856,Z2316,Z2316⟩,⟨Z3372,(R Z7378 u54 54),Z3372,Z3372⟩⟩,⟨⟨Z735,Z5067,Z735,Z735⟩,⟨(R Z1812 u115 115),(R Z6158 u58 58),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2471 48),(R Z6985 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3566,Z7611,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z159,Z3879,(R Z7812 u58 58),Z159⟩,⟨Z1181,Z5527,Z1181,Z1181⟩,⟨(R u48 Z2038 48),(R Z6582 u54 54),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2991,Z7148,Z2991,Z2991⟩⟩,⟨⟨Z350,Z4616,Z350,Z350⟩,⟨Z1411,(R Z5656 u29 29),Z1411,Z1411⟩,⟨Z2223,Z6744,Z2223,Z2223⟩,⟨Z3202,Z7274,Z3202,Z3202⟩⟩,⟨⟨Z550,Z4914,Z550,Z550⟩,⟨(R u32 Z1634 32),(R Z5970 u77 77),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2349 48),(R Z6874 u54 54),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3425,(R Z7416 u77 77),Z3425,Z3425⟩⟩,⟨⟨Z777,Z5129,Z777,Z777⟩,⟨(R (R Z1870 u98 98) u116 116),Z6230,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2515 113),(R (R Z7016 u52 52) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3649,(R Z7627 u58 58),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4052,(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116),(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),Z5559,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),Z6622,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3032,Z7175,Z3032,Z3032⟩⟩,⟨⟨Z392,Z4704,Z392,Z392⟩,⟨(R u96 Z1451 96),(R Z5710 u29 29),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,(R (R Z6773 u52 52) u116 116),Z2240,Z2240⟩,⟨Z3254,(R Z7300 u77 77),Z3254,Z3254⟩⟩,⟨⟨Z595,Z4990,Z595,Z595⟩,⟨(R u96 Z1653 96),Z6066,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),Z6904,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R (R (R Z7462 u52 52) u77 77) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z942,Z5158,Z942,Z942⟩,⟨Z1923,Z6290,Z1923,Z1923⟩,⟨Z2776,Z7037,Z2776,Z2776⟩,⟨Z3703,(R (R Z7713 u54 54) u89 89),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3823,(R Z7773 u58 58),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u82 Z1018 82),Z5248,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1989,(R (R Z6426 u52 52) u116 116),Z1989,Z1989⟩,⟨(R Z2834 u115 115),(R (R Z7071 u77 77) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z296 u66 66),Z4232,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1333 u18 18) u58 58),(R Z5603 u29 29),(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u34 Z2141 34),(R Z6676 u54 54),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3105,(R Z7201 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z489,(R Z4773 u29 29),Z489,Z489⟩,⟨(R u96 Z1549 96),(R Z5746 u29 29),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R Z6830 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3324,(R (R Z7364 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z694,Z5041,Z694,Z694⟩,⟨Z1765,Z6133,Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R (R (R Z6940 u52 52) u77 77) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3525,(R Z7587 u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R Z7795 u58 58),(R u65 Z125 65)⟩,⟨(R u82 Z1139 82),Z5286,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2020,(R (R (R Z6510 u52 52) u89 89) u116 116),Z2020,Z2020⟩,⟨(R u113 Z2927 113),(R (R (R Z7122 u52 52) u89 89) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z333,(R Z4524 u29 29),Z333,Z333⟩,⟨Z1383,Z5635,Z1383,Z1383⟩,⟨Z2189,(R Z6728 u58 58),Z2189,Z2189⟩,⟨Z3157,(R Z7246 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z529,Z4843,Z529,Z529⟩,⟨(R u96 Z1601 96),Z5841,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,(R Z6860 u58 58),Z2327,Z2327⟩,⟨Z3385,(R (R (R Z7383 u52 52) u54 54) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z739,Z5071,Z739,Z739⟩,⟨(R Z1817 u115 115),Z6168,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2475 112),(R Z6991 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3614,(R Z7615 u58 58),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z173,Z3883,(R (R (R Z7818 u52 52) u54 54) u116 116),Z173⟩,⟨Z1194,Z5531,Z1194,Z1194⟩,⟨(R u48 Z2047 48),Z6594,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2997 u114 114),(R Z7155 u58 58),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z354,Z4632,Z354,Z354⟩,⟨(R u32 Z1418 32),(R Z5661 u29 29),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2228,(R Z6753 u89 89),Z2228,Z2228⟩,⟨Z3210,(R (R (R Z7280 u52 52) u58 58) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z560,Z4923,Z560,Z560⟩,⟨(R u32 Z1639 32),Z6002,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2359 48),(R Z6881 u58 58),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3433,(R Z7421 u77 77),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5140 u29 29),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6252 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z7021,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3660,(R Z7698 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z261,Z4096,(R (R Z7838 u52 52) u116 116),Z261⟩,⟨(R u96 Z1232 96),Z5568,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6632 u52 52) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3041,Z7181,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z434 65),Z4734,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1458 96),(R Z5723 u29 29),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z6777,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3261,(R (R Z7304 u58 58) u77 77),Z3261,Z3261⟩⟩,⟨⟨Z612,(R Z5002 u29 29),Z612,Z612⟩,⟨(R u96 Z1657 96),Z6075,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,Z6910,Z2401,Z2401⟩,⟨Z3465,(R Z7470 u77 77),Z3465,Z3465⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5164,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u34 Z1942 34),(R Z6322 u77 77),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R Z2783 u114 114),(R Z7048 u54 54),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3710,(R (R (R (R Z7718 u52 52) u54 54) u89 89) u116 116),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7723 u54 54) u89 89),(R u65 Z25 65)⟩,⟨(R Z983 u81 81),(R Z5211 u29 29),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1959,(R (R Z6337 u58 58) u77 77),Z1959,Z1959⟩,⟨Z2796,Z7055,Z2796,Z2796⟩⟩,⟨⟨(R Z270 u5 5),Z4164,(R (R Z7843 u54 54) u58 58),(R Z270 u5 5)⟩,⟨(R u96 Z1242 96),Z5577,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2115,(R (R (R Z6654 u52 52) u54 54) u116 116),Z2115,Z2115⟩,⟨(R Z3050 u115 115),Z7187,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z470,Z4754,Z470,Z470⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5731 u29 29),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7326 u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z622,Z5014,Z622,Z622⟩,⟨(R u34 Z1723 34),(R Z6090 u58 58),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2406 48),Z6916,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3505,(R (R (R Z7477 u52 52) u77 77) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,Z7781,(R u1 Z92 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z5259 u29 29),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2004,Z6434,Z2004,Z2004⟩,⟨(R Z2865 u52 52),(R (R Z7079 u58 58) u77 77),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z308,Z4400,Z308,Z308⟩,⟨(R u82 Z1353 82),Z5613,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2168,Z6714,Z2168,Z2168⟩,⟨Z3133,(R Z7222 u54 54),Z3133,Z3133⟩⟩,⟨⟨Z501,Z4787,Z501,Z501⟩,⟨(R u96 Z1560 96),Z5766,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2308,(R Z6838 u89 89),Z2308,Z2308⟩,⟨Z3331,Z7370,Z3331,Z3331⟩⟩,⟨⟨Z716,Z5058,Z716,Z716⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6145 u52 52) u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2460 48),Z6964,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3540,Z7601,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3872,(R (R (R Z7803 u52 52) u54 54) u116 116),(R u65 Z130 65)⟩,⟨(R u21 Z1159 21),(R Z5459 u29 29),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2025,(R Z6528 u89 89),Z2025,Z2025⟩,⟨Z2973,(R Z7127 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z341,Z4564,Z341,Z341⟩,⟨Z1404,Z5642,Z1404,Z1404⟩,⟨Z2205,Z6735,Z2205,Z2205⟩,⟨(R (R Z3184 u54 54) u58 58),Z7264,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R Z536 u9 9),Z4861,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1606 96),Z5855,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,(R Z6866 u58 58),Z2338,Z2338⟩,⟨Z3397,(R Z7388 u54 54),Z3397,Z3397⟩⟩,⟨⟨Z769,Z5106,Z769,Z769⟩,⟨(R Z1843 u52 52),Z6206,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2480 112),Z7008,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3620,(R (R (R Z7620 u52 52) u58 58) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z187,Z3984,(R Z7823 u54 54),Z187⟩,⟨Z1199,(R Z5538 u29 29),Z1199,Z1199⟩,⟨(R u112 Z2064 112),(R Z6610 u54 54),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,(R (R Z7162 u52 52) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z379,Z4656,Z379,Z379⟩,⟨(R u32 Z1431 32),Z5683,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,Z6760,Z2233,Z2233⟩,⟨Z3235,(R Z7285 u54 54),Z3235,Z3235⟩⟩,⟨⟨Z567,(R Z4968 u29 29),Z567,Z567⟩,⟨(R u96 Z1646 96),Z6022,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),Z6894,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3443,(R (R Z7440 u77 77) u89 89),Z3443,Z3443⟩⟩,⟨⟨(R u82 Z920 82),(R Z5146 u29 29),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1906,(R (R Z6270 u52 52) u116 116),Z1906,Z1906⟩,⟨(R u113 Z2724 113),(R (R Z7026 u52 52) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3670,(R Z7705 u89 89),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7728 u89 89),(R u65 Z32 65)⟩,⟨(R (R Z988 u81 81) u115 115),Z5227,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R Z1971 u98 98),(R Z6406 u89 89),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2821,Z7061,Z2821,Z2821⟩⟩,⟨⟨Z277,Z4196,(R Z7850 u58 58),Z277⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z5589,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨Z2125,(R (R (R Z6662 u52 52) u58 58) u116 116),Z2125,Z2125⟩,⟨(R Z3077 u52 52),(R Z7194 u77 77),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z475,Z4761,Z475,Z475⟩,⟨(R u32 Z1532 32),(R Z5737 u29 29),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6809,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7344 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u29 29),Z5020,(R (R (R Z644 u5 5) u9 9) u29 29),(R (R (R Z644 u5 5) u9 9) u29 29)⟩,⟨(R u34 Z1727 34),Z6106,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u48 Z2411 48),(R (R Z6926 u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3512,(R (R Z7487 u58 58) u77 77),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3857,(R (R Z7785 u52 52) u116 116),(R u1 Z102 1)⟩,⟨(R u21 Z1098 21),(R Z5263 u29 29),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2010,(R Z6497 u89 89),Z2010,Z2010⟩,⟨Z2876,(R (R Z7101 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨Z320,Z4464,Z320,Z320⟩,⟨Z1363,Z5619,Z1363,Z1363⟩,⟨Z2181,(R Z6720 u89 89),Z2181,Z2181⟩,⟨Z3145,Z7226,Z3145,Z3145⟩⟩,⟨⟨(R Z509 u66 66),Z4816,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1578 32),Z5797,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R Z6851 u54 54),Z2313,Z2313⟩,⟨Z3339,(R Z7374 u58 58),Z3339,Z3339⟩⟩,⟨⟨(R Z721 u77 77),Z5064,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1796,Z6153,Z1796,Z1796⟩,⟨(R u48 Z2465 48),Z6969,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3559,(R (R Z7606 u52 52) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z153,Z3876,(R (R Z7807 u52 52) u116 116),Z153⟩,⟨Z1167,(R Z5521 u29 29),Z1167,Z1167⟩,⟨Z2029,Z6574,Z2029,Z2029⟩,⟨Z2984,(R Z7140 u54 54),Z2984,Z2984⟩⟩,⟨⟨Z347,Z4592,Z347,Z347⟩,⟨(R Z1408 u89 89),Z5650,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2217,Z6741,Z2217,Z2217⟩,⟨Z3192,(R Z7269 u58 58),Z3192,Z3192⟩⟩,⟨⟨Z544,Z4911,Z544,Z544⟩,⟨(R u32 Z1630 32),Z5958,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2345 u77 77),(R (R (R Z6871 u52 52) u58 58) u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3418,(R Z7396 u58 58),Z3418,Z3418⟩⟩,⟨⟨(R Z773 u77 77),Z5118,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6221 u58 58),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2484 112),Z7012,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3644,(R (R Z7624 u54 54) u58 58),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4028,(R Z7830 u58 58),(R Z191 u66 66)⟩,⟨(R u32 Z1209 32),Z5543,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),(R Z6617 u58 58),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3026,(R Z7170 u58 58),Z3026,Z3026⟩⟩,⟨⟨Z385,Z4676,Z385,Z385⟩,⟨(R u96 Z1445 96),Z5704,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,Z6770,Z2237,Z2237⟩,⟨Z3250,(R Z7290 u58 58),Z3250,Z3250⟩⟩,⟨⟨Z591,Z4982,Z591,Z591⟩,⟨(R u96 Z1650 96),(R Z6042 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z6900,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3449,(R Z7454 u77 77),Z3449,Z3449⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5151,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1919,Z6280,Z1919,Z1919⟩,⟨Z2770,(R Z7034 u58 58),Z2770,Z2770⟩,⟨Z3697,(R (R Z7709 u58 58) u89 89),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3763,Z7769,(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5242,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R Z1976 u98 98),Z6417,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2828,Z7066,Z2828,Z2828⟩⟩,⟨⟨Z293,Z4220,Z293,Z293⟩,⟨Z1307,(R Z5599 u29 29),Z1307,Z1307⟩,⟨Z2134,(R (R Z6670 u52 52) u116 116),Z2134,Z2134⟩,⟨Z3101,(R Z7198 u77 77),Z3101,Z3101⟩⟩,⟨⟨(R Z484 u9 9),Z4769,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1546 96),(R Z5743 u29 29),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z6814,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,(R Z7349 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z678,Z5036,Z678,Z678⟩,⟨(R u50 (R u34 Z1731 34) 50),Z6120,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2431 112),(R Z6933 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3521,(R (R (R Z7582 u52 52) u89 89) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R Z7789 u54 54),(R u65 Z116 65)⟩,⟨(R u82 Z1134 82),(R Z5267 u29 29),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2017,(R Z6502 u89 89),Z2017,Z2017⟩,⟨(R Z2892 u116 116),(R Z7119 u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z328,Z4492,Z328,Z328⟩,⟨Z1375,Z5625,Z1375,Z1375⟩,⟨(R Z2186 u98 98),(R (R Z6725 u52 52) u116 116),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3154,(R (R (R Z7242 u52 52) u89 89) u116 116),Z3154,Z3154⟩⟩,⟨⟨Z518,Z4828,Z518,Z518⟩,⟨(R u32 Z1582 32),Z5809,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2317,(R (R Z6857 u52 52) u116 116),Z2317,Z2317⟩,⟨Z3375,Z7379,Z3375,Z3375⟩⟩,⟨⟨Z736,Z5068,Z736,Z736⟩,⟨Z1813,Z6162,Z1813,Z1813⟩,⟨(R u112 Z2472 112),(R (R (R Z6986 u52 52) u89 89) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3572,(R (R Z7612 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3880,Z7813,Z164⟩,⟨Z1191,Z5528,Z1191,Z1191⟩,⟨(R u48 Z2039 48),(R Z6584 u54 54),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2993 u114 114),(R Z7149 u58 58),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z351,Z4620,Z351,Z351⟩,⟨(R Z1412 u89 89),(R Z5657 u29 29),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2224,(R Z6745 u58 58),Z2224,Z2224⟩,⟨Z3206,Z7277,Z3206,Z3206⟩⟩,⟨⟨Z554,Z4915,Z554,Z554⟩,⟨(R u32 Z1636 32),(R Z5986 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R (R Z6875 u54 54) u58 58),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5137,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨(R u113 Z2516 113),(R Z7017 u54 54),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3651,Z7628,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4056,(R (R (R Z7835 u52 52) u54 54) u116 116),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z5564,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,(R (R Z6629 u52 52) u116 116),Z2083,Z2083⟩,⟨Z3035,(R Z7177 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z403,Z4708,Z403,Z403⟩,⟨(R u96 Z1452 96),(R Z5715 u29 29),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,(R Z6774 u54 54),Z2241,Z2241⟩,⟨Z3255,(R (R (R Z7301 u52 52) u77 77) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z599,Z4996,Z599,Z599⟩,⟨(R u96 Z1654 96),Z6070,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),(R Z6906 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R (R Z7465 u58 58) u77 77),Z3455,Z3455⟩⟩,⟨⟨Z953,Z5159,Z953,Z953⟩,⟨Z1924,(R Z6298 u77 77),Z1924,Z1924⟩,⟨Z2780,(R Z7042 u89 89),Z2780,Z2780⟩,⟨Z3704,(R Z7714 u89 89),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3824,Z7775,Z88⟩,⟨(R u82 Z1027 82),Z5249,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1990,(R (R Z6427 u52 52) u116 116),Z1990,Z1990⟩,⟨(R Z2835 u115 115),(R Z7075 u77 77),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z298 u66 66),Z4236,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u82 Z1347 82),(R Z5606 u29 29),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u34 Z2145 34),(R Z6684 u54 54),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3108,(R Z7216 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z491,Z4774,Z491,Z491⟩,⟨(R u96 Z1556 96),(R Z5748 u29 29),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,(R Z6831 u89 89),Z2295,Z2295⟩,⟨Z3325,(R Z7365 u54 54),Z3325,Z3325⟩⟩,⟨⟨Z695,Z5042,Z695,Z695⟩,⟨Z1770,Z6134,Z1770,Z1770⟩,⟨(R u112 Z2435 112),(R Z6942 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3528,Z7597,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R (R Z7797 u52 52) u116 116),(R u65 Z126 65)⟩,⟨(R u82 Z1140 82),Z5357,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2021,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2021,Z2021⟩,⟨(R u113 Z2930 113),(R (R Z7123 u54 54) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z334,(R Z4528 u29 29),Z334,Z334⟩,⟨Z1385,Z5636,Z1385,Z1385⟩,⟨Z2191,Z6729,Z2191,Z2191⟩,⟨Z3158,(R Z7247 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z530,Z4848,Z530,Z530⟩,⟨(R u96 Z1602 96),Z5842,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,Z6861,Z2329,Z2329⟩,⟨Z3388,(R (R Z7384 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z740,Z5072,Z740,Z740⟩,⟨Z1818,Z6170,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z7002,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3615,Z7616,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z175,Z3885,(R (R Z7819 u52 52) u116 116),Z175⟩,⟨(R Z1195 u85 85),(R Z5534 u29 29),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2048 48),Z6602,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),(R (R (R Z7158 u52 52) u54 54) u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z366,Z4636,Z366,Z366⟩,⟨(R u32 Z1419 32),(R Z5662 u29 29),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z6755,Z2229,Z2229⟩,⟨Z3211,(R (R Z7281 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z561,(R Z4926 u29 29),Z561,Z561⟩,⟨(R u32 Z1642 32),(R (R Z6006 u52 52) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),(R Z6882 u58 58),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,(R Z7422 u77 77),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5141 u29 29),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6258,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),(R (R (R Z7022 u52 52) u54 54) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3663,(R (R (R Z7699 u52 52) u89 89) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z262,Z4120,(R (R Z7839 u52 52) u116 116),Z262⟩,⟨(R u96 Z1235 96),Z5570,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6640,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R (R Z7182 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z441 65),Z4739,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z5725 u29 29),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6780 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3262,(R Z7305 u77 77),Z3262,Z3262⟩⟩,⟨⟨Z613,(R Z5003 u29 29),Z613,Z613⟩,⟨(R u96 Z1658 96),Z6076,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R (R Z6911 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3467,(R (R Z7471 u58 58) u77 77),Z3467,Z3467⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5172,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1948 u54 54),(R Z6324 u77 77),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2785 u114 114),Z7049,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3715,(R (R (R Z7719 u52 52) u89 89) u116 116),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30308 ok30308)
