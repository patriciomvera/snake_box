import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s32112 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3359103) (lf 1098989367538040902) (lf 1171593)) (node (lf 128655344124075) (lf 9298140900131284402234) (lf 128655344124075) (lf 128655344124075)) (node (lf 129207314784459) (lf 137449758998598) (lf 129207314784459) (lf 129207314784459)) (node (lf 9445732885817342951584) (lf 9002893894868871446548) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1187857) (lf 1134990677303001112) (lf 1187857) (lf 1187857)) (node (lf 3892740147) (lf 1125988426656464904) (lf 3892740147) (lf 3892740147)) (node (lf 16174948497) (lf 6272640657369000624136) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 134150485868566) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210760) (lf 7527046288075924013086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67624059232307) (lf 88520618721300) (lf 67624059232307) (lf 67624059232307)) (node (lf 122609976631447) (lf 7748398199865981878284) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 11006427172) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 7600977387255553949740) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292319) (lf 91270270205990) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 801718803695550478) (lf 6241869909) (lf 6241869909)) (node (lf 3457321) (lf 9224281857446180896810) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11342585993) (lf 7822122127965194256400) (lf 1126034055449444422) (lf 11342585993)) (node (lf 97318390292621) (lf 9150548944137946316878) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 14093918290) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711983305) (lf 9932996628) (lf 16711983305) (lf 16711983305))) (node (node (lf 97316510998665) (lf 7600770212876601507868) (lf 97316510998665) (lf 97316510998665)) (node (lf 93091568025198314593337380) (lf 882782501436162060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995625029) (lf 74774039019528) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975031351) (lf 765696603746287642) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738740763) (lf 8043618172535514284062) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393259) (lf 88520752939030) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385241) (lf 9395814412) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 9076563787469136674854) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2953117733) (lf 9372080992216517935150) (lf 2953117733) (lf 2953117733)) (node (lf 1548449) (lf 909820594022334506) (lf 1548449) (lf 1548449)) (node (lf 14832803997) (lf 1098956382189174798) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 9224254840246463135794) (lf 3506497) (lf 3506497)))) (node (node (node (lf 41783321034765) (lf 8043564121643404345360) (lf 137453047332946) (lf 41783321034765)) (node (lf 11142112670088899674150) (lf 9372081032898448162936) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 52232104534031) (lf 1126035157578367094) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727060930637) (lf 7748380190965030502422) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525703317) (lf 6862972507520915324956) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669491) (lf 1157506477624295438) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330785941) (lf 137448081276936) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515480) (lf 945840589646643226) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 51129237069845) (lf 9371927861033094037534) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227823600260169882) (lf 882794047985975322) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909905995) (lf 7231790287708884205582) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 9224281855247157641254) (lf 2105593) (lf 2105593))) (node (node (lf 12282355879) (lf 1135024762163740724) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 945853789087875122) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 137448483930126) (lf 14967070927) (lf 14967070927)) (node (lf 3391835) (lf 9002956961756329164850) (lf 3391835) (lf 3391835)))) (node (node (node (lf 43433863667727) (lf 7526974227183351070744) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288670225) (lf 765686712101060616) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 9002677715489687502856) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 9002812831175090257942) (lf 16846348531) (lf 16846348531))) (node (node (lf 100615985504407) (lf 9371783744745506291740) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639543) (lf 10805690382) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 9224038646573628030988) (lf 1761367) (lf 1761367)) (node (lf 68177976049722) (lf 135250265948186) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 8117414157133615890572) (lf 918828887084269612) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091053) (lf 765702107411333156) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 6272631653468280750094) (lf 138003676356819) (lf 138003676356819)) (node (lf 3473689) (lf 7453367404769078444074) (lf 3473689) (lf 3473689))) (node (node (lf 101716168319113) (lf 9372026953419035902006) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101460473106039095304) (lf 1157559257807093828) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 729121) (lf 7231889370199221420052) (lf 729121) (lf 729121)) (node (lf 3482023) (lf 7748542345840383574084) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1368207) (lf 3473791) (lf 14093533254) (lf 1368207)) (node (lf 59926672416811) (lf 9372026955618059157562) (lf 59926672416811) (lf 59926672416811)) (node (lf 128656686547147) (lf 13556596769) (lf 128656686547147) (lf 128656686547147)) (node (lf 16242262244) (lf 1098959680724058132) (lf 16242262244) (lf 16242262244))) (node (node (lf 26939175854089) (lf 8043699234030272217112) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053390700723) (lf 1157506477490077708) (lf 133053390700723) (lf 133053390700723)) (node (lf 5772050515) (lf 765686708141637640) (lf 5772050515) (lf 5772050515)) (node (lf 9298276040563618513108) (lf 738675005982015514) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 119307280507029) (lf 819741997224329246) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576050203) (lf 88520619032596) (lf 34638576050203) (lf 34638576050203)) (node (lf 999917878962176150) (lf 7748434228663000907788) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727329366077) (lf 115459727441956) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843072142) (lf 9298086849239174463532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 11141390374) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 97866064740366) (lf 6241820749) (lf 6241820749)) (node (lf 3522863) (lf 9076743933653255077930) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13490266249) (lf 6862900443329807499280) (lf 13556875338) (lf 13490266249)) (node (lf 97318390243469) (lf 9371927887421373104206) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 1108000967859552338) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712081577) (lf 135249863294996) (lf 16712081577) (lf 16712081577))) (node (node (lf 7674638256168252850316) (lf 8855148809891132719132) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772796967) (lf 909804099200434188) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 7748542312855034740744) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204444672215) (lf 9002776804577094483994) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 49481915809819) (lf 9371783745845017919518) (lf 49481915809819) (lf 49481915809819)) (node (lf 105015911211163) (lf 141297311383574) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 909804097791148044) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889919) (lf 801732000385220646) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11544101029) (lf 954865381221548084) (lf 11544101029) (lf 11544101029)) (node (lf 2105529) (lf 141298653560874) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 111060204470286) (lf 1826911) (lf 1826911)) (node (lf 3424585) (lf 11945951282) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112710479126669) (lf 7600977371862391160848) (lf 16778215532) (lf 112710479126669)) (node (lf 105015105904783) (lf 10805583942) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 630578721870413832) (lf 114912858300559) (lf 114912858300559)) (node (lf 68177238007884) (lf 7231889371298733047830) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 14228357269) (lf 981870486713958428) (lf 14228357269) (lf 14228357269)) (node (lf 100617327796375) (lf 747686058359308302) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 6051171644292049518604) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130805) (lf 1107970178647900186) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663781805736280076) (lf 774711498374479912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 909815645750247450) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694811) (lf 81373390077966) (lf 67626072694811) (lf 67626072694811)) (node (lf 3482023) (lf 11140956198) (lf 3482023) (lf 3482023))) (node (node (lf 26940786647049) (lf 8043618185729653817398) (lf 26940786647049) (lf 26940786647049)) (node (lf 125358017413317) (lf 1157560356110778418) (lf 125358017413317) (lf 125358017413317)) (node (lf 17114587351) (lf 82473304375316) (lf 17114587351) (lf 17114587351)) (node (lf 3408225) (lf 1098976173398786098) (lf 3408225) (lf 3408225)))) (node (node (node (lf 42884040736783) (lf 7526983234382605828120) (lf 42884040736783) (lf 42884040736783)) (node (lf 11879702697) (lf 74775448305672) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 82472499068936) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 9002893895968383074326) (lf 16846315699) (lf 16846315699))) (node (node (lf 118209782161559) (lf 9371864809538799108124) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825541145) (lf 1107974028549603342) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254295) (lf 693631313126834188) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204713140443) (lf 747687702794911780) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52228882915351) (lf 981879282806980652) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 945846092506480676) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356763) (lf 90169483231246) (lf 138003676356763) (lf 138003676356763)) (node (lf 3391773) (lf 9076680883258471776298) (lf 3391773) (lf 3391773))) (node (node (lf 6789194545579406164104) (lf 8043681238323460374586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14564270277) (lf 111059332055110) (lf 14564270277) (lf 14564270277)) (node (lf 1827025) (lf 9002776801278559600660) (lf 1827025) (lf 1827025)) (node (lf 3408249) (lf 945863681135755332) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 22541666230281) (lf 6346364587667236257808) (lf 884806) (lf 22541666230281)) (node (lf 59926403964941) (lf 9372026963314640552008) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 1098989370558283850) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 909808495837659156) (lf 16443547845) (lf 16443547845))) (node (node (lf 82208726765350394861289480) (lf 9372026936926361485336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339638579237) (lf 1157509776025010188) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361361107) (lf 9002776794681489833992) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982748884) (lf 6272640667264605274138) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7969714099905612644488) (lf 981871586225586206) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 67623924883483) (lf 1107974028952256532) (lf 67623924883483) (lf 67623924883483)) (node (lf 1108007568553951382) (lf 9224173754562449391628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245757) (lf 135250937036836) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 9372080991117006307372) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 1157560355305472038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241755165) (lf 7748515294555805351950) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 134151828045866) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261243017) (lf 6420241635954756255760) (lf 137452510462026) (lf 110512261243017)) (node (lf 846773498580123788) (lf 9372026969911710318676) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8117504253868195217548) (lf 141303619682412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355549839528) (lf 6125012669280108625942) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 29139004497941) (lf 6862945485923151052828) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 141296640294924) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762089264516544363790356) (lf 945830695786921992) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805995245751) (lf 7748434236359582302234) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120409073901723) (lf 9371864810638310735902) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001260109995) (lf 1157559254720086038) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 9396125708) (lf 14564368585) (lf 14564368585)) (node (lf 1153061708849987774) (lf 945847186716409894) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1368103) (lf 927853678659469364) (lf 1368103) (lf 1368103)) (node (lf 9445588753034933305504) (lf 17248370730) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 115458251046926) (lf 6376087583) (lf 6376087583)) (node (lf 3539277) (lf 7748542335944778924082) (lf 3539277) (lf 3539277)))) (node (node (node (lf 112160656195725) (lf 7896134284241535614992) (lf 137455463252086) (lf 112160656195725)) (node (lf 855780697969049742) (lf 1157502079175065608) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114363102478478) (lf 78074452492296) (lf 114363102478478) (lf 114363102478478)) (node (lf 1974385) (lf 9002776802378071228438) (lf 1974385) (lf 1974385))) (node (node (lf 47830836387863) (lf 7379535384781250838556) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 801718807654973454) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 639588120148426764) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114361) (lf 945840591391571994) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572230805) (lf 9371864816135868874792) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107765) (lf 10805788698) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 7453160223793056235534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408145) (lf 135251071254566) (lf 3408145) (lf 3408145))) (node (node (lf 97318121824421) (lf 9371864823832450269238) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 107762944622660) (lf 5302198343) (lf 5302198343)) (node (lf 17114587295) (lf 84672327663636) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 9224471013028577312818) (lf 3514795) (lf 3514795)))) (node (node (node (lf 96217938927759) (lf 774702702281457688) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 1157540562082611208) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 693629114103578632) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 10066903062) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429905047) (lf 9150566931048665137180) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 725164212334313492) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 90169349013516) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578660539) (lf 93469494558756) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 34636696838159) (lf 1144008871808237612) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 11006910500) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 7231889366900686536718) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522845) (lf 93465736691754) (lf 3522845) (lf 3522845))) (node (node (lf 3892674603) (lf 9371864826031473524794) (lf 3892674603) (lf 3892674603)) (node (lf 972891882211803272) (lf 17247862854) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1810641) (lf 97866467393556) (lf 1810641) (lf 1810641)) (node (lf 3506553) (lf 1107993268392394820) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 39584029343753) (lf 5829873768000938803216) (lf 16375513158) (lf 39584029343753)) (node (lf 59926403915789) (lf 9372026965513663807564) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 115459526328402) (lf 59928820162629) (lf 59928820162629)) (node (lf 974887) (lf 945837292856688660) (lf 974887) (lf 974887))) (node (node (lf 82209907429036952849055752) (lf 711654506521411612) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64324987412517) (lf 765700456734605324) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055538430163) (lf 97865662087176) (lf 133055538430163) (lf 133055538430163)) (node (lf 69827109511223) (lf 7748380193164053757978) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 7527109338470707314718) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 1157516373765963798) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901719) (lf 9002893890470824935436) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606779068) (lf 765703200816054310) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319065) (lf 8043708253324154880046) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 882798996258062378) (lf 1564833) (lf 1564833)) (node (lf 16980353243) (lf 909805195021041678) (lf 16980353243) (lf 16980353243)) (node (lf 3375425) (lf 882803388197666866) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42333143965709) (lf 7895981161854204739600) (lf 14093746258) (lf 42333143965709)) (node (lf 26941189349415) (lf 9298239996915272777818) (lf 26941189349415) (lf 26941189349415)) (node (lf 990906280989720716) (lf 17248993398) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16846250187) (lf 9002704744784033169430) (lf 16846250187) (lf 16846250187))) (node (node (lf 28589181566997) (lf 7600833263271384809500) (lf 28589181566997) (lf 28589181566997)) (node (lf 93696104730989123407855638) (lf 1157559254048997388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771155) (lf 1098953083654602760) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117028513516011702) (lf 882790194058133530) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 119859250954395) (lf 8043744273325080887326) (lf 119859250954395) (lf 119859250954395)) (node (lf 9224227824150620029098) (lf 765700457674129434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 135249326424076) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 1107976775717666854) (lf 1056889) (lf 1056889))) (node (node (lf 29689901285415) (lf 981897974504865844) (lf 29689901285415) (lf 29689901285415)) (node (lf 46184589230149) (lf 1157562554597195818) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604047) (lf 1098956382189486094) (lf 8523604047) (lf 8523604047)) (node (lf 3539285) (lf 9076707909254282559538) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1171471) (lf 9372080975723843518480) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 1157506477221642248) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 6567707497755597504520) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 801723201742061590) (lf 16577896691) (lf 16577896691))) (node (node (lf 47281013456919) (lf 8043618171436002656284) (lf 47281013456919) (lf 47281013456919)) (node (lf 9076653869361651826838) (lf 1157536164438687758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 6272559594774731063308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827377979451) (lf 9224317877447106904090) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121506572181645) (lf 7527055302971760164908) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107373) (lf 1107974029354909722) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139083) (lf 693632412638461966) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522833) (lf 7231925411090868355114) (lf 3522833) (lf 3522833))) (node (node (lf 12416524455) (lf 9371900852629469298742) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 141300398391364) (lf 1646665) (lf 1646665)) (node (lf 1056863) (lf 738671709997269012) (lf 1056863) (lf 1056863)) (node (lf 3375473) (lf 13153910852) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13892837519) (lf 819738698689445912) (lf 13892837519) (lf 13892837519)) (node (lf 16174686353) (lf 1098953083653988360) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9002704737087451774984) (lf 16174948557) (lf 16174948557)) (node (lf 68177774944340) (lf 111060741341206) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 31337759301653) (lf 6862945487022662680606) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622809) (lf 765700457271476244) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215052822) (lf 747674511205515276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372081034555501002938) (lf 107763145932836) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 87421577519247) (lf 9150422824656682041388) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 1157518573862993958) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 93468018163726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473695) (lf 1125993373518839850) (lf 3473695) (lf 3473695))) (node (node (lf 129205167055019) (lf 8043735281518988918842) (lf 129205167055019) (lf 129205167055019)) (node (lf 6040420427) (lf 2105414) (lf 6040420427) (lf 6040420427)) (node (lf 2105561) (lf 882786895523250196) (lf 2105561) (lf 2105561)) (node (lf 3416479) (lf 9224471022924181962820) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1237129) (lf 3383707) (lf 1107996566926999622) (lf 1237129)) (node (lf 1417261) (lf 9371927876426256826426) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 945866983227408458) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925349) (lf 945837291111759892) (lf 1925349) (lf 1925349))) (node (node (lf 9346855575561) (lf 9371765728147973521432) (lf 9346855575561) (lf 9346855575561)) (node (lf 3892756531) (lf 725157614727577612) (lf 3892756531) (lf 3892756531)) (node (lf 1728595) (lf 91268592222216) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 135249997512726) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054252200188107194376) (lf 7600833264370896437278) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624059232299) (lf 141297176854548) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804116164759) (lf 93467883945996) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084845) (lf 1098968476817080356) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122608365592719) (lf 9150503889449974857772) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325175) (lf 909818394999078950) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 7453286324582622838798) (lf 6241869901) (lf 6241869901)) (node (lf 3391789) (lf 945849387484594218) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490069641) (lf 7895909104260166680592) (lf 1126035154961088582) (lf 13490069641)) (node (lf 103915460059301) (lf 9298122896727891165262) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 17248698450) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711983273) (lf 1098959680724369428) (lf 16711983273) (lf 16711983273))) (node (node (lf 114908697043081) (lf 7822131141761518780444) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 88520081850380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 9127378952) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 7748398207562563272730) (lf 7986667575) (lf 7986667575))) (node (node (lf 31887850700827) (lf 8855274911780210950174) (lf 31887850700827) (lf 31887850700827)) (node (lf 138001394393243) (lf 141297311072278) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 1098955282677547020) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893577273406) (lf 9224137740059081523238) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 3489988645) (lf 954863182198259764) (lf 3489988645) (lf 3489988645)) (node (lf 2105533) (lf 909820591874850858) (lf 2105533) (lf 2105533)) (node (lf 16980353229) (lf 1107963581578133518) (lf 16980353229) (lf 16980353229)) (node (lf 3522881) (lf 909824986230341682) (lf 3522881) (lf 3522881)))) (node (node (node (lf 41784394776589) (lf 954842291477315600) (lf 9224471030620763357266) (lf 41784394776589)) (node (lf 11142112670088899641358) (lf 88520082333708) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100948774286038799349235726) (lf 6124949611188743929864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 747680008763654166) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10470228117) (lf 7527055294175667142684) (lf 10470228117) (lf 10470228117)) (node (lf 135802102669479) (lf 1157507577135939598) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 9076897037348888281096) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 84669643669530) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237069837) (lf 9372026940224896368670) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 84667093229594) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 666610814874189838) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105585) (lf 115459861659686) (lf 2105585) (lf 2105585))) (node (node (lf 100067236446375) (lf 1144046255204073524) (lf 100067236446375) (lf 100067236446375)) (node (lf 125908377247941) (lf 141299190431794) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587355) (lf 9076897040647423164430) (lf 17114587355) (lf 17114587355)) (node (lf 3490139) (lf 9076743938051301589042) (lf 3490139) (lf 3490139)))) (node (node (node (lf 25290780835855) (lf 8043483061248158040088) (lf 25290780835855) (lf 25290780835855)) (node (lf 7583703081) (lf 801729253485199368) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 5682272789415183171592) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 9076599807470062682134) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 8043681221830785957916) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 17248141326) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587207) (lf 675616914617319436) (lf 48934106587207) (lf 48934106587207)) (node (lf 69277487677498) (lf 137449289236506) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1302559) (lf 927836086473228332) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 1157518573728776228) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 7453223274187839537166) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 882798992701292586) (lf 3490073) (lf 3490073))) (node (node (lf 12416524453) (lf 9298276005921082507318) (lf 12416524453) (lf 12416524453)) (node (lf 12101460473106039078920) (lf 1126007669787672644) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 106390194915959185433296928) (lf 765693305211404308) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506545) (lf 909834884116725828) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1368215) (lf 3506559) (lf 1098993765584617542) (lf 1368215)) (node (lf 33538124898341) (lf 9298276008120105762874) (lf 33538124898341) (lf 33538124898341)) (node (lf 128657491853515) (lf 13557309514) (lf 128657491853515) (lf 128657491853515)) (node (lf 2007269) (lf 1107966880113016852) (lf 2007269) (lf 2007269))) (node (node (lf 26939175837705) (lf 9371864807339775852568) (lf 26939175837705) (lf 26939175837705)) (node (lf 16241836211) (lf 725162012774154252) (lf 16241836211) (lf 16241836211)) (node (lf 6040485971) (lf 7748398197666958622728) (lf 6040485971) (lf 6040485971)) (node (lf 1135043461982863588) (lf 7748371185964799000602) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101715094446217) (lf 837756396002246686) (lf 101715094446217) (lf 101715094446217)) (node (lf 32439015923739) (lf 141297177165844) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571222) (lf 801717706734059532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 11006738468) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 9298122878036193493036) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 17248337958) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 9002812826777043746830) (lf 8389369941) (lf 8389369941)) (node (lf 3391797) (lf 9224317886243199926314) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001391241) (lf 7526983229984559317008) (lf 1098989367538319434) (lf 92919001391241)) (node (lf 103915460010125) (lf 9372026966613175435342) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1126015366369067090) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174882985) (lf 137448886583316) (lf 16174882985) (lf 16174882985))) (node (node (lf 7674638256168252850312) (lf 9150296715071022415900) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 31339772796951) (lf 945844441829752844) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995510293) (lf 909801898767892488) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204444672183) (lf 9076563780872066908186) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102815008792731) (lf 8043681222930297585694) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610987) (lf 10805755926) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384969) (lf 111060070252556) (lf 14564384969) (lf 14564384969)) (node (lf 140204310257855) (lf 97867675353126) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125355869667493) (lf 981886979388424244) (lf 125355869667493) (lf 125355869667493)) (node (lf 1450145) (lf 11408850977) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 9002920913168100835342) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 1098976173398474802) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552868493) (lf 7896125277042280857616) (lf 1126034055449444460) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 17247862817) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 6272532570977943535624) (lf 122609439694991) (lf 122609439694991)) (node (lf 68177238007852) (lf 765694404723032086) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 116558702772373) (lf 6863008536317934354460) (lf 116558702772373) (lf 116558702772373)) (node (lf 135801968418983) (lf 765700456868823054) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 6272532573176966791180) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130777) (lf 1125984577425817626) (lf 16712130777) (lf 16712130777))) (node (node (lf 85837127663781805736230924) (lf 954855485616848936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 945844442769276954) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 9002677718788222386190) (lf 67626072629275) (lf 67626072629275)) (node (lf 3514795) (lf 1098969576329019430) (lf 3514795) (lf 3514795))) (node (node (lf 31338833158153) (lf 9150422830154240180278) (lf 31338833158153) (lf 31338833158153)) (node (lf 125358554284229) (lf 1125997771565187105) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967038111) (lf 6051225691885624573972) (lf 14967038111) (lf 14967038111)) (node (lf 3440993) (lf 134152364916786) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10671497359) (lf 7600770210677578252312) (lf 10671497359) (lf 10671497359)) (node (lf 11879702673) (lf 141296371548168) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 9076473698983914684424) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 909809593067552790) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282224791) (lf 8043735265026314502172) (lf 12282224791) (lf 12282224791)) (node (lf 8120639529) (lf 1125988427059118094) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470487) (lf 693631315676971020) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067229403) (lf 91270471270436) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 34636696870927) (lf 1080958476085526572) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 90170758889508) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 9002749776382260445198) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440925) (lf 9224254835848416624682) (lf 3440925) (lf 3440925))) (node (node (lf 1400875) (lf 8043699252721969889338) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 115459526115398) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105567) (lf 801722102230433812) (lf 2105567) (lf 2105567)) (node (lf 3424633) (lf 115461874925636) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 40133852274697) (lf 7526956208386795044880) (lf 134148204101702) (lf 40133852274697)) (node (lf 26941055082509) (lf 9371873843126332932172) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 1157559258209747018) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 111060607123476) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907356971112272592904) (lf 9298275989428408090648) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325255864371) (lf 738678858970333196) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970954121427) (lf 9224137723566407106568) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2023543) (lf 6567788572444494970906) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 8043600158137004769310) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94902964506261946789871642) (lf 1125988427461771284) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777753) (lf 882782497476739084) (lf 1777753) (lf 1777753)) (node (lf 139105067049149) (lf 137449960325156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270353) (lf 9297996778346138517550) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 1125991177113255974) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 107761669537806) (lf 8389369885) (lf 8389369885)) (node (lf 3359035) (lf 135251339690026) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294652559497) (lf 774698304234946576) (lf 9076897073632771997770) (lf 900812294652559497)) (node (lf 846771849111306380) (lf 9372026971011221946454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 936861435992506508) (lf 141303753916524) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131956697792680) (lf 693636810684973078) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 46731190542357) (lf 8043537106642709839900) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633258023) (lf 10805673996) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400632852) (lf 115457848393736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310192311) (lf 97866870046746) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102265185861787) (lf 7896134291938117009438) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001260109979) (lf 1157560354231730198) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885013) (lf 1098955282677858316) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 91266713436198) (lf 2105473) (lf 2105473))) (node (node (lf 3154452519) (lf 954875276826345524) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 1098971778372239402) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 9002956941965119864846) (lf 6376054863) (lf 6376054863)) (node (lf 3359055) (lf 909824988512075826) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112161729937549) (lf 8043708236831480463376) (lf 9224480056511715786868) (lf 112161729937549)) (node (lf 3288719405) (lf 725157614459142152) (lf 3288719405) (lf 3288719405)) (node (lf 999913480378728590) (lf 9002650693891923230728) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1657395039200477232) (lf 9076563778673043652630) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 47832447000599) (lf 7527109337371195686940) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 882794047180668942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 78074720927756) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812229816) (lf 115459056353306) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386186381) (lf 9372026945722454507560) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094009373) (lf 17248239642) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 7748308128972945932302) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440913) (lf 137450094542886) (lf 3440913) (lf 3440913))) (node (node (lf 101716168335525) (lf 7896134305132256542774) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839069255) (lf 909834887673495620) (lf 5839069255) (lf 5839069255)) (node (lf 778333) (lf 9002704743684521541652) (lf 778333) (lf 778333)) (node (lf 3539297) (lf 909834881834991684) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113810124972175) (lf 6862963498122637312024) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686381) (lf 141296371859464) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 7748326140072920563720) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 1098960780235685910) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870386419859607) (lf 9298140883638609985564) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622839) (lf 738678859507204116) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 9002749775282748817420) (lf 65426780905495) (lf 65426780905495)) (node (lf 138005018534075) (lf 801730898323456036) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 86441664369572614550798358) (lf 9371765739143089799212) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 17248321572) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 765690006676520974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359007) (lf 11409080362) (lf 3359007) (lf 3359007))) (node (node (lf 3892690987) (lf 8043708259921224646714) (lf 3892690987) (lf 3892690987)) (node (lf 1663051) (lf 573473) (lf 1663051) (lf 1663051)) (node (lf 2105565) (lf 9002812830075578630164) (lf 2105565) (lf 2105565)) (node (lf 3539321) (lf 134153572876356) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 39585103085577) (lf 6420169578360718196752) (lf 16509747270) (lf 39585103085577)) (node (lf 59927477723149) (lf 9372062994310682837068) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 141301337915474) (lf 44535388872717) (lf 44535388872717)) (node (lf 581671) (lf 115458653700116) (lf 581671) (lf 581671))) (node (node (lf 79724190736521) (lf 6715326497336932417564) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 1157518572118163468) (lf 64324987412501) (lf 64324987412501)) (node (lf 133055538446547) (lf 9002812823478508863496) (lf 133055538446547) (lf 133055538446547)) (node (lf 8121147447) (lf 91269800181786) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437673631771) (lf 7600896314765679738910) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399648923) (lf 765700457405693974) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401625) (lf 909804095509413900) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609204125884) (lf 7748398214159633039398) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319057) (lf 9298140893534214635566) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 93469293461546) (lf 2105535) (lf 2105535)) (node (lf 14832853149) (lf 945833992576876558) (lf 14832853149) (lf 14832853149)) (node (lf 3408193) (lf 7453367409167124955186) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217707533) (lf 8043555114444149587984) (lf 1098993765584830546) (lf 42334217707533)) (node (lf 26941189349391) (lf 9372026973210245202010) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 16778535034) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 9076491721079005593622) (lf 16846250155) (lf 16846250155))) (node (node (lf 46181367611413) (lf 7822194192156302082076) (lf 46181367611413) (lf 46181367611413)) (node (lf 93696104730989123407757334) (lf 1107974028415385612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530389) (lf 1125974681821478920) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050661371592886) (lf 107762474844186) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 119859250970779) (lf 8855419026968287068190) (lf 119859250970779) (lf 119859250970779)) (node (lf 9224227824150620029082) (lf 1157518573057687578) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 137448349712396) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 7748542329347709157414) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 1135020364117164084) (lf 100617059377319) (lf 100617059377319)) (node (lf 5100863557) (lf 882803394304573490) (lf 5100863557) (lf 5100863557)) (node (lf 6375989279) (lf 1107963581578444814) (lf 6375989279) (lf 6375989279)) (node (lf 3359063) (lf 9224281861844227407922) (lf 3359063) (lf 3359063)))) (node (node (node (lf 25840603766799) (lf 5829873772398985314328) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288703017) (lf 725164211529007112) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 666607516339306504) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 7453286328980669349910) (lf 16846332147) (lf 16846332147))) (node (node (lf 47282624069655) (lf 8855274910680699322396) (lf 47282624069655) (lf 47282624069655)) (node (lf 3825655861) (lf 945844441963970574) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 7231790286609372577804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727731871803) (lf 10335649818) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117288054694580748428) (lf 819749693805723692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 1125988427864424474) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 84671925010446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375385) (lf 801734196858339370) (lf 3375385) (lf 3375385))) (node (node (lf 11342766217) (lf 8043744286519220420662) (lf 11342766217) (lf 11342766217)) (node (lf 44535120453701) (lf 13154656324) (lf 44535120453701) (lf 44535120453701)) (node (lf 761945) (lf 90169885884436) (lf 761945) (lf 761945)) (node (lf 3408241) (lf 1098986069003124804) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13892968591) (lf 927825091356950552) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 1098953084527083528) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 9076491713382424199176) (lf 14027432081) (lf 14027432081)) (node (lf 68177774944308) (lf 115458787917846) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 48929945346069) (lf 8043537107742221467678) (lf 48929945346069) (lf 48929945346069)) (node (lf 1116994424628641944) (lf 1157518572655034388) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 135804250415315) (lf 91268860657676) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372081034554964132026) (lf 909817289648947236) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014032031895) (lf 9297996777246626889772) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325087) (lf 801732003941990438) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 9002776797980024717326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490079) (lf 909820590465564714) (lf 3490079) (lf 3490079))) (node (node (lf 102266259734699) (lf 8043744288718243676218) (lf 102266259734699) (lf 102266259734699)) (node (lf 6040436811) (lf 134151224066118) (lf 6040436811) (lf 6040436811)) (node (lf 1777825) (lf 7748515297854340235284) (lf 1777825) (lf 1777825)) (node (lf 3441021) (lf 945866977925742662) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 1368201) (lf 3408255) (lf 1126010965704917062) (lf 1368201)) (node (lf 26941055131685) (lf 9150666026733141884986) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173398221003) (lf 111061479817290) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1990885) (lf 81371108786196) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854093) (lf 8043618169236979400728) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213631667) (lf 1157503178955145228) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618231379) (lf 9076545756577952743432) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 137449020801046) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84122774184073) (lf 8043555122140730982430) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576115739) (lf 909815645347594260) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068439) (lf 9002776796880513089548) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727732084797) (lf 1107975676206039076) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140627843104918) (lf 9298077842039919706156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 945847192018108454) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 7748434229762512535566) (lf 8389369947) (lf 8389369947)) (node (lf 3359023) (lf 115460130095146) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11342651529) (lf 8043483056850111528976) (lf 945866979670638666) (lf 11342651529)) (node (lf 95119232770189) (lf 9371909873022863589454) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 1098993768604794962) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369576617) (lf 1125981278891245588) (lf 15369576617) (lf 15369576617))) (node (node (lf 6493974569610265067656) (lf 7895918118056491204636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93091568025198314593222676) (lf 909804095509110796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 1098953083654291464) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672243) (lf 765696606296424474) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 49480036745243) (lf 9150422816960100646942) (lf 49480036745243) (lf 49480036745243)) (node (lf 105015911276715) (lf 1157536164975558678) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 1107962482066505740) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893308837950) (lf 801731997835083814) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 3490021413) (lf 963870381587218484) (lf 3490021413) (lf 3490021413)) (node (lf 1515697) (lf 945849391041364010) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 1125977980356050958) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 945853783786176562) (lf 3547567) (lf 3547567)))) (node (node (node (lf 41784394874893) (lf 9371765723749927010320) (lf 16375513196) (lf 41784394874893)) (node (lf 97318524510375) (lf 88520619204628) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322848423588720623630) (lf 6272523563778688778248) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 62129722466349) (lf 91269531746326) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 116558702772373) (lf 7600842270470639566876) (lf 116558702772373) (lf 116558702772373)) (node (lf 105015642841255) (lf 725164211931660302) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 9224470989938833129480) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259286072) (lf 10335338522) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85835946946058649289785356) (lf 9298275992726942973982) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124085) (lf 88521021374490) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 7748299121773691174926) (lf 67626072694859) (lf 67626072694859)) (node (lf 3416479) (lf 9076743931454231822374) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 1135043453861691444) (lf 1384489) (lf 1384489)) (node (lf 1026937276964864197) (lf 17248436274) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070879) (lf 9224470993237368012814) (lf 14967070879) (lf 14967070879)) (node (lf 3539291) (lf 9224317890641246437426) (lf 3539291) (lf 3539291)))) (node (node (node (lf 42882966880271) (lf 711652307498156056) (lf 42882966880271) (lf 42882966880271)) (node (lf 7583703057) (lf 74771488579592) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 6272568599774962565128) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 882787995034877974) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 7600977378459460927516) (lf 12282175639) (lf 12282175639)) (node (lf 3825639449) (lf 1098966829294845966) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 6272586616372495335436) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204713140467) (lf 9076897047244492931098) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 17044242358287) (lf 954857684640104492) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341815) (lf 90170758578212) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 7748371179367729233934) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522841) (lf 107763548586026) (lf 3522841) (lf 3522841))) (node (node (lf 11342749833) (lf 9372062982216054931510) (lf 11342749833) (lf 11342749833)) (node (lf 14027399365) (lf 111055641034785) (lf 14027399365) (lf 14027399365)) (node (lf 1827037) (lf 765693307761541140) (lf 1827037) (lf 1827037)) (node (lf 3539313) (lf 111063828348996) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 91269532598408) (lf 3539327) (lf 1108000964973576262) (lf 91269532598408)) (node (lf 24741897609229) (lf 9371864833728054919240) (lf 24741897609229) (lf 24741897609229)) (node (lf 128657491869899) (lf 13557047370) (lf 128657491869899) (lf 128657491869899)) (node (lf 1876165) (lf 1125981278890934292) (lf 1876165) (lf 1876165))) (node (node (lf 44531361882121) (lf 7896134288639582126104) (lf 44531361882121) (lf 44531361882121)) (node (lf 16241868979) (lf 1157507577001721868) (lf 16241868979) (lf 16241868979)) (node (lf 6040502355) (lf 765686710691774472) (lf 6040502355) (lf 6040502355)) (node (lf 1117027414004498644) (lf 90170288537626) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 119309428007061) (lf 954849988058710046) (lf 119309428007061) (lf 119309428007061)) (node (lf 67623924949035) (lf 10805739540) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108004270019068054) (lf 97865930522636) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852675792889672121417788) (lf 1098968476817391652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270367) (lf 9298140892434703007788) (lf 270367) (lf 270367)) (node (lf 466993) (lf 1157559255793827878) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 9076599803072016171022) (lf 6241820701) (lf 6241820701)) (node (lf 3424565) (lf 11409391658) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187435657) (lf 7600770206279531741200) (lf 134153975529546) (lf 110511187435657)) (node (lf 846773498580123812) (lf 9372062995410194464846) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793800333) (lf 1319020) (lf 121509793800333) (lf 121509793800333)) (node (lf 16711753897) (lf 9224470996535902896148) (lf 16711753897) (lf 16711753897))) (node (node (lf 7674638256168252833928) (lf 9297870667660967264284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307680295) (lf 1157540562351046668) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327672045589) (lf 111059801817096) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775308983) (lf 7231925402294775332890) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407194837147) (lf 7600977379558972555294) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001528610971) (lf 17248206870) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 115458116829196) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099733975230) (lf 882796791127900198) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15302197413) (lf 1135009369000722484) (lf 15302197413) (lf 15302197413)) (node (lf 2105521) (lf 11409825834) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 9076707889463073259534) (lf 6376087631) (lf 6376087631)) (node (lf 3539273) (lf 1107983372787433522) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112711552966797) (lf 9298077826646756917264) (lf 135256305746036) (lf 112711552966797)) (node (lf 855780697969082534) (lf 2105377) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122059751022794) (lf 6567680476157833232392) (lf 122059751022794) (lf 122059751022794)) (node (lf 61579966644268) (lf 765694407273168918) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 1237015) (lf 8043600157037493141532) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 801718802353233934) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771093) (lf 7231763265011608305676) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130745) (lf 111061009776666) (lf 16712130745) (lf 16712130745))) (node (node (lf 86322065875085) (lf 9371765736944066543656) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074925) (lf 1157540563290570778) (lf 4094074925) (lf 4094074925)) (node (lf 104575551798932480008470554) (lf 9076464695083194810382) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3547567) (lf 1107976775717978150) (lf 3547567) (lf 3547567))) (node (node (lf 10920724719606218145800) (lf 9297996782744185028662) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125358554316997) (lf 1125997774183022642) (lf 125358554316997) (lf 125358554316997)) (node (lf 17114587343) (lf 693635711173345300) (lf 17114587343) (lf 17114587343)) (node (lf 3473761) (lf 135251876560946) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11745239183) (lf 7895918115857467949080) (lf 11745239183) (lf 11745239183)) (node (lf 16174686383) (lf 909815644542287880) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 6051225685288554807304) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 945838390623387670) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429708439) (lf 8043744272225569259548) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 1157562552718147598) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 9224065668171392303116) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067163867) (lf 9076545771971115532324) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 52228882915343) (lf 1116987273641361452) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309039) (lf 141298250907684) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 7231871352502177021966) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 909820588183830570) (lf 3473693) (lf 3473693))) (node (node (lf 32438747504683) (lf 8855355991966666555450) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490495625) (lf 7248330785) (lf 13490495625) (lf 13490495625)) (node (lf 1826977) (lf 7748434233061047418900) (lf 1826977) (lf 1826977)) (node (lf 3449251) (lf 13154222148) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40134926016521) (lf 7600743184681767469072) (lf 135247849947206) (lf 40134926016521)) (node (lf 59926672416805) (lf 9371900864724097204300) (lf 59926672416805) (lf 59926672416805)) (node (lf 42336231399437) (lf 1107996569813041226) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 9002920916466635718676) (lf 15369543845) (lf 15369543845))) (node (node (lf 82209907429036952849072140) (lf 9372080980121890029592) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64325524299827) (lf 1157515273583230988) (lf 64325524299827) (lf 64325524299827)) (node (lf 119861130461395) (lf 801715505160667144) (lf 119861130461395) (lf 119861130461395)) (node (lf 8523817079) (lf 747682205236772890) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576584) (lf 9371765731446508404766) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124558541550665754) (lf 1157509776696098838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 7453367388276404027404) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606975708) (lf 6567806593440074252326) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319071) (lf 9371864819434403758126) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 801734202965245994) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 9002893891570336563214) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 137450362978346) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 6862963493724590800912) (lf 9224471026222716846154) (lf 1155085)) (node (lf 846773498580074636) (lf 9298276023513268551766) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 137449758998636) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136354744303784) (lf 693636813235109910) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 46732801155093) (lf 774704901304713244) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258007) (lf 17248124940) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400518164) (lf 9002956938666584981512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371822294) (lf 9002812833374113513498) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 119857371906203) (lf 8043708244528061857822) (lf 119857371906203) (lf 119857371906203)) (node (lf 138001260044443) (lf 1125988427595989014) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368537) (lf 1125976880844734476) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 11140644902) (lf 1056895) (lf 1056895))) (node (node (lf 3691323431) (lf 1135019264605519924) (lf 3691323431) (lf 3691323431)) (node (lf 46734412161093) (lf 1107978977626996778) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 9076743918260092289038) (lf 8523604055) (lf 8523604055)) (node (lf 3391829) (lf 111062620389426) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112161730035853) (lf 9298122862643030704144) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288719401) (lf 725160912994074632) (lf 3288719401) (lf 3288719401)) (node (lf 122059751022734) (lf 9224011622776840503304) (lf 122059751022734) (lf 122059751022734)) (node (lf 13577380161132188794928) (lf 9224137731262988501014) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47832447049751) (lf 7822257242551085383708) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 88520216068110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 9224011624975863758860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 9002956948562189631514) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 783720896652492844) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107757) (lf 1098966830100152346) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 675618016679084046) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457297) (lf 9076897053841562697766) (lf 3457297) (lf 3457297))) (node (node (lf 11342766245) (lf 9150512902146787754038) (lf 11342766245) (lf 11342766245)) (node (lf 5839118407) (lf 107762944933956) (lf 5839118407) (lf 5839118407)) (node (lf 778329) (lf 9076491719979493965844) (lf 778329) (lf 778329)) (node (lf 3359079) (lf 945863679390826564) (lf 3359079) (lf 3359079)))) (node (node (node (lf 113811198713999) (lf 7527046284777389129752) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879653521) (lf 10805641224) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 693629116653715464) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 1107967979624644630) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 9371927859933582409756) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 747686058761961492) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215151174) (lf 6272640659568023879692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372081034555501134042) (lf 97867541135396) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664369572614550798350) (lf 7527109346167288709164) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 1157559255659610148) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 7748398200965493506062) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3408159) (lf 1098971775351963690) (lf 3408159) (lf 3408159))) (node (node (lf 102816082665643) (lf 9298086856935755857978) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 1318982) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810593) (lf 9076599806370551054356) (lf 1810593) (lf 1810593)) (node (lf 3375485) (lf 135253084520516) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 39585103151113) (lf 6862891436130552741904) (lf 16778215494) (lf 39585103151113)) (node (lf 90673421238059478307602444) (lf 9372081008709192351820) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 14093533217) (lf 59928551661581) (lf 59928551661581)) (node (lf 196820500791334) (lf 9002956945263654748180) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 97316511015053) (lf 6862900449926877265948) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524299813) (lf 801729253753634828) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 882780298453483528) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 9224119719063502241818) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859676187) (lf 7822257243650597011486) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001394393267) (lf 1157522970835828758) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385289) (lf 945832893065248780) (lf 5973385289) (lf 5973385289)) (node (lf 69827243728991) (lf 765703203366191142) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1351717) (lf 9372026949020989390894) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 93467145977898) (lf 1548473) (lf 1548473)) (node (lf 14832804045) (lf 78072573902862) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 107764085456946) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217805837) (lf 9297933711458680799248) (lf 134154512400466) (lf 42334217805837)) (node (lf 25841409253391) (lf 9372063014101892137072) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139599) (lf 17249026170) (lf 44535523139599) (lf 44535523139599)) (node (lf 15772246187) (lf 90170020102166) (lf 15772246187) (lf 15772246187))) (node (node (lf 46182978224149) (lf 8043555121041219354652) (lf 46182978224149) (lf 46182978224149)) (node (lf 101717107957927) (lf 1125988426924900364) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785989) (lf 134149546344456) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050111280234678) (lf 9224254827052323602458) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1286173) (lf 9150566932148176764958) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 801729254693158938) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 9224470992137856385036) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 111061815083046) (lf 2105599) (lf 2105599))) (node (node (lf 11745435815) (lf 1135023662652096564) (lf 11745435815) (lf 11745435815)) (node (lf 5637734469) (lf 97867339972658) (lf 5637734469) (lf 5637734469)) (node (lf 8523603999) (lf 134149948997646) (lf 8523603999) (lf 8523603999)) (node (lf 3424599) (lf 945853785531105330) (lf 3424599) (lf 3424599)))) (node (node (node (lf 43432789811215) (lf 6346382606463792283672) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288702993) (lf 738678858701897736) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 666607518889443336) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 7748434234160559046678) (lf 16443662547) (lf 16443662547))) (node (node (lf 47282624118807) (lf 9150422815860589019164) (lf 47282624118807) (lf 47282624118807)) (node (lf 3825655849) (lf 88520216379406) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 666609717912698892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827243499579) (lf 1098962979259252762) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615939732) (lf 837764092583641132) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 1157562553523453978) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139035) (lf 9002704740385986658318) (lf 138003542139035) (lf 138003542139035)) (node (lf 3408153) (lf 97867943788586) (lf 3408153) (lf 3408153))) (node (node (lf 97318121808009) (lf 9371909859828724056118) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 17248583748) (lf 40136939708425) (lf 40136939708425)) (node (lf 761937) (lf 91269397528596) (lf 761937) (lf 761937)) (node (lf 3441009) (lf 1107993268392083524) (lf 3441009) (lf 3441009)))) (node (node (node (lf 113811198828687) (lf 954846689523826712) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439284441139) (lf 1157559253780561928) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 90169080578056) (lf 16174948553) (lf 16174948553)) (node (lf 65978550091828) (lf 10067214358) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 48932092846101) (lf 774706000816341022) (lf 48932092846101) (lf 48932092846101)) (node (lf 1531963) (lf 801729254290505748) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 9076545758776975998988) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 945846087204782116) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 122606218076311) (lf 9371783753541599313964) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325179) (lf 1157522971909570598) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 9076563774274997141518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522847) (lf 111062083518506) (lf 3522847) (lf 3522847))) (node (node (lf 128654538801323) (lf 8855419042361449857082) (lf 128654538801323) (lf 128654538801323)) (node (lf 120410416455883) (lf 141303619682374) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105553) (lf 882786898073387028) (lf 2105553) (lf 2105553)) (node (lf 3506557) (lf 111057922768966) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 1237135) (lf 3441023) (lf 115455969345606) (lf 1237135)) (node (lf 26941055131661) (lf 9298239979323086733370) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860593524939) (lf 141300801044554) (lf 119860593524939) (lf 119860593524939)) (node (lf 1990891) (lf 9932685332) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 7600977376260437671960) (lf 44531361898509) (lf 44531361898509)) (node (lf 12483739827) (lf 725160913262510092) (lf 12483739827) (lf 12483739827)) (node (lf 49483795300435) (lf 7231889363602151653384) (lf 49483795300435) (lf 49483795300435)) (node (lf 139104664461525) (lf 9224470997635414523926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094462613) (lf 8043564129339985739806) (lf 101715094462613) (lf 101715094462613)) (node (lf 67624193450035) (lf 945844442366623764) (lf 67624193450035) (lf 67624193450035)) (node (lf 1108007568621101266) (lf 801717704183922700) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329366109) (lf 111061680865316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627843104910) (lf 9371864818334892130348) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 141298385125414) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 801718806245687310) (lf 6241869853) (lf 6241869853)) (node (lf 3457327) (lf 9002956957358282653738) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490135177) (lf 6346391609265000529936) (lf 115462277578826) (lf 13490135177)) (node (lf 103915460059277) (lf 9298140911126400680014) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1157559258746617938) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081609) (lf 134150351650836) (lf 16712081609) (lf 16712081609))) (node (node (lf 7674566190327676371080) (lf 8043492070646436053020) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 909815644810723340) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 1107960283043250184) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538391) (lf 93468823470106) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 49481915793435) (lf 9297996769550045495326) (lf 49481915793435) (lf 49481915793435)) (node (lf 105015911276699) (lf 88520753250326) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901657) (lf 7748542315054057996300) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889951) (lf 7748434242956652068902) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 125905692598437) (lf 1144014369366392884) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 93469293772842) (lf 1515681) (lf 1515681)) (node (lf 16980353181) (lf 7748542316153569624078) (lf 16980353181) (lf 16980353181)) (node (lf 3408201) (lf 97863783202866) (lf 3408201) (lf 3408201)))) (node (node (node (lf 95118293082253) (lf 8043618164838932889616) (lf 16509747308) (lf 95118293082253)) (node (lf 97318524510351) (lf 93469293944874) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322848423588720590862) (lf 630578719320277000) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68726792233005) (lf 9076545764274534137878) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14228324501) (lf 837755296490618908) (lf 14228324501) (lf 14228324501)) (node (lf 135802505322675) (lf 738678859104550926) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704470319253) (lf 5682236762817187397644) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710125068344) (lf 1098962979258941466) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85837127663781805736280084) (lf 9372080983420424912926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 84671052955674) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 666610817424326670) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 9224317884044176670758) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 7896044233139708969014) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924391109) (lf 1157559256599134258) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038159) (lf 675621312663830548) (lf 14967038159) (lf 14967038159)) (node (lf 3375457) (lf 11946262578) (lf 3375457) (lf 3375457)))) (node (node (node (lf 42884040622095) (lf 6862900447727854010392) (lf 42884040622095) (lf 42884040622095)) (node (lf 11879702701) (lf 88519813414920) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 675614715594063880) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 107762206408726) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429659287) (lf 8043699236229295472668) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 1157559254183215118) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 6567734521552385032204) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204713140459) (lf 9224480007033692536858) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 34636696870935) (lf 963864884029063212) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341807) (lf 909817295487451172) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 738668411462385678) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 9002893906963499352106) (lf 3375389) (lf 3375389))) (node (node (lf 12416524425) (lf 9372080996614564446262) (lf 12416524425) (lf 12416524425)) (node (lf 114912455598217) (lf 111061479538758) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827033) (lf 93468420816916) (lf 1827033) (lf 1827033)) (node (lf 3375481) (lf 9224281871739832057924) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1122313) (lf 5756068777307456864272) (lf 1126015363751493702) (lf 1122313)) (node (lf 59926403964965) (lf 9298239987019668127816) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 17248632906) (lf 1679437) (lf 1679437)) (node (lf 1876133) (lf 7748542319452104507412) (lf 1876133) (lf 1876133))) (node (node (lf 44533509398537) (lf 8043744270026546003992) (lf 44533509398537) (lf 44533509398537)) (node (lf 133053390700723) (lf 725164211797442572) (lf 133053390700723) (lf 133053390700723)) (node (lf 120410953392339) (lf 93467615510536) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 9076536759274302636058) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6789122479188201341064) (lf 963857187447668766) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 67623924949019) (lf 1098966829697499156) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108007568621101206) (lf 9002812825677532119052) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 114852675792886373586534460) (lf 134151425392676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 9372026947921477763116) (lf 270365) (lf 270365)) (node (lf 1056817) (lf 1107976778603741222) (lf 1056817) (lf 1056817)) (node (lf 8389369933) (lf 882783596988366862) (lf 8389369933) (lf 8389369933)) (node (lf 3359031) (lf 1098971775352274986) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261177481) (lf 8043492064049366286352) (lf 135253487173706) (lf 110512261177481)) (node (lf 792728653582860428) (lf 9372081009808703979598) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 2105452) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136355549839560) (lf 6051225692985136201750) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1220629) (lf 9371657643955939688476) (lf 1220629) (lf 1220629)) (node (lf 34638307680279) (lf 88520082161676) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327135043605) (lf 9224281838754483224584) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 801725400765317146) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120409073885339) (lf 8043699237328807100446) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 1098966829831716886) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384921) (lf 9002956940865608237068) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118423230) (lf 107763280150566) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 15302230181) (lf 1135017065582231604) (lf 15302230181) (lf 15302230181)) (node (lf 2105505) (lf 11409563690) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 945833994321805326) (lf 8523604059) (lf 8523604059)) (node (lf 3391821) (lf 1125997771565350962) (lf 3391821) (lf 3391821)))) (node (node (node (lf 94568470151309) (lf 9371864802941729341456) (lf 137455329034356) (lf 94568470151309)) (node (lf 855780697969082510) (lf 137449759055994) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 999913480378728590) (lf 7748272096877392019464) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68177036410924) (lf 93468555034646) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 30238650343447) (lf 9371765730346996776988) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 801729253887852558) (lf 135802505322647) (lf 135802505322647)) (node (lf 134705007206597) (lf 639588117598289932) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114393) (lf 9076707896060143026202) (lf 16712114393) (lf 16712114393))) (node (node (lf 103914386186389) (lf 8043618178033072422952) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094074909) (lf 88521021685786) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961242) (lf 675618014128947214) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 134151559610406) (lf 3383707) (lf 3383707))) (node (node (lf 10920724719606218129416) (lf 9371846809433940754486) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 47834058006599) (lf 1157562555134066738) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 693635713723482132) (lf 14966972575) (lf 14966972575)) (node (lf 3490145) (lf 137450899849266) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13892722831) (lf 8043492068447412797464) (lf 13892722831) (lf 13892722831)) (node (lf 11879686313) (lf 945844441561317384) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 6272586614173472079880) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 82470620413974) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 8855419025868775440412) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 1157507577538592788) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 738667309400621068) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578791643) (lf 765702101304426532) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 52231030431771) (lf 1135001672419278892) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 11006148641) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 91268994875406) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490077) (lf 945849385739665450) (lf 3490077) (lf 3490077))) (node (node (lf 3087368235) (lf 9298077849736501100602) (lf 3087368235) (lf 3087368235)) (node (lf 14564270217) (lf 10805411910) (lf 14564270217) (lf 14564270217)) (node (lf 1810649) (lf 801722104780570644) (lf 1810649) (lf 1810649)) (node (lf 3473785) (lf 1098986069003436100) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 21991843299337) (lf 7895891089861657165840) (lf 137447141638214) (lf 21991843299337)) (node (lf 33538124849165) (lf 9371927886321861476428) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710733) (lf 1126010968322555978) (lf 59928551710733) (lf 59928551710733)) (node (lf 974919) (lf 9076707892761608142868) (lf 974919) (lf 974919))) (node (node (lf 82209907429036952849072136) (lf 6346391615862070296604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 29140480991253) (lf 747686058225090572) (lf 29140480991253) (lf 29140480991253)) (node (lf 133055269994707) (lf 7748434226463977652232) (lf 133055269994707) (lf 133055269994707)) (node (lf 69827109511255) (lf 7453232287984164061210) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161560200) (lf 7379535385880762466334) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94905178124558541550600218) (lf 1157515274254319638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401673) (lf 107761535320076) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606975676) (lf 7231889380094826070054) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319069) (lf 7896134300734210031662) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 1157522972178006058) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 9076680867865308987406) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 9224471008630530801706) (lf 3522875) (lf 3522875)))) (node (node (node (lf 24740957921293) (lf 7600833256674315042832) (lf 9224480033421971603530) (lf 24740957921293)) (node (lf 1433647) (lf 9372081014206750490710) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 17248977012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136355549610152) (lf 84672461881366) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 1098966829160628236) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 9127690248) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371822262) (lf 9076599809669085937690) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 981886983952629915) (lf 8043735266125826129950) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7010609527555859234970) (lf 747686059164614682) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885001) (lf 134149814779916) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 1098969576328708134) (lf 1056893) (lf 1056893))) (node (node (lf 3691372583) (lf 1144026463994478644) (lf 3691372583) (lf 3691372583)) (node (lf 46184589230149) (lf 1125993376136511530) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376054815) (lf 9530343438) (lf 6376054815) (lf 6376054815)) (node (lf 3424597) (lf 9002920932959310135346) (lf 3424597) (lf 3424597)))) (node (node (node (lf 918828892453732493) (lf 9372026932528314974224) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719377) (lf 666607520298729480) (lf 3288719377) (lf 3288719377)) (node (lf 122059683872910) (lf 6272559592575707807752) (lf 122059683872910) (lf 122059683872910)) (node (lf 140753663295664) (lf 7231925400095752077334) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 29688827412503) (lf 7896044218846057807900) (lf 29688827412503) (lf 29688827412503)) (node (lf 9076653869361651925142) (lf 909815644944941070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 6051198665889813790732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827377979483) (lf 9076743924857162055706) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 103914386137229) (lf 6862972516317008347180) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 1157559254988521498) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 82472901722126) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490065) (lf 9224480013630762303526) (lf 3490065) (lf 3490065))) (node (node (lf 11879653543) (lf 9371873831031705026614) (lf 11879653543) (lf 11879653543)) (node (lf 47284235075655) (lf 107760797450308) (lf 47284235075655) (lf 47284235075655)) (node (lf 778321) (lf 738671707447132180) (lf 778321) (lf 778321)) (node (lf 3457383) (lf 107759387852868) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11745353871) (lf 7822194189957278826520) (lf 11745353871) (lf 11745353871)) (node (lf 16174686377) (lf 17248092168) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 84671522357256) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 1125982378402562070) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 9372026939125384740892) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 1157516373631746068) (lf 16711622825) (lf 16711622825)) (node (lf 103366625961301253300994070) (lf 747674508655378444) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372081034555501134010) (lf 882795691616272420) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664369572614550765582) (lf 8043618180232095678508) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 765703206922960934) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 765690009226657806) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440927) (lf 1107978974740922410) (lf 3440927) (lf 3440927))) (node (node (lf 129205167038635) (lf 9371873833230728282170) (lf 129205167038635) (lf 129205167038635)) (node (lf 5235114059) (lf 1056838) (lf 5235114059) (lf 5235114059)) (node (lf 1777873) (lf 9224173758960495902740) (lf 1777873) (lf 1777873)) (node (lf 3391869) (lf 137452107808836) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 10268844169) (lf 7600761199080276983824) (lf 1108019656671526982) (lf 10268844169)) (node (lf 97318390292645) (lf 8043744299713359953998) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 14094180434) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712081637) (lf 9076743921558627172372) (lf 16712081637) (lf 16712081637))) (node (node (lf 114908697059469) (lf 7526983236581629083676) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 882794047046451212) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369477) (lf 909801896486158344) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800631) (lf 7231889373497756303386) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738724379) (lf 7896044219945569435678) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 882794047717539862) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901717) (lf 76973062275084) (lf 8120901717) (lf 8120901717)) (node (lf 69827243728959) (lf 93469628776486) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 29140078370853) (lf 9298276001523035996206) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 909820588183601185) (lf 1548465) (lf 1548465)) (node (lf 16980353237) (lf 9530032142) (lf 16980353237) (lf 16980353237)) (node (lf 3473729) (lf 9002893911361545863218) (lf 3473729) (lf 3473729)))) (node (node (node (lf 24191134990349) (lf 7527055287578597376016) (lf 135254024044626) (lf 24191134990349)) (node (lf 34637770743823) (lf 9372081028500401651824) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435743043599) (lf 1157560360539963508) (lf 43435743043599) (lf 43435743043599)) (node (lf 137454725709994) (lf 747680006213517334) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 46182978256917) (lf 9297933718055750565916) (lf 46182978256917) (lf 46182978256917)) (node (lf 101717107957911) (lf 725160913396727822) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206611) (lf 135249057988616) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 909811792090808346) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 9298140884738121613342) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224218816401005428890) (lf 1157522971104264218) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398278171) (lf 6567707501054132387854) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105597) (lf 9076707902657212792870) (lf 2105597) (lf 2105597))) (node (node (lf 12282306727) (lf 981902372551442484) (lf 12282306727) (lf 12282306727)) (node (lf 5637767237) (lf 909824992068845618) (lf 5637767237) (lf 5637767237)) (node (lf 14967070935) (lf 135249460641806) (lf 14967070935) (lf 14967070935)) (node (lf 3359067) (lf 115460666966066) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43433863553039) (lf 6862891440528599253016) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703085) (lf 1157516372826439688) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 81372987424776) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 97866601611286) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 9297996768450533867548) (lf 10671562903) (lf 10671562903)) (node (lf 3825655833) (lf 141296774512654) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 81373255860236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69277555056698) (lf 134150754304026) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 8117414157133615939724) (lf 900814488306352172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 747687708901818404) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 9076491716680959082510) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 882798990151155754) (lf 3424537) (lf 3424537))) (node (node (lf 11879653541) (lf 9298140897932261146678) (lf 11879653541) (lf 11879653541)) (node (lf 99135164195684672269221896) (lf 1098986072023400516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1056857) (lf 9076545763175022510100) (lf 1056857) (lf 1056857)) (node (lf 3457393) (lf 1126007667170000964) (lf 3457393) (lf 3457393)))) (node (node (node (lf 927837191354318991) (lf 963853888912785432) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3624304691) (lf 1157560353292206088) (lf 3624304691) (lf 3624304691)) (node (lf 14027399313) (lf 9002749773083725561864) (lf 14027399313) (lf 14027399313)) (node (lf 68177573347380) (lf 1098960780235997206) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 84628054252200188107210772) (lf 6862963501421172195358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064487963) (lf 882794047583322132) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804653068499) (lf 765688907164893196) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372076526007534436538) (lf 90167201808420) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 105014032031887) (lf 9298059827641410191404) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292335) (lf 882796797234806822) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 7231925395697705566222) (lf 1810525) (lf 1810525)) (node (lf 3424553) (lf 9002920928561263624234) (lf 3424553) (lf 3424553))) (node (node (lf 128655344107691) (lf 9150566947541339553850) (lf 128655344107691) (lf 128655344107691)) (node (lf 129206509478091) (lf 135250735710278) (lf 129206509478091) (lf 129206509478091)) (node (lf 1712289) (lf 107762072190996) (lf 1712289) (lf 1712289)) (node (lf 3539325) (lf 13556596806) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p32112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc4f389730c86306e8a88c3097e31d0c3a087dd13ad276601a873d0e8627843a089e50fba273c29184690e660bb436387eb0e8e24540c88753119e011c42282650131245601a873d0e8627843a089e50fba273c291873f13ce1ccc8a189150c82211402589d0929b1f74864873f0e7a279c3a089e513b219c43a189e10fba273c2fe85f3129a274421c803513ba30c432189730096013442288cf229e44da4eec7430e82275e305862e929b19041da8bd88fbb1cf43a189e10e7e279c3ee89d10c8230ba3eec7dd001e17e485e873d0e8627843a089e513ae253417587dd001e1cfc4f387330bfa17e41d783a913b219c428f858b0d8e1fa43a287b513ba190c4b9913d108a00444418117015e12d41d983f093bb1cfc39e89e70e8227944ec86711862182c4ee49d793ae451461886252292277639e87410e7e17e42f586890cb219746198c1b17e2141c27689dca2931f7400785f9217945163ee800f0e7a1d044f2873f13ce17e433890bd13b1275e3ee800f0bfa17e44eb83f0922b1cfc39e89e706ae164c3a189e108da09940c9874113ca1ccc1d78914a26f1cfc39e89e706ae164c3a189e108da09940c9874113ca1ccc1d786710a3e245636387e90fd61d143a387690ea61f2c0a480950bc604640b68059222e24524ebc73d0e86278439f89e70c8625cc8a987dd001e1d044f287330bf217cc1d783a907460ecc1e089d90ce2147c2c586c70fd21d143da84b5015e045c44180b322891f7639e874113ca1d0c4f0873f13ce17f42fc85f3075e0ea43ee86430c8225cc4e891532292453421c80350096013442288cf032609942c9835713ae1d443a287690292052c057914b0a4e220c89b80030225454e39e874113ca453e17389a6a2931cf43a089e513b21cfc4f38671229229f4348c60b0d21452639e874113ca276428f873f13ce19c439986c70fd61d1c3a9874313c21f7432089d10c8625cc2fe85f3229e275c1f6843893af00d40258845032645223eec73d0e822794539915507da1d0c4f0914f13ae1f743a3877f17e2454c29388830062253430d81cca2ab0bac176894d0062220a8a9ca7307da1cf43a189e1229e275c3ee87470fd61d044f2873f13ce1ccc36391518ce6269a4ebc73d0e86278439985fd0be617ac32a846508be11b44e889d7108a10e404d8454a29f098c132894d005e21128a6c73d0e86278439f89e70782274432083ed14e5452e08c873d0e8227943a189e10e7e279c39985fd0bf217cc1d783a3015e137c0ae866f119e1b1c8a1813f0fd6190c320874712e627443a9843900962114132914988da02628a3c3510e1d4516467804d02c1450e1ab85930d8e1c3c8a0c7e9227f1fe43fb513d8bfa0ebc1d6804b015944ee25990cd0fd144e63a087430c611d963a68764a26f17f42fc83f0a26b001c85651338b26052a5d4cba9156208345b651318cd60a3a897c5f9075e0ea40898003022d44b63348333051d44ae302828ea253184c893c65f20c544961d6839b0016001c1255123853e0692890c5450915447e39e85cd0c0144761b682db072142f623b90bca237435c0a551198bd6115288bc39b0bd6061a88ac60d0799444e332828ea217178c88587caa19f178c86784b4a223178c84b88010f8d44060cb859b2201443e3c582a4a21b0e443ce910b8e8e1fac3625109832e0d6c1bb83b0a1cb0dfc87250f1a1e215d2883c6150359441630781aca20719a414551018b82180287fc53109b143d623885c121f643d430083fd0a620f3287ec3c10b3a10c287dc5950b2e0f3287cc79b072143de11581aea1eb11c422750f387fa113a878c495092e199c2bc50ef837a0942876c6b70cc61422875c6590d6d43a616982d921cf199414650e5a1b60a3433281bf05b1438e33086b4a1c30c3414150df8a32435a86ec74d0fa5436e0dd82d2a1b31d1c3f550d78bc61da43fc87c8a1ab2de40a250d38c160f32868c5cd08a9433e3e490cd8ff21ed23e7c74b0f9e178a865c391212e1e64400c80310013d661878f58a19318341e550c78c2a06ba549ca9515260ec2862c3590519430e0cc90ad0bf20ec2860c14b054a1dac3f6878ca17f198430450bd87820fc285dc65b215142e630a842e821f06640874b798ede0e443a587a095eb2bd457b83b096ef2ddc5bc83b0a16f0ddc19b50b3818642cc06450b585ea42ce29a90ac95f72be457d83b0a16319a430450af833214e408a50ad83320452855c43f1fa942a631d8608a14f18f4304509586ae4252852c63d0819428e31c840ca143200c3c9509f8e8611e41398656a13b0fd420f509b881e0fe2392c7350b721c9284cd0910c95425e39a8724a12b1cdc2c9839102961e6c849c7f90ed1424639d865307221f7c3f0879ea11f131424c508d8cc6126a3edc7f90fb5422e112804ea113184c30450878cca1822842c66505151eee40187baa1071f64840c8030f6541fe1d6839b0c7a0932838c66320e141f611e81f2a0f7059409450798cce182283bc427079941d609f8126a0e700ec55850718e821cf41d4839b0d6a1adc28182d2a0df0ac4599506d85660a0a835c299050141a626280c8a0cf1d0439f84c70d11419601180aa945b1a7451650638e821cfc345506188260fe282fc3c1085d417610c841720b704fc0225059841e2dca82bc6b5059a142282ac61b17f1) (ReplayFast.packedGroup 6 0x44bc06088e9146219c45e349d7875a0ea41d1839b13ae430a5e3c73d0e821d0c51e80e501ce1f7435d8a330d3a30fa5e1c5770daa1c2a5c8c18f023a16c45c6d0d702912e1e2fe85f30ed2286c01a843896db2ff459887430e7a17e42f58c270a122c2e2778a3294e70bb436181030fe2292e3e88762943b00241264a1b86ae052a50cc7430e7a119422d8a2a942f19cc8a34783978e2e341d4839b16620b4c3c14a15936e1f1a506c5fd223127c62fe83af075a01bc05447558ebe1fb43e547498e921d524f2c5f90bd60ebc1d4839b01be42b44f0c0010311275e3a08743004e009431b49d18ee605d24dbc8030ee5269e01380df215924c6081894d02950d563a1873f0e7a0d544988a3e930f02b442b49738c2606b2474c7410e7e030434847db8caa23a409687410e7a17e42f583a90736001400189870c0a269c16987dd0d6e1f6c445850f12a11f6e3ed87430e821cf44b986411479269e3a0873f0e7a17e42f583a907360a2c34882d9098e264628486b492e7000c00287430e821cf42fc85eb07520e6c16987db0fba1adc320888b0a1e25ca4c3c003000a04b43a187410e7a17e42f583a90736418c32c865d0cbe141c16c87db0fba222c4a88641147a25ce34e8a3292a31d0439f873d14821a7451b49318c8a264248ac613018600940d643558e861cf41aa48e98e861d042fe85f907e2275a467c7430e820eb41d481e90c61222e5e4906f1721213e3a187410c6d0d563208647131d04b63a1874106aa182c09686550c6217f42fc89dd00520fc23ecc7430e8217f42fc83f10c5d195626990d2825b1f641aa866f062600d409687410e7a286c3a18a190e6617f42f583ad075244bc44581910a4e1b1c3f587470ea61954467884f04ca11b404c8095001e01640f481bd08aa245232ac65506a91f6639e874114360bac3ec8950919f17f41d783ad0752008446781e8854719cc1a882a311071b1c3c587f90fd11f663a0873d143617e41d482ed05c2222c3ee802501ca42b21aac7410e7a286c39f8a1d025a26dc33987d9038a2dd43a18a1906aa190c0d047d98e821cf450d873f143a26dc33987430c6e18c41ec860d07762f823c9d0710a1d0d5639e874114361cfc50e8355142a19c461890d313ba2f641ec83ba86ab12741aa83bf17b10d561aa8bc3025a2db43a0873d14361cfc50e89b70ce60a5c61884d316151d661f683c88cab182c89c41db8e861d040ed863086ab1d0439f89a71862182c32f868a862704b439e873f143a1d0c50c87330be617ac1d783ad07460e6c11a898704be190c1aa8ba9149607ac3ac884f110611b4474865502be1f643f181190e9e1d2c3c9875712e6003c00180010fb6025c594818904f60cbc49889f102e20c4a4b9c12d0e861cf450c873f143a0e8c1d68235130e190c3ac884f15622db41d48a7301062b7c00481e9170e071c4a847db97860ea41cd800500062e1c1698b290f070ac43ee4759875a17f41d780ad000202a2150c74d0eb1087622f9090825b44144e88035033a1cf43a0873f143a1d0c50c8733025a2834234821d130e069c317421d84be190c1aa821d0caa1f6c3c1412d8e7a26dc39e82a10062222c017884f0e82286c39f8a1d0ce604b2150c73d0e82286c39f8a1d12e6274401a819d0e821cf450d873f143a17e41d783a90542213c4f288e90b260d5c4db82e7142e02bc05889e0942f063c86049e593a21cf439f8a1d0e86286402389870c8630c44cac613035d0a863a1873d143211b4132819313a200d40ce874114361cfc50e87330bf20ebc1d489b706a20b9c096888b022e02bc152878b0f1a1d143a387510f361dac04a8391054244cc47442a180b21d0439f873d075e053406091170d2224c40b58b56825b1d0439e8a1b05ce1cfc50e83510e8628641328193010227440ce87330be60ebc1d1852713ca02bc05888e902ba014c1128c1b0e8a1e2c3fb82a1025a0e443ce87470fd61b1a096c27b0e7a1cfc50e8733132a24c4095812d13e2285c18385850e15265639e83a907360dc41b789950fba06f489282d298371d0439e8a1b05ce2fc63998a138fd21b1a4f2c7410e7a286c29382e70e7e28741a88743143211b4132819313a200d40ce87330bd60ebc1cd82a50f161d143a8875d0f36025407f839100b203340b881891261274639e89d1136d278608b888a93b3183c3a1874103aa18c24e8c7410e7a286c173873f143a0d443078743143217f41d783ad07520e6c4e891290d16196431881e503aa02b416a884f0fba064c132846d0d362f245c882ad2121274639e873f143a1d0450d89cf8ce630da4d3c7410e7a286c39f8a1d12e719cc4db494d8ed21fe43ae4915932a017c50947df8e921f7a467c0090155220e09e82030c8600dc02b8ab08f571f843d548458cca1ada3eec73d0e8627843a089e50e7e279c3ee89730c862fc460d47dd8e7a1d044f2873f13ce454439e874113ca233c44182ed17e21d0c4f087dd139e148c234873f13ce1ccc2fe85f318621b1c32087ef13a21d243d5884507c627641d98438908b1cf446788830fba273c0078013227a2112467c94d0e7a1d044f287dd139e148c39f89e70e660eb41d18c33226e44bc05780c1134e233c1a882e70d8e24543f482350e8a067488751378e7a1d044f2873f22a2279a619cbf10e7a1d0c4f0874113ca)) (q (ReplayFast.packedGroup 6 0x163e3a0873f0986197434442a3872204043ce81718fda1d7a047c79d072100a6014807b000e2cb439e87430052023c448807b00d6250c0378a2b0b7601b44ce83710012001c02c81710e8228f41768527032200d439f8a3f0e6617cc1d783a30fee1a4c36287e70fd21d3c3a287730ed205d408c815d11ee164c50d82578162270a03dc7410e8617f41d783ad0156008c0108636805305c439e8743011e22443a085f90be60a8c441807b005218bc305860d0b1d01ee39e874310ae023c448807b1422004c53b407b85461cf43a1885702e21d0451e808f11220bb429381910e7e28fc39985f3075e0e8c4eb805900f628ac2308257133a01dc4a185bb0bae0e2c4e1867301621b1c47b87e702ba1d3c08c89d08baf1cf43a1808f1122064401a85d684af1cf43a1808f1122064401a82570baf1d4c04a407b93ae016439e8743011e224442b82a30e8228f41768527032200d439f8a3f0e6617e403c807b128626741b882570ea6025404885d708ce03dc0968177217a1dcc518874f0ce21f9c36347538e7a1d043a18a3d05da149c39f8a3f0e661d4c3a387eb14b31e4436349d78bfa4464441873d0e86215c51589d7133a286602f8ae293af0eb41cd90ee91071cf43a18857011e22440c8803512a60044130888313ba1d1c3a98099012201644eb49dd84c2004439e87410e8628f4176852703221ccc3af877f0fd6040406681cd0d8a06c434987f691071cf43a1885712a60984047889100220a8c0b88741147a0bb42938191006a1ccc0008003000a277404c87530e8e1d7c3f588830201277639e8743011e22443a085fd0bf217cc2f5846708c204b4515844f084e18c4305858f89be270c05a8a3085471cf43a1885702e21d0451e808f11220bb429381910e660a8c2c7846708c211ac0968a2b142228644a98011020629643b18003000a277250cc5fd0bf217ac01483f1084e1132151c1710e7a1d043a18a3d011e2244176852703221ccc12b8261133a254c0de82a3020629643b1800313bb1d2c57787f111071fdc34986c48b1f1cf43a1885702e21d0451e808f11220bb42938035109e0a8e00783a9075a1cf43a1801112a6163c0f4819d0e8228f417685270e7e28fc39982a3138619cc44182a48b1f1d0c39e85eb075e0e6c004800b037a2b040c4899d00b6250a151c73f0e7a1d0c1518a3e82e31cf43a1873f147e05c4151c351138505c6057873d0e821d0c51e808f11220bb429380350e7e28fc39983af054617742c9858b0b1e23dc518812d029a013402489c3131e215c339825d083e445c4a181710d8d213e0c8810301321ebe3af87ed0ea505c60c887eb0fe21d1c3a587530f3a1d8c04a839102e203fa20fc73f0e7a1d0c51f8741147a270c33988910bf2000485e8a1113ba004c53e42a38e7a1d043a18a3d011e224417685270e66107c3d7800905461b1436386930cde1fdc59842a3815e1cf43a08743147a023c44882ed0a4e064401a873f147e1ccc2f583af07520e6c3f487f10e8a1d2c3b48763143603fc47b814d030a250c06787dd05a609ec15189c28fef1d0c39e85f90bd60ea41cd850f05b228cc06987dc8f5f107c057873d0e821d0c51e808f1122149c0c880350e6617f42fc85f30bd60ebc1cd818912861ebc42787f701a228cc22785090a1e28ac3318ac315be123c2628a3b085e04b41fa8a19180e2b6488d835500ba23dc023885695bf023c39f873d0e8628fc3a08a3d14620314338814d16ae05945734ac38bfa17cc3ed90670c2210ba3fbc0af0e7a1d043a18a3d011e22441768527032200d439f8a3f0e6617cc2f58b2501fe2cc43ae866f0e8a1da43fb8a1b0e1623dc36a814d0af22c542a58a3a909f1cf43a185eb083e0e6c1d78189128602bc3a08a3d011e2244176852703221cfc51f873317b2109c4278a3301a22b0c07f875d0ebe1d143a38b870f3a23dc0a6804d00922c544c7885702d609741c8484f8e7a1d0c2f580af0e8228f4047889105da149c39985f90a12143c2418693109e19bc26386c3227628c2427c5eb0e7a1d0c1cd83af0312250c2fe884f22321cfc39e8743147e0eb41cd8a2b081a429431c824f133a01845738adf0e062bb25ecc73d0e8617ac1cd83af0312250c04788910fb62cc40688a33141a213c2034b318e7a1d043a18a3d0e7e28fc3c88b30909f1cf43a185eb07360ebc0c489430e7e28fc3a08a3d0bf21424247856d146219c45ab8ae702ca2cc23d7c73d0e8617ac1cd83af0312250c39f8a3f0e8228f42fe85f90b6216ec2db8a3b145628cc284844f091e15b41fe8a310fb619c45ab816d15cd107e057873d0e821d0c51e808f11220bb42938191006a1cfc51f87330bfa17e42f583af075a0ea4066800b0006001c07f875d0ebe1d143a387690f5e1f2c50d88f7029a445c4a189d70bc616c42dd8a3b1456113c1fe83f3025a107c1d983f1109e29fe0f4860f0c5d275e39e87430bfa0eb41d780ab10ae17e42f5846108d6119c5158a11025a113c21383f0811f00d439f873d0e8628fc3a08a3d0e6617f41d783ad13ae44bc4f2800301ca039c0038bc7015e250c3ee86bb146602ac47b818d05c20dbc28c85b70d3a215c2c98357212a446c0478a7e97931cfc39e8743147e1d0451e87918ce6270a15dc7f305761d343c8478f90061e3a5e3c73f0e7a1d0c51f8741147a) (ReplayFast.packedGroup 6 0x1fec3a387b7096602bc05986b08a9b1cf43a08743147a147c39f8a3f0ce20c4c04480cd06ae164c0c780290e6617f42fc85f3075e0ea43ae8891022602bc0a3876b0ede1d1c3a587b70ffa12d438783b3086204b43ed841d15710c4e04480cd0e7e1cf43a18a3f06ae164c3a08a3d0bf20ebc1d4858f02320c4c007854d14621d74448874502251d7628f818f05da02cc3a7c103129a051a3a2c73d0e821d0c51e854d1462147c39f8a3f0ce20c4c2c7811906ae164c0c7813d0e6602bc0a380c50ed200943a289530fd20bac363454d8626163c3a1873d0a9a28ec2b68089005217f42fc85f30e9e135c26a84390fb51d3e06687430e7a17e42f583af07520e6c00081890a12250c51980d11122044c5e484d316d90c4e3a1873d0b1e02242a68a3b0ada1d3c3a1873d0eba28c418987430e7a163c08c8741147a0eb41cd83a30752022406690c311220bb4293873f147e0d5c2c9818f0e6603dc0a387690e8a1fa452c475d8e7a1d043a18a3d075a0e6c1d183a901120334861889105da149c39f8a3f0e6619c43da874514250c4e39e87430bfa0eb41d78029015a215c2fc8a51007242f4189474f8e7a1d0c1d6839b07460ea406690c3112217f41d78029015a215c2fc85eb1422004c5388509161629aa2a6c089019a1cf43a185eb075e0e6c2a685ad0b6228ac3c589428a9b163c08c8089019a1d0c39e85f9075e0ea42a681130fd61d722a6c53d0b1e04f409a811907e6022439f873d0e8628fc1ab8593031e02bc0a387670e9e1efc2a684830fea181c2f580cd07360ebc0c487430e821cf42fc89e50012224428486b50fed1fd62f58089019a0e6c1d7858f027a04d40c4807908191e2e03c81888ebb022406680290e861cf42fc83af0752044c544875d11211ac608988908b1f0fcc04480cd00521d0c39e85eb075e0e6c0c289430b1e28ec08e85b115221ac444882570ebb1cf43a08743147a0bb4293873f147e0d5c2c9818f00521ccc2fe83af075a051c3b487450eba1f2408185e3001e02344c346b18e7a1d0c1cd85eb011203341d78185128616c408e873f147e0d5c2c9818f005217f42fc85f307520e8c08980af1792051c5ab87670fb61d3c3df85510daa1b6c504843906761844893458f8112033439f873d0e8628fc1ab8593031e00a42fe85f90be60ebc1d486b10f16224408980af1792051c5ab876f0fb61d2c3fe858f08711e2e044873d0e860e6c2f580cd075e06144a180d10e8228f429386b10a7a1cfc51f83570b26063c3d98a310ce202cc0a3876b0e8e12343db84b28d631cf43a1839b0bd6022406683af030a250c08d8a090f161ac23d9c73d0e860e6c2f58089019a0ebc0c289430e7e28fc3a08a3d0e6617e42f9852705da0344519848f0a1615dc34986d50f220d5c2c9870b22821b0a3c5c3a3073618f431c833c8d631cf43a1839b0bd6022406683af030a250c0b28029075a0ea41d186b10f1604b420489f110ae00e454280010012430c52881e9110622423c5c3f30e861cf41fe878b14551ac60448165019a04f401485f907521ac4542813f15821ecc8568bc9122a2b9a3d9c08900520594542813f158204f406146b1819a1d0c39e83ad07520e8c1cd80010012430c44880d1019e1fdc3078a330fba1ac4304478b8e7a1d0c1cd85eb011203341d78185128605a40b280290bfa0eb41d483a30f161fd43fd874f0e8e1ecc4228001001202b486181e910ae22444ee8952908b1cf43a180290bfa0ebc1d680a910ae1184222478b8e7a1d0c014873f147e1d0451e85fd0be60eb41d1878b046a10e44c7858f138619cc5ba82191571163e1ab85930e6617cc2f5866f0c22163c5e1478b8e7e1cf43a18a3f0b261d0451e8733142e270a044ca1b01121d143b480290e861cf42fe85f308721e2c54680030f6a211451883c114211e2e558873d0e8600a41d183ad0f1608d44c785fd075e00dc10c885715b22c5a558c73d0e8600a41d183ad0f1608d44c785fd075e2ca4558803710ae2b6600180ac94371e2c01487430e7a0eb41d1812d046a263c1aa803d1561275e30a83cc93a318541e54931886a0d54096478b8e7a1d0c3c580af138602c489788908f17067404487450f161cfc39e8743147e0d5c3a08a3d13860a9633982e70549220e00889528fd7095c44847b58e7a1d0c2fe83ad075e00a405688570f6a1da439f8a3f0b26063c3a08a3d0be619c428f87eb143612d401c83b308720c4a3f5c7430e7a17e41d783a9015e02cc3f548458e7a1d0c2fe83ad075e00a405688570e7e28fc1ab8593031e17e41d4814b14a202bc00987eb822e2242044c73d0e86270c3cd87750eba1cfc39e8743147e0d5c0c780290e8228f439985fd075e0eb417387eb112221142ea85190a4628cc508893101c603a44a187dd06de0e440bb80590152215c441808892630eb41d483a30736009c86148838e861cf42fc83a907160984042895302ee00c44a180e32159022639e87430e8228f442285231422146451985d50eba1fac44882e70f361dd439f8a3f06ae063c0148733151a038c07489430fba0dbc1c8817704c202244a9803114a1211639e87410e8628f4173873f147e19cc5f8469d94661a743ee47eb85ce063c29380b101fd1e060c885930162286a3b9c7410e7a0b2c422475f8fc21e023a9c1911261175e3a0873d21d5))) (q (q (ReplayFast.packedGroup 6 0x2254457498f8c2e30e247bc5f30bd615cc2fc8507187223dc57148578c362e2a15bc5f30bd615cc61e8c23181e151442b82b6929b1adc1688990928f41545c5488b8e821cf42fc85eb129921664a387410e7a222a42bc00715c510c639f873d08611b6e42b86db0e7e1cf442c42b3978a0acc61c498d8106019a4c3c53d0815254e39f873d0ae2198437a49518e821cf41d4839b0d6e1ad407882d2929b199482b86b68def1cfc39e86690ded220e82c8bb08fbb0e6c1d482d50e8217e42f588830a1e1f744e386971395251e3a0873d128e28b43ee49478d2e1a844ea49438ada10324a0c73f0e7a15ac37a488b91162892498c8f5187123a64748bf892532e2c11e8bb08def0cc437b48f78bd617f402c8455187a2fe460788f5115f10fc45748f597f213b461148e9887e303a15bcc2318722e2c2fc85eb07520e6c16c850b056e2cb2470c7430e7e00a451c86d913f922be39f873d1446289436b8a1e912b308c2778b2c856f0adc27889da912304fc01f488b93a61a64510488391062c6444582b516f9220e44582b3056e2c7236dc6dd0db601ea42cc85714521b6451348578e7e1cf44f989f70dae27d2422c9770db22632420cb53062230f241fc83f1092018441547fb8ff620bc03088408ff7017402f89068fef059403447f5831e02cc17481028d031a0434386088fd709c40544115804a04523edc48104f202aa3dac3630e311ece23790f28f3711dc2cb86008ca71cec32947938332038c0c4479188fe02a20b0c19702c11c361ab870c8eb318343ac458b8bca17a421a43558a56171c238860082ef178c50a817686a30d4439b82530c8e44741aa858a8f1b063c1a4811f028d1e2e2fa85e506f627823c1c51b01a203fa387c193007216440a5458b8e6e162c33b870e8ed30a6414f8dea8ec7197426384988eab0bb429385e30eaa03fa1d7c52f022501ee1d7807b0e861d042fe85f9075a0ea4000800907e229fc31b44318cc21bda1d7c4310e7a1cfc1d783a900f6001c2fc8001022a225400487630ed2186c58c80f714bd1da659180f714d51d8e57b861b160510c61d783a900f6001c2fc8001022a00242f5839b015e1d8c21882d90cca1da428484c5018d10c639e873f075e0ea403d80070bf2000408a88950e82279c21887410e7a17e42f585090a1e19ac35b47638e7a1cfc1d783a900f6001c2fc8001022a22540048741148217ac1cd82d313ce1d8c0698a370f2614223b1c52705da064439980ff163a2c643b182b30fa21fc4362477d85d6073a3b7c42700a101ee39f873d0bd60e6c3b780050bfa0eb403d885908aa1e2a3b7c73d0e7e17f41d683af015621643b787430e8217ac1cd863708aa43bc3c1476f941a1cf439f876f10b20eb41cd877d00161e2e12887838e7e1cf45178a1913411df639f873d145e1dbc42c83af0bd60e6c0c4894700ba2b8a3abc7d10ead1dbe1d785fd075a419204ac26508da02523b4c7410e7a1ad23a7c58321391d362b6840a8e97080c02a474789a60f2a218c6bb08611d1632c86f38c161822218c73f0e7a25442188a368d631ff434ec7d10edd153632c86088863034c599441f8cbe18221aad13f0f350c4e3088608825b04b447a88e1024222ba096c12d1252047450142a5878210e2125c24b054a0c3c1888b96854b2ee41858bce84af1d343be424b96762d741868b3e825b047c08d894081130c440f840298e7a1d043a18a3d074600a42f983af011223dc0b080af1792092c4748891032204b400787330a4e29cc34985f90bd60ea41cd800500060b64287869c849704b45e485f300520e8c1d7873d0e86022447b815f0bfa17ac1d6839b0002001400180a915ce1e0c5b6818910ae250c02e805b14562674125844f065e15b409d412d979200a40968257157104b609680290e7a1d0c04488f7074617cc1d781610e7e1d042fe869109a610e212bc73d0e8617f41d683af005202b442b8bc914fa020c573873d0e8617f41d683af005202b442b85f30746022447b8257025a058420f80c684af1cf43a1808911ee17e41d48256825b1cf43a185fd075a0ebc01480ad10ae2f242f983a3011223dc0b085f907521f6c53e812d12a600444488257978e42b2096c3a3005217cc1d7873d0e86022447b81610fb62f2455c85fd075a02b442b8a7d01062b9c12b85f300520e8c1d7873d0e86022447b81610fb62ae409683ad186208d420e81a717c20f34262800716d9095e09680290e861cf44c7835520e50226014873f0e7a1d0c51f8741147a17f41d783ad07520e8c1cd8089019a095c05690c310ae2244152812d0072294407b8a890fb61e4455c42a58bfa00a418985f30869095e39f873d0e8628fc2c98357001e15345188431054a22443a08a3d0a4e0bb412b858f831e1d3a152c43106260224066873f0e7a1d0c51f83570b26063c0148741147a1ccc2fe85f90be60ebc1d683a90746044c5e480af1386051c3b5876f0e8e1d2c3c687fd054a1c3c0ce8235126110c61898089019a00a43a1873d0bfa17e42f985eb075e0ea41cd8119030a250c08d811d141228ec2bc85750de61ecc448811317922b0c2628ab917c2304c2188415025915361898089019a1cfc39e8743147e0d5c2c98741147a1ccc2fc85f30bd60ebc1d4839b0ce2147c2a68119030a250c08e8a3b0af215d436a84830e16) (ReplayFast.packedGroup 6 0x2a6a5c6c18f06a600f45c64bc782e6095c2f14bc3853e068a3edc61717f110c61d1839b08621f6c19b49418cce25025dcc1c503412e5e2a2848c97230cd41004b8787fa15ca5bec32f04012dd6400909696db186c5bb438d8fbe20220c9c1930f961f243a48171012e0e34081415b818e056a5aec35f04612d5e136865696a700c417a8116969b199c2b78498967f080c0f84b3b8e1644fc87c4b338a7a04f409c4b318c5a1a32596c49d0cfd2ca63078608964b15bc5384aad955a2aac1d84b23969a2d2c1d84b1da106194a4fbc66913ed2c6629a8112962f09cc32b4b159afe0f746264b0b8e12161437b4b0383c625ca57bc49d15df14f42454aed88f61f62573c4af0ac1010e108804294630f64864421d843a28c22b0c413077d087610e8a2b041e199c34986170016158455ccfd91513104c50b8ab88ac3158426284c3151115863338499092e43242b083e90a1d2b7e37f86f506ba1c6a179c2f30da52b6615a8282843b087430b900895870c2c8364ac18a7a2ae624c8ab1893a0efa548c4c109312a3630884c307992a26703912320312a162aa85610c0129fe37e871b07261cc253ec611079129ce261849694e3199c24d4a6b88f2195a52fc4730cad0f161ec83c4843b0874518c6171e01087610e820f0c2e3f645f98413146628c40f74a599bf20bf43fc4a51826a065c0aa860094831b4c31b4a3f894e122251ec65b0de528ee2a383fa945b002c732421d945628b4107861717e6001465181a1034a07bc0f8864d07ee0b8c0e4834506ce087251cc3ed219128b65158a39081e183451683cc947313b42788a37801639c2519c20f03e128c61b381a503420eec326834505c6095423490909457186451546fb85da1bda37cc6fb0c0e1be2517c1c7034128b624e84889457185c79a4a2980d6037c0c44a278ef60e42512c6691431288e2448a21881e12741e64a1f8c1a43241e485290b3a180250dc52d0da51e563ca90f8943318343044a178a7a0fe250ac20f0349284e11e81ee942303dc06d49f7863a0a32191c32313ed28363e587ab07c1282614d827e940711ec05549f7865a0ec24fac53b018d27ce21683cc93e30e040c449e788260eea4f2c41313c312941df49dd854e44b24eac48507f1272e0f889c785fa0a324e1c3610e3526e614b827e936b08dc0f749b1894a12224d0c0830085267614c827e8627196c1894991852e06924a9c30b12a307c447bc203035d23a62518488915f1f3c40546518e021944324478784861e1c3cf48598cd20ccc14648038cb642223fcc14d02711fd620b83f68fdb058c09d47eb8a8e12323f0c14d01911f5e0c7911a8fab063c86a475583221d523e9c58717211f4617790e48ebb16343ae47a58a421fd208ac2f502291e0e0c887828e1b1cdc38646c78e721b1a362c7390d891b0639c86c08293063c0a44147831e051a0a2c18f0289052e0c7814a8e431cd439047238e6a1c8a048c1930121024e0c980928d871ce4361409983260262081c191020503fe0c880fe82030644080470b8e6e1c2a3cbc7a50f2d1e263d287888ee31e943b847c38fa21f0a3bdc7d10ef51f363f087cc8f0f1f843c347bd8fda1ef23dbc7ed0f6d1ea63f687a88f831fe43e047958ff21e5230ec8030c391efe40187be8c3b1f5430e47cd8fae18722f1c7d30bc51f2e3e685e28f931f2c2f147c78f92178a3d0c7c70bc50e463d083908f3f1e7c1c84173831a05ca0bac18d02e9025e0c980968fb718e44a947938b961e4a3d9c5c10f651ed639f87b48fb3066c3f5479183361e421d7c199075d02560c980948f1b161c3c647a38a6242f23cec47721f902b60cd80ac814f066c05340a583360292055c19b015505760cb815c8153066c054415b832e056a0afc19702bd06260ca8188830b06540c246578e86195a08bc199022d04460cc811082270664089471b8e7e1c6a398c73d0e611b4e3a086d2830f06540c3472f8e7a1cba396c73d0e591c6639f87188e2f1cfc38b47158e7e1c523ccc19b0fb507360e683910f3a1dfe3f6877e8def0e442f190dd0f45115e3cc839088a30e443d287a2856f115c2f4845083b717f42f581db10b21cf415b86630c761cfc37a856b089a1bdc83880090c1217cc306842f0e8a183c5e28c0f15c62dcc6178bdd186e0a6447487d890b31d0415b873d03b6198c35b85fd0bd60e8c1cd88590c7a251c3b9800908aa250c19d81c1040121663a082b70e7a076c33186b70e86251c42c8603037e18c242cc2b7128e1dcc4ec81db0cc61d14304860d0be617f4217873f187a2f146078b73185e2f7461b829908261c0c4da47d9882626c23c2c5eb0bfa115461c8ae311d22162159c2b31715175e401878483b71d0439e85f90bd6076c31d86f7056e198435a86b70a120b444a842b7931e2fe20edcbf90e821cf42fc85eb03b6181c2eb82b703b618f447b42b78bd6076c3a086070e7a17e415b85d78d6a1adc0788508856f002402c81db0c7a0ada0edc5fd0bd6263c4a3800908aa175c204800b13b2222c3a187410e7a17e42f583ad07520e8c1cd85090d6a1aec302863103b61f6486d8427046a07f22ebcc3d131e251c45782d113b2175c2f985eb0ae617f4004845511162f146118c0f15c630dc5b98545087e0a644dc48af8be617ac2b98947001230f42fc85eb0a1217f422a8c0f15c6)) (q (ReplayFast.packedGroup 6 0x7840d6497d844a06ba4bdc5290a1d10de2ce8238886710dc2f8843292f30f741dd49478b9a1cc24a2c0f7003924a62a283fa91eb17042e3849a91c315ac53848bf84020d640fe43038a560c0a190c32103fd2256177886c9127080443681fc911b0e04077888b8b960622441c63d03fd21b61378359041120f61778208902f12bc1de47dd83aa18d23edc195032e0cbc099479b832e06640614785867204ca3a1c009177a186c5bd4741832e0664062473f833606540cc888d102e0174436473d8cd6125a399cbe70c362e0a38fc5290e3b171c11c46db8cd20a32356c37b0b8a04c40c2469f86be057233ac0ad0ce709ac0fe46458c72102a179c6ad05e5142e294848f0a1517862ed85df0bc21b641b58b3a8c03140c33184968bfb038408942e785ce19cc36145f98b920e0c359872c8be70d8438c45eb8a7614bc35d44658a76044a222ca3d0e35055e0ab80c28863044c08b875909b6137c28186630b2a126a1ffc56b08150ec60fe837903fd0eb62f885ef0bca002428785090cc60ea41d1859b0b4212621d4c5970b3a12621d1c05500a209c4055439b898203221aace5d0946395a014c029143d0d060148a50867f00a4542432380520c8a181c0290f350b560148354856700a487a428580524402125c029221108e60148600841300a41d841db867e0e4c1a040298fb61e14014863903b608242188c3884131e140148639049642c2074c40f130d01ee27083d68053076c1048c3d0e7a0eb41d1839b01d200a403d82390cb2197c19c8c2f176230e45e28643061a1864142897c847303a403d8c3d07fe30ba074c3a30736076c10480e90cca0ce432c82b3090630f43a0873d185e2ec461b8bc50e060c3416a823909c21aec5fc88950c360b445c542d58e7e1d045058c370cea26b211cc489056503a661c869501d230e461781db04121d041d683a3073608e461b865f067228144bc8619050b08b44ec8b8a847303a461c8c2f0566120c61e82090e821cfc33787030cda282c142823881d330f461c871d0e3e076c5d887410e7e1b641818311061a2f1434a80e904731a7c4f140e998720acc24181db0e821cfc4e280e911ea28d2074ca4d0e821cfc39985f90bd60eb41cd850b01de03a406682c9128a224c1268b8b02e60b944cf8239144d0ace1048c230cba30dc61781db0412308c5d88c3d0cd62f14186870307460e6c0ed8209184619ac19c86630e7e0ea422289d905aa0acc4e6444587460e6c0ed8209184619ac19c8bb10e7e0eb4116905912f50ffe3818c36852b24c449f4293823a237a104c7850496429c6178c3d04961d0439f8293052a092c1048609075a0e8c222822d11060ffc3c28c3d08ca101c29e86e088cb1cfc4c2824b0be60e8c232883d00a62ad420e803917ba22fc1e68161098a222c3ee44658bfa17ac0378454888b27644a34295938e08261258609187a092c3a0873f04120a4e381868b186d08265d88c3d178a0c341d1839b0672082439f83ad12f608b439f8c3d061a1d0c50383ff13de119439f8743140e01ec3c28a4d04961d044ec907f17161a2c4d68993047230dc149829506e642421ffc40f0c9d08263c287430e7e2f644418bc517620c3410488e1140e19141ff84010db628042d689d90e7e1d0c503845f0f0a0fcc83f899312522c7422248e18f0a1d0c3218647005227b436b840111c12f66125860891071e1431e8882979f109c3ac4bc98cd6126a5c8c21103dd28163a187410e7e282c3218a0496e7199c85449eb8cc242a2473c8e7125e046c4f54b638ade04d2338c671116d2b8e44b8905023e23fa54ac48f0ae929de25389bc941f18ec19a81fe939f05244c7c0950e921db24c1c0f90ded255e335828c929b0c440f947858f0a255a467c2b104fd1e164a381eb07460eb43c289d904591e1612589470016233c3a187410e7a17e42f58631037e1e14876850e8f0b1d0439e86bb0f09233e1258009000206bc12588ce928318ec5c849319402046c4794857841e272a338c11d1201092e1258c0f049617f42f9860d0c16183c2178c2f03b60e8c1d6822d0e821cfc61b8b7317ba2ec4209820f130a260c33883be9083151c245483589460ef23b9c14d00a9092e5fc824b0c0a263c3b988568fbb1cfc2fc85eb0a0e24c44c547738e821cf42fc85eb1299092e0ed860304961d344a087dc849720d41258603128218142fc85eb07fa210424d89cf0a1e01e45fc81db07460e6c09d83390ee6215a4e7c5fd223220d2420c6031282076c3eec7dd10822ec241ac83512af076c5d848358fba180c4a0894310811f7661781db1762183c5198b728497273c125800317ba2fe461785fd0bf20fc453b83dd141e0eea125c60312821f744a181db16c60e6c1d181db067a092c00385fd0006076c2f583ad07460e6c0c3824f015620d4307822c906b23fc4ab883500b62b8a4e7c60312821f744a181db0c2a18445d48a9516c60e8c1d6822d07360cf43a0873f049625e44bd89cf12b92ea621384088fbb2ea428187dc8c8b191432189ee975318143a0873d0d6a1f762fe87dd22312d8e301894107360e8c4a1833d0c0a0a323eec603128218140ed85f90bd60ea41d1839b0012001c16c850f093615b419e912b04961f7461c4a0f8e861cfc3228647141d2a6e11281aa952b2ea454d8b6304222a5254dc20f0432) (ReplayFast.packedGroup 6 0x20941b28913077224f43af884f016224423afc2e904c200440ca819707420eac01a8037027e2b8c08182350ec206743af877c904b0ba41308011072223343ab88248c4b1b5c174819b032a046c417826100220d240c585ff07561cd41b588cd072204fc3ab809908da1892126c1950572046c36b824d05ca2442355c7df0f5d0ee62f683990d561cc2126c2b9023606540cb83b906ce0d941b58907122604b40ddc1bb11c617b41d583990499238e1d085f50e3222ce383871a849b1cc4397824d0cc218ec37e43b98572046c0cd8195105e17fc1d583b904ca18923dcc70b127d0ee615c811b032a24440c582b902361ee41a4808f02e21b5c05883b90205229e059870f077612d2437c01308d6040c412c13f01311ee60ca873b0e7224ec314893c8773065415c811b0bfe0eac1dc873b0c4b195c49d43b98572065408d86d7033620bc009892b01620d2414a85fb0316065c2ff85f508a2023c1c887b902e21a7407f870f11ce209449b83b907822f8c21786250c72182451e866709a920960cb85ff0bea066424e858d0196052c01a8439076612c483f8b0085731b5c0cd81950316065c1d085f50332229c4128369057223cc38d886f0d0a232406588eb068a0b9405a8521148a2334459862911de099404781710206004c31688e2919b00441308c31020521be0cb82b911e61b5c47882ed0a4e065c47887390bea0e8438d866f032a229c1b4819b104a062c2ff83ab0d8e195c3f988ef04ca11441a288c88e0f17b41cc86e70e8a1cc215cc195032e229c1b4819b104a1b5c2ff834b057223c417685270e0e21bc38086f90a4e0bb439b85ed03160e6422887f31199249630d8242919b1b1434987308e0f065c0ca82950bda0e6461a88cd0e5a04b40ca8197114e16f439b819b104a062c46e88ef04ca11b422886f70fe61c1c36348dd8bfe0eac32b48cd8e6e065c0cd8825031617fc34986c50fe61144437c25d04ca22f458b88ee85731c0436b82b90df20a540cb819b104a0654453878f1502004c00888e30c5a22ca3c7c00100062bac0b28b34857317b41cc873106961cdc3808195032e229c1b4819b104a1b5c14a818b0bfe0eac0cc86930d4a1aac35488cd01e6033c16f8b350dfa195c31d88ef1636099418584570f1e0ae214ac5ed07321b54397829490cf066c0ca882904ca248a422c195032e249408e88dc852706540cb82928fcb06540cb819910be047443346d9812a04fc07f46d7832a065c0cc886f0236218a34ac73905da149c88542958bea0e8436a8719033606540cb85ff025a0a5436b88470d2a09741328845162e27f234ac19711b217d41d086d50e3228042c98357032a24842de8375033222140cd88470e6a062c36c8451101a425c3f289fd0d2a27fc31389e908d6149437b47e5831611443f2819b0f5e211a36cc195124216f40cc88850336211c39a818b05d20bb44a789ff0c5227f4236862d0ca627a43f185250f9d0a560ca81970dba1b6414a46d7832a065c36b82938526249a892c26704691a7e2cd869ea23b0c6c146511b841a068288cc0ef0b96061288bc5170b66178a887c63d081144260268160a20309c405644cf8a6a1352264c4c9099e08e287ec1110a5e14d424950f5881611bc20650f38f2614bc0718395022510d62cb8434a1df105c1fc50ed817e047c140483d865e0a1c14686070c0a2df40ff81ad04ce0dfc111883ca1d7127406450e5865e220a86ec9430ada0926303849a848f09241238208a1b7109c20350d7852e0694140820305fa07fa538c63915bd22561bb81af112a25ca38fc46f0cce0ea43338a710e3e126286ac4b72191434e252848a89fb12ec27e8494940f18f41c9832b140e278a861c5ff0bea10bc82b50c1866a04ca85ec60d0791427630d8b8980122e2284ac2fd050128760cd819507560e6450e807ea11313c42464b8f8c36185c5c74785832e06541d083990f0941fe277848ca0db41b45f5507395b615b4562507185fa04ca837c703095e0a7c33f506d8ada2d12833cbf520cb186c5c45063874e0e841d58399155a15b454750598336065c02750578336065c028505580121cca72ec297050135fe364868a96db2db45cd4c4d95b600245c2861b17d530fe0cd8195032e01fc1fe8050987b051c0b989b70ecd30e61d383a107560e6455684a5153d30de5a28c338c2e2d62618c171011d30be2de837502e9309e1ab870a9847080c0d24c1b8cbe0a2a609c3670721293623a8a4c952b16542df8a94981f1524246423384120c6c16b422f845e0e7c1194c07887e0fda3d7c26508da194a288c2ed0a4e04043d780968a1b14442f3850c8d870bb43614bfd8ba206225fcc54909152fc62cd857697c308a4115820897bb18e485f4bd989de12225e2c49d01892d5e23c8b56976308940ff4b8b9b122dee7da843f1f512cee2cc8718963b0e0c3974ab583aa4412542c60f13d52946309854c949b09ac03a80a8946b173c09a4a278d9a18da50fc4a3077d282e1128438940f18f4502c38706fa08024f7c5370a6627424f6c387128d278e37c86ff0cb61c6a4ecc35d03fd273631e89ad935a10224e2c2d50b8e27442948238935b18544eb840b079214c42e0859508e208e2181c5bf0605267e20a83ba93271c0c33f4987866a04e24c2c63d110607f41bc8269041105862d2816083c3)))) (q (q (q (ReplayFast.packedGroup 6 0xae62ff8454852b1b7414a42a38a4e0bb4151429586d61c82149c11b11910a2637e86f90cc2251a126c19b032e20ec01c88bc839f066c0ca893510a6016c4cc41bb8a4e1bea0b7c0cf187905b630586c90c5d05ae0028b368287182c3648630828318ec189408f832e065409b808f16a104b610181fe81e70bb4293910c811f04b40cb808f01e604840ca811f113203cc0ca808f0242047c0cb85f507421c6c456834b0b0a05040cd881911ba22a423682650e76066442d85ed03160e6417281430e621a4c0b587c90dee43641b282e711360ee4455416b832e06540cc885b0a36149c452875f1155050e2fa83a10e360a5437c8c3a825b05040cb808f01e604840cd8195023e206446e88a908da099439d819910b60a540c5866f028622b42c2834b0e161ff43e7851b0a4e2294455875f113204b417285e0828705040cb808f01e604840cd8195023e206446e88a904ca1cec0cc885b052a062c44c834505ca050c096836b08a220343914143832e06542fa83a10e32196c0cd881908da066442d85ed03160e6439886e70d2618243408683114622ac2c086948283023c0798121032e065408f819910b617b41d085f5073216ac2d785ad114a04b445087310e5e1acc3578143113618e430486fd0e361a1c451889901960a2405a827d15f903ce0cd81950bfe0eac0798829028211b432b8922828317fc1d58657011e1f940a088450a4e062c0ca819701e622742c3816d02d604b42d787cf0fc6066c41487af124505ae04787e5028221140ca819701e622742c385ed03160e640b587310d261a520b5c08f028221140ca819701e622742c387e50b56150c2d6891f1236149c0ca8197113a17b41d085f507321cc439786930d5e050c31c86fd0c121c6c337868712161b0c48e80b12275050e2f685ff089905060b6819501e6023c0cb814302d605042d585af123e1d7c096416d832a03cc14a8197074217d439a8737149e04b4459892682d70654079808f0fca1484292891d122e05ac3138867032a248c0a1819b105218b447c801101321d5c3f1865282d706540cd8829032e22742ff85f5006a00e41528918828706540cd882908da11ac4918627122d05060478195032e03cc44e8587033620a43f2818b0f9e1f1c2f187fd2126433415087650282248c314862711f2245c13082e910dd05060478195032e03cc44e8587033620a43f28295074217fc2fa8265028219bc38d82930e1a190448c8143123a242c172878110de00d415289168287065433b890a828306540cd8829032e22741d085f5184e249c38d8685123a242c172834f10de229a079c08f0fca066c0ca818b032e0e842fa8199023a16c440e80f3025a1cd446e88db08da050438c871b13c619bc31c8143108a1a1446a88c70196160429080b50f8e2c1486685470965050e0cb808f023a23742d8819501e604b439a85f50742050438d866f0e32278c31c87e505da149c30186bf0336065c40e88db08da062c2ff85f50c5e1b1c3f887cf0b061604469905f11a905060cd8197011e047440e88dd11b611b4132819501e604b439a81410b621f9414a818b05261be42c28c350286211417685270dee1f3c38487f10d8d050e0cd8197103a1e3c54080130022234431688b081e7065c047811d0bfe0eac079865711b503ce0a0808f023a17b40cb83990e621cbc34980f3108a05ac2c288df0dce050a0b5c08f0fca066c0cb811d103a11b42d8818b0d2903ce2f683990e62066c0cb811d103a11b4132873b0b621f940ca818b074217d40cc83b90ebe232c07988d7019e0b7c593851b0d921c6c5978b0b0525050e0cb83a10bea16142c088df11aa1a0438d41418336065c047811d103a1f940ca838b06ea05ac0b3837106de04b446088cb11ba0ee446d884508da144400881bb1161023e12685ff0756023c32b89fc811f06641268885011e27fc29382ed039e065c46c819b108e0654490818b074217d40b789310e321c6c0a187610281050e0ca8921032e0dd4383812c828305b423682650dee0e440a081430eae292c04a816501fd05b6132816c82df099429382ed06ae0ae40b6c16f02da05a41c8875714961b6215cc3570b2611b4132852705da1bdc2f1816b02ce0a8404a813f0ea9023e0e7824d0332221404782e51355073e126819512420a540cb83a10bea1cd439b8a4f025a24c43738444811f09343dc877d05720664442819711b2066c423819512420a540c583a10bea0eac1c890f9011e1d5c5258625227e1dfc4f486d7129e00443d289f906921c6c49886270b261c340e789fd033a11b4321809912ee00d411a46d7849a1ee43be82b90dad1ee60ca8921032e0dd41b7812d077227223bec197049a23643b0c34f13551b5e0cc8885032e23640cd884703160e44312862d13d1189652587570a4a21ba1a4c66f0d0a24c42c9870a8573066c423826104ca253c31489fc849b0a540cd81950316065c36b82b902360d24417824d0baa177c2ed85210a3614942938937127224ac49e86250ebe04b43b0877d08a2098413288fb0c5624ea3bec19505d218b447d47618bf60e9c0ca880d0ffe1c8434986d30cde1a143dc475f8bda0e6435487308c4b06540cb836506d6244c1dc812c849b065415c811b033620bc1a486d70316065c12688fb002209841748625025a237449d873b08da) (ReplayFast.packedGroup 6 0x235a46dc29b0179236630b8d9691af0fac1e348d3a1da122a40bc3dd102d234627787ea919b0f7441a48c187ba12941de48b3895e40ea458c4a3108122a6253848a914b17942f8844c914713c4607489d89461294704489991661022243c547090d225629484d682bb013c02985a502b921fe11081fe90fb0534062487989aa1d02432c5f10b3a0e8a42dc04f14060152421c13d024d20a650a8db68f73126424d877f8a52137a385c40b081217042bb46f18e061b821d6c32f03fd039e30d8da28123213c073809082b3028c02940e78efe1274302870b0fc2039c24b8499018e056429785bf0a7a181430183ad0af2002c00281150a1e42b44378395074a1b3416186b703861bc412781ff04061ee46c48dbd0fcb0a640d247b99ace41846b143ad8a5e08e400583ad0a1d1e6618581f081cf1ee442d849d0e161f843cc80e7000a1f942518da7189e1e3e209897881cf1274063879900160014073878f1b7a128c14c8829054e2672414cd53105214346da82b509e62692414c8a30d961b3485640e78f32181443780e68fdf0f441fb47e59b6636ac6ae87dd88262072073c0e70c2e128c6e147b99b5e128c6dc47999b42128c6cd478f9b0a128c6c54757861628ca3a3c42f07451c761c386b68e1b108c3ab470b9b7a12bc6a440e79052185c073469b8e161d1a149c69b0526226408f891085270484149469b918e26ac08e890a876f103487a871c875b14bc30184230812001408a82d508e6289c85643a98bca179c26f434b8be217dc26f431d934a2424068887885f708cc48780cf10fd092e178811284670354069886483b3044443e41bf870a06220acc4c102b20322097c26b015502466de884f112a35a40028091116208cc0df831d119902460978895109e35a41a58091037e00141d483b7075a0ecc861800b0c0a0ef41ec867d0d7e1ae435b84fb05f6070c0eb81d9022a055c104872904961ee217dc1bd070e18dc136c26d049d02460df83a9076e3624349800b0c0a180c33e86bf0d721adc27f84fb0122070c10081d9022a0df40618197112502461de85230d7e0f6400583bf0fba103c00281bd070e0914570872f04fe18dc19082ab0f320824362805105f61fbc06087491296210c00a826101210ede14c8d888753001415383a904fe0eb61d98d810fca2c541db43a9853222921a5cd69000a06fc6c4831d85320efc1de840f07fe1e3c125c3dd18a106fe302886f116206fc119c56111a106fe459834a825f36f4386884f112a35a41d9812f115206fc45888cd0cfa09fc34d889c837f0ecc09788a9037e19f435f88b3000a002c30286b9046613ec0884233800a002c1d986050d721adc27d83ad0b4e137c4d9887d121a268c06787dc837f0ecc09788a9054e09fc6c4412f800a002c302860312ae0a2c15e886f04960ddc0e081bf115a2304119812f10b20c742aa820902ba234a119c3a9085e17dc23b8479148104be1bb8233073e0cf409788d380aa09c402848d19b32185c6d648cd9b02185c6c648cb8b321c52125cbc9093214a426f85e50a1d08ce119824b04120d6402b80ab0be217a42bc470d9b7a1c3444a434b87fe180c3a6860512ae0a2c15e886f06960b144568209067a0914460470d8e1a35a2464c30d20d51c363868d491b6e41bc6e048c1863207f41108208917b185c6df48b3881e0efa458cd9d0c2e36ea456cae90c2e2b52455c20305fa220a454c299053e34fa44acdb1112a213a453c30b050122963f283be9147181435c86b70a5e1724284489d8ac236b244ac8951b3d226e2078aef08152256005848909de355a442c83b09a921be165828a90cf12241e983bc90b735ac2518d648e1b1814301870d0ad6103487a90d090a71ad458e86b8909f21146b748478a6a030a422c61b1b3d20ee2ca859d08151dfe24e8ae5095e1dfa073c49d0c0a368425184af1b36350c24b80c7093214bc073855f0a1d20be07a80c6905312743028dc31b6a12bc6a68497018e12642df852f01ce143a412c33112ad1c7e2b583ff0e3e103240ec54707f11ffe14c88ce89bb0cbc14644db89ba17bc26d47fd8e06193a3f2cd830826361a3eecd51082635523dccda51b3a35cc3dac30d14651e3e6d289931b391e06185906a8eff06640cb80cb157d1df636586368ec3138415386bf0d711d7e0ff83b106750c8611383208eaf10a411c47558aee023a3a7c30f05011d1e6a284af1b650d2e1cf835906b6180c20584090696015a386c56b07fe10a4538470b894612946a541bb832206ea151c191054503ce0c880f284670ddc11944318a6a10c2384c59117191a560c886948e0f117488b46fb8c26225236cc7390ea90ee623783b88daf197453946c384b2194a33ad1010ce90eb600583ac8d67116c3a742e78a4e0b9a357c593184d1a1e30887468d070fa486a45fd85e217f2285c5bf0a15190e30787dc87ff18e41ff4641865e04ea08ac1990229189631e840a86930df41a445f3870244622f0c35f2211169e1c48bfc85e714b4179446585f211922c2c5a30be515f631e82008af714e45a9451b8c2a0f22288c5a70f6911161b0859f0e310c8631d8320877317c42fb847107920f1c30884d887170c6412343758afa17942bd436f8cca0b34145434f8a461b121a5c47501521ecc02a43498de20ba62e1872e85cf0bb436242e58bda)) (q (ReplayFast.packedGroup 6 0x1b460d8861b0da1024601a80908e3f18e438f4d7f8c1635fa776c61b2161330e305910894f7198c43746c388be1b0a368c6d11e01211e0a688470fc126ce09d838504a11b4615886d1198626cc31c901d21c23dca44ec49d14f622743a28e179c161f8469249b3838e068c14c9019136643b2661c1c705060bf42be82370371243e5398a2f03da06e244ec49d113a1f8469146d19e6a243c78086d118ff000465146d18da213c46cf8c7f0c723dcc6d3901c98ff1ffc83c46d184ee233c14b8489093a1b42487c90f1e0129e60b18132921f243c27887ff14f129ee76387451d9129e631e907893f30534099490f84ee18f444d849d094a1b42429c6191a4920be29e813a900720bc06d46d1856229cc24680db05fa14f407a80dd018e058c09d8dcc894310e4203449f9ae61d5c6ce43db8a7a41ea16fc43f147509de40189f909de033409088d104ee0b7c5ec848d093a129425185491c2e40cc81b860b0cb6001434686d10d9e42b406342df84ee27e416f913f024213bc246854920a10b7e13b89f91dda04842778bd9091a128c29e85491986414c1ee863909420eea13bc9f91f4209dc4fc88d117b2128c8164277900627e416f82770c1e07545ee891907b61b240a1864308fa2c5c0d543db92a644347cb427785be27e413b860b1dda246424f83db18fd127e27783dd093d128620783d70876101224fc603121e0eea1edcc910eae32e213bc80313f203342418bdd07b6196413b83d91a7e0ef21edc91900120f6c6ae904e87b7214c6e242df900618f43a289f91dda002427782df07ba0f6a16fcf4b093e1284252914109de29ec53c8c5302ca12341ed854305bd3bb600288039e0a27e430d84ef0242234479f90d51e422f6424684a30a923d547ab86391e9a1d5c4018eeca1ab3c144fc88d10c36048479f84ef228218f460791331ead3c164fc8f051f4319643058d3f17b104b617e812d03493c164fc89190c363d3a1edc48d15c60eea16fc3db05bd3bee30590ba93f304847d08efb1eee0c2c78290030a8e27e2782cf051f423bec7bb830b13f2152489f90229e0b3e8477d8f7721f2407c3c08ab51e093e8609090f91df603347d0901f0c1642ec81180090a920c3c86a4fa19df604642518fa12283128c7a5513f8c7228f289dc60f12f943e65158efba1f244ec3308efb0c16210469fc49d1a7d43e689d8efb0a8e27e4420830b09461f747ba8a2713d53bee89d90f90cc244fc30789c90ec23bea89fd13b21f244fc77d89eb12a63db289fd13b21f244fc7b687571ff944fe4f5913a8ec3128c14c867d09121d8413f50f98c7228f487c8639113544f60f29104a277407489d8bf9094626ca89dd01d17f212742518d4d2031214e187854913f109de364816d0c6a09dc32b85e90bee14244294d7f8cb235fa89cc4ed091127fe31c89fe91e318e447851378c7218ec7be51338c2e186c51e8f54a25f42ec80f512b8c32400a894cf710c7a3ff2893c479222d1b7e39a87370dbd446631a911784ee195a830c4ef20c21232886c54920fd442e3518282a21319643648688a1f3128c80c50ed8a9a28aa58ecb1d0dc1435673a907b1b45433615a84f11ac528ae5158f392163186480d50918cca429a83cd0190e8a406a830c5472061417e2a490049f433b2442090029e970efc2078d439a86122a7a0c27501553c361878a72824313c415a848d01ba048456c4ebd861a2b626f4c40d0a7a434a6ddc575011d36d61868a7283b302bc066800f01ee07624fcc9f9091936ce20a83f89b5706dc1414da7861a41f23aac3990bea0e8419d87549b2f151c7a04d8d8b921cba6c2c619205d360e1878ad89ad718647c94b5396a63b826b2c8ab0501358e0b280dc9abb15246aac30f20f52b8e29e8ae29aa715141fc4d518676023a6a6c6591a7d352e20784069a8714f43124d3f8d921a3267ac155074530ee32c86c90d6930d631d82009863152c1fc44458d9206bc34684450d15309e1048247065207ea5fec70d0472156c2034b8d8c7242c25a9c6191d35264e14d8992966b18ec4014b2f86fa1cc2593c223035d2c76380868e963718e483c4b158876103c8874b0b85363c0a577c203141d2b8e207862495030c2c539c2b10505293e2f4842e9497083c0f74a458c1636e204dc09b02b92906101803703fa08dc0314a278c16404a501c397045927fe2b8840a93fb04f406549f98252035414149e996f21c3a4f1c30f1ef1272630590009367182c80c49ab883a269610c89a0934712bc1df499986f606124bbc60b2059253e21f83fa91d71834475494b8bce06224a3c43f0fed24fe18681f2927b063c0c880b8926b183c49a493b8c163d2a49bc60b1f1d24d63058f0c89671edc25949318c1639fa495c60b20551fbe3f783ba924f08440f848f382ca23ca491c60b1f91248610681a4923f08640d2491d8c1640ea48dc29f1f9124662518bd8922f10741df49138432448a0ffc35f03fd244625284a31c45243e074848c9137226c1df490d894e2f62485c299052e37a2484cf1d043233d2483d0f5087123ee2528866914f0a6c453425f84be424247cc40f156123ce27980dc91e315c420648ef8c363baa475c60b1fdd239e7b58ebd06163e823b2c29714290b7e2f180d901ba1d9416f48e3861a07c216fc2df0205237e30d8f2e91bb183477c48d78996) (ReplayFast.packedGroup 6 0x2caa8b9d17320ad45e60cb819917892136381884c917700ec45d51758a7a41928b9c0f120b145be0ca8197026544ce2b69064963f36ec5a08ad320f62c7a885c3350ae2023a5c7c009171d430e3348331051d256621d807a918708340f8484b968a2c0409f8aa2907f14f42464823904620e401e884a9037066c0ca8197103620fc8618959006e230a861c05b00be24b2839c40f077529763b78a5c9b7736ec5fa506d94c6015a832c195032e04d26f4c197033213140624dbb801641925afc4c316bd30fe17e86f097730a643aac1c7034506f63aa89eb17ba06f25b6c61718512d7e30883ca964314f409a48798bf617d443c47558bda1d52462c415134520c66088b0513462f4a40dc19b032a2314590881b007a209c03088309037066c0ca81971036018440c4b21832a065c01d805d0072225a462c8370072231241bc19b032e20dc01e881e93a717b40ca81970bea274a536cbbf160a0a6c60849d38ae604d24cbc4ef09e630a2499ca6d01ee2c12428c5ed0bfe113c0cd819507560e641278a7510a11cfe2f685ff089e065453a873f13a6033c49948519266214402d899695eb07540e14a7597ea10fc605489d913a2dfa462c195032e231402d88a094c70e841d5823114bb066c0cb8051081e17b42ff844d143a2fd48b78c0a8ff717b41d085f507321fea0dec5ed074217d41cc81bc8ff70cf42bc808e839f066c0ca87fb039d282e0f48632913b186c5e843fd8bda06540cb85f5026a04cc19a8572837b0cdc6dd40f1837a080c20780f103b3066c0cc83bb07b22ee401940f1876617fc2fa80f114162d7c00281bd81e20ecc2ff85f514160e841d5823520e62bd41fe80f1076617fc2fa8a0b081e00d410185ed032a065c0de8009187e07d4099889d14ba07648998a62913b227486141bd837a080c53a889d945e25e45b241d9834a0a5c5b641bd94ea06540cb81bd023204cc3ed82fd077614f431e83dd20da2ef424691411bd20efc885889c837b2d442ff853d0756430c0058657037a15f417e897915aa41ec59041bd8bfe0ecc2fd83f10bda07d40de83bb07ba18cc899879b0c160762861c979170141ce1d985ff0bea10ba57acaf501e12e1659b845496db1e6c52a4af5966e2bd20ecc5fb0bea0ecc26f8b8116ca2fec580800b0ed212bc0ec8b20966f0024586909d17012c3630d8bf495eb0b948524a8b95322a745458a8f11830c2c83d40f181e20e841d58230881b04cc2bb40f18766080c20790c322ea45ec078840d11820ecc861856d0ad6120c000839907420e9c1d58b6d15ea2cdc0448b9295eb2bd45098aea95eb022450990729183000457a440d8766430c00082e5081903c68bc917b0766430c8ba85fb032a065c1d085f5073223043cd8b0d081a023c5c2866716c60cdc8a58bc909be184c14590bf01e21c625c2c08f0bf617b40ca83a10bfe0e648b94b0d8766430c10183a1073215b42b5833d12ae0ecc861856b0ada14f41d383a107560e645868ba716ee2e5459c8bb7061e18643788bb514a22eca586cb0d0f32238c5ad4b0d967a02245e64af58f362c3457a8b8514262b6a57ac9e1074e0e841d58399157e284c57a4b0d874e0e841d58399174a278457d48c18f36307c5fa8a7511822c328bdd1790c1e45ea8bac5fb0bda06541d085ff0732100431c9174a2f745e40ea81aca2f30e841d5822ca2ef14f417e808ea2eb023c8b9c34106792d7e5af861b16c945c6226807ea2df301c570516d82121334062516b8996134411c42bb85761b128b3c59d09b1074e0e99167035945a63068634a2c7183c8b151678c0a0a2a8b2d1610225458e882886d035d1c665e4914b0a52171c28745558e2e1c6c2aa859f229512fe38b8b3b097e1c628b0c52f0a6a125a437c66510dd069e0d3868ea19714a42cf8238a0bf16e439a8265219529f626b8a7d09b13afe8b08ebf20be3fea8b0d15f201e152c760515f8a8e1514765515d87ea160c8adc7c70f8215421c6c653071a1c8a13cc00104f145663058634a2af18540d551558006062213cc48104f1454e10f915183ba06aa8a7c26f16b912fe25f90f8a29b0b041454f4781ea3cee24e80c69d3b030c06385a102bd3a6632f828c9d2f19ac508831d854e0a2a17dc2fb0639365e6cb8f471d32152c79d4d979b2e15242a28e969b2f365c74e514b8cd6126283cc83b20f145262cb83fd0af1451e31e81fc83ff07fc0995145a1f615da899c9570db644cc2bb8597221d44ce4ab86db06e944360998381051d07460e8910c868b0d1489951438cd60a2a886c21f221a180c0d5513385c6115a3c4c789101909e613c80a8a21b087c12281fc8df7197c14586fb0519442632e84970c2227d287cc65d093109b63648659001207040de86b702860e1c13650ed80a211d403783a2a1ab03dc05e50798a520eda7d0c5950a5216fc11c49f59f420f2a346c9f50d19414e1bd8338a0670ce41bd813486070c0c21282d508193e861e68303093110de1e583c90a5210da7cbc42707913d5e2a4907a9eab083c68149b384ce26ca20fc60b083d3d2e43f82509e7f08345094a2b9c521d1471347fd8946226a368c61b0da21ff431e8f728ffb1ff4368c6d1036228ac3078bdd1b6a4072790c07902753c160a6885a8ffb1b440d886191ee628ac83c8a850c1e40744be8d21035e4044101841d0ff9))) (q (q (ReplayFast.packedGroup 6 0x2d2218ec195032e43020ecc195032e2b148608ad703b22b2a01bc19b033221d401b881283b30fe429e8add011e08440b3c2fd03e1049e033831d02ce2cdc09384ab082a076426f8abf13462cd457244df882a2cac0ca819702ca227c09f8b090fba2c1c3338a8889572cac5828ad7027e10360b2812322ee04920ecc1d9158e2afc56b905d15b907665958195032e059410d889f134204fc52a81d915e505a60b48415081905a60b4831c89531074602440da2f20efa10dc19b032a065c10d889f006e20aa10dc19b032a065c01e803b1031059e18e8195032e298c2068167132a086c5d08ba716c2105410c867107f1086e4ca8195032e05a420a8db30a7a151c3388763041a2da20b4c197033230145e2891682cf298c0cb816702d22c14602813f083a084445b4169832a065c20a8db30ce20834108897482cf298c59581950316065c0cc8a4717422be45d38415027e245c45b889f0082218425484ab07ee097410d816902ce11844c1440d94c60c742fd85f5024e137c20685fb0bea137c0cd8197160a3044418813f095e22ec410440d82320e841cc84151b6614f42a3808f066e452c58389a31849049e3a0831d093a245c1df84151809019e0938067063b45cc55942e595ae152c57542b98336065c8368a9882d745cc54740678bda17d40b582e50af2049c033831d16922d6c20a83f90a8a0ae45a5431d82d60b94033840d024e0c740ca80090bda17d42bc8b2b03321ccc46382b9186230ac2a38888918f019c206812702d60b9482a831c9113123449780d111111cce20a8732863b17b42fa85791656231c20a8b4915ae2394335849b09c20c746b148c7874e0e841d58399118e23545a48b5b1aa62c8a46ac8d511cb2cac4728c03113a30aa472cb2b20f63d5c2a38c1691ab2b5c40e8ada918f17b42fa8579057122762a5907a85cb019c172816b13a61f6c5d08127082a0ae429e82e502d6019c3ed8ba11b66049a15ccab1229505ae172806702d61f6c5d6416b966e05aa126d10f143905ae172816b167217b415c910e82d70b942068b2b07420e640b5833d15960f6c047416b9656103403385ed0bea189429e857720f62b5430b8ae90c3629ec564412785ca10340338b990fb6415c54f81270c4a14f43ed816a824f2d045f185ed033606542fa8bd30af2152c0478b1f07f60fe4093843b007a01fc0fa824c82d705ac58f4897833606540f9823707f610ec03f48738a8a4222413c19b032a065c48088970072209a030c06103e521260cd81971092260401b88e48e0b065c0cc885d007221d2172c40d03e608dc59b8705081a0b945708b3f1035217e5f5913316890b9659b82e48fef1e6c5434705881a066c0cb8ab3167e015a206c06705fa255c103412582ca0492103c08f0bda06540cb85f50819019e0ca819700ce41c438280670fee081c899879b10bd21a65398b8290bf2cac5df8a731706002456b9057180a2a9c002841d1266217a103c20700ce1c14832853d10d20ff443981970332221e5e2848a90e72cac84490d3162218f48a08745161d21a6103806707fa2cac5e0863d15b20a0461488690f362c1a434c29b052e30945288b688fef019c3fb87050f0a104c82b8aae90bf06640cd8813032a21a400485ed0bfe017422988868fef019c38284150f0b45d41fc470580ce2cac5dd870516fe45bc17e8a728e0b0024569870517a6019c5e8843f20ca1d0e29e83fa839f17b42fa84830a8a15cc0e74705840e443c172816b80122272033c39907420cec10385ed0bea023c2bc857d046e443c21d8b2b00ce2cf43fb874280cf0e641d0833b040e17b42fa808f0af2443c033816b20ae2af20b5c08f0a7a2cdc82b8b2b151e3554541406787320e8419d85ed0bea023c2bc857d046e10ec3828b37158a019c0418a5b02d60eac1cc81b104a11c16595823708761fdc382830f15d600245868b928e0b2cac5398b8905c9081e2fd83a7032e0e842fa83ab07320ce44398afd0f36137c3c287051516081c5db8b3915f62ecc1878ab6840f065c0cc917d040e2d54587813f11aa217c05a88c6840f45f410388ff15e1081e0cb820716262ade09f84af11a92a2e0cb8bdf17322d0457f829b22fa04fc46347058e0a415c54f47058f0a21cc2fd85f50f36137c1d08afd07320ce454590570e0a2ada545c19b032e2bc45438b1315f22f5402b49a99b762a2c5414705957a26a454c42079656023c539853d0dc2022483d87370e0a081c3718b2b031607cc870837305561e1a57ec3a107320ce4047853d16562f345ca916f167a0c4483d87438e862b3a4d4c30d11ff12bc14d89a890e70e841cc8339032a065c09983a107320ce40cd819710e623fc57e805115312bf68be8afd151e45cc5a04afd8336065c57e805115792bf6595808f0a7a066c0cb80890406015c56c86e115761c046bf48ff977645cc54e487387420e6419c808f0a7a21cc5e68b95167a0c4483a879b15f921ce047853d16560e9c1d083ab073221cc5db8b39061e41ec5398acb00122dda439d17d10e62d0401a83a1075608c447f8b4e90e745f45b58be310e62f56101808896d745f401a83a1075608c447f8799041a25d64ca8b6a91ff1074108897490e72cac0ca819917aa084414188ff019e21ca8bfc2110f3145f6185830d16b545ee590848a878b12741e24b2b9b76) (ReplayFast.packedGroup 6 0x66c0cb819917d6217c6f48be716020fe420780f1177a1f6c39e8a63093a015c05d82b9154503c603380db05ca08cc58084e1049e03c45f584a717f6184410380b5019e17b40cb85f503320bec05b829710c62d942b981af063a298a17dc0cf05020bf48b740f1960209ec0338b2b1b760e9c0ca83990332125c36b866317f60b5c07842e581b608cc58080b509c2019c46d848b17f61b5c5f5424f84662c0405a8067093a236c2458bfb09862faa119c067032e06646f4888717d5081e0678119032e066442f848b093a031406d8b2b032a06645808207046609fa103c0db1656033c08c885f09e22ffc2538bfb0cb2019c308849d016a065c0cc80b7052e1a3c4318b650ae206bc2c289d6816b036c06781191656065c0cc80d3040e1f6c5de824f10be09fc245849d016a032c580424f81b62cac10380cf0fb62ef40698be709be2c045048bfb2136019c30883cd151a12742458bea840f019c0cd819714ba036c5cd8b2b01a20e841d58aa3049e08c40679133032a2fbc10881f1120a0bf42b88206849f2cac06d80d114c62f9c84d821a849b0fec55340db81b6033c899848d17d5036e06d80cf032a065c2468b6317d5018603083fa839f123453740db81b62f9c56a8a7507f5036e0de80671bd2036c5958b0101ee000453340db819e45bc17e8b2b17ce00245c0889701b60ac45cd87db177906f62f685f50ae6049e83280ce8243123456d40cf965636ec2fd85ed074217d41cc81bd0a1e04840938579011e0cec5e480cf17fe3afc8448bea819f06f461985ed0bea04840938579037a17ec6dd850f07320e84047833b17922cac4cb82fd11ca073c3cd80ce839f049c2f685f5024215e40de85fb1b76143c1cc83a1011e0cec5e482fd11ca2e3c17240cf873204842f685f5024e15e40de85fb1b76143c59583a7032a065c0cc888f127223b406789db05b200244df80b1157d049e0de8067032e066c3b7812716b2073c6f48bff213a093a0e7c1bd024e2ffc5ac8121188230a42a484aa824f019c0cb819b0ede04845958b510c2e300430c8b810012073c6f488a317d504860de8c37166e0484033819703361dbc09386171656073c6f48beb09e245e4244412780ce065c0cd81210ede06f43cd824e824306f40909057081e2cdc45681bd024e30546038bfe824f2cac5a881270bda06f42fd8dbb0a1e185c5f3881d07f22fac29e811f17920cda090c1bd186e019c0908de9037a093459b8617049f2aec5748b11027e049a126c067024237a459b81ce8243048424e81bd165609345ff8beb168a2f9c2788486849b06f4595899709122db2090c1bd0bf636ec2f6850f16560e9c1cc824f011e0bf417d824d0cd20b5c59b833d132e1cfc090424d849a06f42fd8dbb0bda143c12782fb011e0bf459590a908a62ffc5f58b4517ce13c43f54453837a114c30b8b5918522ed460a8547112d114e0de8b2b132e114c5628adb11a22b5a229c1bd0bf636ec2f6850f10a10cf659581bd17fe0cde56c8bbc85f7199c249424f837a17ec6dd85ed0a1e17d487841cf968a212c0938ad4824306f45958acf15d22b140908ada837b06f412781ce83f3199450c41cf96a2307c0de81cf03f2019c3328639143107e60e781bd0bda17d42ba8c0b0bda17fc226808f06622874595808f05fa151c83d8ae0839f06f433280670bda0e842ff8399049a0cdc10382fd067a421c85381f905f6114c0e788e515b62b5c21ac81d144221020e7cb5b16962d240e78ac4866f06f4127ca7b20cd09363068066837b019c30681bd20cd07061fc8be6837b17b41d085f5073206f433181c1214e27ac33841c180ce06f433186090336065c1d083ab07320cdc04781c10ede10042018231049a093c559881b158a2b2c56e917f159d0706531905900ce06f41d08399066e023c33186090ff617fc21a86ef14c617b41e68a950d7a06bc22685ff07420e6419b808f086a298c29e8009038226a440d8ac5158e2b2c56e8757159d19c62bc8d5089bf019c6f483fc85f717b40cd81950bfe45c2078c29b05f5019e0338bdb01e217fc2fa9059087102e607b80b8895741fc59544a9841a2682206c03702d60ae601c803d807a20420b5c19b032e066401b885d0076203a033c06717b5049e2068b2a80cf2cac1d083ab02d600d415c84a900ce0594118821a80cf019c09389ff16a112a6033812707fe313459584a909de2fd2254c12700ce18e441f840a8573049c2f685ff170a443a0b5c067024e45cc1d383a107560e64322853d0ad62ab486987f682d30bf436d4127824e05a40b58067063a0ae40b483a7033606540cb83a107560e645318057150e12a45568c3922f512a60cb8067032a2d8a15cc16900ce0c7453182b90336065c02b8067074e06541d083ab07322d8c099887905fa26545498a33155d07665588b4c82d305a40ec841509510c760ca819716c60ff20eccb3703b1086e10d8826806f065c0cc803710c10766093806703b212ac578831d160a298c3998af88957019c09381d90956137c53186711742301410881ef0086016c413467194c619c45d3873387ee0fe421d853d1036023c11b82fd03e519c62b089e50fea127421f8b4d17d5137e5318b3916920fdc21d8b4f103608444da44ab9656019c09389a30c760c745aa84ab011e0bf41988b3d15b21d145ac44ab942e)) (q (ReplayFast.packedGroup 6 0x43e066836106ba25741b481730eea424c12b89b70bee11642f88363116a063c1a18591187a052405780391066120423f847512d6257c4b1873b0e0e1e844b385230a4a25b443886850fb2140c26c40b78236047c47e89690b8a061a015c3430eea424c0a4803504ae26dc1b080b7093a02c4057839d073e00ac08b802d12be147408785e30e7609e44b5410f86c211642318961010b168c51c8438805717dc29d85390a5e02b44b6895f12ce00ac39c89490e0e0bac4b18457149a09544aa405b92ba0da408d818d073a0d0c1cf817302ea033402c8113021e11941d785f70a2614e44b6896712be1ce406a895b00b620cc01580a9129200d417581490ed61a743b890d907221c1c362825512c61a4c34b895513da25c202dc73912ba0da408d818d0686016c23589550f8e424c0a480850dee0bac3e88948901f118c3e39093029200d401c80b3815220ca058c0b110e202cc4b240b1816e02c443b4177831a118402e85bb02ed0be617c853b21591fee1bd81888fef009c85747db81be169a01ec47b00791f6629d82f90da51a8635087208d53064429387ce88db1aa42e48730881b11b420647d38fa61e6c7b8821919fd1f4e77f8cef04223bba3cdc20f041a347a080c0d102011e1633184ff09351d0679d83bc8e7f18f44788571066a0a22399d07704ba436a38fc40901e2102a386c42702d51c2625b853922c218141e542b389860aca0fdc39f072609440fd470588e202ea37dcf4f05323caa377cdf91c06371c6f582771b991b6e71f8e4709da3902325c20f0c951ac617d83ca8d1f08340f746739bb2084466b46718d62051a2acc559081517fe6e982971d6917ee70a82971f6d17d66fe89111c3117b62f68297123517b66f782991c4513ae6fb82991c59139e5bc814889bf083467c44c9899234441858cec89930c441868ce689673b741078ea8895712ac10c820d1d4912ae675820f19c9121e2d584850a2a12cc3e444538b5a116c8ae443784b2304a206c265012d0ff6262831c876f04d41ad8338875717142e58bc8871317441c4863b0e5d0e9e197828e83ff0c7c0ff43a1844209140fd43998732326c14f8c5887330a6414b8c60871711bc19fc3e5079100a630683c9085600a219ec39d1d390cde76c830d1d610c8e21f8928863b0c7424b4037806e1bea18ec03713e90c0e01b843685f700dc8b542e5806e432a16ac03720f10ae601b83b6856700dc884425d806e3e82127c0370605093601b9162848f00dc5fe4239806e309a119c0370e3d086e01b870c841300dc2644207806e0e2a0e7c0371079070601b8be0837b00dc123419b806e224a0ccc0371309065e01b886c832b00dc4e2418b806e27320b5c037135900a601b8028824f00dc19f4121806e0c8a07dc03705a903c601b82b2819f00dc88f40bb806e08e205ac0370411023e251848a80cf0b34889403d8096440201dc0a90fb219ca01bc5ff032e06540cd85ed0bf6033c01b8051081e0d0429e83f9006e033c0cd819700ce0144207876f009e298c3ed8195007604cc17e84df044a2c1472e8b668077023c0674037806e00ec20781270a7a0fe4605403b819e06540cb907100ce00dc06791331656081c20780b50fb618f401d80db007a2f0456c8c288077033c88587db226606540cb803b178230646158c250e0641ac3278b69040602ec0d740db8c22153205ac0cf22662cac1038ab3032a065c09a853d20fe30644938ba4811f1e145df403b964212aa01bc0cf023200ec0e080b5024e00dc2559062806f033c01b87db00762a745958195032e2a9c09980fb05fa2a0c0048a73152d00ee0678037007645d405a403ba13a00ec04780cf00760fcc1fe408f819e2cac06d833513fe023c601853d091a13bc05a40db8bda17fc0de8455221d00ee06787db00ce06540cb91331bd24194099853d05fa036c01d80f101f62c141408a6d052e130c4eb8b6681f7033c832853d129e02d2078c0b5129e2efa06dc19500122cac067819702660bf489987db01b621a45df40db819e1e1420b8c2c8077033c832853d22662b5c1fc841715b900de0338b37006e2a0c01d80f10eb2294a01dcad516562b6c27781270a7a048201bcb37006e05ac06d8aa31532290c0678067165617b40cd8195032e17fc0cc91331bd2113c5538a87087e093429e813707ee0bf40f981f100b6205440f803b01f60d4c23187d282d700dc5518a9914862cdc067811900ce2cac2f6819b032a062c0cb85ff033205ac8998de914c6113c5538a87087e24b4481824d105a228412e83530b060524034886b0d3a08fc07c839082d700dc06dcaab154600f659584ef107e049a01bcb37019e36ec2fd85ed07420eac01e9133024e142429e8231006d00ee59580d107ad00de0338b2b043600dc041803b01a21d640e7403d8bda17fc531844f14ea036a01bcb2b043600dc068819b032e208a01bc19b033200dc01e816a840f02d40e0c53d024d03c606780671656066c0cc91331bd2298c55f80f7081900ee01b803b0e09036e0cb8849106e00ec01c88b88177185403340b5819e019c0cd8195032e03c45de87db173602d43b78aa302660bf40f8821117dd02d606d8be7165602ec27584e7016a292406781190336065c0cc81c114c60fec207805708b62a8c0b587090072204205dc0db016a1384067811900ce) (q (ReplayFast.packedGroup 6 0x63c018802d106600bc05d8293016e052401c8961010e16a408785c50b8223f44b18c2f010a1de44b68749081a189c4b5410f86860d841ae895d06c622d40c78031005a20cc01780bb052602dc0a4803912c2021c01a85a912d21b74087855107e6162a087c361073e1f1415080ff881a0512043c035017616a4043810f11fa17142e885cb12d225c44b3836b0dba03fc3e287c302971e5c40583150d4209fa087c0bb0b520da402e896301f6033c2e0896712e225a439a86dd01fe1f143df87c304ae1e84405817309d21c8207fc54f0aa212141f9879d12c902de4ae88b501760a4c2d48767100226dc3df808b011a23f41b4805d02e6258c07d80cf0b82259c4b889690dba1c84278854e811b16a42e285d112d225c41b5817681171d9c3df89b710021dc44ae88b5052616a40c7827912ce092c47e85c50ba2173c4b4897112c61cd41b586dd0e4211842a784e50bc500be1b0802d106600c41b188b506ba25741a183930bce144c29b852b0a72043c4b6896710e20bb4045802f0ea600d401c896107d210e2045c071028e1dac0b880ff0f0603340c488fc80e3046405b402f86c214e4438853712da0bb439c852b12ce0d8c45a810f0a26179c0c7835d12ba0d0c1c98059005e00e4045808d12c201c40a3878d0232046c4b488fd030a033436c85b30b6a258c4b886e9229101c63b5869d212605c41c887c70f060d9c2d988fd12aa01f44b1402f8a7221c40088949021e052c3b68749012a18ac4b5402d86c60d8445a818f06ba25741a1839f072600b4438816f0bce144c29b852b021e25b44b3873905da00bc00780ad015600d40a5876b0d3a05c43c188fd00e225541b38437072225ac12a862b129100be17687390b1e1d4c08c811b006a02dc47e80ad00e206140178955019a25241b3825505450a4e08d811f11fa17144b4416f873e05bc05680010f2105be0118031017616a41b0802d10e20d8c45a835d12ba0e741a1839f072602ac003800900d6015487488fd0f46256c08d8369016205ba13cc5a912ba172c2df88fd0526092e1b48174805b0e741cf802d215e001c055403186c60d8445a835d12ba0e741a1839f072617942f785a30e26167c2cc896112d2047c080876b0eda05c43a48031049600b413c424b916a2594438824b00aa02b2125c00f005e1e944a44031916a2584125895d12d2015c419803908ce00c40658ce10dba0bae3978970806300c413cc0c9022d00c60078031013209844a4424b815e02c408b857b001e00b44a488330072119c1308098820305240a38039015e02c4419802d022d00ae0378361016602144b1835d12ba0da41b188b50236063c1a187750ef6424c4058149028e0bac080895f021e02ec2d1859f12c2259401c802b1065043e298853901610406037836106c622d412b80b30e72063c1cf852301f3178c234814480df0d84059808512c60d744ae836906c622d408d839f0afe176c2c6858712ca25a42e0825d0176259c29a853110e2257c06882ed02e61ddc0b88101001e004c419806f015502ce1b0835d12ba0da41b188b5023602cc2c8896108f611e4237883312d6258c02e81750d561de206ac6e90e5d02ce22c836106ba25741b188b502361ce40c7839d06861c0405980d50eea26dc84987a1028e148c28c8527015e257c4b3887108ee0ebc087896081ab11642f8895d06d2046c39c818f02ea035484987c70a4614644af896701f611fc4b1805d106503564ae8369023605cc22c80b3093a1ce41a18147015e016c438852701f21aa43f8867f0d8d02ce4ae811b0e72063c1a189650a3e1f1c2f1909304ae051c057805b016102161b0835d12ba0da41b188b502361ce40c78343073e02144b380d501661d9c8498801136e05d402c805d106602ac007824b12ca147c3ae87c710e21174016895e84970d841ae895d06d2097417289690b9225c40bbc6dd0e4503561b0808512ce0d8c45a858d01aa14a44b240b386c202144b3835d12ba0da41b188b502361ce40c7839d0686051c05780b312ca02c428f83af00b603340158177106502ce1b0808512ce0d744ae836906c622d408d8739073a0d0c2cf825d0a520b944b485c912e202cc2938871075e0334280827881670d841ae895d0dba0da41b188b502360d0c1cf80b30e45051632b896a810b0d841ae895d06d20d8c45a811b0e72063c1ce8343073e14640a28775136e095c849824b02921c1c3d0803512be118422d883312c202b404285a30549092e1cf8343073a0d841b188b506ba257408d8369028a1ddc3de8519072616342c3896512d203542f385350a6221c44af80d1079e13e4349869712e21ba439640d586c20d8c45a858712d215fc06a80ba828b146439c818f02ea05cc02c805d019a03444198871015202ac01a800f005a257c22e83cf07c21e9c3d590930f9605142c680af16322592059c18f100a202c849877b0f9e05240ba8461006a016405940d586c20d744ae836906c622d408d8343073e16fc2e1896712e21a5c39288051016424c3bd817502e6016402e80cd01aa0344419895b10e202a41258035015e0512175c5a90b9a17042e3897112d2259c36e86970e4109e60b98775212626dc39c818f187a052405784d704f21e84291852712be21c41e0811712c200b401c883284f3117422d895f078225820c3c6850da5) (ReplayFast.packedGroup 6 0x269c438406f86c2258402e897106ba25741b188b5006225a42c3873b005617dc22c85f1031e0e741c98685030e11b4352896700de02bc3c690930f8e145c4af83e509361352037c5f70be2126c26c405d86c20d744ae8363116a00c44b4811f0b0e00ac2fb85f1073a0dac36e85af00ba25b434281870d261c8440290930f821e342a780af0906136202ec5af06c20d744ae86dd06d60d8c45a85870e7600ac22c818f073a0d0c1c980b311fa0174057872310161f3c354851910e202144b3405d8b5e1b741b5811f0b0e11640c7878d010e1d9c849872121421f1c3498699062a149c4ad827b10e2038416b40318e7600ac2fb85f106c60d8445a835d12ba00c44b6805d0daa1c44374897106d601cc4b0859100de259c24784d509b202bc04585b912c611c485e408b86c20d744ae836b00560d8c45a8343016623f404387210d261a6428580ef12b5021e2c88459031e201440590930f9e1c3c291883308fe257a039c45908f611bc419896304ca16e41c6405d805617c438a83610056017423d85e90be20d8c03985730986013c219407380ba1004340405d86c200c44b6802b0bee17a42f88363116a0e741c989610b220174039848f0ae61cbc4b880870baa148c29380b312be21c44d388fc810f123c01585f70bd2141c1b0835d12ba0dac1b188b512c2164439d802b08b2063c34986810806258c2dc911080e70d844b6802b0bd20e4c4b382eb00df146439d802b08b217c41b18361116a063c1ae895d06d6023202ec02b0be21c52018c73b005617c43428715073a00ac2fb81870d261a1422c85f106c60d8445a818f06ba257436a86e90dda1bac85f8971143218841b584d512be120c24789670a2e16d4390880710161ef43e784f50b220f3c4b0802f88de258a015c36106c622d41ae895d073a0e7c01585d30bba16342c3896512d200bc4b8836b006225b42998685030e1a4c32b896b212e20243ef865304c6232c4a486ed0c4642fa018c36106ba00bc4b88363116a00ac2c389690b1a259412e85d30afe01bc47e85c5017614c429a887105da257c4b3869712ba0dac1a78b750fcd00be1b08363116a00ac2c389690726170c06a402d81aa25a2015c361005a257c018896b08d200ac0178363116a063c1ae895d00e625b4043897106d6017405d85130d9e14b438a89670daa16d43e7880b0e450176015802f06c200b44af8363116a0d744ae8343073e168c2cf859912c225944b4851d00b9021e1c9872f0e621c4c36580ba80e70d84016895f006225ac234802b005e0d8c45a818f06ba25741a183930a4601cc4b880870e5e1cc44b487130dca1b9c349811f017628640458439006a05243b5909321b21f1c17385ab10e214bc4b3408b92ba25a408f83930e5e1b54291818f12c2114c4b18645089901ce1b0802d12be148c015802f06c622d41ae895d06860e7c03980bb0b4616644b0805d12d101ce1b0808b12ca0d744ae836b005a257c291803112d611a4015802f06c622d40c78343073e0e4c2f7808d12ce14bc43880b1012e16e42de896311fa01cc4ad869901e60b9c13282590fd220cc4aa909300ea01c40a3409785da063c3e481bb0fae05c41328035020620cc00780ac811b16d434b87cf10161fc439086c10daa19bc38a408b86c200b44af803112d611a4015859f05ca02ec4b385350b6a1a5c34a8870810f1664374872d02da1c52042c0e3075d01ce44685f300e6046441980130eb90176231818f023e1b7422985af101e258c2f180590ee2095c125814911fa00e4039883280630e7c32b402f86c20e4c39d87350e7225ac4b8896d005e187c365872d0dca1b9c304402f872602ec389872e80570d841ae895d06c622d414985a9005a257c0c78343073e00ac419802f11fa0da4018880d00ba03e41b0835d12ba0d8c45a82930bce17944af873512e2033c2e185c912c604dc4b383cf168d01762f385a906c20d744ae839d0a3a148c28b896512da259c0c385bf0b921a4c4b489710dba1c82018c343073e1dc412b8149049600d402c80a8805f0a4c2d4818f0b8a17442e785cb12d225c44b189670dba1cd41b5845d0e0e145c3e7814a80570d841ae895d06c622d414985a9005a257c0c7839d068611ac017802b10e2149401888fd0ba2173c2e5897112c6259c39a83cf141900c62f385a90bca0da4018805d12c6033c2e3897112ce1cd40688bc6806305d43bc89b70e921e841c7809680570d0c1b18361116a0d744ae8293005a257c0188147015e0e74017846b0b52063c04388fd00b602143bc802b0e9225b4206809712d609843148948810f179c2d485c50ba2172c2fe896912e2259c4ad86dd0e6a0dac28b88af0d41021623585e70b5217940c7805d00b6258c4db80cf0b8e25c44b387350a2e1e82018c46b12ba22d42f385a90bca063c3b387710116200404688fd00ba258c06785c712e2259c39a85170bc500be4ae88b50526179c2d4800f002621c48568117019a02bc0a38767100226dc04688fd06d205ca016c36306c222d41ae895d073a0d0c018802d106600bc05d8293016e051c0a480af006a00e44b08085001e045c15280b0810b0d0c1b0835d12ba0d8c45a818f006200b4419802f01760a4c05b81490072258404385a9073e02144b885d111fa0da40ba87790e9203fa042c34306c20d744ae8363116a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc24d4101813e014207fc42b0ee503f62ab8a9081f3131c5a640f382b60312077c6050c0615b416a849881c709c405240d5829a43b2065c56702fa04d205bd0ab1b2102ce2b58498816317043d983c7079a11c4302844f015b125c2a980fa81532f2416a914a813319a426e40978eb626dc0b9409581c20622049c6390ab1008e23f80230155023607589f08117425c3c48242810f0bd40f4408588be1b0c841844680e70cec0ed837903f901c638b836113b101be25e83cd097a0176302849880b714ac05d403986ee065a018c359016a0cac118402f8cba131c24b402d8a3a0ed4867402b87d2432200ac0030b4d004e1b0835d06c60e741a1895d116a063c01584590bee00544b2858d0062004c419848108fe11d423d896b12be258c4b0873b076a00b405780b10226045c043800f0f961eac1f1402d86c200ac009883308fe257c00a896508f625841da848112d61cec23a8343073a0d744ae8363116a00c42c685e908b217c40c7802d0bc61f243b887b7028e1e34258811912d2120c2ba85770dda1022016c3610056004c419847512c617a41c9802c80270054015836106c622d41ae895d073a0d0c1c9805b00261764017895f08ee11c423e896112c625ac01c870f0b7216cc2d682650eda25c44b389690e921ba423680950bf225b402c895b05c201c41b287d4805f0e4c1a1836306c20d744ae802b002a016c45a89650b1a11640178071028e1db43ef805d12d60994329405d86860d8c1b088b5002a25942c6835d0056016c1c9895d005e01c40a3876b0f6e0e74009803108e611e44b189610b7216b41da897112d212d4374866f119500be1c98343073a0d8c1b0835d12ba00ac00a805b002617a445a8059005e00b44b1402f88de11cc4b0896b0072263c3874013916a00c44b2858d0bd211642f8818f0026032c02e896b0e761f5c3d085e3007242043b88961028e1e3423b8119023601c44b4895f11fa01640c280e321e2259c1f9802f079e110a02ec081116a25942c6845908fa11e44af896100ae0ed401c87d7078e2a82009c8b5006225942c685f700ba045c438806f0e76295c4b5801308fa257a037c5f708b2063c3eb85e300721dc44b0814708ee01c44af805900e6064a02ec8b512ca163422c818f001e01bc4b5873b0f96178c3a48771081a01740a3406f8102259445a847d08f2257c1e3896100ae0ed401c8cda80b702041c98343073a257445a803112ca16342fb8459031e02bc0588113022e003c02d896b08fa11cc23c895f078e258c4b08057076a021c01c8aa100de178a02dc0b1073a17dc0578117001e044c06683930686257401889650b1a11640c7873b010a00e44b0847708de257c4b180870f421f2c4db87bb0f56016c47e80e312ce0f3c1ef84a509ed021e2d985bb12ce038c47e408584ca1cec4b2858d0bd211642f8818f00de02642f187512126052408c811b023e01c447e896901c6259c87885b30892258a018c9650b1a17dc28e85210a2a257c438896708ee11fc23e8961106625ac01881010e1e046c057808511f900c6355876c802b00ac2fb836306c222d40c7835d12ba0e741a1803112d611f4240847912be20cc4b080150bbe148c28b852512da259c4388685030e0bcc314843112b62524057836504c20b744f4401586c60d8445a802b006225ac23c89610b2211cc4b18481106617a422c818f06860e4c04380af0e1e1db43b88749002a178c016c5b90b5a00b44b8401586c60d8445a802b006225ac23c8961090220cc01c847d12be116439c838f12da026431480151291021e1b18361116a00ac018896b08f225842c88481106600e4239896308fa257c2fb84590be20d744ae839d06860e4c039806f0f62021c3d683b307be1acc1e7896912ce123c53e408787260d0c1b0835d12ba0d8c45a802b08b200c44b58481106611e44b080390b220e742fb847d12be01cc037847312c617c40c7834b09ae1a144b687390bc61c1c2d68967091e25a2037c77105420524049805d80b201c2018c02b0bee11641b18361116a063c1ae895d073a1cec01889690b0e017423d847708de20cc4af89630b5a01bc4b387070a2e0f3c3b887c90f1a1ea405783e100e7003c009811710e101be1b0803112d200ac02e846f12c616b423b895f08f620cc1b188b50b0e1cec22c818f00de25b429187cf0fc61eba037c36106ba25741b188b5006225a4037878d015e00ac02e846f12c616b423d88330b0e1cec2fb84590be2063c1ce834307261a140c3846d09b21a4c35389710a060dac8b2905f222203f4438406f86c200c44b4802b00ba11bc4b185ad08ee257c1b188b50b0e1cec2fb8459031e0d744ae839d07261d9c84988010f8e148c4b6818708da1a4c14a897080bb0d841ae895d06c622d40188969023e161c015845906860e4c4b0805d0b5616b42d8896712c623f423a84711066257c01c82650292273c3b680590e921e4c04c801310e101761b0896106ba25741b188b5006225a408f85870e7600ac2fb8459031e0e741a1806f12da02cc47e807300ba20cc01c80870292437c4b3405d87260d841ae895d06c622d401585e90e7600c44b4805d12e2047c0c7847f08ea257c4b1852308a61b5439740878e76063c01c8149139e424c02c87c721e6149c43840738b0e063c057878d21261f1c291852712be) (ReplayFast.packedGroup 6 0xbcc86d40ad878e0f3423880ac8893112425c4259898a09641e6452b8a6214ac39e455385361362037c55300dd174626c901c8b87443c07886248b77180c1e445b98c2a2a6a097c47b025d16d625b83828b0b16148634495892a3d6c4f18ea0892b12542d883111f5d1256757830d1d950ea624d84950cba0ea22d9c29b119d052e2138381029516c6187830b1ef116be3038498857f14a415f45a9a03a40443819018833303ec7cb4197832e06622d3c0bb0c1a169a02ec4bd00ba169e25e89f288032b7c2008a7e8a03210c06443e787ce02ea1d7c2ed097a0ebc38283c88027004c38d42ed884a0bb2093c6670176049c280849a8b472ac4300459f8cc60ff22c9c20f0b2319944e5458f86223d5a2c5c219041e34022c3cf8b0e063e1a1c1c55f07051606473858106220c3475645819eb23a7a233c5f508ce3fa42538fee88cf129445943918722332c2338d608aff0a5c490457b9a0a33cc1078d328aeb196c388868a8ab30f2c8b383c88aab06ac10188e288b7116c7e540ad8c0a180c2ac844d0aaa02b424c45598c0a23d22aac83b0a6202ea2a8ccfb0c36214a299c5330e79153e25191388a77186c689453793ee1552297c16509de0372170c4a310cd0aee33e836505c20aea240c7370e7219e2040c52f125614dc5228a27087e23ac0408481123a14b60cd83b510cd1206297892b0a6e2914513843f11d614b449d82790aa10206297892b0a6e301c5224057881e069486a80b904060ed409e84810102015a29cc60321ad14be513861b0a5e001449d452f8a5e24dc47585390a5a24ec2a7891d144e25e420786250a7a41fc29d454f8a5e24dc4758a270c0a0f744bc83bd081e12748878959092d14be297854f0aa3001429c454f8a6e291449a86050a9e24ec0e3823d034606e4153907d051609f4491454f944e23ac302860307ba25e41de840f093a102421d83d709c2125c48e84ef0a77002c49845398c1632e229bc0090a5f24ec296c61b144d149e30284dc8a4b1814544452384323d52290c4f111d107ee11381fa8097012c576436186c2449228ec01f05e242b2053c47b014d14262958508807b00f403f45198c0a0bc41454513a1360142095c07f000e266409580508a1715f485283db85fa0f6a283c6050c062b7a25cc44b0175124e25c84fb092513e6009871689ef151c2a48fba825b04b48354245848a216a023c271008e2d7227ac635224e18ba274d1190c5d0f7e1d2839d046a1d7a1c1c55301750ba62098561077612741ec83de84cf1b2461d86b907060ba20aec26704d60572272cc35064206f226cc30d050100e630790e7220a421401c81ae89af1b2430581430c6a11f41f84373898a4322045c37301151186266868c86bb15bc1ae418f8446063a218c5e908c10d5e1ab843082ef0e2c0bb44b5864e4432198c33103250e062b68146812b0e0404a40b38cce02ca1c5c60d071500e617780388327165c0c944b18c163532136c26d0385128635c85c90d6d121e05a81c103be455a240c0f700310a861e482a102da1b242f4911722d1097618a825c88e718f45d4446d852e35a2235c4171aa511a630d8f5e87230e44106820f19a1119e10682191aed119618581f288c317dc18a82cf0a0d111e14d844688bb08641068f8c88b73a0476f8ff304ee40f222cc61b1f51114e2378454889f10147d587691de5111e14b8f0e8887135406344378ce608341078cdc88631abc2c98670881b1b6c2068f3909de3d12206c4f109e63cc2202c405052e0a6470444059616375a201c569017510062e48b2e87c7160424343e1842226821efccc30ca205b21a4c5630175019e16680670a060d2433586bc879f16fc28785ef0af1053e0a7831b0265066e0cd8866875f18e42b58404872333241088d66871f33a46838d1f19fe1d5c67741dd879a0f2423882fa835302d40e081dd03510e3620a8a1e86570cac05a436b8cca13721b4c56721b50d9e0a6804e86c7007407a874086bb0cd44a0813b00ee0d0a1adc045077e0d3e09e90ea8697086420b89a086870e1444543318bce17bc5c3402d88c6162401643158bd217dc28442f381f60f22176c42101750bae2af85e90bca1282173c4c321f10b9635c86b706fa363216bc60d07f9030e0a680c2857f12f405d42bd8c2a05d414542a580a21a7c02942a3817e04f484a813885430f2c0b6847904110a56224840882ef18340bb407d8b9e01f40df42938cce0ff213cc3dd07ae0fec270853d077a127424a4269881e25e2132c5cb0ff5098e83b842704c3180c20442598c0a125a12bc0d5081106462ce80ba80eb11d403a418d8322063427780d8849f42e40d5424b86ee0e04099424383be06aa118c6171f11074e15e81d283d3020c032416f8cd205ba0ddc2bf050d066e1eb848507f5064e2e0846f0175063e10f8a050169061e29b86d2830b09a41d283970c76066a0bbc5c7060505d61bb81af035a0bbc0cb41738c363dc20b8c639062505be198828c828f131484786070c0a102c0a383ca82c315b42138421084a131425b80bb0296056e2e585cf21b9052e09d813506b605820a3c3c109321254303824e828b10744bc407580ea04ba09bcb27035a06bc13780b4823f020c20b8042823704d43fd8138822f03b409d41138ae2261a087d03d05323c22081cefd0532402a077c6050ada)) (q (ReplayFast.packedGroup 6 0x17d47eb46798c7228f450f86788cfb3d7c4f08de3029a04d406f8ab110f9044e4ff8113009a283a1c3c61b1e02186c690838701260d8400086971ee50cce2b888f106663c822d2ce4b0da23d6a049c0930c4d11be21c85e508a90e1e30d846e81d715c4478863901d50d862b883351282283c1b0873f070e1be2075c0eb0b4911be23780931d8a27fc212867d0d1a1f4c67f8a13199d1a364ff84250cfa3dcc79f8d9e8cfb15c44a08a0f140e19f2237c68d0d2a11ba346c0931d761a3434a80930da238da346c69508de1a322d2c669066616942e686fe8b4b44b419989f1027511be4ff88f108de15c434c811b0b4a10e234cc46f0bca10e2346c0931d76024c34c869d0d1a331a34ecf3f1ab51a6604986390ffa3a9c0b78a3d1d691a5634a80030d2e311c3cd8a2e8d2f08345178ca28d2b1a5c34a8f728d2f024c76246958ae20cd44a08a0f02760d840bd873e81d715c4896833301d604ea346c23d14963b6a33ec3610e7d191671e800318f9187e5ee8f108127186c0498f00890b127424285008a87129444d453f8b9229c2049c61b0125106e1858e5c871f18647fa42958c1a0772049c61f052a106c29f8481071e18e4213860d012514fe31c848101e21ff47ec44818c7228f480c441b8c7228f430f8eed0cc2286420d8001090214fc2a1875505321ff47cc45438c8a325229fc61f0c7228f477686611432106c00084810a861ff429f441b883619e68098f75041e19e2078c4271752102c30680f10791191e7d38f5b041e19ca29fcf5f041e3f5a240d0131eea188c652441b8ffa3d7c7eb820f0a7d0a5631c8a3d0c3e0a548588661143240641c7d1411fb10a5631c8a3d0c3e12043308a190fa60e3c2a182950c8e3e621c7c7d3145e046433c853f08360e3c4e58cfe8cf33dd45098da08903187c3e984810a8628bc7d480010c89150e31c8a3d144a28bc14a800119390a5651787fd0529120631c8a3d0902150c3f286739eb6284c6c045438ce63eaa240c639147a289432684810a7f3d7c5098d8e890328bc0d885510837128c474848b077e20d424085430a7e106c20e851717da2832339d01f15863dd214ac0011949024e14a862501260f242b283e90175194e30c8fdc8c9b186480f46479fae1d5c7af464599421d5c644461f846640222e9c3d9081e0f220b4c16903e10f3e10689ca82930f3c0a485d31d9a3b147718ed30a8a41fc71b41498c3e174c346860d0c8a001433883cf00b6167c746800902920adc02d86631d9a18342cf831d097a356c38a843f1ba20a5c0d289bb1db6191c603414984f62d1c5a18ecb18e23b1c2278e331d8605246e6461f8c8a19c44378eb2842b183410a44ad881e2a321e7c4ad079e1a3433085ad8c762862256c4ad0d1a0f3c2d6863b0626187c096c2990259187e34a8ee48b5b05bc75786171d6d12b634683cf0c7616b4181c6611431085632c86c906050526835912321aa02e40d18301060e086410a84ad0292072c5bc43cf9d1a0f3c346861f1d4e3b6c10781a5052e0a6476f85f31ba117fe14c85fe8c3f0f3c7468ea71d66164c76d43cf8d1a3b3432683cf03b6174c3298e8f1d563adc7738e3b0c3e120c1ba850d1d9213bc339461f9d6e3b9c76b830d20d6187a339c30d0a8a27ea329c64d079e174c32986170cf1174e00586448a1313b424643cf8c9a191476683cf0a123b2477389290012174a284cecd0c8a002c30b8e3309e2457c24643cf8c9a1a3432285091d1e3b5c00583cf0d3238ec24e84c51dca375414f90d50ce51426326868d0c8a1a7433e8509079e1274262800b000a1a5c7638c791c72374c2798e968d2f1a5c350869f0c2e3732350c6171c651a7e14f90d48cfb193434686451d163a2400583cf1c5e13142798dcb1d2e19f234ec64d0d1a1914284869989860f3a326cecd0c9a3b8234bc61718e11a5630b8ec68ca7185c757464d8c9a194a346cebb1d8a3b343148eda8d17185c770419b87ba066a344c20313411a1626384b08d030b2c861467d800a31b21e7c00b079d19e6719849515b1193610e864c8ce319c47704673800a31ea338c6171d89194e30b8ea08ca31974379464d8c2e3b0a2d6c5ad1d1d19163138e9a84131964308860921c61c9c37382090d110fae33184c5211e125c06484ff07d5166684d875880b7198c2618b5f19860f9436b84990b32016a31ac66505ca0a3a317c49d0c0118ae0d181b504fd18a620987ee80cf140c03346278c363b12311c20f145d188630590bf098e1d8c3768cc28c3f0acc77243cfa2960f3c39e45fd887e09e22d6c6171d11021632685ad0109142630b8ec08943104c1df83f9093a14f48a54315893a200a181c6b90942002c18a8509060517e633282bd21cd17d61078a128be7134c25845e3873a42ca2efc1d5220d019e0338bc88bbb0f741de43eb8b3615e20bad14302ea255a1f3c3eb07cd064623781908bb7123c44a43ef8d960fbc31745d98c36404202dc5bf00b511b62368d48876f0edc09d45d5872e0e7c19c45d39abe10fc76745af841e083468542d58cc6126416a908c8a6310fc1eb44b985321d3a088d161022111c638a88cb097a452a179c39f04a10ae62d7874c849309243a642618a7a2c7207dc4bd05e6131407d85b5054a11fc23a8261079103ee25b84bd17920ae486d80fb0b750bce2b680ef1792) (ReplayFast.packedGroup 6 0x186c2304463a0720ba481f44618126052424f846108c618ec0b784e51f3204b47ed87450ca5139633384d795124042231cfd908ca3ea42318f7288cb12848084461836640221c3c415158236ca0d9c1b3012605241c3846108c6186c3068f730c7604b485f864c88c3024c0a481b308c2118e1858dab08c9118630d83870c1a42ec7b943878c361aa404981490c8e1f74808435d88c2135a0d9c61b1f52186c0d983578cd20cae42b901083b3185c81741b3812605240d983570a8e0d747ae863b070e0cac7cc830303b10e1e30d8efb11623eaa1aec35702de0e1c4688e4e86af3ed40b78f7c865714247ce860d217e234473141d99cb242247d641b58c160fb415041b3800e005a0b4c3210656139200bc61b1b3e186c00b80b78bea404200bc01706ba18643068f730c7604b485f912e802f186c00b8d93016e024c0b4814906ba005c6d481b30cfa17ec6a286670c4106ce05b809302d2052400b8da9199e07646cd40b7816e024c0b4814906ba005c0d9867d036a35220d9ccd30d1e06cc88d40b7816e005c6c9809302d20524231861b0b060d5c2fdc2651b350d5e6b9863b022e36bc2098a3d06ad160e2c181171b35160e6658d7503b310540ec44638c36118a28bc3350cf22502231cd9d0826287c30c8da105d2368a1abc69b077d02de00b80931b51005e1ab809302d2052400b835d08c63f9428b8335141e045c1018583016e26446fd40b78ff214f405b83fa8b070cd431d831721ae186c6fc451788d2118e00b835d012605a40a484630a2e024c0b48149141e080c08b801712820cd431d835d025a069451782970c32160c2fd8e1d1c320ba470f45fb8fc21fe44fc849d0ad2158434681be8b07069418b861b052e101470282e91c15145e33e85170c56186c14c8de71ede03e47ba45179bce06d60a683170fc20bf424e8283077e06d4207874b034109960a6856f164a2d8c3fc80ed04c9118e04981690292005c1ae8f7d0c760cd44a08a0f064221fc61184630ff227e40618569070a06fc08380b488c70a6413d8efb0bf50c5e3f08af70ff106e65078317173e2e8c3ca401786ba06e41ae8017052e024c0b4814908c61a946814463812605a40a4801706ba0a5c23185170c36160a2d5c163105d160e7af853b8c76435a28bc415034a0efc1018219093a12945078b4d1f05118e1ae8017012605a40a484631e7e34aa231c53b0daa340c68a8aa9154a045c69384a521a612241df83bd0b56160c28b846322b51a966118a0e8a770a5c0d282030432283c7bd401786ba06e400b435786ba06e611e8a1303e618ac0cf827d0371005e1ae8093002e340c695853b0c3618ec09686191a4634941748d1e822f0cd42b781171649005e357835d012605a40a486d50d4a041400b8a0f04060d5c30d8fd686af10541ad4017802e3d8a082c4170432193c0d2804505320d5a00bc09302d205243528415077e127430d8105038e020c00b80410d6703d44fe4105991e024c0b48149082a0efc24e8b4d06ba3dbc1df849d020a0ac44ea8802820b031c0828e4a8d4b3df45078fe50406186c35246ab899a135a352c35b083a3ff233cc7f90cf227e234fc33512821fe44fc8569070a455233cc569037d191e30d8fd886bb186c1ae8679012605a40a481b10c8e1a5c29e8b8b07f5191e1ae86468d3b128c2b04697866a25044d98a0e86bb0d7434b866910ae36da34bc09302d2052404c8d7886bb186c0b480930292026434f4117822e0d7233cc0931b52024c0b481491f6a026434e41698c3605a2310cd411512351a0b4cd9f0c361a9433c86ab02d2199c16b8ca30c421a5c359863b16e61bcc3aa829901022a247f946218126328c30c86208d3b1a748144621a00618843aa829920011ace333846915123e3233cc61b0cf11a762fa8f7c8cf31aac0b480930d3a3ffc30c866720361acc27085030cf239c2359c6b30d832ae480846b38dae381c6519019038e2f0a357c61b1c0d1aae35486a502d2186c355863b0cce000c3578745217e286435987ff1fb62a2404046b39cca2a2473746af8c323a0c3ff8a3d203d1aae30d869e8d53186c24f46a78c363ffa352c61b0d391a861cf8e9c8d3b05a434e860d16e61a7a34ec16901263ffc34f8667104a3e645448fa68d33103c339cfd90eb2328a24fc0931ffd0e1e0b78f7282d3186c1c381691b350e1e0b4849f070e18ec51e863b1f7e04b481e43879f0a08f42328386893f05bc7c285f5207105a634c80931b3236740b4863b02de360424f812d1b41127e32d87dd1432363a0b4cd9d1ae6083c0b4849f0ce505a610781688d33024c34c860d086a1a7234fd0110bea3dca34ecffd0bea3db431d90bf22551a667ff90110fba3f6234bc30b20f91a562a390ee8d1b000c658467d852e18aa33cc2b11ac5024e11980928c3f18341f48f968127024c2d2c61b20110e1e2fa8fbc8127186c1c380930b4a27fc2138ef70b4a18e430c861f0c161ff478145a58c360e1c04989ff084e16947ec800706663ea43688e708b4b0e1c04989ff084e15c407586790b4a19f47cc8e6505620a0c4dc8a588cfb06c433e80eb0c8e1b446a785f51cdd16960d88387012619f44ff84270b4a11a233ec9ff085215c431c83351282281c7a545a58cf2024c07583870226169233cc3870126044c4ff8427081e15c433e86791b1e))) (q (q (ReplayFast.packedGroup 6 0x1c9c119863b025a40044e490ba8e5b002c735472784663db2392c66705ae1c943338f5f15123dc2392c63b16e63f64292812d01011c8e72e8e208aff38942bf8d348e431d94715471387ba267a131c2631e011c4681b861720091c3e30b90468e1307647ff4707841e193a382c6171fe915963f583d514750e0e2b283828dff3fb43ab8f648def0a9c4dc46f38c2e3dca376c61720a11bae18688c28dd3185c7b446e78c2e3f0a372c1810ae513ce45284f28dc7178c19c46dda002151481046db9f52397c7da88d11d651b6677190611d091b3e3228fa881af03dc06b46c78c2e3e4a361c61718d51aa62778a108d371ed480846978c2e3a0a0c3c1870c6510de21b8de50432336233ecff71eca1ed47f642678cb2099a336c617207d191630b8fcc8b6f3d7c7ef87b51fad099e2db82668c533e9480785ad9ede1ed4803405f8c1a017c2d5c5f70d9613a61f484e881bb13c406e85ab2111169e09e8a788abf1d0c34b44ff846e1b4209fc13f010641d4571804089eb127486a44f38b8215ca1dcc47307721152223c2b71e010d3633584dc856f23bc27a82628507199c2d6426391de0a0c77c80091ad2098c7838c0708263c2a141c8ef04c63c1c3618d69087e0adc77a834d000a31f40058e3d07f614f430b82e70c1a3c442cf86631bb643f407b844710f5098e1a6823311de3bd4789800f0c7a0d340048d6904c63a341878283001638f415a907b1e2212de29e82d484c7003c31e8ef5069a098c2b68f1109e619b221cc54b129d01ce1238072867f18f41d440298cc60c7425b8029211a158c2d382bf88560cfa014c4ff057e00a2131c56d05a9051e262806f028e02c42af847304c50ea62b689430e9a43d422a85e502b6171c0a58135087205341d4434d8c8a3c1c1a686291e1519b60058e3c8c8b23bc784834d000a31f432288cd1e1d191630b8f11001e18f43a2439fa1ea11ba1b6cd8d0d6d0d36784800f069a3c1c3618d6906463c4c46e861713d63c421a6cf091df21a6c71e800f09de123429e90a508761aa219dc40f0c1a14da16dc65f0a4d08d615a88f280e701cc89282350afa0e5c19d42538bde179c2b942478c7a0e4c1cf8251117d034e089836080bf2864347866c803b443c852856705d9003e12386c7001e3be433382331e0e2a24785400f8cfa3c4c1238ef11dea094c6b4801d001e19146da86ce803b3be463e83dd061a369c0f98eeb046e438400582a71c7a070c0e2801d0036034c02f83d684a701647788f131dea2dbc5b8830d21c207cc1b681f10502094c16d834d08ae175c4924529a29625ec5e4450f86221b8a175c56d0932126c294850f0b8e0baa279cad9056a13cc17e87ed01b91b463f6806889fb15b40a684fd026a056c076821b04911b3e0028eea8d8f23bc00282471e121a6c63e8ef91c7a2f6424e88cd1e1e185c2588f108d4b0fc4274424791de1a941238f07001235a421f83f70c2e0fec2078f110a7a198c3068499211a1e141e482bf87ca0afa361c00911dd1a961238f070d3623bc7848e3d0d4a1aa62778bd907ae127451846a5887e00246b4469b801623ba346c5032119097612e850f0b9604d2123c67d11de3bd47788f0b048e1a3478986390cce2862346c30d048e1a3478783730aa6376a346c611098641dc34642478d363c241238f130c72185c1818f10848f0c344938cf10c1a41dc24e84d90916111c2a48ddb048e3a3234dd13f1e260c34308892719e241dc24e86171e223c241688bd91c790e0e22490a286e70dcc34183e50706051a1fec6110cba0ff2347c6110bee0fa436784e885a30b4410a468d924e33c21b4c4a71325091e3068427179e187c7cb85bb01aa0f941b482468cfb23bc27ac86f0c2e3c421b4c44b06d106d630683ed0eb206d427a86cb0ab119e636482e48b77109c0a680d50ede0e8c5d4847f0b75098e88780f30e120bb207dc71f079102b621380fb015a098a216c42d19e90d4614083510dc1192621582fa862b0ad4278831509110bce0de8c34858b074c162864880e718f48a3888306f20bcc03941118cd60442054c56d015118c62b68762830f061c3184475852e1d3a152c4750549194e0d6914f035d193626387e08c93074405a831912ad18860a6877e80871fd420b8b9100be010a2edc703082e19222e1c30d03e2080c86343af896e0eba222c659088914de2e183c882bb0e7c0ae44538b8e114a19ec2f5067911c629b8470829715b40a545b78b2a176a124c56d049101be212806e8a3b18f405444938cc6124a199c0e50a390976247825c81d70ccc07540d18cca453200bc19d002d025e2db80d1012e1e0a222c60f08890a8630582a08b070ad44dc45278a4e18221cdc61d08ad05460a8839a8aaf0c4444e435b8bd21d1a0aac5e502aa155c08d41c786b62bbc0a4409385d23dc200bc61b002e18ec0e38093002e045c80486a90b06191c808869d2031160e77d8016838f18340d94017802e160c2fa861b000e000465181c71ce20ac448745838bea186c00b8093000221642c18c948bf71d5465145f58c363dca2c1ca2f041e3e9a272c569030204d2230c49d0fc1024e23080930c1a18ec0d9d0bf1dd9024e30d8093029206cc7b98fa9061628cc80841b38366199c24fc32b1ee506ce30d8093029206cc24f8f6f1f4a1d5c803449f8cd23e1442b903888c3) (ReplayFast.packedGroup 6 0x1f82020cd9f000a0104031810301aa40740928061061a07c4107853b0c9a1e6a030c0d51ee50106031804101aa40740cc84950292152c44e812900c2002c7254125a03a381c0d88297001606940d1827f04b60b7472e893d061a0c041838b9d1c961e7c2c187cc81ab040c02080d50dde0a44157800b024a0aac14c814904921f8424e84c7202615847ed42af994634841a590108557152c6aa8e7085230a44155800b1c0e0a5c72e81a505fa080c1d0885b027a02e473842ab836229945348c5b052e002c0d281a304fe319c12d82dd055e397418081cc8523381c14b81a5202208646904267898e0322124c14d20d1072614b827f034a068c86a80b9055e0aac1a981c90b1a139a105c2670489040e80486ef00c6010408181990a8a2fcc7b9893f21c20c3489083f906a207c20ccc1b1200a2f945f48f6d061a07c40f98205041608fc14082910f3e002c3e68ebd1cd5040e00281028323103c32a410380c6040c80e80d5032240240208545091a0fec7038bf317ee10f4220812509160fe480882990a2a162420990ce83234024690846b202104963a781a50502052410182fd07423c12081c6ef01aa40242a2829704fe123480882a70d460da44f2901b203208547ec40d59ffe0106081804100c6034c06a82490362064426387630a7a15b400580c9033204f475081251c9509262418e0d062a1d8c2d8853d001641ec73b40d580c6040c02080d301a909163468785023614446bf421d8c22130c83b40d38c7a1942020c00501a6010403180d5203a06442d681b1001606647258d5d1d4205342da4199861a07c40f9820f0416081411f86df21c22fb473782ab056a0e6a06ac0af01aa1a6c7b941919bc61ed470240d5a02e3de43b28e0c81a700140318041020602c406981911c0e02c47ec863d00163b140a680c30fc242cc08680d48323402431e85431fb1035624e889901aa06441988a3481a7066430e80d3061e18f400583451cda360c3a2900c8333403c7ef8277001639da081c0630082040c10e8405203a0664122842d0b6e15b412484fd029a0a9609a815b02350926835830d1ee241bc6f14199854a0176213856d01de092402e819921b510160028404885b2324750440580c60104081821d080a407412282a500c610b40a6800b0b6b136c78285a78bc608b226dc3a5216510b614c85b70c52136c251906b05fa0c347b88de30e0622a44de853d0a2204e2202c005203a0a941dcc5bb0c3e18342ac907707ca10b487f42a59d421ed47614245a0261ed47ba421d8206018c2d8853b0eae41ac7ba410380c64074081821d067e3b1210ec63d025a0c3c31e800b1ce6360c83d84b7203d040e03180410162407410e800500c602c431e8071054a402c7608103200e1c0c1228fd52016380c26d84af13790a9603180b10c7a01c4152829922823ae47eb8703077209160a68c2304890ee626d8a771bf10a9631e8ec71fb6150c70480c30fc214d44424245848a451a10ec30f0c7a169c096850b2016226c10e8404816318f421384730772102c3a680b1028e0a942da43b98c7a109c23980050c62102c06a85c1077118c631e842708e600142058453a1da17045f8438b8532142a18acecb1c1a18c48074041800a1bbc02086eb1a4101060208d20819f183429b84250c7a017c00e838b08a6033c35d404180820fcc3928c891ede1c9c7ba8651225226ac18a8f5e8e4f0a643e981a48e4b18f4392865120111c9631e8312808301047b943159ee21f4c4d281a5081e0a5c32a8de280830c5430e863d1c0e328c04180411fb10c5630683150c3a381c32a8687081e0f6465189a10036067c28543158c7a04b418a840f0a6d1bbe031901c8c3b0a5c285cd6503490106020889a868b2fe410ec485181d018e0318fa881f7269420780fa80c73c046cf850b00c63ffc0d8901117e62fdc10e820f149607c40d281a10c3a08ec11f83448d2b0a6450a45a7a0d63f6a18bc2fd062d142e780913f0a16018c1198103142a401a285d13f0a15006e041801a8a17142c031453ba0d6404a285c6390a163f643fe90188a1718e407890191a42120614c892080c7018c7d4413f915604fa1dac7eb09123edc2518f9a871b39843fe8e56862b348c65289a52025018e78080631ee50c4e0969018838f08dc4c6406380c614ec70340d38232002c377406380c63dca049c63901e1018e031863b025a18ec189901880c71c9403180d31ebe3dbc67f800b1c9609dc750814d01263db4082c57111e204d42e7811a8127002c72583151eee19843b080931ee9034e0828fd9038e09dc1c680d32282169a1c6c0cd0292145c69041c7838e4504005913f1ce5071e0058e6b19c6145c71987dd1cdd041631d812d1df6402a031c0630e4a3d7c6b98f6f000a32240828f6d0c7244fc3fe8f74820b0d2c7b840638e4a04140314041893a0324063813d01ea01041da801880c70e340e38d8f1fa6034c0028eb9193a059404181e900c610ec11b850a838f00140e38d9b1b3209dc0698d58838f18ec24080d3025a071c13b85a7a27e3b1a240cffb193e09dc04181491282283c19a82370406018c2d3803e871b18ec396812d0901071e89f900a820b1c9405786d5071a071c7ea8695020a3f5a34ac6951fad071e1f98415038e09dc804438d945a002c31d8e6d071a28f473947258e4a)) (q (ReplayFast.packedGroup 6 0x3a421f83fb0a7a1d8c13c841b18b9040e3ab9029087e0fec29e82e70dfd03d607a8f7d087e09e464740f59efa10fc7b280f3895a0fda069c041005e014c0a480d30eae03a416f903881d31d5c81440d381a6052206dc04100a6052401780db01e606c45d580e901ea0a64835899d034a068c18282ff04b60b747be843f04f229840e640f59efe17f464840e99f220a644ce81a3054e071407a80e91ec2070c0058237128e392207ac299034607144ce82a70e9e3e040e1800b046e251c72a40e981d2267414c81a305ba069412d906b05fe0c145d581b1175e115c2eb8241128e002c72740e98cce44dc50c40db8082014c0a4802f01a61e0408740d39f0a0b7c7be405381a603a406d80e901a6014c76f906b061a08cc77140e981a600bc75340d380a6010406980e901ea177424e81030eae002c87c853d118239f2081c979081e0ffc1ee8781209e1e6423a874f033e0d8c71340f581e61d5c1598fec81e71d5c3c0904481d31d5c65b40d38082014c0178c8f01a625e420783ff01d219742ee849d1f2a0c3c23a8de70ec614f43058b1c81d3323c4bc840f07fe3e4414c874f1f29034e074823301a63d9c2c0906a81d33d941fe821d00eb379c681829708ba0692029c0751da601d40298041005e3a9c63b8ebb07ba20d476f80db9db6083c06d81f081b303a483f407580a60104017807505223e1203ac00b00ea0c2c3ab8281052e036413b8e7c81b3399c0b284ef17b2036424e80f5018e37f203ac00b01e6040c03a815f04ee393a0afce491aba44fc7b54103919a3d92079cc6504ee321a057cf671f1e26ac68240759ece09dc7284053808200bc0058053015e01d47518ed1041e07c40d28337053244fc76a407580163a9c03a86110206134c07983cc8207040c14080db861a036a03ac15f00ea0a640d2820f1db501d671c84b309de2f640d281f1093a01d20afc5ff034a083c2598dcf121a38d2079d077081e0922057cc6318ea31bc63984ef041e12240d281f1093a02bc03ac27d1005014e005802f0082014c03a868709a6184483b83cd084a03cc3fb839d02be032203ac07501a61e0418587571cfe05945ec834f0245034e7c882990e9e06947c68f950126148a029c0d300a50a463ab903881a7034c18587570e45014e02980759f0a1e043ab903a80a7014c18587570bda0a02029c90b04fe06940d182a704060714148842700aa014c1578603038601d45d442afa0ee3e5c155c5a121fd0a46485843711a6129c7c782190af5092625589a119ca07c489f84c8846b3e344d28d0282070a5c6e840dba27e3b8a069c0d301ab0a5c6f340d38e9e44fc7ca40af852e317a02bc60d0b3d00be0578d5b015e015c06a80d301b600bc6de40db825a18ec25c8dc081a70354057863d0ca2034a06ac0af001601041a880af0016040c31e80af00ae002c06d80d38c7a0c52057c0af0292034c31e86510521034e02080af02920354069863d055d04a61ee8979162a0f5a069ced31dbe31dc4668eba815f035402b8041015e034c094802f805e1d8c13385bf0b3615e431d8650825309240cc40d3801618f409680d30c7a08cc740904f046a355425b904c815f010402b80d5056a0aac33780af02510ad6155863d00161d14382866d0c2e09dc74142ab80160aac1a984b908b50aae005863d025a116a06ac057001603540a4863d01b60a4631e812d1dbd035602b804101aa051c1fe828307d60a4414c874f0dd90a468168439209d0356020805701aa0a4400581410be60aac81f90411b0639ea155c2df03b10a46005810f053204b43a7834a821f40b416f903c81ab015c00580410c7a04b406a80db8d0e134c308871f20ee10940a083df0fee03ca06ac50b021e3a040b284ef17b23d1c06c40578016010406a80db056a352414b8c511aae364c6d4897900ae0a42081c2ab1aad036e06a8041056a052408180db0737317c70985fd1bfd092614c812d0e9e0e8206dc00b01b5040e23a839b0742040c12443a18c0e18ec8188ff7151241221cdc47500160d4c1a581038a721534081435388b604b41a5c63b0db2410215ac0d5056a18f4005812d069618743288e268697187406dce1b1b9209dc6ff40d58082035406d814906a60acc1a5863b1b8212e46de435380160d466ab8db111a236a206dc0d50c3a352206ac04101aa052406d82b306a2389c14c812d0e9e18ec71543518566002c14b84750492180c303863b063a330427a8e84849311d4005812d06a2413a06dc0db1c360b7c70940db88ea036c31d903105be410206dc00b025a092430880db020711d414b800b05020bf41008237020642ec742424988ea09241a8c2970a720a044f582fd040208dc0818e8081ab035415ac61d1ba1035631e800b025a035411982b301620ad4713829708ea3a1c69e81a502ca290405c40d58c7a04b4005861d1c4e18f406d8e1b01aa37221a5c2b3062b04b46de42b5825a331423a8c60855f1d1433842ab9b6209dc6c942919b261c4c6694263998241040cd8ff6849340d416f904283af32bc1ee8fe6833340b47f985fd197904a60949027196630746108feb087e0f744bc85dd07ae10441f183fa825304a413b82df001639e2094c2df1fc904968168ff3207a32f421f819a8207251c2c1902e81ab4334714404184c601047d440638386075c782406189a6) (q (ReplayFast.packedGroup 6 0x23346b8402f80ba0d8200dc013008200bc00d806520d60c347fb82e12081019600d802f002600440208065012e0b847c2863d207232cc820906f12f2386c2078256812f004c7f58013012e18f47b240978082004c017801b00ca04b47b58f630022004c14c83691bc2002c0a684db1846216a032c06300ca233404b863d1f09025e466812d1f090196170838b1915018e03180650c7a3e32032c12d1ec9018e14c891f1a2d006e00d802f0082004c008806500c6034c2ee903d093a1294822820f03e20c343f08e2c80c73fe418690e103e207cc72e82a7040608dc0318e0080cb0194822820f01a607c44d5830d1a7901967fc86eb1a31006e81e80410026006c0098ff31f220044020863d0a86389c3f0800b093a2f64740401ba07a0194822401987ba020c00d8979039623ec2078019081210ec0f4898d07ae0dc404b406580ca02bc05f840f0c4a14f406d89ab1a6d036e83f800b1cd102fe4d28d36805f004c00880410c7215c447889ff21ea103c01780bf01b610a40678299034a083c83582fd0ff2185c23383bf1fe1036e14c892101b502fe4ff88f10ae218e487a80bf0852017406782310dd224642a7800b1ca5033e31c90bf21a2141a05fc5710c7243d44ff846f11e100be00889ff081e004c020802f1fde25e465c402f80820044009802f13fe103c4788571017e083c0d281f1052e0bf43fc8e0112f20e6205fc639073d00be0178f9100bb27fc21488f10ae218e41908335140e1c6c144402f93fe103c1b080bf1921004e0088013067e0e04119805d005e033c34a88c90afd033e14c856d0702033c6468de520d6002c17e8e4d027204f405c40cf8532017448f8d02805f0e0402e833f005e08cc074402f9216341448f8f8e802700bc00980410022033c07a82991242040c3da83b919a1040e1dc8cd481eb36e43da8dc4819f07ac4ff842707221f943068bdd0c2e370a017c013002200bc06780e90532232449081a5041e0ee469a40e981d2412c18686eb1cba34cc2dd8e2281d3083c0f8830d209d033e4ff840f084e12a4067829901b706941078d30819f27fc2138d368027036c6db8041002200bc00980db1b7a0a6406783b907220692067c2990082185c6e08dbf133a1c0c153867b0d7e033a06dc041002200bc00980e901b603d41c58f8281eb0104008802f002603a406d829901ea161c1dc822f0b1613e44b740f581620a6448f8d2c81b73e1c81d80b101b634ba074c0e901ea0e2c7c640f581d2004401783b900820a6448f80131a060a6402086171a7634e438183690cfe19ec66f849d0d7e4324067800b05861fdc06340e98022411401780db077234da06dc219134a069420782971f22443c3128e270b820a52009c6390ae227fc212842706c2036c6bd8391053241ac00982fd0dfa185c3308d7c81b727fc2078427046902fe68289a51f1d00be01780bf01a7034c14c906b034a0c341078cba81a733143da8cb8817f00bc4ff8427197a0a6449081a5041e3122017c02f017e322c1c58cb4817f02fc2dd80b118ae32446468369192502fe0328cbd0532142c6464065997a0a6428581a504323112029cc93025a3312017c9ff084e0d846488c8d188a0a6448f4011805e3acc0178d8900ca00bc020805300220acc05f401180ca0044017913f1f8e083c0694065805e3624032802f008203a405f80da81d3036c0328011005e3f2c074800b1cbe3ed42ab8fce81d33f1c10791230cce0b5c6f840db80ca0044017804101b63ecc16f8fbc81b7083c52581a1046e071400581c3054e036c16f8fbe81b73ec42978e5a80cb00bc6c4802f00ca3f1a069c0891f9d0196020802f0022019406d8c99041e07ac0f88311046616047e88bcb12f2034c2ee40db80ca00440178fc7041e28540448fcb224618341b98b1b09d500fe041820d007e1acc00c40d3841e2854525841903420b8c14e8677047608fc84c4065802200bc0d8805315a22b346c58d87041e28540f881ef03420b8c14e830904aa1e1a029c011005e3efc0208fc7041e292c0d08237038a002c0e182a70a5e397a008c02f1d6600440178d88802300bc020801100a63d7403280bf1f6a10fc0698f9d03363efa069c2df192d019615980650872050416f8fc480cb3ec430886171f7227ac27b82d120fe396a029c02f00223d74020802f00a6019405fcfb5193210fc05ec2791f390196029802f00823ed421c82831f9d014e017804100ca3efc02983b509de002c1aa88411cb50196017804100ca3ec421c8fc50c1a27ac3734065805e002c36d405385be3eda008c011005e3d72008c011008200bc31e87450c890046008802f0082014c64c8f9d025217742708617093a125c3318fcc80a732640a382330162014c6f78fc91a1604fc8914053846602c431e80531a1a244c50c86170cc637d2008c041005e00447df8c990c7a02f431e8064817b1ff47ce40659f3e04a4277800b071900460178fc7008200bc64c8011017a0194684821906762682032c0651a1902f631e80f080cb020c10c89a1007e103c09e862515ee0322008c63d002237b47e0829f123e03c4684401180a637c451f88a9094e0a7c5e183d5017e02f408e801100c9014e31e8df300a603c4687405381060864448402f80a6356c029802f1af21d5c6db4053805e0104029814901b6034c07a87570206) (ReplayFast.packedGroup 6 0x183402f801d0876006c016c00b1cbd006e27783d70ba6269200cc0130022010464c801903d63efc7da8fc711e227fc31c820f0c1a03c421080a717ba343411784551f9a020c2e384ed107100667da802f1eb9004e00d80190026010401686171b7e364c1748db6805b004c15980410026006400d802d0c2e36fc6d88dc105a2151483f8d56805b00b40f586171b7e01d42f9846c805b184485d8d788037006c00c80131b5244fc6e087b51b6d006e00c8013008235e46d4863d0e8a22f200cc0130022010400c801b005a10fc1f983fb0a7a1d8c87c839b093a0a5c151402d887e03ca00dc01300320044020801b056600b401f80530c16010a029c30d0dd63974709864d1a5500fe159802d01f240a43b28e12805b15b43b1823303d619f402e8c5f0eca32da00dc01300320044159801b007e00b4008403f8082197400880ef0ada429c12286c6805b01040ec84b1098e082a00dc233022e3df200cc0410022004c00c801b005a00fc30b8096807f10fc1fb840f0caa386c3b29038805b10fc029803f087e0fdc29683fb0a8219bc069802d00160192016c4ef031a2f64016853081a71cec39b864b17ad00fe21f83f7081e184401f86550016372201fc4ef17b20f14298401b803201040098011003600fc06990410f6a40e2069d13f1fc2409465481450eca177469384611c1d010e0eb8fe70e220ef432c8d3e807f00fc021406980161a5a021c04320923fb4375830d0e46219c2308d308087083c0d08617038a083c0f8830d20a21c8432c860b06b900fe02180691fc632ac1ee85dd093a1294708803f0fc234a2034c65b041e1d940d081c503b219bc709897706b9010e32d857111e227fc31c90f5081e11542e686f50e021c1c7f68979196d006e02080190026004400d804320524124375830d0e4616ec698404382e240a200dc20f0eca07c430b830d003641442f98e2a803705c481785f31c25006602080130032006c7c2843f0c2e0fdc207852d1f263d9432a80d500e9006e02080110026006c0218cb30c2e19b4034809788c63faa034c5f305a2386c2588e7b052e13d2021c43f0c2e0fec2a2905104c617cc10a86f71c55006e21f8941046e01a40b18335105e0fea00cc0410026006c00c804280eb09fc0d182a7038a09b2021ccad03b2010c7f285dd093a12c2021c5f3042a1bdc709403586da1ae200cc0130022010400c8f8502321b1c64780351a06010c7b288fb10ce11846f34043975e2eac2f982d11bce072472740359f1a00d44d589a500ea06447b240198022004c020863d00321d1433640198c7a010c337811921ae185c3a28a2b003234e4058825704d23fd200cc63d0e8a006438286550e1e103c4d240438c2e1d1465f401b8026006c77d8f7c803744fc009c01b0086004c00880411b7a36a46288617053236fc6db891f19a6025c0678d92812f205c2b084611a91014e14b83fb034a14f414082fd03da1b4200dc04100a6004404b801a80cb39f4634878f1ccd006e02080110086004c0cc8cbd0c2e1834826802900364112029c0530086004c0088065053241ac4ce81a305fa0c3415381c50386002c8188b250ade0d0c09d40538022004c020805300c9033e306802880a70a6483581a504fe014c1a38365053209fc0d182dd034a096c6068c092062185c22890290fe61c0c33f867b0a3e1b12032c0132059010e02180651b7a0a6441440bf8a8a2e5c1ea83fa80cb010c6d88041008636f46288065119a364a032c04300ca02be0058d5680cb010c02080131b5213bc30b8d791b7e18344f58063972e3702021c0410022004c0218063087e01940924063a05a409c7f288cd1959014e36a8299023206940d1906b133a080c12d8365068e0b740dc404380a60104009801100860a640d2820f012e40a2021c0530082004c0088043205a10fc1fb840f07f614f4822820f03e2183417e83c9079a1fe41558138808740b469b80432089014e02980410022025c0098f7d00c6014c0098041015e409c814800b1cf2004402084ef20620da47098461091102be31d8617060640ba031c0530082004c0088063012f10fc032d06b05fa0a6413f82a7034607141fd853d09fe070a031d0290532247c69540538022014c020801300ca3e4431d8941141e0cd411b820300c6069414b806902c627e430b8a2a80a70044020801300a60196816903d0646413a029c0531979018e21f902c80a7006c8158f8f1a6610fc0e38940803734dc4d284172059004e00880410026006c029806300ca08cc02e80d280cb08cc7fc87b51fdd018e14c856d034609fc0e282a720d6070c00582fd0276056c0df405d87ba15b42ee83bb093a103c15c40538ada01740318053067e323c05786070932126c363868d0f0a0192029c56d0466014c1ee8097015e181c24c849d1f1a245c68140af84d21d3204bd0730c49014e14c81b100a60e2c5d58c4514c206940d1827f0426085c16e906b060e0732029cc930c7a014a031c05d0ada018c19f86171ed2198c3468785211a1264032c1550c42046a02ec33f1f21006e00980110082006c02e806501ea364c6d888cd11923152032c05d13fe103c31c80650532025c3fe8979189d025e31c857121ea27fc4788921199a10a406788d880cb27fc2078c5312f2365202ec05d0c7a36f46c987fd1b6101766ba8c4b1af6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d603a85f48163025c02c80750c3602c480440d5843e034e19480b48163186c2fc8615036202c44be80bd88d63482058c54507e644f405680690c2a3dd4381846b19fe06bc0e0822b0e2e02c41ba849503b62802058c00d02f630fc4fc40af844a01f2056c4d30d0e25cc32a80a98c5a161434840a78c32186c81140978c36407203ec1ab03be3c1203dc61512a501d611e8615035e080c0f74071849a01a60f1910480cb002400840638a3a255c29e8c3e80bf17941ad405d856e3ba2029c5450b31010e18f81fa805f1084212802b85f600ac05d402d8f0a046a00dc51d07b6255a008c4470022006c53d802d117a367a016c011003629ec0178069005900be008801b14f6010c008801b0cd600bc03240438022006c53d8011003600bc021834d1f25010e021802f005a00440a4805302de3e4a029c1d908724142021c02f0036004402180a90c7a3e4a021c02d0d8e006c008895705fa147429e907b0ce100be30b802d805a006c0178465002100fe1b78e76805b28dc00d8011005a0d347b9866b065500b600d802d002200bc1f98149203a3f640b2889d05fa44c461882a7081e358c27082591c0e035c339402f946e00bc00d801114f6406a017c02f0086004400d86930e121a4c066803f00a615b48a5871911f2101a029d01d1d8a02241079010807f00fc379402f805e006a021ca370022006c0178053008629ec8014043819a004400d803f00ba018c021805e80c7004453d856d22963f7438c8161080d017e76482cb22620bf45198ec280bb29ec7bb40538022006c01786930e121a4c06680530ada14a438c84070756052c7ec4053807e1bcc762804380860834044901c80873f640568d20807f19ac28e89570c7a149c29e82fd20f63b12017c2331ffd006e017801b00a500be804801b803602bc017803f003613bc031803f0c2e006c00880711b7d00be00d802f0022010c4378dac8087185c01fcd9f0037006c0218019002221bc01f802f205d010e01f801b005e004402e804300be28dc43790230a8a163c8908db321a6052424e8e1680bf010c01f80110cd2215c038901480bb00fc017801110de400a01fc617005e00fc51b8693211240742a28708807f00fc00d8011146e19a442b885900b9010e7b98a37007e00bc008804320361994165828f074e0bf40a48ebf20f5010e340901a807f28dc02180cd0d26006c0178011007e017c60d84f1054e358c0a4832f01b9017e29086dd2111010e008816f0de500be01780110086017a038c2cb2205017e804802f80be004400d802f10de01a448c8617209a197c032c857208d017e008886f00be00bc00d801100ea0194363868b001601c42768e8280cb0194284848b1d06128c1648c1b209901c641f807080eb13bc066848d0a7a019434586c700e318f45be864100fa4292032c5490dd9017e008886f005e006c008805f00d219a442b891901022e3202fc16f0d8d00be008886f1b3e00bc008801b146e017c80d85212032197c195405f80be408c7bb863d00ca3b24293865f0ffa407a032cf570ffa0bf474c901e80bf017c2908f731d8a406431e82da80bf13c46b1848d0a420a9c2a48c1b204100be00d8011146e03ac334802f10ae405402ec52109e201741538d631db5017660d9018805f05bc7bb816f0c72148451e8f9080370044437802f0e0a006c01780538022010e437866c80370014008886f003600bc02186171b7e1b1c008902f087e1c3c49488570cd24142021c01b005e010c6df80110c1a2e34363870f20a232fc10781f101120bf4338828d1d320ee430380fb1a71006e008886f005e006c0218dbf002205bc0ec832320a1010e30b802e803700440b7800b0162185c6df863d0e1e1a5c69c801b197d00be0178d9e808317140c4403f9ef23ddc7b688731c9500be804802d008200bc008803f0cca3f6431f8a18807f00b4017803e80834024017802d002200fc33282cb074e052480e8fd9059619941d38ebf0c1a085421a828f200230fc7fe403fa03a406c7ff8545211228da017c011005e00b401f8665093d00fe00586650c7a0dac50c8eb91fbe3f5473289c71ead00be804802f1fb20044002860d0016406c7b98e71194613c4244849d20ee34841e790110c0e03ea017d009005a3f64008863d083e001405880710016143480d8e710b52328c690901109e2020c10c885501c6262a016cfd9002219a450c863b06ae3dca014c30b0a01004602082b7000a004200cc43f0a5a301a009c4bd0ad6238429f83ae8023004c6c48041002210fc00c8013193202f401640118032004c0208011005a32640148b7b00ba3e72016c0190026010464c802d08762dec7df8f9d0016397c83f853d1a9625e2016cc991f7e3e741ee800b1cbe13bc1eb40298d9e3ed47ce86630ada0f7403d849a8033006415980190026010432285f319323efc6f8821505a20a9c3548e5e803300a400980410022006421f802d0fea3f1a016c6cf019e3432014c01100260064020802d00521834322859f1f96448c6f840298c1a191401485af1eb900b6008833f1f6900660098fbf0026010400c802d087e13bc1eb8c0707b2103c85e401b81b2269200cc0410026004464c80191f7e3ed430683b91a1a00b42778a23095100660098fbf00263f1c0098f5d00320104008801319323ed431e80b11a1a) (ReplayFast.packedGroup 6 0x3ec319403b8c1e01f4081897d0076186c30c80350066363c6d18137015d00ee081807d006a031c59384bf01e600cc01d80a50c8e00cc219861b0c3200d406381b1026e02bc6c28551015a408c80f8ca7082a020c42641378c36181c7ff8129870e3482081c07d006a014c853407d8066191c03e845881e7131c4ca89730ec6099c32e81a706be2cea03ec07d0c36040c2fa40af8cc62ca203ec035036202bc03e800d02f627e417e837d06ee186430d80f31eee41f46d140f38cc6140c35e40ed8cc60e1a057c0af08b2031c30d8e71203a36d47b940af836200d4057861b1ffe3bb469084150b4502be006856d0752181c24d80ed0ca604d201ac0390b4a03cc77680af0c1e00040948b270c36031c2228035028225f43af81ad1d3a0cf409b81bd031e08041bb813e806b04a459380c7035a06bc01a806901a902be307913d0252186c06380af203a3ea4762830f203a0d1476241418c7a3b1480c88b11ffd02be06384450c36404480c80af0946245c690413f8bd644d206ac1bd01a900d6303813f072a0bdc177803481ab080406a81fc827f06f40a0821f044a07dc05a817f027d05068a380d50af904fe09d813309e6166c03f85730bd24402094c129007300e477641298c363ea406381258bea186c3078951061a4072090c30d12a1047e302828b051a0ddc0a6911d0186039428c81a9216504660a690330ff1043e18690e1036e07ca063c0c70232043a08ec63914e2172420041198c1e2c6a08bc60f02e9043e06386670066186c36086a68207254c762403180620bca07acb2722a6078405a40c7818e186c30c803301ea406a07dc1e500d2183c85a90b30186194a07ac97303be0794034860f0cb612c436484cd0aea02d43948c3b0d6e10c4352407186f201c2079c0330c8d031e30780c70c7206ca063c0330d4e186c323901920121a74808407d80d2183c0e0807c806700cc06380f1802e111a063c0c7006601d422c40eb8bca03aa063ceed0066031c30a8bdc818f00cc30a80f112fa186c06380e301e5031e019861512fa186c0d880c701e7189c03d8f7281e300cc30a89eb01e218540348001000e03ca078c6a70c3617d489e8d9f2022348408f8ca281d7179c1c140e98c721c32071c14d09ca036406dc2fb0fc103662158100818f1854034913d00fa0034062c22903820484060c17b13f102f632d861509a61a1c59889728163185405840758cd2036a039c19500fd014e3318eec806700cc306859f1dd900ce03a80328077087c121403381d2038c029863d006600ec213847308160004876825708962fc201dc05301c600cc07581b100761834039801d005e0774887401d8bce112c00e40738c1a001c31e83df017a108401786750bce112c85690a50b8a01fc06386a116ae1e8c505403b800200ce07180530c7a03c4019842708e6102c2e0803b0be2028c2bb814d0edd00ee2e088d705f60a141e38027018900ce071805301e203ac0d8824700e618f41f68759147203d421084cb0ace00ec00e85cf01b204ec09a80c10066079c0cb40f181d6014c071844701e206c4039800d0c3603d40be856702760bf47d4906b203103d6306802f0a6d03c631e842708e6102c2dd845281d7038c029863d01f502f6312910f08964512029c0e90d4e16940298447020602f430d80f0817b186c08740978c3639c2029c0bd00a6025a05ec0eb012e038c30d8eed0c1a03d40a49011065e11ac05e8d2081d703ac081c6a70b4a040c30d8003088e043e7d48ca317724062081c0e301f6181c77682cd074e03d40a440fb83f23bb207cc3290186042c05a40f58a8e210424690e705fa1212078c053088e3ebc81087ff1ced03ae0d8800c81d317cc77640e7a2424072071c0e300eb067403a85d881c717d430d9011088e038c30d80970f6a3ea2071c5931dd902f63fc89f921f61b92056c6190c36405203ac075088e02b405e861500d2038c0c590c7164e00bc10f80b5108a06f42258183000200f2071c0ad017a211430d809700d2001c00080e31f523dcc0038db51ce1038e30a90b30ca6109c0b5860701b70af414640bd8b4a038c30a80db164e1c5c034809701ce03a40de861b017a0dd475f861b1f5216a430d81b1133606dc4ef82d306ee28041878ec4817b186c0348615164e03ac05e86a681d72a6c11281df047103a607381b1227a0032073c0071089038e06d8615164e06bc10f81cf220e25f419e80b5064a0a1c1bf828d0c0e080206dc0db01c601a430a913d035e42cc1018653029a410430d8f6f01123b02071c0db01c603d430d80e71ae63dd47b687030a8a03a424a86e081d303c407440e781b6038c07a861b01ce03ac75f849501f201ec3788ec681f31bc47d540eb80d200040758fa3061a249c0788d1a81d7170c23580eb1a0d03d606d80e300d2185430d8da51ef23ebc03d8ecb000203c4079c653216503c6000806901d7053485940e380d218542fc913d035e42cc1018653029a029c30c861b1ad6022476440db81b6001c6d840db81b6038c30d800701cd03a62358cfe81cf36646b98d810a8a01ec245846b1ab212743f08cce81c7001c2fc80dd8c32039a06dc0071b8102c6058851b079a13441f340b1884a10841f386b080eb3bb422380b100ea111c89e861b0d4e328c0c590c7081e109c10189a11a4103662b383290275)) (q (ReplayFast.packedGroup 6 0x16a016c0cf1dd5009e8a38207110500967758017019d008e4e190c68033033c78f8f49019e0064011820f034a0a5c37d85f31bb9008e78f80230cc61a34016856d004d008e0118f49041e3d0c4c88ddd062e07c2011cf49041e009200cc023019e3c7c00c80cf02561e6474d806100ad00660118019019e3c7c016864d0256015e37d81a4805b04ac012c7991d35006600c80251e663cc471f8f2d04ee3a540678f19041e06940d08299038a1f843558f36804b3d0c7228f2f19062f64466849d09623d3a00cc0190047033c6ee812b1321006600c80011add006679a801900ae00640678f431e3e04ac5e78f3d05be10fc1fd8e9b0a7a059c3fc40198006067400c80cf0002008c3318137004a009e7a48f3d15123cba012c1590ada05541198493005a1e1404180bb02a60e5c11680c680473d0c79a8f2f004323ec6ee4019800600643318025033a033c000813704ca03f40a6863f005a19443048563012200840138f348043028c0508023004202ec32b877c804f0534028840f180e3cf200cc0251e8600046b78f3511be006479e4025827e00040928025014602840118021003e195c0b0863702da21f430186cb11090096000813f024a05340288367213e10a401280270c06050c0b28f42812302446b641659e6a237c3fe8f4e804b009406140278286009a0b0c023004218ca09fc0cf026f3d2474d87571e3d009e31983ef004e110a095cf49041e3c7a067c19d00ca3cac02dc05b1e7a18f409f812a80b704ac02d86610c76033c50c8f2e819f3d240958413019e3d0c1748a1f1e9d033e7a4863b0a4a42fa02dc1371e6a39147a9812b02ca3cbc0b08f491ea6198c16b8ddd052e247c67d805b019e3d3c25c8e9a82cb3d4c0a881619e86057e2778b9682a3198c0a3ca891e91051646f8f2c827f1d140968f4e826f3cd41f9812b026e3cbc0a28f43027e3d4a0a2cf491ea63cd4281868d0dae1bec7a788cb0e0641ac4e0830f07a60f5474d89af1376158c1f2844c826f3d247a98f35025604dc7a1813f8646001c6b741378c0212742b0412b833a019407dcf350c2e3d42068c41d0432193a05bc0390c3602dc06880fa8253053427e856d054904962b6814d09fa00b2059c14d0ee6014405080b2813f01ac04f834902690346311901081674314116409d81a2198c2b680b3223a05345e487f90f0a02d409a84fb013a01dc03c821b0255039e00b8039888e00d6776803500721d1431c844481ab0b3c35e4039807204da056c37f0e3900e635380390c363f647768035010b0ba480840398c36021401c8eed006a029c1cb8613057e195c89e865b0d920a84394814307b21adc0e282cf1946251473840a79606184c0e081ae810b00e404280350c2625f2042c125028d01f6309812080731a9c30d803900fa021420a89e10b49021668f89e51a3901f630d8039006a197409440398c8e1764353861b00fa00d430980391a4211ac85d901c806300c410f8185035500c60d78223006101f62fa80850d4d00e62d282b3006b00d435780392276054201cc61b2032051430d80390c8e029c808403982a200e403e861b0906062c863840f0406051c690905b1d8a054401c8035015a16cc73840ad8316431c2f08425015900768638223031618f400e80d501970bb40f189ef07d218da056c0cb027d029e20e89a280fb16940a8807d00731a9c30d90190072186c056403982a200e40ad86468073186c01c80a720163fcc30d861902a2185407389eb203d039e30d8d23202611ac81040a7828e0a6c053815101ce057c542838e82bf054430a89eb0c3618640d885d90aa2105c467881d1cea3b140038003141e367c3448ca281cf029c253861b01cd029e2d280398c3640643538039014e191c056c4af0ac24042053c15b02a100e6353861b2032029c01c86a6814f186c69088c50c8d00e630d8d212032054430a80390c363ea414d8b730c3609fc14082ad055224f40af80ad014e105c3fa87030bb60c04327845f04bd057e331831d0b522cb20adc61512f905462fa860f006a1abc30d814702a23bb480c8bdd053617420acc56d000600041d481550c0e1ee20a8c5f50d4e054430d81370bb2191c573901882a3054430d86151b3e23dc5094151806a1abc0a3861b20320a6c00388cf1ce1051e30d814682970084027414780723ea2042c1450c361764042913d1945021630d841704222e443fa83e1010a0fe20a2c61b1a4104fe307813f017627bc2744141865e04e209fc5f707ca156209bc0350d5d045e8748286821f43ec2b940b38cd60b1c0594103816a07048a840fb98fe367a059c327051d004e3338013016503ce25e831c81db11242b38406807715ac3464035806a045c89e803a818f108c0ac40a594be29ac88740838ada0edc0ad9154807700cc323861b1f5200ec307897d006a01f4353861b1dda03b4690407d8c7a02bc776403b8c1e00ea029c0530c1100ee01a803b018e01f4003861b0c32020c07d80f30c36186408780a481f7186c8028db51cd5020e7b88f7701063db2079ce6f1b6a405a052d0230107198c544407d8c3600ec01a80c7000e01f487b80831ee60294738407d806a001c30d80331ee639c403e80a595023b12041c56d023101f60a8856d00fa241c205407d8c0e001c2b682eb0f0a423424c84fb089202ec203847908ee) (ReplayFast.packedGroup 6 0x46c2b98865019101b603682270442004400a80f9010e043406f408781f2027c01e805700da088404382f9002200540a680c9018204d42ca85730bd2028a060c14d0192060406040f9813e00f402b806d0442021c17c814d066a13940b489f9021a03043f040df84a602d419487f8818301ac02881150f4602ec23c863681470be400a814d04a603241f8859522b20572036c011029a01b204fc011029a0894036c773018e04aa02bc14d00ca00240e88225023a216a01ec0c3007a00440a6810700ae0c7c05a80e10442031c21785970285015e06f89f8807b0ca40604011829a18f401e8011026a429487a85cf08a9004601e863d00ae04c4100887f17620e14008825080af159c2ad803d0c7a00540a680570006095c2dd821b22da057202bc03d00ae451c1128011001a27e431e81ff00ae05048a3405793f218f40ff803d03ea0d9c3b9826b01f204ba01ec1130c7a00540a68001000e095c02b8331013e27e401e806d03ea013a01ec03d228d027e03b86ad0af9015e02b8134802b01540a68015046615b409484fd0ff204d4000837b0dc6015e03c90a4802b05343f084c1097600540008007013e013c051817f024a05343f084c10976005404f804f040600242638055044a03f402b805c81fb0054051817f029a1f8426084bb013e013c09987f906b2088405a83350012015400380fd1dda198c36682e4826705343f084c10976005404f80a302fe01dc027800900aa001c07e80010922123c3568133044a08041c486bd1dda00b2099c14d024b045c03481c0822f136c2d340a3829a1f8426084bb002a027c028804f000e000402a89f916c604d40c9807f03ea0de43714015829a049400a8051003f007c06140158266028c22381250006099402a811702960054067414b84ca01540a5835920a5052e0a6804101cb0e4c5014015824a1f8413280a30266045c00a84c509820394001805501fa053421785e90236124424786bd1dd9045e02a89f906b2045c0a0c22101f104ce092811d0185028e09287e1098205340518773018e052c12740a381ca00d479e812504ca1f8425d84c100aa0534112806f0a7a158c05d80a30a25049607287e109761304262814d001a017c05d80c70406049401a8f3d044a04cc09f816713f104fe06f80c282673c5c78e8c810f1e3c62092c7e109761304262814d01ca017c05d80c7001a09940618055020e037c4fc8359022e034e11080d2822f0d64501833881cb002c002801104ca1f8425d84c1098a01540a6805f0176031c1128095845602541ca90b2818f0d9c23d87728167002404ec3f91e79025619c804080ab049404a8055069a027479e80b71ef9027602a856d013a452a02ac14d00aa0cbc0a0813313f21714872857d0442089c03b81bf070a06ec05a4055824a02cc02a8393073a053c18d815701be045a059c095024a031c0598f3c818f053406381350ace05840728091029a1f8409f84cd043601420b0c14d026a156c0008007018642cc0ae82f1183505763f084cf0185031e0a687e1018614d4063809109aa01ac2148050818f053432f8e99027e04c4063804e82b3037c0a68367023a01ac42d90ad072e252a09fc7e101860a2c29a8332825710bc08ac59d0191031e3fc831b018e08b41d2814d026a04540008179216504563fc831b018e08b41d28055064e053409a80e5024a030c048828b01be1e4c3ed8c3b05b1039632f809080ab025409280c7029a00cc79e842700a9025604a81250256199407d4095812a030c0a6911d096a0a2c17880b4812b1f84061853507e60534072866b069a13148a18095066604d429e851281cb0fcc072813f0cbe030c33287d901c21f841e0814d022a013c1379168822b03843f083c104ea45a2072c28b01c20e943f080c30a6a053419980e5009e04543fb82730a2614f409a83f302661f8404a83c30c65015602a815581c208b20a9d1211e4504ae09580b707e604cc2fa414381be04d2070c14d01c102ce0a68033027e12d488e828b01860bc405a80b301c301441388772816705340198133027e025409a88590fc216545278572812b0a2c06182f10fc214d414680c701c242b4000878b0166293c04a413f829a19a432f8139064e1f84061853509aa17942f885950b3a0d045148050827305343fc89f90b8a15cc09bc595019104ce0a68099065e05044fc85c50ae616543f0412b806602dc1a6846909420d3405b8172824b031c032409d897605342b6812909fa2f2404e825c80df183c037411f85020aec13f411d803e0d9a07ec14d04960b4c17880c281af43ec20140b985fa04e409d813d02c602e413e80d6804f02d4110802680c30184856409b8c7a0eb48a388830762057418c809b04a102f6484820f09bd028630780bd014103763818a00818f053408f81ad018606bc17a81c1064e092c14340418272010409940a99e6a10fc79e40a192e6134c1e680a90d0d02460a687e1018614d426a85e50be2156c1a080df0235020e335860d09ba42440a44037806e29ec4274037806e00140414037806e020e06e8d6e806f00440e9803703aa183c0c380830c8614ac23e83f1162e455a041ca1b0a661b4a01bc011006e0b1460d4037806e35bc05b8d78806f00dc008406fa1ee046201dc6670ad600ec470806f0239004e306801280c30bd40d6405b84f6))) (q (q (ReplayFast.packedGroup 6 0x9a027c2c10d9a18d2016c61b00390096357801d803a2ad4032801d803a00b47a1401d804a013c00e806b1e7a28ec0128e9a809f3a6c79a801d1e7a001c4688e44804b3cd400e8f3d004a013c6b7805b06463d4a02dcf35003a3cf4012804f1ade10fc2af404f803a3cf479a8007009e3d4c19a894100ee04ec29e907f07f2105c721404f8a8a41fc722402599f600c4012801d1e7a3cbc4f28f48804b00940ad805c806333ec0048ddc804b067479a801d1e7a00942b28148804b00c404c819d004900c679a804f003a3cf402d843f006235ba02dc01d1e7a24a47a9404f803a3cf47a9815f1e6900b679a802d0022237c3318f49003a2a2479e402d805a19ac1598f4f0c1a013c8548f491ea61c0c0ba860d05663d3c775829f165a0c72016c011005a198c027402d802200b433182b31e9e1854854831d1ea63d24795849d13250076028801d04663d4c31e801100b60b543a289570a7a3d3c17e86f11e91016e00e80510c7a0044057802c803b00740288f42803b0074028cab500c9007600e816f1ea6016c19780510c7a107c7a784a3091615245a98e9512320dbc718405b803a0a34332801080a300740a2863d0c1a421c008401d9e56014400e8f3480a318f402d860f12fa103c0c5814500f2185c0378051188633f41ee8745106a3d3a028c41d0ffa01447a6407999ee1074799406f80b60074207818b028a01bc7a784a31a8501be001801d081e189429e84830c7a1d14206848c803b016c89e805b00de051400e80071ade431c101861512fa320c4d08cfa803b0074006406f80de016c89d805b000618f41708f4f0c2606bc1018cfb0c2e011409e89150e8a120c20689b11bbd01be02d806f00f20b847a740798c7a2942037c61712f2321200ec01d0063001c722401d800200740a280311e9e233464140318c7a1d14008401d89de033402d90c7043e18f40b58615227a0034052801d00de03ac065803080df3d4c6078e9a80b7016c02e403192fa00c2036c6590cf101ae0548d6e80c318342d5405f856611c202bd077084e20ec38540558c363cf2028c7451e9d013e16b8ddc80830a4c6ee82b31e9e0104795829b114e3a6c5a6849d1e9243543b28c83009744f422340418cce05d415b88571e9100f689e8c82803f199c0798126802b02dc79240119dda03ea004c055002200541b380c70012211c061803d023a27e42ea80ab00820e5400f4041802a030c08e8367029a00f40638055002200244fc85d50156001c3714009802a1dcc207800900ca01042b880e700c101060a68135007b0054063877306ce1f8406188470b3a047405d818102fa02ac1d290ac803f000489a401580120044072801100aa053400a803d00820d6419c8105003e103c00a800900ca01540a6803d00820d64008804b0671007e0278015029a014400f83a2809f0054004806500aa053401e804106b2004419c80e70bd2046c29e85711e7a0fe420781548097039c021cf3d1ade02a41fb403d827e27e41ac8011001200f41d2822c807b0024032805513f20d64008833901ce053409a85711e7a14f405a82710a25005600080090022053400381168013004400a8055029a00f400080090ff204d40bf81790dc6038c3f080c3108e42d44b984d500d616740284009809600f401a853d00121dcc20780b28013010c2e289f905fa15a4025803d006a004400a814d0406002479e80c9093a07c40a98f1a8087053409b8043007a000400a814d0be217dc06c80070192135406190b512e5012e01e814d009e159c02584230201012e025804f807a004402a814d026a01bc03c88f08097156c021c847017500f6008801500aa053401e80430096013c028822b0232165c02f8057122a057202fc5970bd2108c2b94057829a012c028801100aa010c027822b0232165c01e842f0ace086c02b81090185015e0a6804b009e004402a80430129012e025805700860154008806f0b2e11ec01e842e8097015c0258995007a00540484057808600d4070801f015617c42f485f700ae002c036844501f5010e0a6804300be0142021c0430006053404385e50b2e046a043c043029a2454036c03d002a0572030c53d0139017e00f8043807a053402180610bde17dc1d1805f023615c4217405f829a01842fb83a30bde010c02f80c506ce3d040d590b908aa23c2030c043029a015c02f80c50ee6031c05d859d0b2e21f40ac813480bf041c0614057807a00540a680c90236165426a897301860bd48594043807a05342b481350b9e23c402f403d829a185401e804300ae179c2b4813502fa01840614057829a036c215805108fe146a021c61521ee0784081832d0ff215742b483e7079619241e4403d8c2a43dc0088055023200f42dd8567016100f689e80550c2a43dc008801502720ce40a68119021e17a41d1840f06f2092c29e803515ea0272008c015029a004401e80430fc2134403689f9026a0cd419480570ae501b602a803d0fc201b40be82fb01fe089401980cf088d01b6021803d002200540a6851702720ca43fd80578bd2015c84586150b7203d47a04057888e00f40198055019d010e01e8055001200cc0a680c9008608940164043807a015400480330ee60f0c4be802c807b030c008801500ae00f4000811d02161a7c02180d3027100f601e8011002a0534036851700be) (ReplayFast.packedGroup 6 0x18345ee8f53003a3c7c2e18012801700cc0038019001a002c7a98f2b00ea0172006c033003a003a005c0190016005401980071dd217e4008400b801600cc0064019800e00cc00c801d088e3c7c019807b1d36006e79e8f49124e084420b82fd008a2ccc1fc4007801200cc0038cfa803300240198cfa800f00cc00e80071e3d003605f8f3c800f00441068591001a002c0088033000e3cd47228bd91242127425886fa800f00cc79e800700d61fd47a4400d806618340088bdd1ea60064375800d06de3caa00cc0330c1a2f747a9820d01123a6c0308019222a0f2426883e501da02ea00cc02f0ace060409d82fd1185002e00180331e8500260058065001200cc74d80030016008c22380650066006c306801f1e7a024c5e790771ea6003424e8bf906de006479340238016019400480331d36000c003860d004e179c2f2800b00ca00cc00f8f3d084e41dc2248407093a14f4011848b1e61008e0018f4317b2391200fc0030c1a002c0328033086a3d0a00dc00b00ca0042005cab50006185401385e70bca01a487b8487057e002401980a11e9e44f4011801f1ea600442fc872b00163e5c02b86070036003422487330d6a18b48834027857e00ac17d89f2803f0044074913d00d2185487b8487057e00243308729003e275c4e889f30056006c064804d0092455c006862d0306438c0568072803f00cc74d8f3d003e01ac51d802580063d0a00fc6610e520bec00d80a109a2008c89e8069030600940ca85bf0df201c400f402583061984394801b006601d400e86bd216e0dfc37c85c1003f01fc019801d218e011c859401b8a0a0352005c003003a076c1ba8d970016170c7488f1d061e0372005c0031b2e0dd400e8f15003a076c0058a010e063ca2007c033001e00cc0328f1e801f2ad478f400b861a0c4474940038006007c028800b004a3caa001c02500a2006c78f80511e92007c00182b7041e003a012c61b003d000e3078175006a0144001801f80a2006c7b980b71e69004e05b8f2a801f19ac4e5400380063caa005c61b0007002c00780130006320a009c01307ba003c00580110c5e0ef2009c0290c36007c15b800b004a3cbc15980131e9e3d4c4648026804b002c79e806b001e00443a1868c803f00d4005801b1e3e183c01a800b001e00941598683006200ec00f83e50a36103c00380428063002c01a85c31ea500a6003800e804b237c005c00b001f003c55a8065001f003c01880b7001f006c78f800f004a00fc67d830d03e208447a4400f804a003c014804b04663d4c00d8f1f061a0a040f88299041e3d3c040865d098e09843b14029804a00a4223802704663d4c1868e5d1bb900a689e800f804a00a400780371e9e08cc7a980270aa6377201bc027046601f47a9400f9e6a006c007827b00320042014c01b1e3e009479a800d0052016400482331ea60c3401b8f4f0ec6099c15b853d027a3a6c3cc894d0a1e048c10286170b7a022a01bc2331ea60c34835801b001d00a601382331ea6183c0904025804a00a479a4025804a0ac401b802921c200d4078901c806f00a400d8f190063006c2fa40298062186c0128037005200f43068f4f00820adc4648f52807b3cf446f8151002100a6014803c806f0acc79e88df0cba051a014c05500520acc32e861b028e3cba018c61b004d00a60148037006a009a014c055006e00d47a7804f006a237c1ee881712f209e44cf83bd006237741fa849d00523a6a027c035004a18542e180411ea500de00d800f0c363d3c14c81a5004e083c7a4402780363c7a012c0251cf2009c032804f046600dc742403f84663d4a012c027000a0094738803f07ba279c73e403f807e1b0c738403f8cc600fc012404f8036393a01fca891cf9009601380251ccd00de0ea860f0aa900962ef8024804f025c72240259ce2186c0328e448037007430d801b004a00dc01a81b100221164223816f009e404401f86a70c7a02444ab80270ca2191c69085a901a100fe00e861b004a006c01b8001003a014c01284590362016c357861b0022019c738816f006a111c651811101ee00fc159805f203216a414f8880807f0074029803e80b700cc01f4037806e3602029c025003a186c3358fa8804b007401a8447004a006c00e861b00ed009600e861b03620a6414b802500221a1480c401b80de006c00e80530cc600fa029c05304f6007401a84470c3600cc159844f0c55014e00e8eed00b6006c00e80e7006a111c30d8053076600cc15980830d5e406480e829f18621d5434c40538cc6006c00e803f8c36135c323401b803a3bb403c863d0ca2014c00e801b01ce186c01f80871ce639bc0318e58810f014c1b7805a807f00fc7d74053803a039c30d901d00f218f432880530cc6007401a84470c361864096901e80a701e485380ef0c7a194400e8035088e186c76284b92031006e00e86a700a60074073861b003602540438fae812b007401a84470c7a039c30d8f0d025a19448104091803a00cc016405380f218f400e8053003a03bc3134087803a186c786807900363ea203cc6a7003901de6cf80010bf501be776801c805b01bc016863d00ee107c80c4077803a00d42238025053e00b4808806f0362247c3aa81a51a42328c101809a80df00b402d801d006a111c31e81b100221d14189405b805a3ea2013c319064a)) (q (ReplayFast.packedGroup 4 0x3d0a005c00700a2186c00e86171e3e3d440058f4f0c162f747a48f530f6a0c344a88eea8017000c30d800100a237740038f430c2e3d4400e8f1f053623ec797860d17ba13647a9400780a2186c795800700a2185c30d836f1ea1001e028861b1e56014400880090c1a001c02880050c36003479e8bdd000639147a18665001624341538f4f00da0a3a006c005000e014430d80250aca02fc7a9800b13ba3a6a005c0031e861aa4722400980a2186c0008ddd0006014430d8f4300a2186c47d8f2e800f014430d80011bb90016028861b1906000c028861b1e86014430d800100420144002861b0002000c0da8f2e800b0144008400180a2001401a8447000a00043238005002e001c30d8011203a00247b9800b1ffe151404780852031002e31e91410e8a4062004c0b70009001e00185a5000b000c7a180011e6a237c00882e11e9e12c424e8866800300cc003800507da1a1c7a78001001233dc00e8f19001600440068481002900360058001001200cc003800519ee007478c8665079d002e0008007000a00cc0058ee88003001c89e8447000e28e426883ed0d0e1d64207860d00660074004822f000a02f40088f49001a2f740008042801b3d3c7a987150e0625fc1e883d3131205dc4c5400ba27a001e02880110066001c005805d0bf2) (q (ReplayFast.packedGroup 3 0x74000800708b100060378001001e000c03c801d006a183421a801080070244000c003001a002c0048079003a000480889e50d5d00461b58148801f000c006c5a50039001e00e81b1000d002e323801c801300040164007800e002400086af052e00243158006801300e4003cf35000b186c00e80511e3e000c30d80511e86186c02880051e9e001c30b80011bba0a6c253890d147e138c08f400580a2186c0008ddd000e003400280510c36002c79e85650012182c30b80bf1ea6196c7a88e9b1e92006c34786c90eca33ec77582bf014e254406b82090e520cb405c813b0d6e39142e581790119003600180510c36) (ReplayFast.packedGroup 0 0x1400180650001000e01a8ab51e69000679a80b70bea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32112 : (runProg 6 (evenMask 217) (s32112,get4 s32112 0) p32112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h55 h57 h67 h90 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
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
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s32112 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3880,(R Z7773 u99 99),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5745,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1905,(R Z6598 u99 99),Z1905,Z1905⟩,⟨(R u112 Z2487 112),Z7254,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z353,(R Z4989 u90 90),Z353,Z353⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6026,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2076 112),Z6806,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,(R (R Z7392 u55 55) u119 119),Z2978,Z2978⟩⟩,⟨⟨Z590,Z5213,Z590,Z590⟩,⟨Z1473,(R Z6198 u99 99),Z1473,Z1473⟩,⟨Z2228,Z6975,Z2228,Z2228⟩,⟨Z3158,(R (R (R Z7535 u55 55) u99 99) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z765,Z5473,Z765,Z765⟩,⟨(R u96 Z1604 96),(R Z6414 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R Z7119 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3512,Z7666,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4761,(R Z7795 u99 99),(R u67 Z173 67)⟩,⟨Z1124,Z5825,Z1124,Z1124⟩,⟨Z1951,(R (R Z6639 u55 55) u119 119),Z1951,Z1951⟩,⟨(R u116 Z2668 116),(R (R (R Z7283 u55 55) u118 118) u119 119),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z391,Z5065,Z391,Z391⟩,⟨Z1329,Z6063,Z1329,Z1329⟩,⟨Z2141,(R (R Z6851 u99 99) u118 118),Z2141,Z2141⟩,⟨Z3018,(R Z7425 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z634,Z5263,Z634,Z634⟩,⟨Z1501,(R Z6258 u99 99),Z1501,Z1501⟩,⟨(R u48 Z2255 48),(R (R (R Z7005 u55 55) u99 99) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3234,Z7576,Z3234,Z3234⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5586,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1650 96),Z6462,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2387 112),(R Z7142 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3618,Z7696,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4821,(R (R Z7829 u55 55) u119 119),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1170 u55 55),Z5872,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1992,Z6710,Z1992,Z1992⟩,⟨Z2748,Z7325,Z2748,Z2748⟩⟩,⟨⟨Z498,Z5104,Z498,Z498⟩,⟨Z1390,Z6104,Z1390,Z1390⟩,⟨Z2169,(R (R Z6880 u55 55) u119 119),Z2169,Z2169⟩,⟨(R Z3073 u52 52),(R Z7454 u99 99),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z678,Z5306,Z678,Z678⟩,⟨Z1518,Z6310,Z1518,Z1518⟩,⟨Z2306,Z7043,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7611,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u67 Z979 67),(R Z5641 u90 90),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1749,Z6506,Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R (R Z7169 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3735,Z7715,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z320,Z4912,Z320,Z320⟩,⟨(R u32 Z1218 32),Z5983,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z6761,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z7350,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z544,Z5147,Z544,Z544⟩,⟨(R u32 Z1420 32),(R (R Z6154 u55 55) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z6916,Z2189,Z2189⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7484 u55 55) u119 119),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z723,(R Z5434 u90 90),Z723,Z723⟩,⟨(R u96 Z1560 96),Z6354,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z7083,Z2333,Z2333⟩,⟨Z3436,Z7644,Z3436,Z3436⟩⟩,⟨⟨Z1029,Z5704,Z1029,Z1029⟩,⟨(R Z1843 u52 52),Z6560,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2467 48),Z7228,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3830,Z7741,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3884,(R (R (R Z7778 u55 55) u99 99) u119 119),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1099,Z5749,Z1099,Z1099⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6613 u55 55) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7262 u99 99),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z359,Z5024,Z359,Z359⟩,⟨(R (R Z1302 u81 81) u90 90),Z6036,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6820 u99 99),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2993,(R Z7402 u99 99),Z2993,Z2993⟩⟩,⟨⟨Z595,(R Z5235 u90 90),Z595,Z595⟩,⟨Z1480,(R Z6214 u118 118),Z1480,Z1480⟩,⟨(R Z2237 u99 99),Z6985,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3176,(R (R Z7548 u55 55) u119 119),Z3176,Z3176⟩⟩,⟨⟨Z775,Z5486,Z775,Z775⟩,⟨(R u96 Z1608 96),(R (R Z6434 u55 55) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),(R (R Z7124 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3543,Z7671,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4773,(R (R (R Z7808 u55 55) u118 118) u119 119),(R u67 Z177 67)⟩,⟨Z1133,Z5831,Z1133,Z1133⟩,⟨Z1959,Z6646,Z1959,Z1959⟩,⟨(R u116 Z2672 116),(R (R Z7288 u55 55) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z403,Z5069,Z403,Z403⟩,⟨Z1362,Z6071,Z1362,Z1362⟩,⟨Z2151,Z6856,Z2151,Z2151⟩,⟨Z3031,Z7431,Z3031,Z3031⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5267,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1506,(R Z6276 u118 118),Z1506,Z1506⟩,⟨(R u112 Z2269 112),(R Z7011 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3250,(R Z7583 u118 118),Z3250,Z3250⟩⟩,⟨⟨(R (R (R Z930 u66 66) u81 81) u90 90),(R Z5601 u90 90),(R (R (R Z930 u66 66) u81 81) u90 90),(R (R (R Z930 u66 66) u81 81) u90 90)⟩,⟨(R u96 Z1654 96),(R Z6476 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,(R (R Z7148 u55 55) u119 119),Z2401,Z2401⟩,⟨Z3654,(R (R (R Z7701 u55 55) u99 99) u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z288,Z4868,(R (R (R Z7845 u55 55) u118 118) u119 119),Z288⟩,⟨Z1188,(R Z5919 u99 99),Z1188,Z1188⟩,⟨Z2007,(R Z6726 u118 118),Z2007,Z2007⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7333,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u90 90),(R Z5122 u90 90),(R (R (R Z510 u66 66) u73 73) u90 90),(R (R (R Z510 u66 66) u73 73) u90 90)⟩,⟨Z1400,Z6118,Z1400,Z1400⟩,⟨Z2176,Z6887,Z2176,Z2176⟩,⟨(R u116 Z3080 116),(R Z7459 u99 99),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z695,(R Z5314 u90 90),Z695,Z695⟩,⟨(R u32 Z1522 32),Z6318,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2314,(R (R Z7049 u55 55) u119 119),Z2314,Z2314⟩,⟨Z3335,(R (R (R Z7623 u55 55) u118 118) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z1001,Z5658,Z1001,Z1001⟩,⟨(R (R Z1761 u66 66) u97 97),Z6528,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2433 112),(R (R Z7184 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3759,(R Z7724 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4928,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1232 96),(R Z5995 u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R (R Z6775 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2937 113),Z7359,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z548,Z5164,Z548,Z548⟩,⟨(R u32 Z1430 32),Z6162,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2199,(R Z6937 u99 99),Z2199,Z2199⟩,⟨Z3134,(R Z7492 u99 99),Z3134,Z3134⟩⟩,⟨⟨Z737,(R Z5438 u90 90),Z737,Z737⟩,⟨(R u32 Z1575 32),Z6374,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2337,(R (R Z7091 u55 55) u119 119),Z2337,Z2337⟩,⟨Z3452,Z7650,Z3452,Z3452⟩⟩,⟨⟨Z1036,Z5712,Z1036,Z1036⟩,⟨(R u116 Z1858 116),(R Z6571 u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2474 112),Z7235,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3859,(R Z7749 u118 118),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4736,(R (R (R (R Z7787 u55 55) u99 99) u118 118) u119 119),Z158⟩,⟨Z1105,Z5785,Z1105,Z1105⟩,⟨Z1925,Z6618,Z1925,Z1925⟩,⟨(R u113 Z2556 113),(R Z7267 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z374,Z5053,Z374,Z374⟩,⟨Z1309,Z6044,Z1309,Z1309⟩,⟨Z2115,Z6826,Z2115,Z2115⟩,⟨(R Z2998 u90 90),Z7411,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z613,(R Z5242 u90 90),Z613,Z613⟩,⟨Z1486,Z6226,Z1486,Z1486⟩,⟨(R Z2241 u99 99),Z6991,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3191,(R (R Z7562 u55 55) u119 119),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5508,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z6444,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2363 48),Z7130,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3579,(R (R Z7682 u55 55) u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z187,Z4799,(R (R Z7814 u55 55) u119 119),Z187⟩,⟨(R Z1145 u118 118),Z5849,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1972,(R Z6680 u118 118),Z1972,Z1972⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7294,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z471,Z5077,Z471,Z471⟩,⟨Z1374,(R Z6084 u118 118),Z1374,Z1374⟩,⟨Z2158,(R Z6864 u118 118),Z2158,Z2158⟩,⟨Z3041,Z7437,Z3041,Z3041⟩⟩,⟨⟨Z660,Z5284,Z660,Z660⟩,⟨Z1510,Z6284,Z1510,Z1510⟩,⟨(R u112 Z2279 112),(R (R (R Z7027 u55 55) u118 118) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3262 u119 119),(R Z7598 u99 99),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z936,(R Z5617 u90 90),Z936,Z936⟩,⟨(R u96 Z1658 96),(R (R Z6480 u55 55) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R (R Z7154 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3679,Z7705,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4877,(R (R Z7851 u55 55) u119 119),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1199 u119 119),Z5956,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2026 u99 99) u119 119),(R (R Z6744 u55 55) u119 119),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2840,Z7340,Z2840,Z2840⟩⟩,⟨⟨Z519,Z5138,Z519,Z519⟩,⟨Z1406,Z6127,Z1406,Z1406⟩,⟨Z2180,(R Z6896 u118 118),Z2180,Z2180⟩,⟨(R u116 Z3093 116),(R Z7469 u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z704,Z5389,Z704,Z704⟩,⟨(R u32 Z1532 32),(R (R Z6334 u55 55) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,Z7060,Z2319,Z2319⟩,⟨Z3393,(R (R Z7628 u55 55) u119 119),Z3393,Z3393⟩⟩,⟨⟨Z1016,Z5679,Z1016,Z1016⟩,⟨(R u51 Z1771 51),(R Z6534 u99 99),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2437 112),(R (R Z7198 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3763,Z7731,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z334,(R Z4953 u90 90),Z334,Z334⟩,⟨(R u96 Z1241 96),Z6004,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z6784 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,(R (R (R Z7366 u55 55) u99 99) u119 119),Z2958,Z2958⟩⟩,⟨⟨(R u67 Z558 67),Z5184,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1445 96),Z6174,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,(R (R Z6955 u55 55) u119 119),Z2205,Z2205⟩,⟨Z3147,(R (R Z7508 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z741,(R Z5442 u90 90),Z741,Z741⟩,⟨(R u32 Z1580 32),(R (R Z6387 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z7108,Z2341,Z2341⟩,⟨Z3458,(R (R Z7655 u99 99) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5724,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1866 u99 99),(R (R Z6584 u99 99) u118 118),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2478 112),(R (R Z7244 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3863,(R Z7761 u118 118),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4751,(R (R (R Z7791 u55 55) u99 99) u119 119),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1114,Z5813,Z1114,Z1114⟩,⟨Z1936,(R Z6634 u118 118),Z1936,Z1936⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7273 u118 118),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z379,(R Z5060 u90 90),Z379,Z379⟩,⟨Z1316,Z6054,Z1316,Z1316⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6835 u55 55) u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3006,Z7416,Z3006,Z3006⟩⟩,⟨⟨Z618,Z5259,Z618,Z618⟩,⟨Z1497,Z6244,Z1497,Z1497⟩,⟨(R u48 Z2248 48),Z6998,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3208 u118 118),(R Z7569 u99 99),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5561,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z6454,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2377 112),(R Z7137 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3614,(R Z7688 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z262,Z4807,(R (R (R Z7823 u55 55) u118 118) u119 119),Z262⟩,⟨Z1149,Z5864,Z1149,Z1149⟩,⟨(R Z1976 u118 118),(R (R Z6696 u55 55) u119 119),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2724 113),Z7304,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5094,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1383,Z6092,Z1383,Z1383⟩,⟨Z2165,(R Z6875 u118 118),Z2165,Z2165⟩,⟨(R Z3049 u115 115),(R Z7444 u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5298,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1514,Z6302,Z1514,Z1514⟩,⟨(R u112 Z2286 112),(R (R Z7032 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7603 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z5627 u90 90),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6492,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u48 Z2409 48),(R Z7164 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3715,Z7710,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z300,Z4903,Z300,Z300⟩,⟨(R u32 Z1210 32),Z5964,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,Z6753,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R Z7344 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5143,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1411,Z6140,Z1411,Z1411⟩,⟨Z2185,Z6905,Z2185,Z2185⟩,⟨Z3109,Z7473,Z3109,Z3109⟩⟩,⟨⟨Z715,Z5422,Z715,Z715⟩,⟨(R u96 Z1547 96),Z6342,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2329,(R Z7073 u99 99),Z2329,Z2329⟩,⟨Z3399,Z7633,Z3399,Z3399⟩⟩,⟨⟨(R u116 Z1024 116),Z5692,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1818,(R Z6552 u118 118),Z1818,Z1818⟩,⟨(R u48 Z2459 48),(R Z7210 u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3826,(R (R (R Z7737 u55 55) u99 99) u119 119),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z4979 u90 90),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1247 96),Z6017,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6790,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7373 u55 55) u119 119),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z568,Z5197,Z568,Z568⟩,⟨(R u96 Z1458 96),Z6186,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2214,(R Z6966 u118 118),Z2214,Z2214⟩,⟨Z3154,(R (R Z7527 u55 55) u119 119),Z3154,Z3154⟩⟩,⟨⟨Z761,Z5461,Z761,Z761⟩,⟨(R u96 Z1600 96),Z6404,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,(R (R Z7114 u55 55) u119 119),Z2345,Z2345⟩,⟨Z3464,(R Z7659 u99 99),Z3464,Z3464⟩⟩,⟨⟨Z1083,Z5733,Z1083,Z1083⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6588 u55 55) u99 99) u119 119),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2482 112),(R Z7248 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3875,Z7767,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3881,(R Z7774 u99 99),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1095,Z5746,Z1095,Z1095⟩,⟨Z1911,Z6602,Z1911,Z1911⟩,⟨(R u113 Z2507 113),(R Z7258 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z354,Z5001,Z354,Z354⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6030,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2083,(R (R Z6814 u55 55) u119 119),Z2083,Z2083⟩,⟨Z2983,(R (R Z7393 u55 55) u119 119),Z2983,Z2983⟩⟩,⟨⟨Z591,Z5214,Z591,Z591⟩,⟨Z1475,(R Z6200 u99 99),Z1475,Z1475⟩,⟨Z2231,(R (R Z6978 u55 55) u119 119),Z2231,Z2231⟩,⟨Z3163,(R Z7536 u99 99),Z3163,Z3163⟩⟩,⟨⟨Z770,Z5478,Z770,Z770⟩,⟨(R u96 Z1605 96),Z6418,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z7120,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3528,(R Z7668 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4762,(R Z7796 u99 99),(R u67 Z174 67)⟩,⟨Z1126,Z5826,Z1126,Z1126⟩,⟨Z1954,(R (R Z6640 u55 55) u119 119),Z1954,Z1954⟩,⟨(R u116 Z2669 116),(R Z7284 u118 118),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z392,Z5066,Z392,Z392⟩,⟨Z1330,(R Z6066 u99 99),Z1330,Z1330⟩,⟨Z2144,(R (R (R Z6852 u55 55) u99 99) u119 119),Z2144,Z2144⟩,⟨(R u51 Z3019 51),Z7427,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5264,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1502,(R Z6260 u99 99),Z1502,Z1502⟩,⟨(R u48 Z2259 48),(R Z7006 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3235 u55 55),Z7577,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z5591 u90 90),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1651 96),Z6463,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2388 112),(R Z7143 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3619,(R Z7697 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z4831 u90 90),Z7831,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1173 u55 55),Z5879,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1999,Z6718,Z1999,Z1999⟩,⟨Z2749,(R Z7327 u118 118),Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u90 90),Z5106,(R (R (R Z506 u66 66) u73 73) u90 90),(R (R (R Z506 u66 66) u73 73) u90 90)⟩,⟨Z1395,Z6108,Z1395,Z1395⟩,⟨Z2170,Z6881,Z2170,Z2170⟩,⟨Z3075,(R (R Z7456 u99 99) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z680,Z5309,Z680,Z680⟩,⟨Z1519,(R Z6313 u99 99),Z1519,Z1519⟩,⟨Z2308,(R Z7044 u99 99),Z2308,Z2308⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7614 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z5649 u90 90),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1755,(R Z6516 u118 118),Z1755,Z1755⟩,⟨(R u112 Z2430 112),Z7170,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3739,Z7716,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4916,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1219 32),Z5986,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),Z6764,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),Z7351,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,Z5152,Z545,Z545⟩,⟨(R u32 Z1424 32),(R (R Z6156 u55 55) u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2191,(R Z6923 u99 99),Z2191,Z2191⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7485 u55 55) u119 119),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z724,(R Z5435 u90 90),Z724,Z724⟩,⟨(R u96 Z1561 96),Z6356,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,Z7087,Z2334,Z2334⟩,⟨Z3437,(R Z7647 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u116 Z1030 116),Z5705,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1844 u52 52),Z6566,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2471 48),(R Z7229 u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3831,(R Z7743 u118 118),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3885,(R Z7779 u99 99),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1100,Z5750,Z1100,Z1100⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6614 u55 55) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7263 u99 99),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z365,Z5028,Z365,Z365⟩,⟨(R (R (R Z1304 u73 73) u81 81) u90 90),Z6038,(R (R (R Z1304 u73 73) u81 81) u90 90),(R (R (R Z1304 u73 73) u81 81) u90 90)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6822,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2994 u90 90),Z7404,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z605,(R Z5236 u90 90),Z605,Z605⟩,⟨Z1483,(R Z6216 u118 118),Z1483,Z1483⟩,⟨Z2238,(R Z6987 u118 118),Z2238,Z2238⟩,⟨Z3181,(R (R (R Z7557 u55 55) u118 118) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z777,Z5497,Z777,Z777⟩,⟨(R u32 Z1629 32),(R (R Z6436 u55 55) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z7125,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3564,Z7672,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z184,Z4775,(R Z7809 u118 118),Z184⟩,⟨Z1138,Z5834,Z1138,Z1138⟩,⟨Z1963,Z6650,Z1963,Z1963⟩,⟨(R u116 Z2673 116),(R (R Z7289 u55 55) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z404,Z5070,Z404,Z404⟩,⟨Z1363,Z6074,Z1363,Z1363⟩,⟨Z2154,(R Z6858 u118 118),Z2154,Z2154⟩,⟨Z3032,Z7432,Z3032,Z3032⟩⟩,⟨⟨Z647,Z5272,Z647,Z647⟩,⟨Z1507,(R (R Z6278 u55 55) u119 119),Z1507,Z1507⟩,⟨(R u112 Z2273 112),(R (R Z7012 u55 55) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3256,(R (R Z7584 u55 55) u119 119),Z3256,Z3256⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z5603 u90 90),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),(R (R Z6477 u55 55) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),Z7149,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3656,(R Z7702 u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z289,Z4870,(R Z7847 u118 118),Z289⟩,⟨Z1195,(R Z5934 u118 118),Z1195,Z1195⟩,⟨Z2018,Z6736,Z2018,Z2018⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7334 u99 99),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R Z511 u66 66) u90 90),Z5127,(R (R Z511 u66 66) u90 90),(R (R Z511 u66 66) u90 90)⟩,⟨Z1401,Z6122,Z1401,Z1401⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,⟨(R u116 Z3086 116),(R Z7460 u99 99),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z697,(R Z5345 u90 90),Z697,Z697⟩,⟨(R u32 Z1523 32),Z6322,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,Z7050,Z2315,Z2315⟩,⟨Z3337,(R Z7624 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z1003,Z5660,Z1003,Z1003⟩,⟨(R (R Z1762 u66 66) u97 97),Z6529,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2434 112),Z7188,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3760,(R (R Z7727 u55 55) u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4929,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1235 96),(R Z5996 u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z6777,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2939 113),(R Z7362 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u67 Z555 67),Z5173,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1431 32),Z6166,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2202,(R Z6941 u118 118),Z2202,Z2202⟩,⟨Z3137,(R (R Z7497 u55 55) u119 119),Z3137,Z3137⟩⟩,⟨⟨Z738,(R Z5439 u90 90),Z738,Z738⟩,⟨(R u32 Z1576 32),(R Z6382 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,Z7092,Z2338,Z2338⟩,⟨Z3454,Z7651,Z3454,Z3454⟩⟩,⟨⟨Z1042,Z5720,Z1042,Z1042⟩,⟨Z1859,(R Z6574 u99 99),Z1859,Z1859⟩,⟨(R u112 Z2475 112),(R Z7239 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3860,(R (R Z7750 u55 55) u119 119),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4742,(R (R Z7788 u99 99) u118 118),Z159⟩,⟨Z1107,Z5795,Z1107,Z1107⟩,⟨Z1930,Z6620,Z1930,Z1930⟩,⟨(R u113 Z2557 113),(R (R Z7268 u55 55) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z375,Z5054,Z375,Z375⟩,⟨Z1311,Z6046,Z1311,Z1311⟩,⟨(R Z2130 u97 97),Z6828,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2999,Z7412,Z2999,Z2999⟩⟩,⟨⟨Z614,Z5253,Z614,Z614⟩,⟨Z1487,Z6230,Z1487,Z1487⟩,⟨Z2242,(R Z6992 u99 99),Z2242,Z2242⟩,⟨Z3194,(R (R Z7563 u55 55) u119 119),Z3194,Z3194⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5540,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z6446,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2364 48),(R (R Z7133 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3589,(R (R Z7683 u55 55) u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4800 u90 90),Z7815,(R Z193 u66 66)⟩,⟨(R Z1146 u118 118),Z5859,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z1973 u118 118),(R Z6684 u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7298 u99 99),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z472,Z5083,Z472,Z472⟩,⟨Z1375,(R (R Z6086 u55 55) u119 119),Z1375,Z1375⟩,⟨Z2159,(R (R Z6865 u55 55) u119 119),Z2159,Z2159⟩,⟨Z3044,(R (R Z7440 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5286,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1511,Z6288,Z1511,Z1511⟩,⟨(R u112 Z2280 112),(R Z7028 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,(R (R Z7600 u99 99) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u51 Z943 51),(R Z5618 u90 90),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1712,Z6482,Z1712,Z1712⟩,⟨(R u48 Z2406 48),Z7155,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3680,(R Z7707 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4878,Z7852,(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1203 32),Z5958,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2027 u119 119),Z6745,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7341,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z522,Z5139,Z522,Z522⟩,⟨Z1407,Z6130,Z1407,Z1407⟩,⟨Z2182,(R (R Z6897 u55 55) u119 119),Z2182,Z2182⟩,⟨Z3101,(R (R Z7470 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨Z705,Z5414,Z705,Z705⟩,⟨(R u32 Z1533 32),(R (R Z6336 u55 55) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z7061,Z2326,Z2326⟩,⟨Z3394,(R (R Z7629 u55 55) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z1017,Z5681,Z1017,Z1017⟩,⟨(R u51 Z1773 51),Z6538,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2456 48),Z7199,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3764,(R Z7733 u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z335,Z4955,Z335,Z335⟩,⟨(R u96 Z1242 96),(R Z6012 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z6786,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,(R Z7367 u99 99),Z2959,Z2959⟩⟩,⟨⟨(R Z561 u73 73),Z5185,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1446 96),Z6178,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,Z6956,Z2209,Z2209⟩,⟨Z3150,(R Z7513 u99 99),Z3150,Z3150⟩⟩,⟨⟨Z747,Z5453,Z747,Z747⟩,⟨(R u32 Z1581 32),(R (R Z6388 u55 55) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,(R Z7109 u99 99),Z2342,Z2342⟩,⟨Z3460,(R (R (R Z7656 u55 55) u99 99) u119 119),Z3460,Z3460⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5727,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1871,(R (R (R Z6585 u55 55) u99 99) u119 119),Z1871,Z1871⟩,⟨(R u112 Z2479 112),Z7245,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3864,(R (R Z7763 u55 55) u119 119),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4754,(R (R (R Z7792 u55 55) u99 99) u119 119),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1115,Z5815,Z1115,Z1115⟩,⟨Z1937,(R Z6636 u118 118),Z1937,Z1937⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7274 u55 55) u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z380,Z5061,Z380,Z380⟩,⟨Z1317,Z6056,Z1317,Z1317⟩,⟨(R (R Z2135 u73 73) u97 97),Z6836,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u51 Z3008 51),(R (R Z7419 u55 55) u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z621,Z5260,Z621,Z621⟩,⟨Z1498,Z6246,Z1498,Z1498⟩,⟨(R u48 Z2249 48),(R Z7001 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3210 u118 118),Z7571,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5579,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),(R Z6458 u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2378 112),(R Z7138 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3615,Z7689,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z263,Z4808,(R Z7824 u118 118),Z263⟩,⟨Z1151,Z5865,Z1151,Z1151⟩,⟨Z1977,(R (R Z6698 u55 55) u119 119),Z1977,Z1977⟩,⟨(R u113 Z2725 113),Z7305,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5095,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1385,Z6094,Z1385,Z1385⟩,⟨Z2166,(R Z6877 u118 118),Z2166,Z2166⟩,⟨(R Z3050 u115 115),(R (R Z7449 u55 55) u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5303,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1515,Z6304,Z1515,Z1515⟩,⟨(R u112 Z2287 112),(R (R Z7033 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7605,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,(R Z5630 u90 90),Z967,Z967⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6494,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),(R Z7165 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3716,Z7711,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z308,Z4904,Z308,Z308⟩,⟨(R u32 Z1212 32),Z5970,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),(R Z6755 u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2924 113),Z7345,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5144,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1414 32),Z6142,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2186,Z6907,Z2186,Z2186⟩,⟨Z3115,(R (R (R Z7479 u55 55) u118 118) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z719,(R Z5431 u90 90),Z719,Z719⟩,⟨(R u96 Z1548 96),Z6346,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2330,(R (R Z7078 u55 55) u119 119),Z2330,Z2330⟩,⟨Z3432,(R Z7634 u99 99),Z3432,Z3432⟩⟩,⟨⟨(R u116 Z1025 116),Z5693,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1819,(R (R Z6554 u55 55) u119 119),Z1819,Z1819⟩,⟨(R u48 Z2461 48),(R (R Z7211 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3827,(R Z7738 u99 99),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),(R Z4983 u90 90),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1254,Z6019,Z1254,Z1254⟩,⟨(R u112 Z2071 112),Z6791,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7379 u55 55) u119 119),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z569,Z5203,Z569,Z569⟩,⟨(R Z1463 u90 90),Z6188,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2218,(R (R Z6967 u55 55) u119 119),Z2218,Z2218⟩,⟨Z3155,(R Z7531 u99 99),Z3155,Z3155⟩⟩,⟨⟨Z762,Z5462,Z762,Z762⟩,⟨(R u96 Z1601 96),Z6406,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z7115,Z2346,Z2346⟩,⟨Z3465,(R Z7662 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5738,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6590 u99 99),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2483 112),Z7250,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3876,(R Z7769 u99 99),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3882,(R Z7775 u99 99),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1096,Z5747,Z1096,Z1096⟩,⟨(R Z1918 u97 97),(R Z6610 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2508 113),(R (R Z7260 u99 99) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z356,Z5007,Z356,Z356⟩,⟨Z1293,Z6032,Z1293,Z1293⟩,⟨Z2084,Z6816,Z2084,Z2084⟩,⟨Z2984,(R (R Z7394 u55 55) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z593,Z5217,Z593,Z593⟩,⟨Z1478,Z6202,Z1478,Z1478⟩,⟨Z2234,Z6979,Z2234,Z2234⟩,⟨Z3165,(R Z7537 u99 99),Z3165,Z3165⟩⟩,⟨⟨Z773,Z5479,Z773,Z773⟩,⟨(R u96 Z1606 96),Z6422,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z7121,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3536,(R (R Z7669 u55 55) u119 119),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4763,(R Z7798 u118 118),(R u67 Z175 67)⟩,⟨Z1127,Z5827,Z1127,Z1127⟩,⟨Z1955,Z6642,Z1955,Z1955⟩,⟨(R u116 Z2670 116),(R Z7286 u118 118),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z400,Z5067,Z400,Z400⟩,⟨Z1333,Z6069,Z1333,Z1333⟩,⟨Z2145,(R Z6853 u99 99),Z2145,Z2145⟩,⟨Z3026,(R Z7429 u118 118),Z3026,Z3026⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5265,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1503,Z6264,Z1503,Z1503⟩,⟨(R u48 Z2260 48),(R Z7007 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3236 u55 55),(R Z7579 u99 99),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z5592 u90 90),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1652 96),Z6466,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),(R Z7144 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3620,(R Z7698 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4848,(R (R (R Z7843 u55 55) u118 118) u119 119),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1175,Z5887,Z1175,Z1175⟩,⟨(R Z2001 u55 55),Z6719,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2750,(R (R Z7328 u55 55) u119 119),Z2750,Z2750⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5107,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1397,Z6110,Z1397,Z1397⟩,⟨Z2171,Z6882,Z2171,Z2171⟩,⟨(R Z3077 u52 52),(R (R (R Z7457 u55 55) u99 99) u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z692,Z5310,Z692,Z692⟩,⟨(R u32 Z1520 32),(R Z6314 u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,Z7046,Z2312,Z2312⟩,⟨Z3331,Z7616,Z3331,Z3331⟩⟩,⟨⟨Z989,(R Z5650 u90 90),Z989,Z989⟩,⟨(R Z1759 u97 97),(R (R Z6520 u55 55) u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2431 112),Z7171,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3741,Z7717,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R Z4924 u90 90),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1221 32),(R Z5993 u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z6767,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2934 113),(R Z7353 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u67 Z546 67),Z5157,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1425 32),Z6158,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2192,Z6934,Z2192,Z2192⟩,⟨Z3132,Z7486,Z3132,Z3132⟩⟩,⟨⟨Z735,(R Z5436 u90 90),Z735,Z735⟩,⟨(R u32 Z1573 32),(R Z6366 u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,Z7088,Z2335,Z2335⟩,⟨Z3439,(R (R Z7648 u55 55) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R u116 Z1031 116),Z5706,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1856 116),(R Z6569 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2472 112),(R Z7233 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3832,(R (R Z7744 u55 55) u119 119),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3886,(R Z7780 u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1101,Z5760,Z1101,Z1101⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6615 u55 55) u119 119),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7264 u99 99),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z366,Z5030,Z366,Z366⟩,⟨(R (R (R Z1305 u73 73) u81 81) u90 90),Z6040,(R (R (R Z1305 u73 73) u81 81) u90 90),(R (R (R Z1305 u73 73) u81 81) u90 90)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6824 u118 118),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2996 u90 90),(R (R Z7407 u55 55) u119 119),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z607,(R Z5240 u90 90),Z607,Z607⟩,⟨Z1484,(R (R Z6218 u55 55) u119 119),Z1484,Z1484⟩,⟨(R Z2239 u99 99),(R (R Z6988 u55 55) u119 119),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3182,(R Z7558 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5501,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z6440,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),Z7126,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3566,(R (R (R Z7678 u55 55) u118 118) u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z185,Z4776,(R (R Z7812 u55 55) u119 119),Z185⟩,⟨(R Z1143 u118 118),Z5836,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1968,(R (R (R Z6674 u55 55) u118 118) u119 119),Z1968,Z1968⟩,⟨(R u116 Z2674 116),Z7291,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z405,Z5071,Z405,Z405⟩,⟨Z1371,Z6076,Z1371,Z1371⟩,⟨Z2155,(R (R Z6859 u55 55) u119 119),Z2155,Z2155⟩,⟨Z3035,Z7434,Z3035,Z3035⟩⟩,⟨⟨Z648,Z5277,Z648,Z648⟩,⟨Z1508,(R (R Z6280 u55 55) u119 119),Z1508,Z1508⟩,⟨(R u112 Z2274 112),(R (R Z7018 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3260,(R Z7588 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u90 90),(R Z5606 u90 90),(R (R (R Z933 u66 66) u81 81) u90 90),(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨(R u96 Z1656 96),(R (R Z6478 u55 55) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),Z7150,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3660,(R Z7703 u99 99),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z293,Z4874,(R (R Z7849 u55 55) u119 119),Z293⟩,⟨(R Z1196 u119 119),(R (R Z5938 u55 55) u119 119),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R Z2024 u99 99) u119 119),Z6737,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7338 u118 118),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z512,Z5133,Z512,Z512⟩,⟨Z1402,Z6125,Z1402,Z1402⟩,⟨Z2178,Z6891,Z2178,Z2178⟩,⟨(R u116 Z3087 116),(R (R Z7464 u55 55) u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z702,Z5362,Z702,Z702⟩,⟨(R u32 Z1530 32),Z6324,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2317,Z7051,Z2317,Z2317⟩,⟨Z3339,(R Z7625 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R Z1014 u52 52),Z5661,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6530,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2435 112),(R Z7193 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3761,(R (R Z7728 u55 55) u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4931,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1236 96),Z5998,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z6779,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2942,(R Z7363 u99 99),Z2942,Z2942⟩⟩,⟨⟨(R u67 Z556 67),Z5178,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1432 32),Z6168,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z6945,Z2203,Z2203⟩,⟨Z3139,Z7499,Z3139,Z3139⟩⟩,⟨⟨Z739,(R Z5440 u90 90),Z739,Z739⟩,⟨(R u32 Z1577 32),(R Z6384 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,Z7097,Z2339,Z2339⟩,⟨Z3455,(R Z7652 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z1044,Z5721,Z1044,Z1044⟩,⟨(R u116 Z1860 116),(R (R Z6581 u99 99) u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2476 112),Z7241,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3861,(R (R (R Z7759 u55 55) u118 118) u119 119),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4743,(R (R Z7789 u99 99) u118 118),Z160⟩,⟨Z1108,Z5801,Z1108,Z1108⟩,⟨Z1931,Z6622,Z1931,Z1931⟩,⟨(R u113 Z2558 113),Z7269,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z377,Z5056,Z377,Z377⟩,⟨Z1314,Z6048,Z1314,Z1314⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6830 u99 99),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u51 Z3004 51),(R Z7414 u99 99),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z616,Z5257,Z616,Z616⟩,⟨Z1489,Z6236,Z1489,Z1489⟩,⟨(R u48 Z2243 48),Z6993,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3205 u118 118),Z7567,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5558,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z6450,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2375 112),Z7134,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3591,(R (R Z7684 u55 55) u119 119),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z247,Z4802,Z7816,Z247⟩,⟨(R Z1147 u118 118),Z5860,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1974 u118 118),(R Z6686 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7302 u118 118),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z475,(R Z5089 u90 90),Z475,Z475⟩,⟨Z1376,(R (R Z6088 u55 55) u119 119),Z1376,Z1376⟩,⟨Z2162,Z6866,Z2162,Z2162⟩,⟨(R Z3046 u115 115),Z7441,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5287,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1512,Z6290,Z1512,Z1512⟩,⟨(R u112 Z2281 112),(R Z7030 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7601 u55 55) u99 99) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u51 Z945 51),(R Z5623 u90 90),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1723,Z6486,Z1723,Z1723⟩,⟨(R u48 Z2407 48),Z7156,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3708,(R (R Z7708 u55 55) u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4892,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1206 32),Z5962,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6747,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R Z2866 u52 52),Z7342,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z531,Z5141,Z531,Z531⟩,⟨Z1408,(R Z6134 u99 99),Z1408,Z1408⟩,⟨Z2183,Z6900,Z2183,Z2183⟩,⟨Z3105,Z7471,Z3105,Z3105⟩⟩,⟨⟨Z706,(R Z5418 u90 90),Z706,Z706⟩,⟨(R u32 Z1534 32),Z6338,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,(R Z7063 u118 118),Z2327,Z2327⟩,⟨Z3395,Z7630,Z3395,Z3395⟩⟩,⟨⟨(R u116 Z1019 116),Z5684,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u51 Z1782 51),(R Z6550 u118 118),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2457 48),Z7200,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3784,(R Z7734 u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z336,Z4957,Z336,Z336⟩,⟨(R u96 Z1244 96),(R (R Z6014 u55 55) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R Z6788 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,(R Z7368 u99 99),Z2962,Z2962⟩⟩,⟨⟨Z565,Z5186,Z565,Z565⟩,⟨(R u96 Z1456 96),Z6182,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2210,Z6959,Z2210,Z2210⟩,⟨Z3152,(R (R Z7518 u55 55) u119 119),Z3152,Z3152⟩⟩,⟨⟨Z748,Z5455,Z748,Z748⟩,⟨(R u32 Z1582 32),Z6392,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z7111,Z2343,Z2343⟩,⟨Z3462,(R Z7657 u99 99),Z3462,Z3462⟩⟩,⟨⟨Z1070,Z5730,Z1070,Z1070⟩,⟨Z1873,(R (R (R Z6586 u55 55) u99 99) u119 119),Z1873,Z1873⟩,⟨(R u112 Z2480 112),Z7246,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3873,(R (R Z7764 u55 55) u119 119),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4757,(R (R (R Z7793 u55 55) u99 99) u119 119),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1121,Z5816,Z1121,Z1121⟩,⟨Z1943,(R (R Z6637 u55 55) u119 119),Z1943,Z1943⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z7275,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨Z382,Z5062,Z382,Z382⟩,⟨Z1325,Z6058,Z1325,Z1325⟩,⟨Z2136,(R Z6839 u99 99),Z2136,Z2136⟩,⟨Z3009,Z7422,Z3009,Z3009⟩⟩,⟨⟨Z622,Z5261,Z622,Z622⟩,⟨Z1499,Z6252,Z1499,Z1499⟩,⟨(R u48 Z2253 48),(R Z7002 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3223,(R Z7573 u118 118),Z3223,Z3223⟩⟩,⟨⟨Z883,Z5583,Z883,Z883⟩,⟨(R u96 Z1648 96),(R Z6459 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2385 112),(R (R Z7140 u99 99) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3616,(R (R Z7693 u55 55) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z267,Z4811,(R (R Z7827 u55 55) u119 119),Z267⟩,⟨Z1160,Z5870,Z1160,Z1160⟩,⟨Z1981,(R (R Z6700 u55 55) u119 119),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R (R Z7316 u55 55) u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5097,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1388,Z6098,Z1388,Z1388⟩,⟨Z2167,(R (R Z6878 u55 55) u119 119),Z2167,Z2167⟩,⟨(R Z3051 u115 115),Z7452,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z671,Z5304,Z671,Z671⟩,⟨Z1516,Z6306,Z1516,Z1516⟩,⟨Z2295,Z7035,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7608 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u67 Z968 67),(R Z5636 u90 90),(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6498 u99 99),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),(R (R Z7167 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3719,(R Z7713 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z309,Z4906,Z309,Z309⟩,⟨(R u32 Z1215 32),Z5974,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R Z6759 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),Z7346,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5145,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1418 32),(R Z6150 u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2187,(R Z6912 u118 118),Z2187,Z2187⟩,⟨Z3121,(R Z7480 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z720,(R Z5432 u90 90),Z720,Z720⟩,⟨(R u96 Z1549 96),Z6348,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2331,Z7079,Z2331,Z2331⟩,⟨Z3433,(R (R Z7639 u55 55) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z1027,Z5697,Z1027,Z1027⟩,⟨Z1822,(R (R Z6556 u55 55) u119 119),Z1822,Z1822⟩,⟨(R u48 Z2462 48),(R (R Z7223 u55 55) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3828,(R Z7739 u99 99),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z346,(R Z4984 u90 90),Z346,Z346⟩,⟨Z1255,Z6020,Z1255,Z1255⟩,⟨(R u112 Z2073 112),(R (R Z6802 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z7388 u55 55) u118 118) u119 119),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z581,(R Z5209 u90 90),Z581,Z581⟩,⟨Z1466,Z6190,Z1466,Z1466⟩,⟨Z2219,Z6969,Z2219,Z2219⟩,⟨Z3156,(R Z7532 u99 99),Z3156,Z3156⟩⟩,⟨⟨Z763,Z5463,Z763,Z763⟩,⟨(R u96 Z1602 96),Z6408,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2347,Z7116,Z2347,Z2347⟩,⟨Z3467,(R (R Z7663 u55 55) u119 119),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5743,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1899,(R Z6592 u99 99),Z1899,Z1899⟩,⟨(R u112 Z2484 112),(R Z7252 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3878,(R (R Z7771 u99 99) u118 118),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3883,(R (R Z7777 u99 99) u118 118),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1098,Z5748,Z1098,Z1098⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6612 u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2515 113),(R (R (R Z7261 u55 55) u99 99) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,Z5021,Z357,Z357⟩,⟨(R (R (R Z1301 u73 73) u81 81) u90 90),Z6034,(R (R (R Z1301 u73 73) u81 81) u90 90),(R (R (R Z1301 u73 73) u81 81) u90 90)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6819,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2989,Z7396,Z2989,Z2989⟩⟩,⟨⟨Z594,Z5230,Z594,Z594⟩,⟨Z1479,Z6206,Z1479,Z1479⟩,⟨(R Z2236 u99 99),(R Z6983 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3175,(R (R Z7542 u55 55) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z774,Z5480,Z774,Z774⟩,⟨(R u96 Z1607 96),(R Z6432 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R Z7123 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3540,Z7670,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4769,(R (R Z7799 u55 55) u119 119),(R u67 Z176 67)⟩,⟨Z1129,Z5830,Z1129,Z1129⟩,⟨Z1957,Z6644,Z1957,Z1957⟩,⟨(R u116 Z2671 116),(R (R Z7287 u55 55) u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z401,Z5068,Z401,Z401⟩,⟨Z1360,Z6070,Z1360,Z1360⟩,⟨Z2146,(R Z6854 u99 99),Z2146,Z2146⟩,⟨Z3028,(R (R Z7430 u55 55) u119 119),Z3028,Z3028⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5266,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1504,(R Z6274 u118 118),Z1504,Z1504⟩,⟨(R u48 Z2261 48),Z7009,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3249,Z7581,Z3249,Z3249⟩⟩,⟨⟨Z922,(R Z5597 u90 90),Z922,Z922⟩,⟨(R u96 Z1653 96),(R Z6474 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2390 112),Z7145,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3653,(R (R Z7700 u99 99) u118 118),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z287,Z4854,(R (R (R Z7844 u55 55) u118 118) u119 119),Z287⟩,⟨Z1177,Z5907,Z1177,Z1177⟩,⟨(R Z2002 u55 55),(R Z6722 u99 99),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2754,Z7330,Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R Z5116 u90 90),(R (R (R Z509 u66 66) u73 73) u90 90),(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨Z1399,Z6114,Z1399,Z1399⟩,⟨Z2172,Z6886,Z2172,Z2172⟩,⟨(R Z3078 u52 52),(R Z7458 u99 99),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z694,Z5312,Z694,Z694⟩,⟨(R u32 Z1521 32),(R Z6315 u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2313,(R Z7048 u118 118),Z2313,Z2313⟩,⟨Z3333,Z7617,Z3333,Z3333⟩⟩,⟨⟨Z992,Z5657,Z992,Z992⟩,⟨(R (R Z1760 u66 66) u97 97),Z6524,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2432 112),(R Z7179 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3758,(R (R (R Z7723 u55 55) u118 118) u119 119),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4926,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1229 96),(R Z5994 u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),(R Z6770 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),(R (R Z7358 u55 55) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u67 Z547 67),Z5160,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1426 32),Z6160,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2193,Z6935,Z2193,Z2193⟩,⟨Z3133,Z7488,Z3133,Z3133⟩⟩,⟨⟨Z736,(R Z5437 u90 90),Z736,Z736⟩,⟨(R u32 Z1574 32),Z6370,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,(R Z7090 u118 118),Z2336,Z2336⟩,⟨Z3451,Z7649,Z3451,Z3451⟩⟩,⟨⟨(R u116 Z1035 116),Z5707,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1857,(R Z6570 u99 99),Z1857,Z1857⟩,⟨(R u112 Z2473 112),(R (R Z7234 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3858,Z7747,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4733,(R Z7781 u99 99),Z141⟩,⟨Z1102,Z5784,Z1102,Z1102⟩,⟨Z1924,(R (R Z6616 u55 55) u119 119),Z1924,Z1924⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7265,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z372,Z5042,Z372,Z372⟩,⟨(R (R Z1306 u73 73) u81 81),Z6042,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2110,(R (R Z6825 u55 55) u119 119),Z2110,Z2110⟩,⟨(R Z2997 u90 90),Z7409,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z612,(R Z5241 u90 90),Z612,Z612⟩,⟨Z1485,Z6222,Z1485,Z1485⟩,⟨(R Z2240 u99 99),Z6989,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3184,(R (R Z7561 u55 55) u119 119),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5505,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z6442,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2362 48),(R Z7128 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3572,(R Z7679 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z186,Z4779,(R (R Z7813 u55 55) u119 119),Z186⟩,⟨(R Z1144 u118 118),Z5837,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1971 u118 118),(R (R (R Z6676 u55 55) u118 118) u119 119),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7293,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z459,Z5072,Z459,Z459⟩,⟨Z1372,(R Z6082 u118 118),Z1372,Z1372⟩,⟨Z2156,Z6862,Z2156,Z2156⟩,⟨Z3037,(R Z7435 u99 99),Z3037,Z3037⟩⟩,⟨⟨Z654,Z5280,Z654,Z654⟩,⟨Z1509,Z6282,Z1509,Z1509⟩,⟨(R u112 Z2275 112),Z7019,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3261 u119 119),(R (R Z7593 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u90 90),(R Z5615 u90 90),(R (R (R Z934 u66 66) u81 81) u90 90),(R (R (R Z934 u66 66) u81 81) u90 90)⟩,⟨(R u96 Z1657 96),(R (R Z6479 u55 55) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),(R Z7153 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3672,(R Z7704 u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4875,(R (R Z7850 u55 55) u119 119),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1198 u119 119),Z5951,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2025 u99 99),Z6741,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7339 u55 55) u119 119),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z518,Z5137,Z518,Z518⟩,⟨Z1405,Z6126,Z1405,Z1405⟩,⟨Z2179,(R Z6892 u99 99),Z2179,Z2179⟩,⟨(R u116 Z3092 116),Z7466,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z703,Z5368,Z703,Z703⟩,⟨(R u32 Z1531 32),(R Z6330 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2318,(R Z7059 u99 99),Z2318,Z2318⟩,⟨Z3341,(R (R Z7627 u55 55) u119 119),Z3341,Z3341⟩⟩,⟨⟨(R Z1015 u52 52),Z5671,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1770,Z6532,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R Z7197 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3762,(R (R Z7729 u55 55) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4932,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1238 96),Z6002,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z6781,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,(R (R Z7365 u99 99) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z557,Z5183,Z557,Z557⟩,⟨(R u96 Z1444 96),Z6172,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2204,(R Z6950 u99 99),Z2204,Z2204⟩,⟨Z3145,(R Z7503 u99 99),Z3145,Z3145⟩⟩,⟨⟨Z740,(R Z5441 u90 90),Z740,Z740⟩,⟨(R u32 Z1578 32),(R (R Z6385 u55 55) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,(R (R Z7103 u55 55) u119 119),Z2340,Z2340⟩,⟨Z3456,(R Z7653 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5723,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u116 Z1864 116),(R (R Z6582 u99 99) u118 118),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2477 112),(R Z7243 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3862,(R Z7760 u118 118),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4745,(R (R Z7790 u99 99) u118 118),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1112,Z5810,Z1112,Z1112⟩,⟨Z1934,Z6626,Z1934,Z1934⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7270,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z378,Z5058,Z378,Z378⟩,⟨Z1315,Z6050,Z1315,Z1315⟩,⟨(R (R Z2133 u73 73) u97 97),Z6832,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3005,Z7415,Z3005,Z3005⟩⟩,⟨⟨Z617,Z5258,Z617,Z617⟩,⟨Z1490,Z6240,Z1490,Z1490⟩,⟨(R u48 Z2247 48),(R (R Z6997 u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3206 u118 118),Z7568,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5560,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z6452,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2376 112),Z7135,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3596,Z7686,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z261,Z4805,Z7817,Z261⟩,⟨Z1148,Z5862,Z1148,Z1148⟩,⟨(R Z1975 u118 118),(R (R Z6692 u55 55) u119 119),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7303 u55 55) u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z478,Z5093,Z478,Z478⟩,⟨Z1380,Z6090,Z1380,Z1380⟩,⟨Z2164,(R (R (R Z6874 u55 55) u118 118) u119 119),Z2164,Z2164⟩,⟨(R Z3047 u115 115),Z7442,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z668 u69 69),Z5293,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1513,Z6298,Z1513,Z1513⟩,⟨(R u112 Z2285 112),(R (R Z7031 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7602 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u51 Z954 51),(R Z5624 u90 90),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6490,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),(R (R (R Z7163 u55 55) u118 118) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3710,Z7709,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4900,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1209 32),Z5963,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6752,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7343,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5142,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1409,Z6138,Z1409,Z1409⟩,⟨Z2184,Z6903,Z2184,Z2184⟩,⟨Z3108,Z7472,Z3108,Z3108⟩⟩,⟨⟨Z714,Z5420,Z714,Z714⟩,⟨(R u32 Z1535 32),Z6340,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,(R (R Z7064 u55 55) u119 119),Z2328,Z2328⟩,⟨Z3397,Z7632,Z3397,Z3397⟩⟩,⟨⟨(R u116 Z1022 116),Z5686,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6551 u118 118),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2458 48),(R Z7206 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3789,(R (R Z7736 u99 99) u118 118),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4959,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1245 96),(R (R Z6016 u55 55) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R (R Z6789 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,(R Z7369 u99 99),Z2965,Z2965⟩⟩,⟨⟨Z567,Z5189,Z567,Z567⟩,⟨(R u96 Z1457 96),Z6184,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2211,(R Z6962 u99 99),Z2211,Z2211⟩,⟨Z3153,(R Z7522 u99 99),Z3153,Z3153⟩⟩,⟨⟨Z749,Z5459,Z749,Z749⟩,⟨(R u96 Z1599 96),Z6402,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,(R Z7113 u118 118),Z2344,Z2344⟩,⟨Z3463,(R Z7658 u99 99),Z3463,Z3463⟩⟩,⟨⟨Z1077,Z5731,Z1077,Z1077⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6587 u55 55) u99 99) u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2481 112),Z7247,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3874,(R (R Z7765 u55 55) u119 119),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4760,(R Z7794 u99 99),(R u67 Z172 67)⟩,⟨Z1122,Z5823,Z1122,Z1122⟩,⟨Z1946,(R (R Z6638 u55 55) u119 119),Z1946,Z1946⟩,⟨(R u116 Z2665 116),Z7276,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z383,Z5064,Z383,Z383⟩,⟨Z1327,Z6062,Z1327,Z1327⟩,⟨Z2138,(R Z6848 u99 99),Z2138,Z2138⟩,⟨(R u51 Z3017 51),Z7424,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z628,Z5262,Z628,Z628⟩,⟨Z1500,Z6254,Z1500,Z1500⟩,⟨(R u48 Z2254 48),(R (R Z7004 u99 99) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3224,(R (R Z7574 u55 55) u119 119),Z3224,Z3224⟩⟩,⟨⟨Z894,Z5584,Z894,Z894⟩,⟨(R u96 Z1649 96),Z6461,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7141 u55 55) u99 99) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3617,Z7694,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4817,(R (R Z7828 u55 55) u119 119),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1162,Z5871,Z1162,Z1162⟩,⟨Z1990,Z6704,Z1990,Z1990⟩,⟨(R (R Z2731 u118 118) u119 119),(R Z7323 u99 99),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5100,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1389,Z6102,Z1389,Z1389⟩,⟨Z2168,(R (R Z6879 u55 55) u119 119),Z2168,Z2168⟩,⟨Z3052,(R Z7453 u99 99),Z3052,Z3052⟩⟩,⟨⟨Z676,Z5305,Z676,Z676⟩,⟨Z1517,Z6308,Z1517,Z1517⟩,⟨Z2302,Z7042,Z2302,Z2302⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7610,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u67 Z970 67),(R Z5638 u90 90),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6502,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2428 112),(R (R Z7168 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3733,(R (R Z7714 u55 55) u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z310,Z4910,Z310,Z310⟩,⟨(R u32 Z1216 32),Z5980,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),(R (R Z6760 u55 55) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2928 113),(R (R Z7349 u55 55) u119 119),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u67 Z543 67),Z5146,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1419 32),(R Z6152 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2188,(R (R Z6913 u55 55) u119 119),Z2188,Z2188⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7483 u55 55) u119 119),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z721,(R Z5433 u90 90),Z721,Z721⟩,⟨(R u96 Z1559 96),Z6350,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z7080,Z2332,Z2332⟩,⟨Z3434,(R Z7643 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u116 Z1028 116),Z5700,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1840,Z6558,Z1840,Z1840⟩,⟨(R u48 Z2466 48),Z7225,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3829,(R Z7740 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4985 u90 90),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6024,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2074 112),Z6803,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7389 u118 118),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z588,Z5211,Z588,Z588⟩,⟨Z1472,Z6194,Z1472,Z1472⟩,⟨Z2227,(R Z6973 u99 99),Z2227,Z2227⟩,⟨Z3157,(R (R Z7534 u99 99) u118 118),Z3157,Z3157⟩⟩,⟨⟨Z764,Z5471,Z764,Z764⟩,⟨(R u96 Z1603 96),Z6410,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z7118,Z2348,Z2348⟩,⟨Z3510,Z7664,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5744,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1900,(R Z6594 u99 99),Z1900,Z1900⟩,⟨(R u112 Z2485 112),(R (R Z7253 u55 55) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3879,(R (R (R Z7772 u55 55) u99 99) u119 119),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32112 ok32112)
