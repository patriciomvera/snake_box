import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s22317 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 11006148641) (lf 2113540) (lf 2113540)) (node (lf 15906218155) (lf 9224110705267177717774) (lf 15906218155) (lf 15906218155)) (node (lf 6241820701) (lf 909835981346619460) (lf 6241820701) (lf 6241820701)) (lf 3424585)) (node (node (lf 909820593553129611) (lf 6272559592575707807752) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 8523341883) (lf 8560235087493820203028) (lf 8523341883) (lf 8523341883)) (lf 9150666052579048063176) (lf 900827138327379996)) (node (node (lf 963857191877664902) (lf 9530015758) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 130306155323595) (lf 747682205102555162) (lf 130306155323595) (lf 130306155323595)) (lf 8523849851) (lf 7379409281792660979736)) (node (node (lf 1315079681179164676) (lf 111062083518506) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 120960776315028) (lf 7748524313849688014884) (lf 120960776315028) (lf 120960776315028)) (lf 3227927) (lf 7600833263271384809500))) (node (node (node (lf 11074084997) (lf 81368424128532) (lf 11074084997) (lf 11074084997)) (node (lf 1433773) (lf 9224137726864941989902) (lf 1433773) (lf 1433773)) (node (lf 14967070927) (lf 7785529412) (lf 14967070927) (lf 14967070927)) (lf 3359067)) (node (node (lf 96217938911367) (lf 7453223270889304653832) (lf 96217938911367) (lf 96217938911367)) (node (lf 1459212463857246212) (lf 8707601875600417259542) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1639371844329504812) (lf 8043465042451602014224)) (node (node (lf 1270046982769180699) (lf 127553281785876) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 114912858300559) (lf 84669777870874) (lf 114912858300559) (lf 114912858300559)) (lf 1135045110511911098) (lf 7895963151853741735960)) (node (node (lf 161631296618535) (lf 115462009143366) (lf 161631296618535) (lf 161631296618535)) (node (lf 14967038151) (lf 7305676356389798494246) (lf 14967038151) (lf 14967038151)) (lf 3309861) (lf 8043537107742221467678))) (node (node (node (lf 22541129293829) (lf 111058056986657) (lf 22541129293829) (lf 22541129293829)) (node (lf 64325524299813) (lf 8707773007988211138574) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827033) (lf 8560235117180634153034) (lf 1827033) (lf 1827033)) (lf 3309935)) (node (node (lf 14026940553) (lf 909801896486141960) (lf 14026940553) (lf 14026940553)) (node (lf 57729259987013) (lf 891795194289618966) (lf 57729259987013) (lf 57729259987013)) (lf 62129856946281) (lf 6346391609265000529936)) (node (node (lf 1286173) (lf 10335322138) (lf 1286173) (lf 1286173)) (node (lf 14027448521) (lf 8707908122574102265882) (lf 14027448521) (lf 14027448521)) (lf 1056881) (lf 6715398552731947221016)) (node (node (lf 10920940896786378440712) (lf 137453047332946) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14564368537) (lf 945849385739649066) (lf 14564368537) (lf 14564368537)) (lf 3326251) (lf 7379535385880762466334))) (node (node (node (lf 92919001391241) (lf 115457848393736) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825639465) (lf 6125057704176870785044) (lf 3825639465) (lf 3825639465)) (node (lf 129757943210148) (lf 137447141703790) (lf 129757943210148) (lf 129757943210148)) (lf 3473789)) (node (node (lf 1237015) (lf 9224281838754483224584) (lf 1237015) (lf 1237015)) (node (lf 50033081294923) (lf 9224317875248083648534) (lf 50033081294923) (lf 50033081294923)) (lf 16711868599) (lf 6641530511643681980440)) (node (node (lf 87421577519247) (lf 129753378816036) (lf 87421577519247) (lf 87421577519247)) (node (lf 119860996235458) (lf 8707610890496253411364) (lf 119860996235458) (lf 119860996235458)) (lf 3547567) (lf 9371846792941266337816)) (node (node (lf 163831125213227) (lf 8707538820807587446798) (lf 163831125213227) (lf 163831125213227)) (node (lf 122610245066955) (lf 9224281857446180896810) (lf 122610245066955) (lf 122610245066955)) (lf 3375425) (lf 9150485872852442087464)))) (node (node (node (node (lf 1138823) (lf 13288128545) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 8560036925811680657422) (lf 1433647) (lf 1433647)) (node (lf 16980353243) (lf 1126008766681628740) (lf 16980353243) (lf 16980353243)) (lf 3195211)) (node (node (lf 43433863553039) (lf 6051207670890045292552) (lf 43433863553039) (lf 43433863553039)) (node (lf 516129) (lf 1062930883302752276) (lf 516129) (lf 516129)) (lf 16846266603) (lf 900827138461597726)) (node (node (lf 1253401) (lf 129751902421006) (lf 1253401) (lf 1253401)) (node (lf 1062970472298815690) (lf 7305676349792728727578) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8523833403) (lf 7895918115857467949080)) (node (node (lf 99517413499013) (lf 11409408042) (lf 99517413499013) (lf 99517413499013)) (node (lf 52232641470487) (lf 7748542328248197529636) (lf 52232641470487) (lf 52232641470487)) (lf 3424537) (lf 7600842270470639566876))) (node (node (node (lf 10134560903) (lf 738675003700289562) (lf 10134560903) (lf 10134560903)) (node (lf 1417385) (lf 1044913185855406094) (lf 1417385) (lf 1417385)) (node (lf 17114587351) (lf 8560199086184591867974) (lf 17114587351) (lf 17114587351)) (lf 3408225)) (node (node (lf 7600770206283894702214) (lf 9224110701968642834440) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1468220762757857351) (lf 6272640665065582018582) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 9298240007368015970476) (lf 5829873768000938803216)) (node (node (lf 102815008792731) (lf 137448886583316) (lf 102815008792731) (lf 102815008792731)) (node (lf 122609439694991) (lf 7748524308352129875994) (lf 122609439694991) (lf 122609439694991)) (lf 16980590828) (lf 9371702677753190219800)) (node (node (lf 100617059360903) (lf 13288505414) (lf 100617059360903) (lf 100617059360903)) (node (lf 1777753) (lf 909818389160558630) (lf 1777753) (lf 1777753)) (lf 3227943) (lf 7822194193255813709854))) (node (node (node (lf 40134926016521) (lf 1126029657402867745) (lf 40134926016521) (lf 40134926016521)) (node (lf 93091568025198314593222676) (lf 8707809036785230168078) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777873) (lf 1044946172009840714) (lf 1777873) (lf 1777873)) (lf 3482023)) (node (node (lf 10182981059645553156100) (lf 1125974681821151240) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 99135754527527676485877768) (lf 82470754615318) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13577380161132188991568) (lf 7379409277394614468624)) (node (node (lf 10478164998020239958036) (lf 127553684439066) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16174948557) (lf 1062934181837635610) (lf 16174948557) (lf 16174948557)) (lf 3227907) (lf 7822203197156533583896)) (node (node (lf 128104447402149) (lf 137454523727976) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794139) (lf 1125993373518823466) (lf 1794139) (lf 1794139)) (lf 3506477) (lf 7822320294045380313118))) (node (node (node (lf 6198790635083801870468) (lf 9127755784) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11585104751533025091610) (lf 9224110708565712601108) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1892551) (lf 3473791)) (node (node (lf 47832447049751) (lf 945830696323792904) (lf 47832447049751) (lf 47832447049751)) (node (lf 120410416455883) (lf 1125982378402889750) (lf 120410416455883) (lf 120410416455883)) (lf 15503909047) (lf 7600761203478323494936)) (node (node (lf 122056462254222) (lf 93469628776486) (lf 122056462254222) (lf 122056462254222)) (node (lf 46734814781461) (lf 7305676355290286866468) (lf 46734814781461) (lf 46734814781461)) (lf 3293449) (lf 6346391615862070296604)) (node (node (lf 102816082649227) (lf 8707556835206096961550) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410684874907) (lf 945849388021465130) (lf 120410684874907) (lf 120410684874907)) (lf 3547567) (lf 9371864818334892130348)))) (node (node (node (node (lf 1089541) (lf 15838576673) (lf 1089541) (lf 1089541)) (node (lf 61026049810447) (lf 765690006542303246) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832803997) (lf 111058459639876) (lf 14832803997) (lf 14832803997)) (lf 3342667)) (node (node (lf 1216014783430656015) (lf 675614718278418440) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1630403) (lf 693636810550755350) (lf 1630403) (lf 1630403)) (lf 16846250155) (lf 5756068777307456864272)) (node (node (lf 119307280507029) (lf 84672327663636) (lf 119307280507029) (lf 119307280507029)) (node (lf 52232104534087) (lf 765696606430642202) (lf 52232104534087) (lf 52232104534087)) (lf 139105067163835) (lf 9297870665461944008728)) (node (node (lf 1026919682631073957) (lf 13556596804) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 119311441748119) (lf 9224281854147646013476) (lf 119311441748119) (lf 119311441748119)) (lf 3293467) (lf 7379535384781250838556))) (node (node (node (lf 11208351879) (lf 91264028819489) (lf 11208351879) (lf 11208351879)) (node (lf 1974441) (lf 1125977980356034574) (lf 1974441) (lf 1974441)) (node (lf 17114587295) (lf 945864780781600838) (lf 17114587295) (lf 17114587295)) (lf 3211625)) (node (node (lf 7600842271574514024582) (lf 7453250292487068925960) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 118211393167559) (lf 765694404588814358) (lf 118211393167559) (lf 118211393167559)) (lf 69826572574767) (lf 7526974222785304559632)) (node (node (lf 120409073885339) (lf 10066886678) (lf 120409073885339) (lf 120409073885339)) (node (lf 999913480378728590) (lf 891797396399898650) (lf 999913480378728590) (lf 999913480378728590)) (lf 2089087) (lf 7600833261072361553944)) (node (node (lf 1035927981128999046) (lf 129755928952906) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973286937) (lf 909818391576526886) (lf 5973286937) (lf 5973286937)) (lf 3424553) (lf 7527055295275178770462))) (node (node (node (lf 84122371432583) (lf 82472499068936) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339772698647) (lf 1044913186258354190) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876163) (lf 1044950569653698642) (lf 1876163) (lf 1876163)) (lf 3408249)) (node (node (lf 117110136316053) (lf 891787500392595464) (lf 117110136316053) (lf 117110136316053)) (node (lf 128106595147913) (lf 8707754997987748134934) (lf 128106595147913) (lf 128106595147913)) (lf 1007733) (lf 8043492064049366286352)) (node (node (lf 120956816408724) (lf 137449289236506) (lf 120956816408724) (lf 120956816408724)) (node (lf 50033618231379) (lf 1125984577426145306) (lf 50033618231379) (lf 50033618231379)) (lf 3293443) (lf 9150368770466037219352)) (node (node (lf 11342749833) (lf 950382) (lf 11342749833) (lf 11342749833)) (node (lf 50033349713947) (lf 8707755008982864412714) (lf 50033349713947) (lf 50033349713947)) (lf 3473717) (lf 6420241649148895789096))) (node (node (node (lf 7379454317793767399558) (lf 6272532570977943535624) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16845856923) (lf 765693308298412052) (lf 16845856923) (lf 16845856923)) (lf 62129453998121) (lf 878288798419763216)) (node (node (lf 1252047979033116695) (lf 9224416946743304585224) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8634004080183119200394) (lf 7305649328194964455450) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136354878636214) (lf 9297861658262689251352)) (node (node (lf 270361) (lf 115459861659686) (lf 270361) (lf 270361)) (node (lf 64327135043605) (lf 9224137738959569895460) (lf 64327135043605) (lf 64327135043605)) (lf 3293455) (lf 7600770212876601507868)) (node (node (lf 1053944578930204810) (lf 6272631653468280750094) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 9224371956933029675162) (lf 1044928579823796266) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293509) (lf 7822320302841473335342)))) (node (node (node (node (lf 2483200005) (lf 78069889245198) (lf 2483200005) (lf 2483200005)) (node (lf 11745452175) (lf 8560054940210190172174) (lf 11745452175) (lf 11745452175)) (node (lf 1826911) (lf 115456506216516) (lf 1826911) (lf 1826911)) (lf 3342675)) (node (node (lf 113809185431691) (lf 7748326140072920563720) (lf 113809185431691) (lf 113809185431691)) (node (lf 42336097181701) (lf 6272631657866327261206) (lf 42336097181701) (lf 42336097181701)) (lf 68727060930637) (lf 6862873421732043227152)) (node (node (lf 118757524668552) (lf 9932668948) (lf 118757524668552) (lf 118757524668552)) (node (lf 61028197523471) (lf 909811792090791962) (lf 61028197523471) (lf 61028197523471)) (lf 140204578660539) (lf 6862945483724127797272)) (node (node (lf 1368103) (lf 901188) (lf 1368103) (lf 1368103)) (node (lf 122609976631447) (lf 90167739007012) (lf 122609976631447) (lf 122609976631447)) (lf 3473693) (lf 6641584558137745408030))) (node (node (node (lf 13356032135) (lf 7785185313) (lf 13356032135) (lf 13356032135)) (node (lf 1491124) (lf 8707754993589701623822) (lf 1491124) (lf 1491124)) (node (lf 729121) (lf 9224416980828165046342) (lf 729121) (lf 729121)) (lf 3309933)) (node (node (lf 1225023081257508872) (lf 765686710825992200) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 8486430125394151096454) (lf 8560054944608236683286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1648386740367253550) (lf 8043483056850111528976)) (node (node (lf 981871590655615114) (lf 10067279894) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5436448841) (lf 8707809043382299934746) (lf 5436448841) (lf 5436448841)) (lf 17114808542) (lf 8855211858086892765208)) (node (node (lf 22542605918217) (lf 127557442535506) (lf 22542605918217) (lf 22542605918217)) (node (lf 16711885015) (lf 9224416963235979001894) (lf 16711885015) (lf 16711885015)) (lf 3195179) (lf 7527082316872943042590))) (node (node (node (lf 84122371432581) (lf 93467615510536) (lf 84122371432581) (lf 84122371432581)) (node (lf 1499303) (lf 78073111101454) (lf 1499303) (lf 1499303)) (node (lf 128658297356482) (lf 1062977063193772136) (lf 128658297356482) (lf 128658297356482)) (lf 3187075)) (node (node (lf 810733705035423876) (lf 8560199052099731406856) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1044949476249747592) (lf 909809595483504662) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8121131061) (lf 5829873772398985314328)) (node (node (lf 17044242358287) (lf 108862657576996) (lf 17044242358287) (lf 17044242358287)) (node (lf 1522266157846528083) (lf 7305658340891777351716) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3416479) (lf 7600896311467144855576)) (node (node (lf 1044928033423917192) (lf 5682272792713718054926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510733439179) (lf 7748542331546732412970) (lf 121510733439179) (lf 121510733439179)) (lf 3473723) (lf 7600959370658021179432))) (node (node (node (lf 13624270987) (lf 7748272096877392019464) (lf 13624270987) (lf 13624270987)) (node (lf 4094074925) (lf 891794097462362132) (lf 4094074925) (lf 4094074925)) (lf 136905372803301) (lf 878296495538143256)) (node (node (lf 100615985488007) (lf 82472901722126) (lf 100615985488007) (lf 100615985488007)) (node (lf 44535388921925) (lf 8707601877799440515098) (lf 44535388921925) (lf 44535388921925)) (lf 13872528070709319761976) (lf 6420178589958019465240)) (node (node (lf 24741763391493) (lf 11141021734) (lf 24741763391493) (lf 24741763391493)) (node (lf 121510330785941) (lf 90167336009764) (lf 121510330785941) (lf 121510330785941)) (lf 3490065) (lf 9150296715071022415900)) (node (node (lf 59926403964965) (lf 7748371179367729233934) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810525) (lf 9224434979833511772202) (lf 1810525) (lf 1810525)) (lf 3227975) (lf 7896107283534492270646))))) (node (node (node (node (node (lf 1106053) (lf 11408850977) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 747675608032788494) (lf 130303739125925) (lf 130303739125925)) (node (lf 8389369933) (lf 945864778902454340) (lf 8389369933) (lf 8389369933)) (lf 3457353)) (node (node (lf 1171471) (lf 666607516205088776) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 8707809040083765051412) (lf 4228309023) (lf 4228309023)) (lf 9150666052579048063144) (lf 927848736091652124)) (node (node (lf 963870386419859607) (lf 108861181181966) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 130306960629963) (lf 7305658335394219212826) (lf 130306960629963) (lf 130306960629963)) (lf 69827377979483) (lf 7526983234382605828120)) (node (node (lf 1315079681447600132) (lf 115460130095146) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1761367) (lf 891802893555384356) (lf 1761367) (lf 1761367)) (lf 3277079) (lf 7895981168451274506268))) (node (node (node (lf 11074183301) (lf 945837291111456788) (lf 11074183301) (lf 11074183301)) (node (lf 1433769) (lf 891790796243107854) (lf 1433769) (lf 1433769)) (node (lf 17114587355) (lf 137447141654596) (lf 17114587355) (lf 17114587355)) (lf 3490139)) (node (node (lf 113810124955783) (lf 7748371176069194350600) (lf 113810124955783) (lf 113810124955783)) (node (lf 1630279) (lf 738672809643114518) (lf 1630279) (lf 1630279)) (lf 139104127590573) (lf 8855121781696298680336)) (node (node (lf 1270064574955225115) (lf 129752305074196) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 114912858267791) (lf 84670180524058) (lf 114912858267791) (lf 114912858267791)) (lf 1144052309766652090) (lf 8043537104443686584344)) (node (node (lf 161631833489447) (lf 127556637229126) (lf 161631833489447) (lf 161631833489447)) (node (lf 14967038103) (lf 7453250308979743342630) (lf 14967038103) (lf 14967038103)) (lf 3326245) (lf 6420241643651337650206))) (node (node (node (lf 40133315338245) (lf 1126010965704917025) (lf 40133315338245) (lf 40133315338245)) (node (lf 64324987297813) (lf 909805197436993550) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827025) (lf 945866979804856394) (lf 1827025) (lf 1827025)) (lf 3342703)) (node (node (lf 114358941237384) (lf 945830694041976840) (lf 114358941237384) (lf 114358941237384)) (node (lf 40136939708425) (lf 909809593067536406) (lf 40136939708425) (lf 40136939708425)) (lf 111225898279995991999184976) (lf 6420178585559972954128)) (node (node (lf 10478020867438799962132) (lf 108861986488346) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16174948559) (lf 1044919783328120858) (lf 16174948559) (lf 16174948559)) (lf 3162371) (lf 7379481339386699038744)) (node (node (lf 10920940896786378424328) (lf 129757942218856) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16711885001) (lf 1044928579018194986) (lf 16711885001) (lf 16711885001)) (lf 3391789) (lf 7527109338470707314718))) (node (node (node (lf 110511187435657) (lf 127552476479496) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639541) (lf 738671707312914452) (lf 8120639541) (lf 8120639541)) (lf 1908967) (lf 3359103)) (node (node (lf 30238650343447) (lf 8560235080896750436360) (lf 30238650343447) (lf 30238650343447)) (node (lf 181424653697099) (lf 1044917584304865302) (lf 181424653697099) (lf 181424653697099)) (lf 17114652887) (lf 6862891440528599253016)) (node (node (lf 87421510402190) (lf 11006754852) (lf 87421510402190) (lf 87421510402190)) (node (lf 119861130453186) (lf 747687705881919524) (lf 119861130453186) (lf 119861130453186)) (lf 3383707) (lf 9371873814539030609944)) (node (node (lf 163831125229611) (lf 6051225688587089690638) (lf 163831125229611) (lf 163831125229611)) (node (lf 138003676356819) (lf 8560235099588448108586) (lf 138003676356819) (lf 138003676356819)) (lf 3408193) (lf 7527055302971760164908)))) (node (node (node (node (lf 1597575) (lf 14093533217) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 8707610878401625505806) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832853149) (lf 945866977925742660) (lf 14832853149) (lf 14832853149)) (lf 3244363)) (node (node (lf 43433863667727) (lf 6272568599774962565128) (lf 43433863667727) (lf 43433863667727)) (node (lf 499745) (lf 81371645984788) (lf 499745) (lf 499745)) (lf 15906726091) (lf 918841536971112478)) (node (node (lf 13745439023113) (lf 9530359822) (lf 13745439023113) (lf 13745439023113)) (node (lf 129757137707210) (lf 7748398207562563272730) (lf 129757137707210) (lf 129757137707210)) (lf 69827243499579) (lf 8043492068447412797464)) (node (node (lf 125906229502117) (lf 11409457194) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834326425623) (lf 8560199067492894195748) (lf 47834326425623) (lf 47834326425623)) (lf 3195163) (lf 7895990175650529263644))) (node (node (node (lf 11208302727) (lf 945840589646340122) (lf 11208302727) (lf 11208302727)) (node (lf 1417361) (lf 1062927584633323534) (lf 1417361) (lf 1417361)) (node (lf 14967038111) (lf 909835983762571334) (lf 14967038111) (lf 14967038111)) (lf 3473761)) (node (node (lf 7600842263877932630150) (lf 7748380183268449107976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 179225630408775) (lf 747680006079299606) (lf 179225630408775) (lf 179225630408775)) (lf 9298226494919463764140) (lf 6420169578360718196752)) (node (node (lf 120407194837147) (lf 84672461881366) (lf 120407194837147) (lf 120407194837147)) (node (lf 122609439662223) (lf 8560181047596826542106) (lf 122609439662223) (lf 122609439662223)) (lf 16980590812) (lf 6420241640352802766872)) (node (node (lf 819750800968704134) (lf 137452242026566) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5973401685) (lf 91266847637542) (lf 5973401685) (lf 5973401685)) (lf 3260711) (lf 7895981169550786134046))) (node (node (node (lf 40134926082057) (lf 137447141654561) (lf 40134926082057) (lf 40134926082057)) (node (lf 12148056213) (lf 945833994456023054) (lf 12148056213) (lf 12148056213)) (node (lf 122060556402896) (lf 1062960570116702282) (lf 122060556402896) (lf 122060556402896)) (lf 3506545)) (node (node (lf 86321931657349) (lf 7453376393276635529224) (lf 86321931657349) (lf 86321931657349)) (node (lf 128107132035271) (lf 1125982378402545686) (lf 128107132035271) (lf 128107132035271)) (lf 16175177961) (lf 7526983229984559317008)) (node (node (lf 121506572230805) (lf 129752707727386) (lf 121506572230805) (lf 121506572230805)) (node (lf 14027432081) (lf 1062934182240288794) (lf 14027432081) (lf 14027432081)) (lf 3252619) (lf 7895990173451506008088)) (node (node (lf 11342766217) (lf 15838593132) (lf 11342766217) (lf 11342766217)) (node (lf 51133398212635) (lf 7453376411968333201450) (lf 51133398212635) (lf 51133398212635)) (lf 3457327) (lf 7896107270340352737310))) (node (node (node (lf 7379382255801213173892) (lf 137448081276936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 94905178124558541550600218) (lf 747678906567671828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892519) (lf 3539327)) (node (node (lf 1252030385236410391) (lf 9224317867551502254088) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 120410416439435) (lf 6125057707475405668378) (lf 120410416439435) (lf 120410416439435)) (lf 139654621610198) (lf 7895909108658213191704)) (node (node (lf 122056462221454) (lf 11140628518) (lf 122056462221454) (lf 122056462221454)) (node (lf 64327135158293) (lf 7748398213060121411620) (lf 64327135158293) (lf 64327135158293)) (lf 3326217) (lf 6420178592157042720796)) (node (node (lf 837765199746654346) (lf 693632415322816526) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 138003407855771) (lf 9224317886243199926314) (lf 138003407855771) (lf 138003407855771)) (lf 3178821) (lf 7379508373079091216430)))) (node (node (node (node (lf 1409359877) (lf 901153) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 7305676343195658960910) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738461) (lf 1126010965704917060) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 1216014783430770703) (lf 6051225685288554807304) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1663171) (lf 7305604289999667413014) (lf 1663171) (lf 1663171)) (lf 15772246187) (lf 5829855753602429288464)) (node (node (lf 84122707067016) (lf 90169885884436) (lf 84122707067016) (lf 84122707067016)) (node (lf 61028197556295) (lf 765696606833295386) (lf 61028197556295) (lf 61028197556295)) (lf 139105067032763) (lf 9371657641756916432920)) (node (node (lf 1026915284316102788) (lf 14093533252) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14564384967) (lf 945846089083928612) (lf 14564384967) (lf 14564384967)) (lf 3375389) (lf 7600896313666168111132))) (node (node (node (lf 13355835527) (lf 1062940778772611105) (lf 13355835527) (lf 13355835527)) (node (lf 1974417) (lf 7453376396575170412558) (lf 1974417) (lf 1974417)) (node (lf 778273) (lf 9224317901636362715206) (lf 778273) (lf 778273)) (lf 3309929)) (node (node (lf 1187857) (lf 7748398197666958622728) (lf 1187857) (lf 1187857)) (node (lf 113812943986823) (lf 7305676347593705472022) (lf 113812943986823) (lf 113812943986823)) (lf 62129856700463) (lf 7600761199080276983824)) (node (node (lf 102815008776331) (lf 127553416003606) (lf 102815008776331) (lf 102815008776331)) (node (lf 999913480378695822) (lf 9224263834251578359834) (lf 999913480378695822) (lf 999913480378695822)) (lf 14093889002893577273406) (lf 7822194189957278826520)) (node (node (lf 1035927981531652230) (lf 13556891722) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8120901657) (lf 9224281855247157641254) (lf 8120901657) (lf 8120901657)) (lf 3457321) (lf 7600842271570151194654))) (node (node (node (lf 92918464454791) (lf 84671522357256) (lf 92918464454791) (lf 92918464454791)) (node (lf 34638307581975) (lf 1044913186661007374) (lf 34638307581975) (lf 34638307581975)) (node (lf 1925351) (lf 1062964968163213394) (lf 1925351) (lf 1925351)) (lf 3424633)) (node (node (lf 99516339626117) (lf 891787500795248648) (lf 99516339626117) (lf 99516339626117)) (node (lf 128107132035209) (lf 891795196973989910) (lf 128107132035209) (lf 128107132035209)) (lf 958547) (lf 9297870661063897497616)) (node (node (lf 14765236378) (lf 91270471270436) (lf 14765236378) (lf 14765236378)) (node (lf 5839167571) (lf 1125984577426194458) (lf 5839167571) (lf 5839167571)) (lf 3318163) (lf 9371729699350954491928)) (node (node (lf 15637749925) (lf 16778215534) (lf 15637749925) (lf 15637749925)) (node (lf 67626072694811) (lf 891806192090267690) (lf 67626072694811) (lf 67626072694811)) (lf 3506485) (lf 7379481348182792060968))) (node (node (node (lf 7379454317793767399556) (lf 639585918440816648) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 138001260044443) (lf 909808493555908628) (lf 138001260044443) (lf 138001260044443)) (lf 66527500509225) (lf 878287699444989976)) (node (node (lf 100615985504407) (lf 74774576218120) (lf 100615985504407) (lf 100615985504407)) (node (lf 8634058123378647646346) (lf 7453223280784909303834) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 139653413519542) (lf 9371648634557661675544)) (node (node (lf 270353) (lf 127554489745446) (lf 270353) (lf 270353)) (node (lf 102762089264516544363790356) (lf 891802890871013412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3375377) (lf 7822131141761518780444)) (node (node (lf 1053944579064422538) (lf 738668408778031118) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9224371956933029609626) (lf 9224416965435002257450) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342661) (lf 7896107279136445759534)))) (node (node (node (node (lf 4630683653) (lf 891790796242821134) (lf 4630683653) (lf 4630683653)) (node (lf 11745419407) (lf 8707628892800135020558) (lf 11745419407) (lf 11745419407)) (node (lf 6376087639) (lf 1126015363751493700) (lf 6376087639) (lf 6376087639)) (lf 3391829)) (node (node (lf 113810124972175) (lf 8559982879317617229832) (lf 113810124972175) (lf 113810124972175)) (node (lf 1459212463857270853) (lf 738672806824542230) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 62129722466349) (lf 7526956208386795044880)) (node (node (lf 1269787) (lf 108861583835156) (lf 1269787) (lf 1269787)) (node (lf 100949364644900102929465358) (lf 945840589646626842) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 138004481663163) (lf 7379454317788934766616)) (node (node (lf 30239724216359) (lf 950340) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430134471) (lf 1125990074984284196) (lf 14430134471) (lf 14430134471)) (lf 3178789) (lf 7379454321087469649950))) (node (node (node (lf 7305658333200028598407) (lf 108859033698337) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1523892) (lf 891790799330131982) (lf 1523892) (lf 1523892)) (node (lf 663585) (lf 1062958371093446726) (lf 663585) (lf 663585)) (lf 3211631)) (node (node (lf 9731956873) (lf 765686711228645384) (lf 9731956873) (lf 9731956873)) (node (lf 8486466154191170060422) (lf 8707628897198181531670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1648379043718479918) (lf 8855139796094808195088)) (node (node (lf 981886983952629915) (lf 137449020801046) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7583965257) (lf 945840591525789722) (lf 7583965257) (lf 7583965257)) (lf 1056895) (lf 9297933715856727310360)) (node (node (lf 57727112241189) (lf 129756465823826) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564384921) (lf 1062940778907402278) (lf 14564384921) (lf 14564384921)) (lf 3244331) (lf 7822230222052832739358))) (node (node (node (lf 92918464454789) (lf 9127362568) (lf 92918464454789) (lf 92918464454789)) (node (lf 1499287) (lf 1125977980356378638) (lf 1499287) (lf 1499287)) (node (lf 15906709733) (lf 127551134351464) (lf 15906709733) (lf 15906709733)) (lf 3219847)) (node (node (lf 954848893111279748) (lf 8707773004689676255240) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1044953874296258696) (lf 8560235088593331830806) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 66528305913909) (lf 6198808653873847435288)) (node (node (lf 34636696870927) (lf 111061680865316) (lf 34636696870927) (lf 34636696870927)) (node (lf 120410953392339) (lf 7453232293481722200100) (lf 120410953392339) (lf 120410953392339)) (lf 3449251) (lf 7896044216647034552344)) (node (node (lf 1400875) (lf 6051207674188580175886) (lf 1400875) (lf 1400875)) (node (lf 138003542139091) (lf 8560199070791429079082) (lf 138003542139091) (lf 138003542139091)) (lf 3506491) (lf 7822320299542938452008))) (node (node (node (lf 11476885643) (lf 8559928836122088685576) (lf 11476885643) (lf 11476885643)) (node (lf 4094009373) (lf 891794097865015316) (lf 4094009373) (lf 4094009373)) (lf 136904835899593) (lf 878297595049787416)) (node (node (lf 118208171532423) (lf 90169483231246) (lf 118208171532423) (lf 118208171532423)) (node (lf 51132458688581) (lf 738675008666370074) (lf 51132458688581) (lf 51132458688581)) (lf 16712016089) (lf 6641539518842936737816)) (node (node (lf 29140078338053) (lf 137450094542886) (lf 29140078338053) (lf 29140078338053)) (node (lf 990910679573217428) (lf 90167738662948) (lf 990910679573217428) (lf 990910679573217428)) (lf 3178773) (lf 9371657643955939688476)) (node (node (lf 1351112876580225060) (lf 8560027918612425900046) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 6241869909) (lf 93466273890346) (lf 6241869909) (lf 6241869909)) (lf 3260743) (lf 8855365006862502707272))))) (node (node (node (node (node (lf 1138821) (lf 557089) (lf 1138821) (lf 1138821)) (node (lf 15906218149) (lf 7305658328797149446158) (lf 15906218149) (lf 15906218149)) (node (lf 14832853205) (lf 108859033698372) (lf 14832853205) (lf 14832853205)) (lf 3539273)) (node (node (lf 25840603766799) (lf 7305577260705321746440) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341879) (lf 945837292990906388) (lf 8523341879) (lf 8523341879)) (lf 8855486620552901755048) (lf 963877533110681628)) (node (node (lf 963870386017198214) (lf 115458251046926) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 120960239378634) (lf 747682208323780634) (lf 120960239378634) (lf 120960239378634)) (lf 68727731871803) (lf 7600770210677578252312)) (node (node (lf 99517145063557) (lf 127554758180906) (lf 99517145063557) (lf 99517145063557)) (node (lf 48934106587159) (lf 891802893958037540) (lf 48934106587159) (lf 48934106587159)) (lf 3293463) (lf 8855211860285916020764))) (node (node (node (lf 90169886703749) (lf 81371645354004) (lf 90169886703749) (lf 90169886703749)) (node (lf 1433745) (lf 909805195021025294) (lf 1433745) (lf 1433745)) (node (lf 14967070879) (lf 137447141703748) (lf 14967070879) (lf 14967070879)) (lf 3318163)) (node (node (lf 113811198697607) (lf 738665113061720072) (lf 113811198697607) (lf 113811198697607)) (node (lf 47834058006599) (lf 738672810045767702) (lf 47834058006599) (lf 47834058006599)) (lf 9298240007368016167084) (lf 9297843639466133225488)) (node (node (lf 1270064576834289691) (lf 9933013012) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 122609439695047) (lf 1125984577425801242) (lf 122609439695047) (lf 122609439695047)) (lf 114852675792889672658288700) (lf 8855193843688383250456)) (node (node (lf 161631833538599) (lf 129755660517446) (lf 161631833538599) (lf 161631833538599)) (node (lf 14430036119) (lf 7748398214159633039398) (lf 14430036119) (lf 14430036119)) (lf 3162407) (lf 7379472335485979164702))) (node (node (node (lf 22541666230281) (lf 115457378861138) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363464596172608667668) (lf 909805197839646734) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1810649) (lf 9224317903835385970762) (lf 1810649) (lf 1810649)) (lf 3441009)) (node (node (lf 1220629) (lf 74774173220872) (lf 1220629) (lf 1220629)) (node (lf 57729259986953) (lf 945838390623371286) (lf 57729259986953) (lf 57729259986953)) (lf 13577380161132323242064) (lf 6641539514444890226704)) (node (node (lf 10478164982626875818004) (lf 111061009776666) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14027448465) (lf 1044919783730774042) (lf 14027448465) (lf 14027448465)) (lf 3195139) (lf 7527055291976643887128)) (node (node (lf 11342766245) (lf 15570157672) (lf 11342766245) (lf 11342766245)) (node (lf 14564270233) (lf 93465870893098) (lf 14564270233) (lf 14564270233)) (lf 3440941) (lf 7822257243650597011486))) (node (node (node (lf 110512261177481) (lf 129751499767816) (lf 110512261177481) (lf 110512261177481)) (node (lf 1531963) (lf 7748371182666264117268) (lf 1531963) (lf 1531963)) (lf 15638257863) (lf 3383707)) (node (node (lf 47830836387863) (lf 8707809033486695284744) (lf 47830836387863) (lf 47830836387863)) (node (lf 181425459003467) (lf 1062931982814380054) (lf 181425459003467) (lf 181425459003467)) (lf 17114652855) (lf 7379400274593406222360)) (node (node (lf 999886538786652302) (lf 11006804004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1744981) (lf 9224119724561060380708) (lf 1744981) (lf 1744981)) (lf 3178761) (lf 9372062965723380514840)) (node (node (lf 102815948431499) (lf 693632412504244238) (lf 102815948431499) (lf 102815948431499)) (node (lf 122610245066907) (lf 8707809052178392956970) (lf 122610245066907) (lf 122610245066907)) (lf 3440961) (lf 8043564137036567134252)))) (node (node (node (node (lf 1597579) (lf 14093918290) (lf 1597579) (lf 1597579)) (node (lf 61026049810471) (lf 747675611254013966) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832804045) (lf 1062960569982206020) (lf 14832804045) (lf 14832804045)) (lf 3260747)) (node (node (lf 1215997190170869775) (lf 675614715459846152) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 466977) (lf 6051225692985136201750) (lf 466977) (lf 466977)) (lf 15906726059) (lf 954870333990141982)) (node (node (lf 84628054252200188107194376) (lf 9530408974) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 129757137731789) (lf 8560054946807259938842) (lf 129757137731789) (lf 129757137731789)) (lf 8255135803) (lf 8855148807692109463576)) (node (node (lf 125905692565637) (lf 137450362978346) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311441748167) (lf 909817292064899108) (lf 119311441748167) (lf 119311441748167)) (lf 3244315) (lf 8855220867485170778140))) (node (node (node (lf 13355786375) (lf 945840592800858138) (lf 13355786375) (lf 13355786375)) (node (lf 1974445) (lf 78072708104206) (lf 1974445) (lf 1974445)) (node (lf 17114587343) (lf 909835984165224518) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 7600842271574581174410) (lf 765686708007419912) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 179226167279687) (lf 7453232285785140805654) (lf 179226167279687) (lf 179226167279687)) (lf 9298240007367613317292) (lf 6862891436130552741904)) (node (node (lf 102814874558603) (lf 90170020102166) (lf 102814874558603) (lf 102814874558603)) (node (lf 8191291231262545068174) (lf 8707755000186771390490) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139105000063196) (lf 6862963498122637312024)) (node (node (lf 1035927981531660455) (lf 115462277578826) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8120901719) (lf 91267250290726) (lf 8120901719) (lf 8120901719)) (lf 3309863) (lf 8043555122140730982430))) (node (node (node (lf 9740205152083120300036) (lf 78074452492296) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12148048020) (lf 945833994858676238) (lf 12148048020) (lf 12148048020)) (node (lf 1892581) (lf 111058459934794) (lf 1892581) (lf 1892581)) (lf 3539313)) (node (node (lf 99516339658901) (lf 7748524298456525225992) (lf 99516339658901) (lf 99516339658901)) (node (lf 128107668906183) (lf 7453376400973216923670) (lf 128107668906183) (lf 128107668906183)) (lf 16175177937) (lf 7822131135164449013776)) (node (node (lf 10537353364) (lf 10335666202) (lf 10537353364) (lf 10537353364)) (node (lf 14027399313) (lf 9224434971037418749978) (lf 14027399313) (lf 14027399313)) (lf 3260675) (lf 8043564126041450856472)) (node (node (lf 15637749927) (lf 15838642284) (lf 15637749927) (lf 15637749927)) (node (lf 52232909840411) (lf 7748524317148222898218) (lf 52232909840411) (lf 52232909840411)) (lf 3391797) (lf 8043681222930297585694))) (node (node (node (lf 7379454313395251101828) (lf 6051171642093026263048) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550758555) (lf 765693305077186580) (lf 12550758555) (lf 12550758555)) (lf 15503777959) (lf 878285499884830736)) (node (node (lf 1252047977422454807) (lf 1044909887723470856) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8634058124478226456770) (lf 6272631660065350516762) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 139654621610166) (lf 8043483061248158040088)) (node (node (lf 270367) (lf 108862791794726) (lf 270367) (lf 270367)) (node (lf 64327403610181) (lf 765702103988781092) (lf 64327403610181) (lf 64327403610181)) (lf 3211535) (lf 6641539521041959993372)) (node (node (lf 1053944579064430763) (lf 693632415725469710) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 138003407790235) (lf 8707908131370195288106) (lf 138003407790235) (lf 138003407790235)) (lf 3195205) (lf 7527172397661583638574)))) (node (node (node (node (lf 2483101701) (lf 950305) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 7453250295785603809294) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353181) (lf 1062964968028782660) (lf 16980353181) (lf 16980353181)) (lf 3457359)) (node (node (lf 87420906365067) (lf 693629113969360904) (lf 87420906365067) (lf 87420906365067)) (node (lf 1728707) (lf 693636813369327638) (lf 1728707) (lf 1728707)) (lf 1126029664986939562) (lf 6346364587667236257808)) (node (node (lf 118757524684948) (lf 91269397528596) (lf 118757524684948) (lf 118757524684948)) (node (lf 43435743043599) (lf 9224137733462011756570) (lf 43435743043599) (lf 43435743043599)) (lf 140204578791643) (lf 6420223625954293252120)) (node (node (lf 1026919682362613892) (lf 15570108484) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119311441649815) (lf 945846089486581796) (lf 119311441649815) (lf 119311441649815)) (lf 3391773) (lf 7896044218846057807900))) (node (node (node (lf 11208417415) (lf 115454224400417) (lf 11208417415) (lf 11208417415)) (node (lf 1080959579624636560) (lf 7748524301755060109326) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1056861) (lf 1044943972583931974) (lf 1056861) (lf 1056861)) (lf 3342697)) (node (node (lf 44531361898505) (lf 8560054936911655288840) (lf 44531361898505) (lf 44531361898505)) (node (lf 8486466157489772093634) (lf 7453250300183650320406) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 69826438094895) (lf 7822122127965194256400)) (node (node (lf 120409073901723) (lf 129752439291926) (lf 120409073901723) (lf 120409073901723)) (node (lf 999912930287337614) (lf 909811794506760218) (lf 999912930287337614) (lf 999912930287337614)) (lf 115457138711704186097745982) (lf 7895981166252251250712)) (node (node (lf 1384489) (lf 13556940874) (lf 1384489) (lf 1384489)) (node (lf 14564384981) (lf 8707908129171172032550) (lf 14564384981) (lf 14564384981)) (lf 3522857) (lf 7822203200455068467230))) (node (node (node (lf 110510650499207) (lf 90169080578056) (lf 110510650499207) (lf 110510650499207)) (node (lf 1396149973103861782) (lf 1062927584767868942) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 1892547) (lf 115456506445906) (lf 1892547) (lf 1892547)) (lf 3449251)) (node (node (lf 117108525670533) (lf 9224263824355973709832) (lf 117108525670533) (lf 117108525670533)) (node (lf 1044953874766045382) (lf 891795197376643094) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1007699) (lf 6420223621556246741008)) (node (node (lf 14765236372) (lf 93469494558756) (lf 14765236372) (lf 14765236372)) (node (lf 6107603027) (lf 6272640672762163413028) (lf 6107603027) (lf 6107603027)) (lf 3326211) (lf 7600878297068635340824)) (node (node (lf 128104447385737) (lf 16778215540) (lf 128104447385737) (lf 128104447385737)) (node (lf 67626072629275) (lf 891806192492920874) (lf 67626072629275) (lf 67626072629275)) (lf 3359031) (lf 7379508369780556333096))) (node (node (node (lf 10403045515) (lf 7305550239107557474312) (lf 10403045515) (lf 10403045515)) (node (lf 137451504222362) (lf 945837291111743508) (lf 137451504222362) (lf 137451504222362)) (lf 1621357445551554600) (lf 878288798956634136)) (node (node (lf 118208171548823) (lf 1125974681821544456) (lf 118208171548823) (lf 118208171548823)) (node (lf 8634058124478159274122) (lf 7748371185964799000602) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2039929) (lf 6198817661073102192664)) (node (node (lf 1351717) (lf 129753513033766) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400518164) (lf 909817289648930852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3440913) (lf 7895918118056491204636)) (node (node (lf 1417261) (lf 7305649321597894688782) (lf 1417261) (lf 1417261)) (node (lf 9224362949183415074970) (lf 1062942977930657834) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162439) (lf 8043681231726390607918)))) (node (node (node (node (lf 4630814725) (lf 1062927584633036814) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 765690009360875534) (lf 96218744414351) (lf 96218744414351)) (node (lf 6376087631) (lf 1126027458379579460) (lf 6376087631) (lf 6376087631)) (lf 3424597)) (node (node (lf 96217938911371) (lf 6125057697579801018376) (lf 96217938911371) (lf 96217938911371)) (node (lf 1459208065542299652) (lf 7453223278585886048278) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 68726792233005) (lf 7600743184681767469072)) (node (node (lf 50029859676187) (lf 111060607123476) (lf 50029859676187) (lf 50029859676187)) (node (lf 100949364644900102929432590) (lf 1044919782925172762) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144052860663447770) (lf 7600815246673852039192)) (node (node (lf 1324087980348211239) (lf 16778215492) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211661586583) (lf 1125990074984333348) (lf 118211661586583) (lf 118211661586583)) (lf 3195173) (lf 7527028273677414498334))) (node (node (node (lf 1122313) (lf 1126008766681628705) (lf 1122313) (lf 1122313)) (node (lf 1523894) (lf 7748542316153569624078) (lf 1523894) (lf 1523894)) (node (lf 106390194915959185433296928) (lf 108859436679238) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244399)) (node (node (lf 114908697059465) (lf 9224137723566407106568) (lf 114908697059465) (lf 114908697059465)) (node (lf 8486466157489704943750) (lf 765694407407386646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1648386740299874350) (lf 9371648630159615164432)) (node (node (lf 981886983818403978) (lf 90170288537626) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 7583965201) (lf 945840591928442906) (lf 7583965201) (lf 7583965201)) (lf 1056893) (lf 9371720692151699734552)) (node (node (lf 57727112241161) (lf 14093762642) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564368585) (lf 891806189405896746) (lf 14564368585) (lf 14564368585)) (lf 3260715) (lf 8043591150937750011934))) (node (node (node (lf 110510650499205) (lf 108860778528776) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282290327) (lf 1125977980356427790) (lf 12282290327) (lf 12282290327)) (node (lf 15638241445) (lf 1126027458379677800) (lf 15638241445) (lf 15638241445)) (lf 3416479)) (node (node (lf 954862087250813060) (lf 909801898902110216) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1044953874766045320) (lf 945838392502534166) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 68727329169461) (lf 6346382606463792283672)) (node (node (lf 34636696838159) (lf 115459727441956) (lf 34636696838159) (lf 34636696838159)) (node (lf 981902380739748034) (lf 7748380198661611896868) (lf 981902380739748034) (lf 981902380739748034)) (lf 3482023) (lf 8855274908481676066840)) (node (node (lf 32438747504683) (lf 675618013994729486) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510733439131) (lf 909820590599782442) (lf 121510733439131) (lf 121510733439131)) (lf 3522875) (lf 7896107275837910876200))) (node (node (node (lf 13624369291) (lf 8707502788712033533960) (lf 13624369291) (lf 13624369291)) (node (lf 8389107757) (lf 7748542319452104507412) (lf 8389107757) (lf 8389107757)) (lf 136904835899561) (lf 878304192119652376)) (node (node (lf 118209782210711) (lf 91268994875406) (lf 118209782210711) (lf 118209782210711)) (node (lf 59928551710789) (lf 738675009069023258) (lf 59928551710789) (lf 59928551710789)) (lf 16712007896) (lf 6715326495137909162008)) (node (node (lf 1315079681447624741) (lf 11409063978) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118761551708308) (lf 1125990074983940132) (lf 118761551708308) (lf 118761551708308)) (lf 3277077) (lf 6420241642551826022428)) (node (node (lf 1351139265865949220) (lf 738668411596603406) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 6241869853) (lf 1125993373519167530) (lf 6241869853) (lf 6241869853)) (lf 3293511) (lf 9529729038))))) (node (node (node (node (node (lf 1597573) (lf 1056836) (lf 1597573) (lf 1597573)) (node (lf 129753983303844) (lf 7453232281387094294542) (lf 129753983303844) (lf 129753983303844)) (node (lf 14832853197) (lf 108859436351556) (lf 14832853197) (lf 14832853197)) (lf 3162443)) (node (node (lf 43432789811215) (lf 7748299118475156291592) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341871) (lf 1044916484793237524) (lf 8523341871) (lf 8523341871)) (lf 9150634525732254580904) (lf 1080971123422527516)) (node (node (lf 963870386419851398) (lf 127552879132686) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 129756332400842) (lf 765696603612069914) (lf 129756332400842) (lf 129756332400842)) (lf 8523833435) (lf 7822131139562495524888)) (node (node (lf 125906229469349) (lf 129753781469226) (lf 125906229469349) (lf 125906229469349)) (node (lf 48934106488855) (lf 9224263839749136498724) (lf 48934106488855) (lf 48934106488855)) (lf 3326231) (lf 7379481341585722294300))) (node (node (node (lf 9597689991) (lf 738672804677034006) (lf 9597689991) (lf 9597689991)) (node (lf 1974447) (lf 945833992576860174) (lf 1974447) (lf 1974447)) (node (lf 14967038159) (lf 7748542346939895201862) (lf 14967038159) (lf 14967038159)) (lf 3375457)) (node (node (lf 6420178585566483398790) (lf 738665113464373256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1468220762757857351) (lf 9224110709665224228886) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 8855504637150434525356) (lf 9371630615761105649680)) (node (node (lf 87421711769739) (lf 9933062164) (lf 87421711769739) (lf 87421711769739)) (node (lf 113813078204559) (lf 7453376403172240179226) (lf 113813078204559) (lf 113813078204559)) (lf 114852675792886373586534460) (lf 9297915701458217795608)) (node (node (lf 100616656707719) (lf 13288456262) (lf 100616656707719) (lf 100616656707719)) (node (lf 8191327264458147414166) (lf 8707628905994274553894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211559) (lf 7527046288075924013086))) (node (node (node (lf 40133852274697) (lf 115456506216481) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950966136852) (lf 9224281842053018107918) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1810641) (lf 1044946171607187530) (lf 1810641) (lf 1810641)) (lf 3457393)) (node (node (lf 10182981059645284720644) (lf 74774575874056) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 57729259970569) (lf 1062931982679834646) (lf 57729259970569) (lf 57729259970569)) (lf 13577380161132323209296) (lf 6862900443329807499280)) (node (node (lf 10478164998020239958042) (lf 115459056353306) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14027432137) (lf 9224416956638909235226) (lf 14027432137) (lf 14027432137)) (lf 3219847) (lf 7600842268271616311320)) (node (node (lf 92919941079177) (lf 15570206824) (lf 92919941079177) (lf 92919941079177)) (node (lf 16711884953) (lf 93466273546282) (lf 16711884953) (lf 16711884953)) (lf 3457325) (lf 7600959365160463040542))) (node (node (node (lf 110512261243017) (lf 9127706632) (lf 110512261243017) (lf 110512261243017)) (node (lf 67623924883483) (lf 738671710131486740) (lf 67623924883483) (lf 67623924883483)) (lf 15638257831) (lf 3441023)) (node (node (lf 47832447000599) (lf 945830695921139720) (lf 47832447000599) (lf 47832447000599)) (node (lf 181425459019851) (lf 82471157612566) (lf 181425459019851) (lf 181425459019851)) (lf 17114521783) (lf 7526974227183351070744)) (node (node (lf 122056462254230) (lf 137449960325156) (lf 122056462254230) (lf 122056462254230)) (node (lf 64327135158341) (lf 765702101170208804) (lf 64327135158341) (lf 64327135158341)) (lf 3211529) (lf 6198817663272125448220)) (node (node (lf 129205167038635) (lf 7748326143371455447054) (lf 129205167038635) (lf 129205167038635)) (node (lf 138003407855819) (lf 945849387618811946) (lf 138003407855819) (lf 138003407855819)) (lf 3473729) (lf 8855355984270085161004)))) (node (node (node (node (lf 106661890015364) (lf 15570108449) (lf 106661890015364) (lf 106661890015364)) (node (lf 34637770743823) (lf 9224119712466432475150) (lf 34637770743823) (lf 34637770743823)) (node (lf 16980353237) (lf 111058056986692) (lf 16980353237) (lf 16980353237)) (lf 3293515)) (node (node (lf 1216014782356914191) (lf 7305586267904576503816) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11806492702015303909408) (lf 6272586621870053474326) (lf 11806492702015303909408) (lf 11806492702015303909408)) (lf 16846250187) (lf 927848737299611694)) (node (node (lf 84122774184073) (lf 137448483930126) (lf 84122774184073) (lf 84122774184073)) (node (lf 1695823) (lf 8707628899397204787226) (lf 1695823) (lf 1695823)) (lf 140204713140411) (lf 9150296712871999160344)) (node (node (lf 810742502202318980) (lf 13288128580) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14564384979) (lf 909817292467552292) (lf 14564384979) (lf 14564384979)) (lf 3277083) (lf 9371729701549977747484))) (node (node (node (lf 10134610055) (lf 90167335747617) (lf 10134610055) (lf 10134610055)) (node (lf 1384593) (lf 78073110757390) (lf 1384593) (lf 1384593)) (node (lf 14966972575) (lf 9224281872839343685702) (lf 14966972575) (lf 14966972575)) (lf 3178857)) (node (node (lf 7600842271574581174406) (lf 7305676339897124077576) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 179226167328839) (lf 8707610882799672016918) (lf 179226167328839) (lf 179226167328839)) (lf 69826572574799) (lf 7379400270195359711248)) (node (node (lf 120407060603019) (lf 91269531746326) (lf 120407060603019) (lf 120407060603019)) (node (lf 936862535504150670) (lf 891797395997245466) (lf 936862535504150670) (lf 936862535504150670)) (lf 16980476124) (lf 7527046284777389129752)) (node (node (lf 1035923583082487942) (lf 127556905664586) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973385289) (lf 1125991174495567910) (lf 5973385289) (lf 5973385289)) (lf 3326247) (lf 7379481342685233922078))) (node (node (node (lf 9740205152083657170948) (lf 81372987424776) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1499191) (lf 9224317870850037137422) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 1126010965705211978) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 117108525703317) (lf 8560181037701221892104) (lf 117108525703317) (lf 117108525703317)) (node (lf 119310502125705) (lf 8560181045397803286550) (lf 119310502125705) (lf 119310502125705)) (lf 16175145169) (lf 7895918111459421437968)) (node (node (lf 120956816408724) (lf 10335715354) (lf 120956816408724) (lf 120956816408724)) (node (lf 1728595) (lf 84670180868122) (lf 1728595) (lf 1728595)) (lf 3285391) (lf 8855220865286147522584)) (node (node (lf 128104447402121) (lf 137454792163436) (lf 128104447402121) (lf 128104447402121)) (node (lf 67626072694859) (lf 8560181056392919564330) (lf 67626072694859) (lf 67626072694859)) (lf 3424565) (lf 9150485867354883948574))) (node (node (node (lf 7379454317793297612932) (lf 6124958618387998687240) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16845856939) (lf 7748398204264028389396) (lf 16845856939) (lf 16845856939)) (lf 1908841) (lf 878287698908119056)) (node (node (lf 1252047979033067543) (lf 1044909888126124040) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8043708269824413548682) (lf 738675005847797786) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 139654621479094) (lf 8855139800492854706200)) (node (node (lf 270365) (lf 111061815083046) (lf 270365) (lf 270365)) (node (lf 64327672045637) (lf 765702104391434276) (lf 64327672045637) (lf 64327672045637)) (lf 3244303) (lf 7379409283991684235292)) (node (node (lf 1053937981860438154) (lf 6125057700878335901710) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8191345281055680184474) (lf 1044928579421143082) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227973) (lf 7600959373956556062766)))) (node (node (node (node (lf 4630585349) (lf 738668406630522894) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 7748398200965493506062) (lf 11745452199) (lf 11745452199)) (node (lf 9298154428528259072156) (lf 115456103563332) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3277139)) (node (node (lf 96216999387275) (lf 7305604282303086018568) (lf 96216999387275) (lf 96216999387275)) (node (lf 46734412161093) (lf 6125057705276382412822) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 6420151563962208682000)) (node (node (lf 118757524684936) (lf 93468420816916) (lf 118757524684936) (lf 118757524684936)) (node (lf 61028197556239) (lf 891797393312874522) (lf 61028197556239) (lf 61028197556239)) (lf 140204578791611) (lf 6715371531134182948888)) (node (node (lf 1026919682631049348) (lf 15838576708) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14967038163) (lf 9224317882944665042980) (lf 14967038163) (lf 14967038163)) (lf 3440925) (lf 8855274910680699322396))) (node (node (node (lf 13355901063) (lf 8657944644) (lf 13355901063) (lf 13355901063)) (node (lf 12550856885) (lf 8560181040999756775438) (lf 12550856885) (lf 12550856885)) (node (lf 761889) (lf 1044943972986585158) (lf 761889) (lf 761889)) (lf 3244397)) (node (node (lf 1225023081257508878) (lf 8707628889501600137224) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 7896134315035445444742) (lf 7748398205363540017174) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1648386740367253582) (lf 7895909104260166680592)) (node (node (lf 837756402579759242) (lf 10067230742) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5436465225) (lf 8560235090792355086362) (lf 5436465225) (lf 5436465225)) (lf 14093889002892771967038) (lf 8043555118842196099096)) (node (node (lf 31338833174565) (lf 137452510462026) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564384969) (lf 1044926380800540710) (lf 14564384969) (lf 14564384969)) (lf 3162411) (lf 7379508364282998194206))) (node (node (node (lf 110511187370119) (lf 91268592222216) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282290327) (lf 1062927585170522126) (lf 12282290327) (lf 12282290327)) (node (lf 1925315) (lf 1126015363751723090) (lf 1925315) (lf 1925315)) (lf 3473785)) (node (node (lf 117110136348821) (lf 7748542312855034740744) (lf 117110136348821) (lf 117110136348821)) (node (lf 972891882211819656) (lf 9224263832052555104278) (lf 972891882211819656) (lf 972891882211819656)) (lf 8121131093) (lf 7379481334988652527632)) (node (node (lf 1302559) (lf 11006410788) (lf 1302559) (lf 1302559)) (node (lf 6107619411) (lf 747687702660694052) (lf 6107619411) (lf 6107619411)) (lf 3350935) (lf 7379535382582227583000)) (node (node (lf 15637749897) (lf 8559955861018387841038) (lf 15637749897) (lf 15637749897)) (node (lf 104576584825608357357961242) (lf 9224263843047671382058) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359035) (lf 7527172394363048755240))) (node (node (node (lf 11476787339) (lf 7453124191697502322696) (lf 11476787339) (lf 11476787339)) (node (lf 4094124077) (lf 81371645640724) (lf 4094124077) (lf 4094124077)) (lf 1621361843598065704) (lf 878294296514854936)) (node (node (lf 118209782161559) (lf 81373390077966) (lf 118209782161559) (lf 118209782161559)) (node (lf 1679437) (lf 8560027925209495666714) (lf 1679437) (lf 1679437)) (lf 13872528070710125068344) (lf 6346391613663047041048)) (node (node (lf 29140078370853) (lf 11140972582) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311307530389) (lf 945846087204765732) (lf 119311307530389) (lf 119311307530389)) (lf 3457297) (lf 8855148809891132719132)) (node (node (lf 33538124898341) (lf 7453223274187839537166) (lf 33538124898341) (lf 33538124898341)) (node (lf 9224371956382669815962) (lf 1062942978333311018) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211591) (lf 9150485876150976970798)))) (node (node (node (node (lf 10000343173) (lf 1125977980355747854) (lf 10000343173) (lf 10000343173)) (node (lf 96218677297294) (lf 765690009763528718) (lf 96218677297294) (lf 96218677297294)) (node (lf 14967070935) (lf 129749754937412) (lf 14967070935) (lf 14967070935)) (lf 3490133)) (node (node (lf 113810124955787) (lf 738665110243147784) (lf 113810124955787) (lf 113810124955787)) (node (lf 1459212463588810756) (lf 8560027923010472411158) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1639378441600868428) (lf 7822104113566684741648)) (node (node (lf 50031738740763) (lf 115458653700116) (lf 50031738740763) (lf 50031738740763)) (node (lf 114912858300615) (lf 1062934181703090202) (lf 114912858300615) (lf 114912858300615)) (lf 1144052860663447738) (lf 7822176175558769311768)) (node (node (lf 1324087980348211239) (lf 111063962566726) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14430134423) (lf 765703200681836582) (lf 14430134423) (lf 14430134423)) (lf 3227941) (lf 7822176178857304195102))) (node (node (node (lf 13745036271621) (lf 1062960569982205985) (lf 13745036271621) (lf 13745036271621)) (node (lf 1482805) (lf 8560199055398266290190) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 1126008766681956422) (lf 1827037) (lf 1827037)) (lf 3285391)) (node (node (lf 14026940559) (lf 891787497708224520) (lf 14026940559) (lf 14026940559)) (node (lf 1646665) (lf 765694407810039830) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 6198817656675055681552)) (node (node (lf 981886983952621706) (lf 91269800181786) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14027448525) (lf 9224317877447106904090) (lf 14027448525) (lf 14027448525)) (lf 1056889) (lf 6641611576436974796824)) (node (node (lf 57727112224777) (lf 14093811794) (lf 57727112224777) (lf 57727112224777)) (node (lf 16711885013) (lf 909820588183814186) (lf 16711885013) (lf 16711885013)) (lf 3309867) (lf 7379517371482252951582))) (node (node (node (lf 110511187370117) (lf 111059801817096) (lf 110511187370117) (lf 110511187370117)) (node (lf 8120639543) (lf 693635714260353044) (lf 8120639543) (lf 8120639543)) (node (lf 15906676901) (lf 129750157607020) (lf 15906676901) (lf 15906676901)) (lf 3441021)) (node (node (lf 954862087519248516) (lf 909801899304763400) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1663051) (lf 945838392905187350) (lf 1663051) (lf 1663051)) (lf 17114800311) (lf 6420169582758764707864)) (node (node (lf 52228882882575) (lf 127554355527716) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661972979906) (lf 8560036937906308562980) (lf 117661972979906) (lf 117661972979906)) (lf 3514795) (lf 7600959361861928157208)) (node (node (lf 163830319906859) (lf 8559964868217642598414) (lf 163830319906859) (lf 163830319906859)) (node (lf 121510733373595) (lf 909820591002435626) (lf 121510733373595) (lf 121510733373595)) (lf 3350935) (lf 8043681228427855724584))) (node (node (node (lf 13624500363) (lf 6051198663690790535176) (lf 13624500363) (lf 13624500363)) (node (lf 4228341807) (lf 909808496374530068) (lf 4228341807) (lf 4228341807)) (lf 136904835670185) (lf 878288799225069596)) (node (node (lf 819742003801809030) (lf 93468018163726) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12249124504285802504260) (lf 9224110711864247484442) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 2056315) (lf 6862900447727854010392)) (node (node (lf 1315075283132653572) (lf 108863060230186) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 120960574963860) (lf 7453376408669798318116) (lf 120960574963860) (lf 120960574963860)) (lf 3211543) (lf 7379472334386467536924)) (node (node (lf 11611234469) (lf 738668411999256590) (lf 11611234469) (lf 11611234469)) (node (lf 6241820749) (lf 1125993373519216682) (lf 6241820749) (lf 6241820749)) (lf 3342663) (lf 10066599958))))))
set_option maxRecDepth 524288 in
private def p22317 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c08d814102ca1d7c36c86f504ee0544209841504521c0c38886f704fa100a13bc159007e00f400a8017016a0104021811b028205943af86d90a4e1bd406b870704521bdc118870d04ee0bfc381857f8826054a17fc3ff09360bfa2a3c2b3007509de01e803f0086038402086f50db2088c67182310e1a005433a80d704521bdc383827704fa1bfc09087110b1610542a3857f01da0e0c125852b06be144c287870b0e260d442588b928807100c24e82ff83fa0bfc2e4862d0c25149e01f8159028200f400a80410086046c0b2875f0df61b6437a822904621bdc38682790a82054c1fc84110826105438387030e22137424e81fd0a4e171c324866099f30a3c29b85e10cca198a675c3bd01b91d8e32d857e8ebf046c0708cf88eab1d0c044875e8ca32e5c1e88b908b9b1d4c04487628b8b1d04044875489ef1b7c04486e882cb03840418117088211141e2816502a61dba124c53f06ea186c2ac865109ed083e11482230f4a338c13c82490b9a173c2ac855b0bc61714147820f03f51636327858c88ff063c4ab41e988da11620a0c011007a005400b801302e602d4020803f008607a40708cfb02b205020a4c47f09f905060a081490dea100430e8913038a245230ec24b12ad129e24484a68803036448c414981c2045c67583a907820f141e383bb0f4a1f2c3e487cf04f6100429f81490b2a165c2ac855b0c5218741c2837299fb124422c4cfb823633e6041816299ef119c22c4ced88b61162675c117078a08a43cd4ce38f5e169c37c4cdd89a629c22dec58f0c7e16f264fc2370dfd16ae1718c9f03c1169e1e281168adb15b432d86088a9f11542358cea8713024c129c5830bf107a6020803f02b2169c0a080e10026005401e801104a607a466e85ab0a9e084c044807f071226ca66dcc6d0c11153e008803d002a004c07081410b4e010401f815919ba07a412981990106005c2d5821301120e242a7800f0076005c2a78209007e005423489b3092611640f981ef04ca04942c585470afe03ac12782390316255a2d5c0150026336c12784d119c208e22a7c293132107a6020803f02b2169c0a0811b01c205cc0418013002a00f40088cdd0a9e07a410989d3008200fc137823d049e338a2a7c0e10026005401e80110b5624a42a789668b57010401f85aa99bb245c4aa854f849632ac06c854b8782045a129c04102b2169c07080170792094c1e983d512fa152c03f89908a970664041803d0022152c679830f0a9e084c66e4ce7812616a42c1c64f0add153e67689bc8a9733b44d642538792010401f81590b4e066408d80e102e6020c00b803d0022152c16f83d10a9e160c00681e904262674248826f0a4608f42738363137907a60708013002a336c1278253047a07a40f281630f45160e020803f0332038401e80110b0616ae1378ce9047a08241278cda8b0733b44e0454f810233b44c1454b82b2004c00a854b1312274c137854f00fe08ec48e824b12b5153e0ac854b13a626242a7820919d1153e0ac854f008233722a7c03f0082004c00b8015061e022466d824f19ee33e403f891719ea25522a5c041007e004c00b80150426068466d85a90b56093c2a5854f0ade160c04980ed061e0c641c18cf7052633e4004807f19ce25fa67cccf312f933de48e895b19eb092c11c4cf38526124c17a438999ca0b9c13286090a8e15fc64480ea870b0e241c2843c99e30aac2fb85470c120b8a676c295001e33b401d4ce9892233a2677c29119db0e6c1b14ceb88d200ec00745d78cca175a674c26f03e5339e23482bc99bb024c2b7854b0b52068215ac2910569179e1278cdc8a6f14ec29b4435851e191c32485e684a709ec0fd85c30b8e15642ae85e30b3210d41294ce5824a163c2a7860d05cd189e21e86210cca189a671c0eb0b06153c2d581a284a70944129828e99c32594125892699bf327c17245a78b4e0104403c20b193616e40ef45a7808200fc0ac820b19b6094c12881730026005c13d85a7029216542ac85e3100e0a3a2d3c159007e01041058cdb049e0ff40d085a70a8e162c0928cdd84ca08f221ac4350291336e0ce80eb19b316ac66bc63f0b0532ee65d82aa8bfb18942fe4ca7994e0b9a66acccd03c515262a4800099a7082c0f14cd183420604667c59b0b49155e2ab85c0999b16fc2a9c0010aa3154c2a84ccb85ce332664f81e2998f155c2d74cc58b5e0abc661c5570bfd330632d856c997f0e7401b8106997b00840c94cbb8bfa18942d6460b8c9e182a65cc01d030516ee2dd817f0a96167a2d1c5570b4532de0c18cb58b3616da63fc00118fe060a2bdc6590af532ce014800e996308340ef4caf84260692656c2c1055532ae01180de8b3719642cd4ca985ca329e000860b194b193c2a44ca3803a05fa650c60f05cd327e2df860f8c4a183a64ec2fd05c9326e2a385a703413266019800e833f151c2d3819e992f151c2d38c87990e08f264ac31319270b9c1578c9198f21822647c2e50542323630385eb8cb217aa645c01b05413226127823c990f093c0d24c85805e003a641c1811903000463fc59b0cb2150a63ec027001d31ee17e82a098f3196c2fb4c778c9e16ea63ac39d06c531ce6348c71834a31be2dc8c6d8cb6169a635c313055d31a610681e298cf08340d24c6588d613b2263c33b08e2131a631c2b105a9) (ReplayFast.packedGroup 6 0x18942b84617803e32ca309c2c10bea17ac14d4603837a068a2fbc02b001d17c615785e598f216e22f1c5cf0bf1175665d81a48b9f193c31e45cd98da17b22e4c3d505cd171e0d28551800215442d645c5871616d22e1c01f049917061c185b5855e16ce00085f70cb615122d7c65b0c75169e18782e68b3333140d2459599be07822c9c24b195515be0ac807381260004652856e80e301cc00180708b1703540aa44c98a8211c42644589888a05522bcc4bb05c60b6e307864085b30b6422482da8aef007c0a74575868e101c225456581ee0eec08a4563803e003a2b0c14303450ece12b823887530ea414f410d876604322afc64b0c5a15e22aec35b0271156e24984588ab30a4463a4435886a13222a7c26703c1151e03a8c988a4f117427bc46308b112b632485b2821b05c408680b90b1219542ba44a98abe187a23fc6650ba90f0e03c83c2883715742bb40998132003a20cc07f001d097e12f824684f309e40c043ef80ee31f21e1c031001d0eb614e83a984f205fa1c2c55d0c8d0dce256844f09510cb6324860285ff180432a864485d715842da42e983aa064a15ec07d001d0ace15682b1853e0a1e2f585f4850b0cf4264427d803a0a842f985a3030509ee66781a284f31684131c6250be1097e2e786550cbd0926136823c841f09c411e41fd80ea04fa0afc0010c2e18fc2a6415d82c204e20a4c6590ac9050e2d78cc3055905061ce808481d301d400740b5881604bc0a94087826605a2042c291057901064be820b12d500fe096800e80770a140a08043007e010405a81730106004c00b8015007a004401d81430dea1c6c04280870e2a1c740a4867701c205740a2871f02be11141db872101d20bfc38b872302a604bc00781a90a8d057e38f834102be09ec39182ff0e4105762a082270e490526110847e828703840b980830226045c2d380cd019e0ea42208449078e0eec3cd87d50fb61f843ee808709b614fc13182ff0fb209243ef83ff09ee1f5a01dc2850282010c01f80b50026005c00a803d041e00ec380808504461d0a01dc011007a005400b8013016a00fc0218141050a083c070815d028605242208445076e0f0c1de8223010a03840b98083056619ec3a587510e9203a429f838505fe00ec3a6414984460214070817301060acc143874b028a05243a441a7887a09f41ba41498682057c3a682ff0a7e05243a84143844605cc04182b3034e110422283b707860ef4384870f0e0e14fc17f81430e1500ee01d812f05d60fba0a1c34102a604bc0a18332834f0d04143870902921c3c29f81450e0e0bfc0af870a828b10440a2403b8286003c0d3803a82bb00f400a8017002602d401f804302820a14107825f044605720afc40b0801057604280e102e60acc39f834102ba0ea422283b707860ef43a587510e9214fc13184db05fe09243a683ff05d21d120aec341010a057c0ae8173010605243a8853f050e1d2c13c81fd089509e620584110e9a0bfc3a441fd875a098c29f842d0ea608a4118872b0e9e09e414785e10bc617942b185590ab6198c2e186530a6e07f426084f8850f0d0421382b10665097e008803d002a005c00980b5007e010c0a08285041e088c37d80e102e6020c1598ce3050e097c1d48445076e0f0c1de87090e1e1c1c29f826309b60bfc124870b02a20ffc097832d0e050a1e675825f8df6097c387853f068209ec384828706e6112a143c419085a1c4c14382630a7e08a411886f70e1a09e42588cf884f70d0415882d6841f03840b98113022e169c06680cf0752111422483c70776083c042822302e609ec3f887f30fd61fdc26d82630a7e092417f83ff0fea1fb4174c2e906090fbe1af83ee841f038408b83c70226033c06685a70f921edc3e784db04c614fc10744018842112a159c40108350a161428013002e2462142c285056513de1748330880302240438ce2856700441598013002e1002196c34702861084174832c88371c1404287468807082c0ce43fd898212ea1fdc5c119860aaa1d5c20b03410e1637e80850e810ace01e80e1022e0f04089801101be0a1600b80150c3909ee13d8089010e1eba13dc7c7010a1fba12fc3c30291050e14882b3001d05061d580e1008600fc02080b502e6020c0098017007a00440b1816b087e1104212842b085e10c40a08127025208ec0a187290e461c8429d82ff0e3e051606b81548287038404182230eaa05242a784ea82830384041816b086210ac212843f08320eac0a0803f008202d40b9801302861b6c39487230e4214ec1fe81450b2616542b185590c4218a41c283d709fe140c295872682870384041816b086211041d58043007e050c29d840302921d820a1c015002600fc02180e102820eac1fd81430106058c0b5842b084a004c00b813d001a2464009801519c2092c1b181fb89a625720a1c08302d610c42178441083205cc11482230eaa173427b8149083609ec0a185930b2a16642b185590aba198c2f185c703f6097c11b85c484bf0a1429b828f0422097c3a8441b8e56022439844038a7614fc3b243fb8022005c00984010757020c01e83aa87f3156c32943ab81c2045c220816a85ff0fec17f437387f2102c208870b0e0e0bfe20d83ab06a210f41b9827d8c52197430d427787aa33920b2c41102a505060ac803f007a005400b80b50082)) (q (ReplayFast.packedGroup 6 0x1dba08cc0d1078204626dec211097536ee0958db98816054a07ec0fd0856059a6bac4931ae915b618b82130ad936de15d8341010932de65b81e09b6b05640754db385620aa23a4c74903c50cfe179833f05e936c62f0859c9adb005c6b64daf862e329a6d6c61105cd36ae1368c8a82bb00140ae4d31862634c46354d59867e34fc1b18d5906c136a60198327015102be28b8538815b02b400480ae9b4f04dc6d2c40b02a9368e168802d0571368611580689b3f0c542da4d9d80de01a41db834d089532b618c8cac9b3710c40b54d998052041a6cbc16302d20e6421283629b2b0ef41da82ba9b2710fc22383309a9b35340424d9180f20c9c1784d8f88d611626c6c4210665362e2188168835f000c0c281ae9b1307bc0028009035e11340c94d8788ba118c67e4d85887e0c326c1c4931aea175c15c80851acf107c6b34d81841207ba6bfc493044607ba6bec41302a935ee20881549af307242338193000606c26bbc039010935d603f82f086170cfc19843078616111c183470980421c226b9c4ed09e635c61dc84fc9adf10b429c456b8ad617ca6b6c2c3053933ae2368cea9ad7042c0274d6987ce0d8a681c1cf1a05359e1db85749acb0c5c1734d63880e0c126b0c22903dd357e07e8d5d885605aa2b6c2e70ada024a691c4931a45356e1b8829e8b0f03c415785870bfd35661da8d57884e112a6aac3e705e5354e17e82e29a5b109409a8166875300741d440c3818608946964d51873e0d7a6a7c0f30229353605780ab085603f403a81669a97124c11581ee9a930f1c08c4d47876e0f140824d45803e05526a1c3c709f935061f383609a7f101c20683608c9f33043b180930c9e03c2676c48919d934f610081ee9a770bdc18782f084f3007413c829e9a730c9c17a4d3799ae03aa69ac49104e607c2699c26703c534c61ea864699030054640465f80ea197a685c4911a1534be03d813e8fcf07e431f47e387aa099c66544b18fc612c43f34d1b8032346a696c07703dd34ae00e829c9a530074693c2bf053d34961b3829e98eb009c63a47498e92024a691c07f03e1348603f81f29a3f0c5467847fb89820c4c3fd4cc999920b8a68ec1bb0341346e1218180875b00741d64635998e18d268cc24f1a2f08fc11c47458e8a0b8a68ac48d08b1344e0ac80929a2306ec0d14d0f842606822b1c02d0ac5343665085be9a1701ec13981f29a1315440d14d07862633c2682c1c71a0700ac0d74d0185820a7414382aa99ff117c22c4cfb801200140618cf9845e01ba1f9c40507e533ce03c800e99d700e40d94ce7877a0ed415a4ce587d60d82671c5b30555337e15f848498e708ec11c8265049e31ca667c31305c5330e084806e99570bf41508ca585ca0d941e48360993333340f04c8b849608ea2efc3830bb70d941af43d784d20f5c2ef85da98fb0fac1b1471383ea1c4a63ac29501d131c60b380b094d7148c28f84090a5d21fe66681de8fef0bf44b547f5800217ac63d47ef88ce1fba313c62707ad1fce12781a28fe30b0c44d47ef839206ba3f6c60b05c9196600d871f0cb11fae00d837118f51f8610682110fc227d40188b588fc300e401989ee8e8b1d1430847df85c6126c25d47dd802e22723ebc39d02820aec1a087d68fb7005c2a447d98412078a3ebc2bb06c60b341f147d58faa005c0098a628fab227c00d887e8f9f14bc28e47c9823e024a3e3c2650a451d9638f82a08ec30de41b0462f857e18ba3afc3c907060d8a1f1c3db07c6112a3aac01914d51d46009854c8e9b130423a47498ae216fa3a2c55703bd19560dc86548e8308440ef42a786260a9a39fc0150aa51cc61e482e68e53082c0d2472798e2077a392ccb503bd1c8e0878721803e01ba38fc5eb00011c761e482e48e37082c0ef4717858a0ab2389c1b503251c3e16388968e13071c0c746fd8216004c33bc0ef0ccb335c2a6466380261552330c41502a9196e4448017153518be31782b88cb30bf41b48c8a8cab00540bf464f8706192618780848c7f15240008c770b3618de0f0818304ca17a22ddc1b3036208240da85bb03bd18c60ef81b5041206ba317c30f05c518b6138823a8c4b01d464246238a8a31e415645e9847e08ea29fc315055d14f61c2843c89f314fc27c414782de051a299c53b0a6514d629d8534817305cc05c40b782e602da261c5410985149629e8524898b150426245dd8bd217722efc62d0c4515562ef85548b0f177c2c3456b8bbe15aa2c8c6250b21161631285848ad318942b446158c9218522e5c6490b95180632a86008b1f18fc2c7457d8c7e15f2315c64f0c6d178632d86308acf196c2b345438cb218ba21ec62b087900062a180008aab155400045458a8a0002264c33b09910a162a08284828300dc0a042f185260bc21afc29506bd0d7614a835c898f150426342bb85220aea15bc291056d0ae614882b886c30a541b04363852a0d8a176c29305d90bd614982f485df0a4c17742f385260bca2ebc07f19e516c632a85b0851f0a3c13485d70bc1197e0b080a883fb05840fe4335842608445d0432f866a110c197465d82b21eca329cc790b39192e03d826d03e5191e64882e68a9b1534000421d843a00c40d9463d837605f231dc2b1055518a600e829e8ab70a4c2ad4621858a158230fc2c10535187612783830b31186e67381a48ae3) (q (ReplayFast.packedGroup 6 0x3b7e0fc89889dbb134c4e84d81837219546c081a09db701f449e4bf1814604fa2a0c45d17e1034e0698d7c850f006c143453d82e614f221ac54108691f5e01b87d688ff0a4c23f4d55891e35523f7c45d0fdd0876235821c99fb0a5467e42cf88d20b3a715c4911c553a0e03e8e8285eb01f417a42cd88ca0b326f0c4651bc10dfe234837e9db30a4c0198cf29daf083452c441985261062006c00d19f93b5618682ee835f06ec0bf4191832206bc0c94df388ce073c6f945638522158a222c117088a054a75fc07703e11fbe003800b0fdd359e03c83270066359a1e1c2930785337e75f8cde87fb0ff42f182aa9da712246c74cdf98f231b41558cdf03413a0e2478e8285eb123c17a4dff847e37fa768c15904263922767c4d317e10ac616082b11c1d3b362358cfc89870b040dd8560890f0ed4278433b82da05c407542ff86760b2417f84c2846308c42434ecb849e3aaa736c3d1062639b2764c4630ab53b1e1e98c2e9d8b0c5c7144c9b99361512761c3d105cd337e0da8cde9d83082c5254ebf897e12ea75ec551195d3aee2f68eb998da32ba75bc5510e51193e0ac864e9d6b005c2a94eb382b204920bfc27b02fd1286250817e9d63134c5ef4eaf841a3a3a756c4290a710a762f9861105393aae0ac8ea99d5215326b3c2b91ace02121c9c159072615326b7cd6f09d53aa666b80f09c3b006c70e4ea789aa2bfa389c20d0aa616b42df87129acf0c9c6b38d909ad7134c486456b80360b1c0de8dd70ad635aa752c4d315153a8e106871383be1c4c0d04ea189aa2e6a5f5c2671d390a7617e829c8fdf1fbc0e48221032518be206835c853b18bc14e4ae197d613445f44adf95c2134456f4e9f862e3a3274ecccd18d13a6e5e8845b179d30de5c2845d186d3a661b48dd70cc617ca74bc1bb0655024e10980929d2b0dc47094e93857e0d9414f4e9184221d22318ce870c613a3e0fc81de991b354c6468c7a8c030dc453745978c02165a746c2110add3a1e17e8e869d1708440f14e8987360212195c5511a1d0c8e195832308953a1e131860f0c5e34aa324c55502be18441c1864905cd3a162698b4a9d070fb41794e8189a62c4a73fc4d3148915e618b85789cfb07e473dc21110fd0e4e2c78124859f0e4c16782ba9cf306f40d04a7789a629da64ec3d1193939de7188af49c5f38bc5c44e7585fa39ce00d83710ec939c618a8ca69cdf13f42754e6d8c8e385a649c315192539ae1c1853e9cd30c542b74e0f8582383a5fbcbf708be2dba733c01d12b539964ab845f132d398e22d89c69cc310bc0b34e5f8632258a72ec01b1225396e26989c69cb3134c4934e57802e218a72ac15901e1394e4cb801b124539464ce801b125129c61b48a709c9f0da41b389269c9b25cc22d89749c970bac3264a7186ce29c2724c3890555391e18c8e45842615ba721c01d00362982720c319042205643a442f587da0bd265bc1f9196d18c60fc85a10b7e18c4651471b8aa616fc38d4e3f863216d271ec1f90e3538ee27a84769c7306ec22785a10b5a05fc6c08d1c8b3f093c08480ee8943167c25043c5869e0f1271bc4d311a538d62698b849c67004c1618d5a850f0b0c1b482869c63134c57e4e2f89a62e3a716c2c3055538ae13781f094ff134c53f4e2987a2329a713c4d3154938962698b6e9c470e2c3114e21822601a26e8c4bb1ba2347270fc4d11831087612c821c9c3b042c1638dd70ad6013a70dc0150032220a70cc25909e1385e1c582ae9c2b134c6034e138e3e375a3f6c7ed0bdd057e1e8815f06b116ee12c85ba850f0a7c1438e0e9c230b042cd85eb0a86328c262849b08e9383e1c582ac9c1b28bc2698a26878b27fc26989f88227044c08a83c500d90dee1da837a9c1710841f94e09837606e443d441f85ea0bc420f840707e1381e1dd81169c0b0b1c0df82789c070ed41c04e0184b206b26ffc1b5030118ae22383328b3f18ac2cf4dfd870613c26fdc25b041d37e62268df88a27144c2954df9871a36541af4d5785ea0cfc6ab4df7887e11041c04df5888e11241c04df3805606c26f8c35f06c610141c0447b88f613c26f7c259047137b61068d1c872b0bd419f842d06650b3601b82cd072a0aea206c405081a0bca6f5c2c1055937a61c8835e9bcf09bc11d4d8183ea36026aac3e71aaa35666ac82f49bcb10142254de38e620d8a6f0c02d05a20aea38ec60b0e3a0d8a654c3d11951377e136823a86ff0e9401b82ba86fb0dfc222837c9bbb093c2784d679ace0bd22a5c0d90a96037a639c20d18e514f62a0853c886b05cc21a47d788ca1f5a6a6c0331a9935fe03f8d7e9a9701fc6a540c38456030a6e2c48d1b8936a603c8da89aab123c6aa4d7988ba35e2697c26d1a5d157e249855e9bb70efc27e4da388ca368a69ac07b1a6934862498d208b1710442c54dd9882a14b26ebc017058e0a7a6eac193000a07c22afc07f05e507a614881e8898b0b0469543f78632084c2cc40b7867a02dc2af84c487eb0fdc21f83f49ba7084c65784bd1ba3173c2d44dcf84b608e26e6ca3714a20c4c51f4dcb8a32108c29c4d7788d235da6e4c46b09e1371e2318cec886b0cf421a453d867a14f41424dc5840607b26e1c31704221d1223fc48f08b1095623f82549b83096411e4dbf9146134c453445588aa009c074476f82de05cc0b686a900c6) (ReplayFast.packedGroup 6 0x7be0b6817102e61a4c119870d00ca368437b8db902a61c2c20984150e060dcc170849b107d0796095880301fa01dc03d815182d2053e21f81528257200c07e807700f601fc05a817102de05cc0b686d90d22362c0b482330de610fc2218425085e1bbc37686e9095e210417083050dcd03f605a817102de05cc0958691017603f40b7817102e602d409586910ce605440f288031abe07bc0b58029001e01740b7817102e61a440a78345044a352c198414f82de05c437286eb029e1ba20f7c17102de10fc2128431085e04f437485d704e614b4281881f10860c5c42540fd83ca03f40b7817102e602d40958691100607bc6c5816904661bcc21786ef0dd207ce257881283df05bc0b886eb02e61a44339802701360fbc374805d0dca053e15b8f0c8257053c09581e502a610fc05d8168829f079409588030252053a095c15103ca02d4401817102e619b40f9824502561a84135880303ca02d40b881730cda07cc122812b01fa0c2400f8577082207ba184c0b502e205cc40181e50cda07cc122800e825704ac2058577001d09ae0b881730d2a34d40948dd90d32348c35283070a0a1a6c24e8848848b05c40b9802d0052009c0b1816b1b3634d4094812b085e1a9c34c8d230d421a74285883d10860c4c42541f382a2079405a88031b7609147858027005205c40b981f30d4109160b881731b761a8400f8d45044205346be84151a1608b4094869b0d4a1a8c2e9869883e70a2c144843302e205cc0b18d9b023604a435386990a1609ac100853282a3200c2468151108e07ca100c5dd0cd507be1ae88210d3d0546401820102a107ae0b2801f01b90546401848d03ca02d40f7817102de05cc11282190cda1a44094816302d2185c21f815083cb02d4401817102e605b434981e5091a12a20f2c171016a05bc0b686d903d602d40b6817102e61a4c0f281e784561bda0f2c0b503ca05b40b881e702e61a4c40181f506e9079e05a816d02e21c440b786d902e61a4c401849303ce1bdc1228703093a2042123c03f02c909161a584130611053e112814e83cb05c40b680b5100605cc34981e5029d07ae20a852e83cb05cc0b68171044a1a4a0a7c22b03d502d6401814f078e05bc0b9816d048e02d435480cd048a079411d45d3893214144244245829e05cc1e3816d02de02d435480cd003e09142e8c1d1031d09160b9816d029e0f1c360816f0d520334362810f049e20040bd86650ffd048e1e88122816b02d4119806300c2053c1e3816f02da08ec066876f0ece1ddc115822508e207b4229844f090a203a05ac23300c6018403d807f029e0f1c00f80c5051a0a2c0b7816d007a079413780b5046e1dbc3b387770ed209143b640b582da0334067818f016a054c20983610ba2200432887b702ee1e7c3ce85d30f411ede3dd87bd0ba61ee2328c7a90f4e1eb42e9c297163117463db87a50f3619443e642479006053c1e3817302da091c22b8671095308ac1bac22503dd091e4018839029e0f1c00f80c5087210dc146828b02de05cc0b6800f00ae014435486c9019a033c36286cd1b121b4c26e82470ba612a41ba82970afe1b2a122c17708e209140e184ad0ba120e60a783c7003e05bc0b9816d1072003c02886a904da033411d483988ae192a1e3c10f078e058c0b5842500f609b411d80cd02790f1e087802700ee0f1c05d8219015610bc7888166878f007c22b83ee829f15940a78d4f01e611041e3816b02ce20e4788c0770c9709b43258847844207c241cc453092214e4275414f8aca05bc0b6814f0782045401488390832211c0308d7b0cfe1dd43b7876707de08cc3bb84711e2237844074f1182da05bc40482a5065e1dc2786c2a51011211e0b7817302da19c4354800f08223c3241cc6f1082235120a7c56502e605b40a78059106b2094366482382e605b4209840b0d961b443b9c29706a220d20a7c16f02e605b441c86cd0ee61a34028800f00f6053c41148398aca20961af8820829f15940a7840b06b9208e7888821904220d44118371108d2086412882106d620e2412c36706d22092788c16f02da05343b9465182ee1942787c1ff03a2064a786c07b029d3c2e1148da09e1308ac0c94f07845608bc0c746658cca0cea782c4e70ef53c0e11b836306c2035c09d813d00ea357a780cd7b02751bc60b8816f02e605b436c80590d51140e0b8816f0dda1bc428186f29dff007477ec2c119c538ae10681a099d338ac1108ce89df715a4131804f053e042477cc36501b93bde06c816501b93bd6132823a9de7119422c46fd8dfa1d44127857d047208fc7744ef1880a108c2254cd1802a06e466842d38182075c16980709ddf034408a4b1996320f4e77783d107a6304a777cc1b07aa302a58ccb2516360f3c58c46518ca22bfc57a83cf15e5194632883d507a62e22701ce0306c1355e1cb8362881b10346ab4eed80fe124c0f74d9988be129208cc25b09e5040e6a8839f04b6373c6cc811902050fd677683f48323085c0c845d984b211ac2794385870a1762776c3f1080e35d20c8c1c5032139860538e610155362620a8152832307fc6c48453089e06420d5c03504ae06aa775c26d00f607aa6c4c1ff042e3622774c10b0026031a773c4531ab335641794d57876a355a772c2c519c518061b386009dc70f4c1c94a5d89aa2972770c4d314b1)))) (q (q (ReplayFast.packedGroup 6 0x1940b6816f007e014401386f102e61aa433f805500ae199c01f816f02da1dac02981730d5201843b3876f016a10ec21c828d051210cc01e805b0cae13e43bc805f0c0a0bac0e0820d0a6e137c3bd405f85920a94270877480b712b419681c10592083415285371e0a1dd202bc16d02de00fc0298051004e1bc43b781730d5201843b38439051a0fe402d877100ae1dec26f877908e613e202dc16f02da19fc0b980990d51015e1fc803f02de05b43b5805302e61aa4030876700a21dbc041843b08720a341448433096a14dc3348615063a0a943ba805f09c213e43bc405581321dc2028c053007e02d40b7817302da00f402886a90ede018411987670eee11c4112876b00aa16c432284c704221ff202ac28d0382082c3fe405180a600fc05a843705160a24219816f02e603cc6af816b1b36058c22084250236353c00f805700a603cc0b1816b0882353c00f8d5f085e01546cd803f016a05bc0b9808700a208cc1158067044a033402d86830f121e0400781dd02661e4a02dc2a500b5033634287830f16003c0ee81330f29016e0b7881b1076016c257878e810f014c079816b1abe10bc02a803f02de05cc35b8f0d0d65015e043866f0d6e1abc35e86b900ae003c09986ad0a161ab411d8eef07ae0d4435a408780a2018c1158681044a1dfc007878703ba04cc3c840678d761a1c028822b001e08943c281330f1a07743cb406588de11cc6a1877880bf11cc270877880b7084441d4055805a11a4042405382e200fc0b7816d0db2014c02a8d9b02d610bc0b781710dd21bcc0b98691046607cc3774055807e05bc0b881730d22015411586dc80ab00a40b8816f007e19cc0b686d9016a014c02a800f02e61a4402d80650db608cc37782250dbe07743718087086210bc11b86f30dd21b8478384af02ee20ba02dc02902e205bc01f80b500a601540b98cf90d2101560b7817102e61a440ed828d007a008402d805d04661b6c37286ef08e208ac36e8121099219343fe82eb03820664105821f0dbd014e01f816f02e205cc05d8690807f033401f80b5087205c401e80671b7608dc067822f0456089405d82331abe054408d812700be014c014805502d6366c21f842f02aa035c12580fd024204a40ee87570e321d643ad875d08e212cc15282fe825310e40b887150e861d1c3a5874f0ea611c415284af05fd03f621b828b051210cc0b887370e5a1cd4399873d06a2142c1eb405f807e019c06782330176089411580cd016a05c4010801f1a8a35f421f841502d60dcc12b805e819f03f4066803f1b7605c40b986a1016a076c11b828b051210cc067822300d200ac013821e819f1a6406786971e1600a4013816b1b36058c21786a702361a7428584b50a6a080413440fd8042170a033c0cd007e03f411d405f80ce1cac397873b02f61ce2029c05300be0894111806881fb04a407e405f80be003a067c6970d2a077434c40cd807e033406781290475033606685891a9d033e01f80f3029e059a033c1211021017e33c81dd0cf5014e33e800e807f05cc0b6817100be1a4c0f380cf004205cc0b6817100be1a4c33a8067016a04b4029803f0dfe088c095412d83ea033c01080b502e605b40b8805f0d26063c11286f903ba327a067c17302da05c402f8693016a08ac112822f04661bdc37c86f50e1a04840ee86ff019e007c02e8d45100a35f438084110e060a5c38340cf80ce05cc0b6817100be1a4c33a803d007e01543808237038605dc37d405f80ce017c00f814b019a033c0e58051047604b409741cb8396017c06780cd02e605b436286cd0da6137440a41cb80be0334033814b0c5a14aa0e1c28d08e2132472581c2825f07ac007829306960c1202fcd7b025e017c03181550aca104c205835d045605b43d587a50f4e1eb43b987a882f712640f7412f80be018c0288067016a05b40aa8d7d082220140f5812d044a07940bd82970395017e12f856500ce05cc0b682450d92017c097424582da05cc36781551b4a1044366835d104504be0b681730aca1b3c122812f0da2055420886cd06ba0d44405425f82da05cc2b28029022a0f0441a424582e605b4338800e83d705b402c8063100a07ac12282970d16003a122c68d001d07ae344800e83cb1f040ee87ae83971f140ee87b482f71ec40ee87c2824307e44004067816a05c40b9816d00ce07ac3494067817602d40b6824f03ca0914033805900c2018c0a6810f019a033c0c781210f4a1ea42bf87a7052e2012090c16d02421ffc0bd879902f219920bdc17b0cc904860b7817302da20a440b882702420cea033c14d02e605b412281e5016a093c00f810f019a033c0e582230d86054c03384130d95072e0b681730d8a1b040b8816f0d7e063c0bb8829102e209c6da81218b02160c2c6808d03ba0482033c17302da1b3403381cb0d920a5c40c820b106109160f280b5045607aa0f7c833041620720f5c1db086e0a34145817302da05346dc8153018a033406786d1082a1b1436686d309ba07bc363827509fe07aa0f7c4dd086e0a34145850503d7097c29241e582e205cc0b68693045605cc0b681710d2602d437b81e50dfe077411286f883cb08dc07e412b83ba1be207ec1eb029902d640180b501fa01fc03d8077025607940f78d9302a507be0b6817102e61a4c00480050e0a07bc67d844702a5) (q (ReplayFast.packedGroup 6 0x13f2032cdc11b96145c10d80650136002401c839480cb08846e082270a2e143c6cc85c3043609bc6e582650a62019404d8039120606a467a8039019a301461d8c3d185639d453c40cd841200e401580cd06ca0d8432281e30b7231dc2d780e6819b03342f780e70c86155c74588af179e375c5de40e7897a0c5c60087db1195033663b85cf1d1612d425c40659b8209bc11382210a2e143c6cc85c3043609c46c58dcb04ca0824298865106c60d84081809b1bde0e0c1b2802b00ca08fc12580cd01ce0c6425e85e3055d039e4cc80e711da2b8c37e8a8681cf0b0415685ff03962492066c2a3065e242c0668a2b144a28a40738872819b033443d89d70dfa277a066c2c1055a17d447c884d019a23da328c6510cae19a44f684d313cd19a63348319097a190432185fd0aae32b47458b0c8cd32cd45a4866f1621195e32b86690cd62f9c6218c530cdf0c5417e8cc88cd719ac336c4d3189919ae18a83d109a6332c5fd4669863212f432086430bfa155c65681e31d9e2f8a32bc6570ccf29142698a3c8caf195c332cee11495195e18984bd0c82190c30785571d86078c50b46518ca2383432b8bc709a62f0232bc1e30b7216bc32b8c0b182e0c5425e465783c616fc30784d3182207bc6104651963619362698b228c8f0c647464645979a18562698bd4820f055c1c181068c0b01e469c46018006177623485d387360d8c1af8085810a36dc21084051b2a112a057c469010a13cc21680ae8b970e6c6f8448d891a34f22e1c45d0fde33da0cbc2911de506560cb82290329121e1df84868b83006c6ad45b184de06822d3c36106be0f641c7844a8b170ddc6f443fb8e820c641fd41a19a4208846914089811206822c4c58905821fc22c4c70f1655160601487228aff00a400f810f05a909ee13d81808aef01fc6aa42d580de01a41a682d48acb05ac09c4537858e06fc0e485359b6211da299c44d073e13c2297c3830bb60a7a122c35f0792091207dc0fb027d14b603d8ce507d609cc2c5813c8a530bf468f452582ae04e2281c1bb039110361f4840d06c509761cf825d1aa10e761ce850287830f041b1450b87360e7c56645059c0e036a206c44f07d201f420643df88420f7c190844a81130224026450386c600dc1e0440d881a0d8227cc1351b2e040a26ec07b19d1132607c816a875f108419841a7875e0a5c0d344c782ba1892257c959095e25fa25acbcf17a213045e944af83f22692256c00303020a7c11f8ef889530c4c1068cca893b005c42a43a18742021224dc2cb089512660dc8015193511ce2698b6a88e3007463d436b8c022f041b58a6c887729c45e34439933610de269899288030fac1078f030c590b362368d771b6e1002080c02f02c2040209ac103073e0eec09a83628283119401b81410ab20e743eb82cd084210bc6db83dd089510ae212842b06c503c60d28cd901e110ce24885388863043c080442f86be382c1b14415852a33b2209c20b0e91103e2478d66881733140d043f9800e11621ebc2c10c8e0aaa1e3cdd7002e1c7a1e0c44d010a10846db835f1bf2379212ec44d006a09740d884f108fa376a1ddc25b04790aa62aa85ff05510e9e2a4860b0b4d0dd618a82e286bb11946764351801201aa19dc20919a90cb618985c8863b08242e3410d88ea11dc19e810c80b3008402c431b88b6122c14984f686131c742f74305861e170217fce9d041a15141328c96811b011404642eb84ca3352174c2651b810af6235814e851b0f541c9428b803e03ca144c3c9072509ae1618ce284bf084466a424586ca323a119c45b1a29067e0cf835e845f0c54671421584de3702100c555079236b20f9c26f0479050e0a181a483df0c5c76140478fa61b54023871483d7333469941e78c12184463681e58aae077639485e719a5072e00d855482ef05dc66941c9803a06020e1c0150372320a0e0c1b5057e15820cfc3830c45039e16287fa81c7038c3fc80e50f7d038e07380e30f9505ee0e48467035905de63787288093012c024869682e3067c2dc4151852212242348cfe829f122467f414b87923592099cd0d03bd04be63b8ef503c104b61328c9882570c64157412988c61212093c46908b103ce14980f282430b0c67840fd841a0c4c3a240f3804e33ca067c2c1056503362bd8ee8816b11740e98f088163018c08a409f9a7e0c3204ec46b1c01026e235809984b2019a04bc5290a5e0f6c2078360812b01e40584087877e0d7a033c1b1044606ca032c02b00720b62031c3bb07820d7a030c3c11ddd017e6328d710bb1016e1db8c6280b311741744057876a103c2254055805203fa029c053164e3b1c613405380a630cc1ea8b2880a70f441e78b3280a30a4c15e403f807e014c028805501e601640b7817300ae007c02d405780aa014c079805102e600fc0b780b500b219bc013808308760a24219800f013a027c03a807900ae1aac3598167041a10fc221842508621ae435e85370cd2185418d82e1060a1ac202cc02702de0164031809b012a003c14882950d021a0c40482a50d0a10ac1dd83a680b715946a783c1104a1ad202bc083051210cc0b78173013a027c03a80950d56059c35984310d7a12d410a85cb0cd214da02ac051004e00fc0b7817302da1aa4378867f00aa025c007405582de00fc0b6805302e61aa403087670ede) (ReplayFast.packedGroup 6 0xd944dd835f0cd60e6c4d2404d858e005c0de846f08c2273473c8603049e33d449183710b8238742f68935006e31e42b385e1134a38b402684750966022405b464f8dbe261a2f8c1bb003a162e34986950a4317fc335413d80120014112806881a70014138862d1d060fb4069813c82e3113c138852100ea05c22bfc361047a08ec09e8f031af51486200827107d61484330813c87830c642f88e8a873b0f24649424789a61bba0d8c1b91c5506362c5857e81bb1bac4a4823b047e08f41278707132a0074377844f089a151463f81f509a63afc0f881ed1372241c0048209073a193c49940d980120014228824b01ba08ec12380d882e30d841b1823d0476357c7818f00813f038404f89a30dde1c1c00e84d3039e10344a481710012026c4b98e47138905c62068949089e35546ac89c90792099c1c9409f926605c404f84970e32154c0c6409f8e3201fc227844d1ace241c49986f70362027c4dc41b18e32113c2268d67120e1bdc37585b112923b8c4e4409f889e10344a4839307920bcc19f809e831b16b42d0807f089e1bbc38384d3039e0634016803910c636044b9418d889a18bc6c1417182e225cc01c844f089a359c483818d138e134c4dc840d078225241c18eab049e1b5a0c6c17112e600e44c2844f089a359c48380110036007425c80511242257c0d889491a0a093c104864f0b72078c1328c8a82e32614227844d1ace241c0c687150022006c00e892112be092c11d8239031e099412781b502e11c564c2844f089a359c483820b0aa633542d68265138a3224657418d8e2a07d44c2844f089a359c483820b092e077c10385b90b7e06344ca871b1d6a006c4318921005a01444a4864f0e3b093c67a4719802210640168863002e265238ac6ef09a2134c4e481cf0e230f9c677470f87360f02385c707132a0074385470d89a21bba385c6ef09a6073c380831313891c1e228844f089a1c0c4e18cff12bd1c0e22e845b12c1073e4dc845b137506c60d881c7039e257a380c5550c220b9c3af85b48bd3154c66a85a104ca17a40c046ff803a154a37ecd1703011bee00e86f1800215142cd8c6d0de2060237cc3c907261bde13281a08deb00042a2859b18da3602379c20b0aa616b4175c1a5049e0bac11e4693998e168c34946f19a32068a377ce6313991bb601a82570dc11bae227864a8dd300c403346e7803a1b962a485550c161b8e2f98caa8dc3113403346df8416326a36ec3170422332a045cea90aaa17fc157808b0b8d1b6e22787ce8db3113435f46d78072019a36ac33f05e60c0c22543298652112a369c1bd1c551b462698b988d9f29342688a4e8d971b2c60546cd9c2a300a365c4d318211b2664085128d8f37b46378eae8d8b1d442be8ee8890305643da423189a63082024c4d3178d011e1188480808b011c02486d7008a1d0a35ac0410d6a280a361c3d9089515e610985788d8311a435fc039013109ee00a81b904f504160048104859b10146ca82cc8a830b0430f85df055900de01b844d04b60dfc1d284f11a8e13f2289c1bf002a0602050c3eb0141017e12c805e859b00e4166449d8a822dba218c01d093910a6014843080b70d0402d440980423c3a167c4090a250a3e2338d0284ff00b4167426189e210a42764241803a07e42d085bf1946060c0f081df04c2090413f828e8d7b135451846bb964a134459146b991f607e448446b78032006c4ab46b5945a083450846b3940a083450946b1922607e449146af84161262036c34500d91ab6234839b056918de30885570c0e166c0fc86368d57096c1dd839f09e7372c277c36306be13bc27984631bb5192e03d864a815f00dc148825b077611a405784588d530b0c15645058a0a0d7a353c01f18e91a9600b86a3858614be2aa86230be614ba350c03308d23a2234fc48f07ce0bb234ec3170f923592317c46900fe124c1cd8d691ade0c941ec862e864b0c9418f844b077e169a1fec21107f91a6e161831319c51a66721875516ad1a5e13681a08d2b17cc2d185ed18da1a4e0d186919a320722346c2c10e9912b66378cb08293005c0a4859b0bd6013c08484ac8d17004c77245078b7216bc28384bc8d13043c1a843ff82ce02a2050c29500f614b41398d0b001e04fc0508d5c836700ac0d94351800a0d4219cc4d516f9069e19c83ff034d1a1e5ab8b5f05822d6221dc1b9037622d21b5c36b08762fa2342c03504ae019a341c48f05d91a0616085c08cff06ec13d44ef847a372c277443f87c2110c21f8d5906c6122c2138ed4810f116c270808709f919f62788ead09d90f5e18983d68cf701e46aa41958496065233cc259041d19d66af813e874311a41d0467387a239c2338c4d3117519be12c823d1b96017a335c2c10a5e37aa334c32105e10ede278848709f905be087805482db0edc1af415582aa131a091c16f02da048a32bc645020a352427846519c7613c20b8c20b02e2334a0bbc23b0472099412781768c8b092c6e7427782b209da25cc01d097212722f1c8a909a2229a2e1c4d110d5143e46a84d111a512e610d84b5849637ba1fec31907f90e5612c8dc8844f074c0c941a98352086e00d8017109d06a648c801310b5039e07388c3002629d2073c01b002e221a066c0cd184a135460c40cd89a2134c60d406588d6088403285391d5a110412c8e191af2))) (q (ReplayFast.packedGroup 6 0x1c3c300839b005a0d7c42d8165056209ea0b2c23f048608ec48c854b0262059212ec04101ba134c00e825d06a215440a4435184ba06ec00e859d18da3444127823905b308fc64142b1849e0eda12ec01d0db225c4387839b005a0d7c42b83651c25073e2f685f318da168c0a4c1bb0d22344206ec0dd008212cc0e7814910ca091e016870e829303740a482470966073c00e86ef008206e438780090066242426889cf19d2193a123c0dd00821b644ba40dd8dde037426981ce81bb116c02080dd120e00cc38740dd848e393422d80410292007437787190aa616b42df80dd03ba261206ec26f01b9091e36c804082e30fac0b8404181c601041234149932e116c4ca404181c6010412e814913261bb4498838b04b21b8411c802b047e216c13cc5130ca61c5a0a4c25d01c6010400e82c104f226fc376825912721b841588e0f0056393c2fa8869037e052213cc0e30082134c12c86e1047200ac11f88611c0a135c29b425d81c601044d082591352263c370823906ce00ac11f8e0510b903962fe82630d120ab2071c0e5131e013e02080e5013600c40158def04ba24c44cb823f04b2116c16c805f132a216c6cd81bf0a260b1400a859d18f2159c156804f0706038a072c04101ca067e015809a81df136423b40e581de0074020825d04b237bc04d823d047e00c413280e5033e07c46ab827903e60d4422d842308fa130c1eb8c83134606fc42e44c3920e381442643d7803a0f5c6418985037e216223ec9331c0a2142211c9491c0a214a1ebc01d1c82320c4e281bf10cd0d464d289351212261c4a58e41139509e60208259047a09d412c844d0a7219f402f847d042e02720f8c35b1b9617620cfc0411bde03940a28259089a121c11e8265013600c4004823f01de0974375819f08b6017c27e8d9b0aba13c20cfc9a510ca261c161862904f217bc0da8c770fb20272072c04104b208f4132809b006203bc00e825d06be0d8407283830792269449a886512120b0c1c98db312960c5420689b081df010412e817506ca0d8407289cd08c20dc412c809b1be6248c11e80030a0a04c46dc40e58082116c04fc66f06c1010604f804112da25e44b5801d0582134c4b884d112f603941c182b306ca067a072c96b06c635a41e4897707ae25ba020c09f0ca2010468885ad0dfe263a020c09f0ca234442d685fd04c6130c020801d0cd50106261809f0ca234442d2859b0b5a16142fe81bb1336346c48c80ef037634442d2859b1a3624641c1835f06ee0d8c2d685710ad217f42378175089a13f4278825b1262010442d81d905b209ec1628015009e08fc072823b1a5a1e6a020c1bb1a36246400f8041055607c40798991062626620f8c90106322662020c1bb1a36246400f8383089a0d7c1bb846f09fa13c412d893106c613ac2118451089e0afc1528351001e009c26489010dae08ec11f80d70c7a04dc0fa894103e2010468946d78a32136e268899c86a30d7c1bb83631de204140688dcb04750416060835081df114438b82af055a216c15f80ef1262185c087825b073e0412077c0ef12020c544c8840d1caa2502077c01f08a2009c00780ef021202ec1a844c3813e194421c8d110b4a150c2cd85ad04c606ec16084c3039218a423b84db06a626fa04fce4d0dae116c4d1809f0e1626ba081c2c310c5027e36b845b132a1bbc26884d31392073c6aa840d00f201fc4838d97130a027c08189328daf1bbc4d284b3039e1c8c1b1872d13620f9c36b472d932e12cc0e7836307920d7c1b2801d0e02155439682a50be618a2396cc9513951c8e4d28997070612cc0e7801d0dde1c8c27385b30e5a0d8426889cf07ce26c463589ca8e5b0d6c37e86d68e5701fc6ac46fd889e025c28e4651849e194472686fd0e451a4e34985fe8e471bbc4cb801d0dae07cc4c382ff13951c76126837905a6112a37ec6ef08b6093c4ca801d0dfa1c6626889c88dfb07cc4c286f785fe2712123c247039d1946127865112da25e44b582c1003a11bc22684d312e2067c1b28ddb1bfa0aca328c24f03761bdc00e86510e3217842ce86fc8e3326a411e826f09a226aa328c24f047206ec11f81c90b3a31b42f0897f1bda269a2f0c5e118f2113416086511bd51bde127899b09a2267411e81f304ca25f44cc8ded18de31a2328c3830ca11a261c185db0c510a7e2aa86230be6349414f85df12b9198616385fd04c6375c692836512ba19ac1af839b12b1167e087802919f21a221cec451004217da0e3cd05038e04f206cc5e7033902de004870e809b12cc4dd89cd01b226c40268d550dad0136026886508de118401080d9136203cc48489cd016e269416086f7055a17d42f58681124617fc663807f130e1c7439440d9939a02dc4d282c10dee0ab42fa85eb0d02248c2fd8cd7096626ec2378461009a21940108451073a2424013800f0cc20e7c49a824b01b2167c11c439d939a02dc4d286f709a2273c16082ad0bea17ac34089230bf2173c25989bb062a1c6405b839d13491c663b086db0a62272c10984bc8e2b05642c346f7896626ec05b89a5058211bc1c18661939a1984230836306be2734226837709fa13ac64585190daf13444e7453384b614ca330c9231ca6170638f85c08967134c4e640b7809a219401689cd0e1e134c4dd404d939a005c163804d0b5a17f41318dd71a4a) (q (ReplayFast.packedGroup 6 0xde1d28037015d13f618c821308150656011819489e70d8c279823c87331aac1b141f184b207c411e4391858618a20bdc17b044235e2169c3910732043c16944ed80ee33a2219c4ed0a2e10cc13a43239bae173473c42b986460ae226ccdf707e505f6163817c89af0b04294424585fa091213fc295048e11a41cd8cef04fe116428a8e6e855b0ab40cf8892858b006c77e42ad9cee0b145758259047a0ab41c184cd86c607c41af42ad858a2bac1568af10e2e17e463b84b309872bfc25ac4d115f912ce12c823d04ca026c01889e303e62bec7458aec858b0ab457882c5037a12cc1c187170ac217fc1278cc715fa134457f81f315da1b4c57d44b3855a2bc457e84d115fe35a45798afb06260d542598aed042633a403b89e286ab0c4c10684b2855b0e54234839b19de2bac1af80850792002401989e315fa134457f8d6919d22bcc57681e71aca2bea14dc355055a0d4c1ab87ed05350d562fa85f90bd6182c14d835505c90dee1ad837a88e737342398c47062a30d2239c319062e30a21c6c47316dd0c8e1c6832289670b1465d8e788947096433c8035112a2234462809b007200c411e88bf10e609941378e41115900d612c846b006a019a245cb6b153215645b444879156238c0dd88a288fb169c1f0836086530c84194433580f201fc19a86b282db0ef40b64167805e197a055c0ab015a00bc0b342b780660ada0bec4c102f90c9623483251add0a864dd82a112b908a61148d7e88ef07e4403417d9cf218d40be447587fe0894638431f84ba122c36a831f05e111461338d330b7a3aca18fc31f04f9113e2328414886f01e433443e39b22101c302439988960f8c1cc8362884718442f982e506aa31ea1ebcccf192231aa1dbc6110dc509161cd824519dd0e7625f84a6813f11b41af809f06c50e562358cef0736027c1af41e5998e07921b3c07d07d23b9a1a8c4d309aa2ffa181c4d314b90c06269886885db134c5a942d589aa134c4ea42cd8036247a158c01d12b90a860fc8982853f23ac26888e884fb0f84361425d86060c0422542519c3e306a121ca7714e908de26988c683f7255c00a885a839f285c0e3c4d3143d066e00e8017114505f60de847482e31ae447f40c183f21c94060412f854209f42f7823f025d0596004809881e3056410580f0818710ac0b3405d80ba030a086c2190219050e01081ff0ba10456755875f07250436013807701763982076c4d1137d037e01582590dc103060fc817c80d707e43928182809b0374732870700d601344ba86d900d603747328707009a25d44b08165134a0b0426989bb018212e406f85c11245037e06e8e6500d62584383804d096a25d2060c6ed089a0e7468281c700c6045412582210e1101ae06e816508a211342278cff03f6016e228844d089e33fc06e805b00d6254a04fc039059901ae06e8e650e0e1c0c36c809b12b200ac42a809f06ca376c6eb83950bda0e0c63c8dea80b70374228844d089e33fc381805b125a35446ed853280b70374228844d089e33fc0b28e650e0e073c4ac82c100b60d7c1b08383071e0f246f585f90b1a31dc03588fb09a203044b3823d07c6093c27385610286147c26680bf036a08242518234818303740e789590e0e39940b2835f070637ac2fa85eb0d02244c2ff83610e061134268896702e20f6c28c81531ae6155411b801101bd01ae228844d089e33fc03582651d660432035c38308a211342278cff047a093c1fb896280b71144226844f19fe03740e7895901c23994383870306ca090c01e825d047a08e4243826500c2376c278826107060d6c0678deb00221adc2fa89130bd60de430f844b05ee030402d88fb01da0c3c18a82ed12b5016e228802701d20b5403581670446016c05640ed81ba39943838deb0bf6335c2fc8c770b0617d42a182c101da043649e86eb19a62552076c1591a26161c076808f03360944086425d88a211342278cff01ba073c4ac83650486399438382c1049e0974004802711f60a7c2ea8209041612344aa429f88a211342278cff004e397c47d425d81ba1144226844f19fe073c4ac8e650e0e0b040b2825d001e004414f425d81ba39943838451089a113c67f81cf12b20b040b2825d12261adc14f425d88a211342278cff01ba0ac447d800504ba06d412781cf12b20d94121870306ee0b540848e5f01ba399438382c1055617542fd820b19ae25546da86eb12790ac6002825d036a1144226844f19fe03740e7895906ca090c7328707058203840b2870300ee255414f86b712260ddc16a806118e6258a12ec24f08a211342278cff01ba073c4ac83650486399438382c102ca15840d183830b5a0d8c2fe859104c60f24155866b0d021504008891305ee097400782b111f60a2c4ad831312c50ac6187831512b63b6c34f807f1d66259c133895484bb0c3c004802705e223ec18a895a8487059406e8e650e0e215421881bd1bae19842f685ad0fe617820e7c0dd0e0e05947328703089a1c3c1cd802d06be21542188365037a15ac33089130b5a0ddc0d184fd1bb9059606e8451089e11344e68cff12c9037602080dd02ca266c36c8979039e090c4df870f073600b41af886906ca375a121c6d912f206ec00e84d513aa3424127823d04ca09bc4e88e9d1315059612e843704ba010406e846f006e1b644b5844d19de) (ReplayFast.packedGroup 6 0x14a606085291d4d002e04c800b1b1d14a60008215094e03040008aed04b21a1404c823d151a2bec018826507160f044f144a78002030429486bf094d14a6294801d000214fc10a809900722c243f38b2c8a7f00042948259013208e4005802b007208fc67688970d922caa294caf1093f1afc00040e5879e36ba060c001128a030458d8af50a7e2cdc072849f16520b0400e821d045e279a24fc0c1163603940008af50a7e2cdc4a280390522096410e86d903e62cec4f38d15167e2ce4260849e81cb000457a853f166e2514585852901ca2ca2294caf50a522ce416e848903d31b640f4453f85ba251412c853f03e62c2a29fc2591be6226459d801d0a7e1a6c594453f852214a46768b388183030429f800104b213cc2aecd710cf914fe29f80010ab3085c2a8c1cd013914fe06085008a331d7c635451786261c02280c001055b096413a823c81df1d7c65340c18002030412c809b03e613cc11e8b21072a00c4583838304ca2c5c1e089e4818300044a282ad01820e5400e8259013613cc11e802b0706162402f851906c20d9431482b304c62cac44b80ef166103064a28001055a08541ca829519da0302259c313057731ac3af82e68183251412c809b018213cc11e851700620e0c13282bb161e0f044f442ad89660ab457b44b3852a33b457c8259096637cc2ab84b9076d127e17e83171d0e18e4320849f0a0212da077c1bf0b4218cc077851287b70f6c3b04529807218c228fc0151129145e5a4812f162114360048ce88003000449f450985821416155863b0bf20d94305873106c113161ab8ca0895b134c4a744a789aa2cca250c4d5168d11ee268895088e32d1c2688b4488670c540f3c1e705cd0eb60f98de7074b093c219433784de29aa042c75f0a7d0006042800105d90b8600e83690aaa1d941ab85ff05c10bb626a82ec829309946434085810a000435d40858002021416e40af84b60e941bf847b015d02160428001098600744a286e5169a13445a540c1965a04bc58440858002021406082dd00020a5468a804f0986007424b83368183141c16e40858002130c04280c102910cde1a983370376162a19bc70d168d05264a28149075a0f5c1f94149968e2c345a182db1655030616e804f8736013a042c0010986052422d8945066e2514042835301820fce5a884d1169d030610680c1062616e430482e703c60f2413283630c3a08f21a9cb3309a22cc219bcb3f16162cec16d8b28829302140a482dd967e134459e4149873613cc1af842f049e0d9435086ad057e18a42f685ef18da31dc0d281dd041a27aa042cb1509a22c4a027c36306be10bc1f980850d5a339c221802d05b9000602780010c99021e1a986228003021c0278e3109a600745a28545000231b42cd8148810f013c7188945010e147c742408788b6003404340c1841a0c4c28640878912116c0cb89451d02134c598836d169d013e060804f1636021c57a40e584f62cea043c01d010e2c2c1cf8b36810f2cdc1eb8b3a809f03044a2893d010e0cdc0728461162e125c027441d837608341898ded081616b41c1860f1bc503964a280c1127a021c19b841d094211c4373801d165a0b04072822f1c7201dc4f444a188e2128409784c4894317c459644718dce2d0220ec945066e038e24b80e2873f14a40f94399873e0e621ebc20d037600742f443ad83762c2458882c106261a4c1554337852a33f422c8489066e2c7c58b8b1d164214245834337803a0cdc17e83d7037610740fc83ad09420b042608b2e883b2c2458883131a010f5e5868b430a2e2caa19bcb4116922cb413dc3131dfd021e4a280c1127a0e6c19b824719de0f5c13d8895002a021a1ebc93d08c20cda13dc01d073633bc123808789e6093c04384eb0a3208ec11f827b0cfe226a19bc29519fa11642448337163e2c1c58e86c716410dbe2568dec866f15844a540c189fe25140608b1b15ea20ac4168b3d066e2ca41b78b3904822c2c24881f304de093c674807714d6279c29883151ba62cea1b7c45b06de0034585436f96760db622d820d062614342dc860919620b8c0fa82f70996129a19bc82d105613fc4a2829119da2ce41208b0b128a07cc1278ce90a0a01dc2d689e7195e2cea120c2fd0482098c30784711a56354c172836d06de0cdc20e86268183251449e80c107ae038c4a286e712810f5e20a8cfd0aa20f5c2ac4551882a33f42a840c1928a24f41cd8de101821c3c00480330ad233a42b08b07112a27940fc820b0aba3a3a2b4c415129503061cd8de1082a24f467e894b0ac22c1c59081f9041a1c9c12780c08ac30074122455d996a19522a8cb1f165a2d24587801d0aa115665838b21162e08341898e8f0a1a16e21ebc12f07ad1546189820d0a8a14362d78cde8a131304189820d1ba1141e14a823285b7083418985070a12143425e82db05cd141e189820d0952141c0f145438aa238aa2a0c2fd06e914ce0fa81ec8a53093c137823b047e19fa097c1f905fa0074097451f85fa00742aa84228a0b0024743400d801a33a2170c2e1055d0f5e5878b0916220aee17e8ccf07ae181c1c185eb0a0a0d7a097c637194a04ba15cc03305720aea262cb0f161a2c2417e81bb0d2a131228bc1f901f914161b28470818322545778b01163e2c1c0dc820d047208fc0604433847e09ea130c2610865))))) (q (q (q (ReplayFast.packedGroup 6 0x65c4de8e97137110d6020842d89a626d2164ca3509a628ea07cc25d134103a60e185030591034e0f98bca8083034c33d80d307ce01041b1838311f603e407482f512c503e607c804112b103e638880d281d3034c020857712a9034e07c804101d214740698af481f30104074851d01f22bd2020c42d01a610b433d804101d2251a216c0f9085a01044a0442d81f201040748435003a10b221ac94707ce33bc4a1442d88f2251a1f6c0d301f10bd61fb85e707810a0e38d831903f2083438d80730aaa1b7c2a28e971d7a07dc1418643036e33046de8435012103a6256842d01a70fb417a80790526034c1388bf101d10e9631683a5041d147e0eb8580895b03e4216c51f095903e603e83ed05ea123c07c82710a6a10b4291453584e205ac09f4073841601ca07cc07d07da0a4c069820f04e2003c07c813e882739744ab410786320f0408384128a530e0c6f542eb841a0baa28fc0410a011476020851992ba1406269896489e3082c02283190ae2344a274ca171c8e2f9a24cc01d1c3505265638e3d13b901062d8804081e30afc39040898aa602ca020c089008219ec4c98983003a154c33d80b3937a01162df85ad041a05246344041808a0dfc151801d06a60474247801d09a60a4c31f89c703f2010427b40898b62022448084e9016602240228995037603c44c98d69070613f44cc40f18416265468e85ad0816154a059c089120202cc07880890416126442d40f1816621642618988816702cc04484e90de6004400c899312320f9c6aa8d691a821d84004838303ae0b4c49880f1049e355c11c80d11b3913a6044897c895f00540dc85530b5a07860d1824f047208fc0e140b386fe02262d881e101121bec0dd81b910c502260f080450166007423c85550aa615142ff85ad0ace2414430801d037238b41618088871f22cc4738eaf11c907862d8804503c20e3c25784e9003a11e2274c01d0aa616b4482820b1a3a26e2257c38f03c200740228479095d138e1c18365019d12be50b8be31d2e26f21c7c04503c212bc149846319da123c27b84e307ce13e46ab83631a821bf41c784e70472018438e44e38542007431f44af803a11e44c141dd8b7e16b40ee447987ce0d841b28363070616d43b2830f05ee1a7a207cebd0e522fba0f0c6fb0376396c059c01d0aa616fc20780b308f205c463f823f047609940f0447988c611fc00e85530b7e16b426984e3131507860f08a1c8167103c10380450df606d400e8199043e118c23f8d6b08c6151466085550bfe0c6475e8213055e093c048838309e202cc23c8234881f0a4c6e340458b62011219ac4691acd01160228335081700741bfc4d313350cd62578045066a102c20785530b7e16b41bf84d309d229646f68a5289d311fc271c20b1d1e347437744af808a0cd4205855306fe103c269890d0526123c23785bf04163a3c377845886ff0fcc1bf43d7915a2f142618a1086ff011419a840b081e0dfc26988bb143e130c5fd437f808a0cd4205837f081e154c2d68d1d037606641eb437f9d9e368c18782d1081e0dfc2698a1f17f6391455f440b88d20cd21ebc6fb0d690d4e269898a868b00744ca434197aa30f408288d2866b011412ec4d3135104760dd86f0820b12bc0e140e383761b7a022c0e308d201144d0409789c61472022c0e308d2038c4d3846908c606641f3848f1ab20cd4395867b043e0d8c1b083b51aae13a427184f9047214740308057012e097434f8341068a04140ec8045119e22bc1eb88be81c7123c1498459023a038c1a989a1081e11dc22d840a895f08fc639440b83b60a84205823f02ee2412205ccb10b6e166c65c8992823b038c1a9819907ce105433d8d551a8215dc388833512fe12bc1038199043e1f9408d8d9718e61e8c0a2811d0ef9038e07189a1091e0a4c22c840b08ed130e00a81b9065511de2d889828817103c48289b9037611dc02640e38e22038a1f9c01d12f9038e23f80e308c10d4e4d3871113790306060800b05d90306005827b05b9002e13d800b01822cea005c27b0016251c269835308d62c121a9c945001612841a9827b128e0fcc261840a898b0c4c1abc5b506ae329a261c45304de07cc1dd84e50a460f2464a838b1255102e2698313168a06ec589820d1bda102c26285ac87e709ec73b435380160d4c269846916610d4e13d800b08d22ca213dc5010d7611c4261800b0a0225141a9827b07e50d4e2348352898714042614471894211c4280c00b073e11ac49f439f8a32140449e8941003a0e7a28cc4a11291140649e84a100162514280846b0a322c745838b01083a253228cc501127a14644a2827b1299146649e801d128a140425085171685140649e84a1001611ac2348b0316122cac59783d7162d129e1e482650db91286231800a8867079421985ff0a3107361af81cd06c1108e0da809c839b0e0c1e48c948183134c5a74099892207a2005c94500160304000849f162e2bbc3428a9116420e2c18980990b6a00ac28f400b8182000425382a30a52002c2118259013208e4015867d047e13d410b809d036a07340e485890a6a1282211c5010017002c10a8000801714a425380c100022514005801d04b208e411e823f04ca155464181b5013a082466a8b0f05fa108a005c01d128a122415186850132002c015803108b61624711822f13b1) (q (ReplayFast.packedGroup 6 0x3640508eb70302083c127862d047e13740bc827109ba18b411f820f049e0c542e280fb0776049c55e4181807a0104005820f049e028475b82a301b213740cc821f065e060422d8489062a2f9c109868f09ed060622d8489062a0104005820f049e09c426e85c51d6e0eec27b8abd04261a3a050c03d0082002c26e80d901420104005820f049e18b411f84dd0de603ec0938edf18fd05e65f38be5024f0c5c1098caf0b5a16942d4860f0b36173c3ef818281f73af45fa40a188b60d742448199043e0cbc27b80a1179a30c410583170d1d028630a820b0d1e0c5c0ad408b808200f400580d90115003e05080fb001d036631684010499022e020866701b211bc020803d001613fc26e820f049e022c5ec820b0e5216b42d4857118ee173c71e8c4306323a2c3a08dbd012212f414081f7050a0e14134408b808200f4005820f049e09c426e808b1d6e049a045c38b0115049e1dd8ab481b301043338041007a002c09384dd18560d7466680d8815f11940574127808200f4005820f0233093c75e411586263b0a07cc2c3002a155431185f30706176c1c840818626141201ec081007a034e00e8900807b010407c8081007a034c08a8517023a2942069c0d3022b045408c85171459046608a85170dca13a452a411588f2154c2d68a1505d6290a01ec0810232049c07c80410102046408a8465089e005401e80b705c61cfc0bc86e50b5a06c2093c015023a0eb450c82ff14a1045600a81271466005414a8a230dca045208cc0810302213404080f9023209fc4814119803a04645114181810203e4020818110ea063408e887a831b21dc22788730dca21f20c0c0f905a609fc1698081024d05e62278465145602dc3f38a10824f047451b41159b8e28e2069c11d147d02060698081003a07ea06cc1791895034e04080f90082034c2a28c6d01b206e40f040d98a3a036423c88b081b30a0c46e40d381f2020402080d90372034c2a28c6d0236365c08e83ad0a06103c0e1823f047208ec1278265033a04541058ab881b3010407c808101a606340c040d3848e06e4069854518da0eb41db844f0282049c10580d919a9049e1d6854918ee070c11f82390476093c1328115024e1b9455d424781a6091c2278465016e154c0ee83d70dca22da123c3b703e6093c75e88d081a7152463b82470372151463680d30282070c11f82390476379c1278265033a04541058ab4848f232c227846511b638f445880b799d202dc67e418d831a0474476418d862e3af41958073049e07cc21d41818aa616840c681b9030208fc2a28c6d023a08e46f3824f08062f6a0c6c11d11b1052e68784fd0b5a0e0c307814b06c505e671e8bdc82930e6c67785cb06be11241d78ce6824f052455840818102049c07c811b0082365c0f9824f048e05e400e8991062a09540c6842884ab093c12a8429926226640ac82130c35091e04081c1849a379a0bcc4790103049c07c8041048e070400e842902f20c5408d8d97054606640408ab102b20cbc10f86b50f6510a60e0801d01f2010408d8081177e2b0c2788c0e838303e428e80f9008214d20c6c01f05460a54214861702de06341c1859f049e070229ac11b010214d2144c2650511091e09380f90082091c00c891d122e05e60bc81dd079217f47358362848f049c07c82470a3a010429ac55303ba2ad47238bdc8a3b0c543804247873203e2093c0f90a3a0074123898f0922049a123c24701f2046413f42478a3a007407c80410732046c6cb8199177a2b04105815918020cbc10f8c05062e1eca093c295048e049a28ec51d08f3379c0f9826f0922151463684788a3b0b4c07c827f0a39103e2a28c6d197e093c2074531995e336c6b2451d85a6140e2a9811d03ba2f3a169c0f900820b4c08c84e9131e1b944d243b78aaa152463b83b70aa6118c20a8502876f0edc71e8bbc8a0707745e844e988c61052040c2950102185a1d5c46f052a1b945e88e9b067b122427b425587b60952169c119133d0956169842882330e6c6f040d38aa6034a07cc0f90232241208fc313023e0112117c60f008904666b580f981f204640f7c01d132505e618a820b02f106de68982531c2d05e609982e702f2182463683aa8233046407c419789a6317a0adc4d31879046600e815b023226620adc041003a264208fc60f1d8504661e8801503de084c18b856d0c1205640ad8cc118da16bc0488d0f195e12ec19e81b7017209542b940f98a06241407c80410a0626b418a854d0a8a0474117807319ae31b415f811917c633a413781f3000a00241dd824f15b6068c0ac80eb036a330c0cb41198aaa190c2318d9f07060c54039811903e6093c75e89bc82330c542748be7156e084c25e8531023101ce1058ca700e6047c66a450381f2140c020851d1cfd14ce3f38a548a3b134c2628a588a07010407c85530b5a140c248826f03e608ec23cc24f047e069410484788a07154c0ee85550c223ac418a8ec2890f155c14e42e394821f9c50a41b190fa29540d88a1a832f06640dc848681a730ac75e81dd049e034a07cc43901f201040cb8503120a26b44dd82fd0aaa184417183171379140e0208d6b0aaa18442168c9d03de272a0cbc4970a06065c4824503808212b46b585550c22134c0f789d0895b10b44d644798a6631fa1aec29106b9065e4dd80dd0912) (ReplayFast.packedGroup 6 0x45558aaf152e02dc0978aa8800311bc08e844f03ee0b7c237811d08ca113c0fd80d9000208040978a031cfa2eaa100cbbb1d3e282a0fdc0b703c107de5b086e516ad07865d386e5173d075e17682dc80bb0d3402e41cf88c6141a0e1c01d1cb9069e202837a82cb11ac0b2405b892e016a0c1c43103f50606249872a807f05d401f415f802e3bea0aac25b0cad051e00b869a823b04741ca897282830f546d7411d823a0e54232829502822d545ab8233048a2d820a0c11d072a0b7c232839b02920d8c2ee835f079200241b28141085e051c0aa82b482830d7c16f814107ca25a409bc26d1bbe035c0b58136828f2eac6d78a02823b0e5408e8bb909a22eda08ec39505be05040a389ef16ca2a5c074811d08e1051e16f814108ca0e5408e847107360d7c2178365056a051c0aac2bf0e3e18a20a3caab175e03a4501411d823a0c3c1cd820106c504761cd811988ca0d7c1b182b5077a0f941ee849a81d3099c14640dd837a1882064c11903e503164ae803f823a00f4064815f003a00fc06280c90082264420e8998818b13b44be403f808200fc06289af02462712064c03d01d201044d6803f137213b44c180c90d8e26f2064c9bb01ba26f4189820d06de060c0648dd0823b051c0aa811d02f200fc00e827f03f505e600e898e82bf04740a34155828e03a40f7811c828f00fc06283450ded031601e84ed007e2612050c0c5014104b613186891bd503ee5ec8399156903a601e84ed01d2102c08e40e9807e0d1437b8ece81ab04b41dd40c985ee07d41ce406991be134c46b403f80d2137403480d9007d031631280d5098d0286263841102a900fe07d803f00d202841d288608143028433880b385fe021a050c3a500d1022e1c1824f062608342cc403f807a01a4107803f01420314059801f08aa022c21c8069023613fc064880d137e09044dd836d1379032617f8edc816702cc05080c508720d4c17f892506d20b840bc40c580d200f403a80c50ac6057a062c0a1018a01a4316823f13420d741508c7e818b03144c7835d03010316034862d047e046c0628369034e15542a68c7f0eca154c2f9857d03ee0bec17c85a10c52031c06483b1028e165c07441a792fe0d7432c8986818b01a4316823f122e246c1ae86b118fd01a601e84ed018a007400c8041007a01a40f7899107e6069c0d8c1231331069e0fd898f1232119416883db0571063628b8988830708bc667410586ba30c2062c03d09da031408282951b8e06064be87e7132d031601e84ed0189048e18980450bfa183c15d40c5818a048c08286e50a2e0a5406e833d1395048e2a98105008213a40c0812317b906060228980820b00f4276810482b7154c0228c16820b01a4059c5530166260a062c03d020a056c01e84ed020a0604062806903062f041ae87e71829060e01e806906ba119401981830aaa070c14e823f17ca31cc629418391ca121c1c741058302031401e818309da063445f8bbd020a30120c6c18d17a604bc2748c3a831b0bfc1d54183830201a401e88cd0306124403b86f4830701a44668bcd020a30c20c0c03d09da057c6f0839b00d2260c034835d054218fa0afc5530b5a269c175897e82b700cc23285d2818b00f4276804113020104062829108ca33b40e741238fce312a062c041036101a62058068810f134c47940698302021c12a8041007a002c0c08183010e07841ae83d1018a154c2a48ca7195216b42c682eb0246056c1888069106e2b24711838b09a6069c0af40698aa616b4175802f00d212bc46240878082002c05d8087031a154c3f385ad05d6272a043c3d1010d06361ae85530b5a134c1758c3c8177154c022866c80d3007c08781d7017601a20c1c041001606040c18247031a047c118418d8302091c020800b0306063412ac2ff0fce307a0c6c25506ba063212ac3d104aa0e9c6d1418d917e063460242558aa616b41758c04848f060c020818103c3154c0228c0e839f154c3f385ad05d6312a0d8c2ff185506360dc8542830701040058181086a0f440438041001610d41e8803d031a060c1b481b10066119432441b183b6134c1a0418383061194019835d0aaa0bfc14e8a88831b01040058435031a0da412e8de10706057a0c6c91b06ba1ac431f408782f232a414b8086830722140828a78830300f4276835282f3155465386190be60d641528628827f0f24292400f84e601ec14a83eb001e31f2093cda7027d01ae6b58904807b010401e800b01b201ac07dc01d0871028602084ac81170d4c4c1400f8a5a003a035c06b0116010401e800b0c5a083c127823f09ba19fc50c8a51041a171a045c03d0082002c107824f0c5a08fc33f84dd1d6e3af45f7406b811603ec020803d00160284316823f01b2049c0bc818114962924106806a8303010401e800b0c5a08fc1388533062608342e2806b077627820bcc4dd039d049e0508041007a002c06c8127030205e452541818142049c020803d00163b840bcc62d047e08340358908824f0664020803d0016137410f820f1426287450d83a510e2368c6f0842709ce2844198830b02e2081c17e834309621fa207dc08b0142010401e800b01b2137407d8127142e292c231836c824f010401e800b09ba02840e3846306da3b8207dc041007a002c04580a106ba036416440a1808200f4005820f049e))) (q (ReplayFast.packedGroup 6 0x32c088c0170586388a065c3ed012b1354553404387da0ce2017c3ed005e010c04a80cb0576228a065c01704d5025618c80948087227c4f9803516ae010c17f4095859227e2017c2930c4a0094065802f02c20254112816681970a4c3128011061e16d41c18101019604441ef815c867b00c404d43318da22e4a195c19f05390c964f782db1401077618982e70c1231b425485e718cd041e12d83bb1bf609940ee84a9020e0f3c500432380220bfa18fc2ff152d094e17a8a0083bb27bc5b281b7879e1b7201dc03b0b89024618c8211036d00ee18c82110076385c129809080870c6410681e503ba17fc2b882ab00860242188c3190b890c2e16982a085f700246aa42ed86c2138c1b142eb8706033a171c17116ad0b861bb847c84830b84759824085c32bf47598aa485bb0c6467142d389a613545ce42d189aa2e1a165c04105750b2626a8a008577135445442b9841a0c8c36983650b5a0d7c2fe8528853b0a744ad407389da01ca15acb8709a22e12150cb9709a22e5214ec9530082098e4b384d112c909167238beb13e1081e18c8ed084030b0429741fb89a22d8a0ecc4c10af105f600d891082e300744a941498fee25d2019c20d02f9000600080330bb9024e6fa8360809f074465e4001809e0004234839b04c633bc1af83d907c20c941008ce70b95013e38880018126013c000409381260002071c01b1239032600b885e80cf099c745400185460004064806713fa27cc1cd8395053a1774131835f13de27c401687e113f60d94191886c80cf000414e80e30332000410f80c900ce11a41cd85dd19de098c1af8009005a0f641f0836503b2382419286ad19ce0afc18f8171040e0ea435a87d081c70324000839b072a1774131835f140600b45048365078e21ba064c00103f6000407180c902920a8414e824515f60ad45b6424599de01041ec82ff16ce11a41cd82448543052400080c90082038c5cd829d05fe2dc20a4c00101920104234839b0bba33bc131802d07c2080413f40c981c6000406487110d8205245ab40c981921772071c00101c6098e3888465073633bc1af83d9064a1ab467382a0848b0c9413140e381c600740338149000107ee1f48cee83d7099c12f414988d20e6c677855507b217cc19281fa826f0fa403e8d5881c71b040338001053a04dc35a80e3029207ac2ee8cef005a0fa444a86af160105265cf8bc30bba347401685ad0e7e22b209bc01500321774016888308d20e6c67783e10401038e5e48baf01c63072033c711000100f61228be0800313e4000803d01b2019c039cb9109a22e3a033c03d01b2000415c803d08d20e6c2ee8cef06be002403382550291019e00080670bba00b446e86c117621abc5ee4067807a03643608067000201cc234839b0bba33bc1af8009005a0f940a48137048a1abc26888de848b13445ef407380021b044b7406780022ecc23486010bba33bc109802d11c2334411f823b00e6052201ec00104f600f45c689f7153a2dd40338b5b07361774279802d049e228400b8ebc80cf11b414b8066807b00043608245007a0ae652384d11489091615c8469003a09ec15182bb15b2142c1418aad09e609141278eba857700742aa85f305760e6c12242bb803a15542f9803f17620e6c2ee81fb00120c3c6748e8d17450ae66078ba90bba130c01688c0856b082c0f542a5881a0d9c2ad42a1859609f214ec469073633bc317835f07c235d415a8ce70ae90a5e733899085072a7401f8aac807b281c01e89f6827704ec11e400185be0004141804e8277357c09d428385be024c000c0010506060a142c36309b20d7a141c02d0bb90a065bc8017114909fe24c87d484e72df400a88c8823304644b541c38d6e070c48c4233915a00545b3419d9202006c47b40d381a623ea0a7c14f10da0074439414f802a005c4f94119802e12e442b40c9807200b43ee8b56813f0f54228408d8b5a16fc751400185be0004046809388d20a440a7809f0465023600082df009f027c02740738262152a000c001023200fc03989fd05fe27c467480090bb901ce0008119011a024c046811901b2365c16f8001073e00fc1a782a3062e01cc0648a99091632fc1e4824f0a6103ae66d8cae812700fc1cc8aa2811b0b7c000811901b20e7c01f81590aa615242a285ad0b061d8c049839b09e617741278009005a03ac67488a516da082c046819c81270c5c049411d89a228c208cc119023a091a136c4d113fd047608c811d04bb28c42688a2e82330b7c08c804f873633bc234804f07ca08040a4411984ba0464134cb7b09a22df208cc39b05be11a467783c9023210bc131c5550be607ea08cc3a70231097608e839b000213cc1278ebd18421344611425587ca04da123c9ff09a22802122c42f03f509062688aa683ef2f1c2688bc880b709b403d8dab1b4e34ba000c39503ee11a414880010912016c22c400185be00040fb823387360d7c6778469052205241bb8e6f0a2a372c22c8c8b08c108be273852284030d7c1bb85391cdd07ee1af8e93056907de0fb8baf09a22eb20fbc39b19de0d7c1e48365194e155418785f31a4e1ab208ec39b19de0d7c1e48365194e155418785f31a521ab2000c00105be027a05bc3c91b5d027e22e8465032a0522000c6c10001019e01c809f00ce0e0c765400188de047422787d708ca) (q (ReplayFast.packedGroup 6 0x1ee0858d370ea101be62b8c1b11d60c4c716400f80de0004007895880df01bc0e082a100de0704169406f80de01ec5ae8b6b015e2992037c95500de104c17f406f80de03ac4a9802d013503ae71280eb04fe0bfa075c06f0d82254a068c48f03d102be5bb808580360bfa03dc6c100dd00de057803680df00ec71a8b808077003c4b1402b821619dc2ef86c4801f0244014800f00de00ac18981cd007607cc6748de7049e00240e1818301a6034410a82e30296084c0da80f10ba900ee01582df00de003c0488029010a03bc03d827b00760cb46988609070631b4279824f03f632bc136403b862628045b28b7d00762a9a03dc1cd00f609246ef80eb020d02160e682df12ce021413d8d31070607c41b1408580220a5403d85f7030500ae0148109001e00a414e802b04d101be00780910052004414a83ef0305003e0488029010a003c2d8827b00de145c2d884ed13ee08545ad8e47050501be0488029010a13b42d881f3049e095c037854513ee3ae45ad40eb84aa3c0a042c0eb010a0a7208ac3bf09d5031e12c8248810b031c014811516ea02142ac8efd171504560488029022306040d08dcb08d6156412c855d0bb1042610a829c820f09346ef40ef87320242075c5170121031e10e80288077084c103803b1a2500ae00884b90056106473340a187aa39c2037c31305be03bc037409f8abe175c19f8d85066502460488b930052027c5c680a115460e2c06389fd062a13545cd81f309ba093c38a8afa814300a412d80a0818f00a42768ea0814307cc750409f81222e4c01485b11d4102464ae830b005213b40f984dd0b62021412780c101220e2c030858702b227da048c5b109ba03040f9824f09da085412d8a9d13b62a5c07581148117108431583f0810b0c4c18c89f680df38fc2da831313ed01861e88c94805300a44b1404383ca079c2ff80848053255401482a301160b7c18980a1065e010c04880d904f6365c09180c70422018410f865d152d0186014808b0142010c04880c704220c4c16f80d904f6048c04f8d97039a0a8c19781071d3e39040ac80110972099472487b3005608ec15f822300c201ba083c1cd06ca0c4c083819f0971041e2848c8d153e040455040c7824627bc28b819f029d027e54d8b5713e60ba4720403b99820a6401d40918142010c0458029013e0244192843303f5027e083809f033e031a04fc211039a0d9418982df15362df404f827b033e026c6f78259113e002411f823d0d8a099453186dd0e92035c09f410793e6067c25c809510d90406233841481232d94048875f03b9031e25c85168143022c1898029067a048c5ab81710e01025616180808117255c0458297012a27dc06588a105fe067c5ad409585fe0cf45ad408b8086255c014808b012a02846b48d551db6034c496838302b20c641088389055d028604a8183048e084406380a112ce04041c183630792114425a41018782099c08f40a1954e2a34050826700ce0e0c2df83630b220f2412040c780220a5403e83e90bee0d8c1c182f502e1025600b80110cf603cc2f1408b80520254045848f07ce35a41c1810711f5022e04a80290086022c063810102120c640888e8d023e0e0c1b1835f03e20bfc575411f85ea067c5754111820207ac546410993b6278c122819f13dd031e03e83e901b20d8c1c180c7048d02864ed82f5033e2a5a045c043012a255c01481110116123c1f38d6907060284083c3c104ca08bc11e408b81160404083810906323a3476d411181163554080810702120c64746826b11250426351886c820f222454689db0632019c2f28e2c82032bfc5008647154d022e03e83e906c20d8c1b283830116031e1e082650cea08f2045c08b10d902861648622812b0cac0148957067a0bfc351889c81170b0c159407980f2321202ac7c70781010e1cc8028805f0a541f480a106c100a6198802f00522dac5bb819f16ba0ac417f4029805200bc712804300aa0b7c1898e2709aa1714269801b1cda0304088896680ab01541c584d3033e022c0088b8f09aa03cc048804116c502461298b6481170bfc5b14055953a067c54b80410129010e54d838b00862dd426a8c9518d62df41e885ff15de331c107824f18ce067c5ab404395360e2c0cf8b5705ea27cc19180f280771824667402992ba389402182df005e00d401480c1022a0f44303860d1b9e096c1dd857b0b1e08fc132811f024a2d5c0ab816f00aa298434c810906d2031a014c02f008600d4014803b020e043c18982a30116024408085f907060a9c15f851f0d0d00ee01a803b1bf61354534801b0989022e08781610202022c0b7402f805e2de445282c305022e4c2aa85f31a4a2e62017c38d12ae00bc0a38dbe82233384316409198ee182c17383c903fa099413881e3041a2d741e78b6480772d5c5bb8dfb07762df413283cf095100be0178043007602445c488a102222a72048c0911146066c57a82c305ba27e419e8b5d00822fac5cb409182ce057400b865b029e0244449415d85760574711809105930b0c43642bb8576224a0b3c33d02ce005c1618e23063d0aee1618e23151900ee5ba8b7700762d5c020833880772ddc19e803a82cf0b2c44e4043806a0a72017ce2f005e010a0aec65b1112276c065c2c305b900ee44f89f315360c6401d404387da0a841f680430576) (ReplayFast.packedGroup 6 0xd4005800101b2031c072831701ad039600580a105be000413d85c90c0e166c0728def033e156411f888f0a262b3a072c01d042e042206cc06100a6007401a82df00160004063827b01b230fc174828c81b300040a089aa80c3014c00e800b006a0b7c06c827b042a018407880d280c300042a985bf1bde11ac12c823f047a320c13281b5035a08242b781e3062e2f4a029c00b00c2014a06bc4f915a5028600084f915ad014e000805280c3002c0008c05006a0b7c005806101ae019c13d80e10142037e12c8165047a129c05c40678002019c61f8bd3033e03a400a88d080cf000418b8067062e3a340a08bd681af11ac12c867d0ab235c42794067802a019c174827680cf00040cf88d480c3002c000803500a60b7c06c827b000205640308259047a099460283171d2101860008215177900d60058001006a018403380df01ae0d9c1f4807d0d0a02e206bc11101a6007400084f91bde11ac12c819f0cfa2b5c549823f111e13d41338537196e2b3c18d8ad081a7000427c8ab280cf0184005800100ce30bc26880e480cf0384030800b00ce032e1f4807d01730d846f78d57028a1592033c1e70559018601a800b0002018410a80f1179501860b28d54806b002c000803500a713e456040358016000401a8c0101c2002c0008067014202e4029819f0215014e029806081730fa403e83611bde355c2b280d7049902860008bd700df13445ea406780020a540c081a100fe0f2413280670726004400a85f710b9019e0c083e900c3000458b40538002269c2a985bf00ce26aa01ac00104b2067c10a8165047a35541328c2b1796232c745873f0b7d002e0298035149600d4029800b00c228f4065819f028e21e201ac05300de00d4069408f803a028201ac06f00a6002c01a821501e22ada037c06100a6002c00e80cb011e02e403780c104b208f41328def047e092404c8ae080df0c542aa8e6908d6096465385ff04120f540d9806e8173311462182590632070c5ec8249018215542b78efd19c618441048c4105860a3c075408f8196014c030800b003a03bc0d58315003a15540ac8549194e17fc30886430b060f2c1e6854106ea023c17c81731dfa16d47168387017214f420d843d0a7612dc42240ef9886096433c831901823a340f98bd88197014c36089a080a703bc0658053001600740ae84c509aa296a0aec00b01e2002c00e80cb00a6018410a81c081df014c03080ef00a6002c030821501e22852077c4d5148d032e0b780530016018400e80ef04b2067c04d8239007208fc43a8a130492030471482170d921544239405380160074029819b019504fe01a82151579032e00580f10016007403080530196067c26a8c4f02ba0b72065c19f042a22c40658bdc80a705bc02940ef80c2134c072c6c11859014e0cf80610016007402986c117962f4c12c80e51d8a08f45eb82710181014e030800b003a014c36080df006a096409f80ee81bf00d456640538016018400e86c101be085412c823d0492099425080530725037e360821501be135412c8239187208fc364416f81e2002a069c03515bd0186030800b003a034c23b81e715c1059e01a8a8e80c3002c03080f1803a034e12c816e80c301840f38350819b046c13a406180c2002c12c823d04ca033412c8239047e007404c40cd8b62071c04d8009033e00d42d8848f003a0334445855502cd03362d8838b09a638fc5fd40618016007412c8239047a08fc1328061019a096411e8265047208fc04d8039003a085404c8a1280c3018412c823d04ca08e411f801d019b026404d800903ca00e426a8bd680c3096411e8265047208fc04d8039033e11ac23f8215003a185465b825f09a6320c37781bf11a1002e0058a27019a302c60b825900c2070c5e08249163636bc0f983d280c3067c078400b819a002c0698a25145a00d44ee838b09aa0184518867913c9034e066800b01a606dc26a819f04e506de00a819f0945034e12c803503ba19e4124823d04ca034c18a85c515922b2c0db8ab083bb030433980d3981e0c4456140d19b3e38fc60740cd8016033451381ef04a200d456283ed0b622c6c60b86471781033606680d30d7a09642d8816f14210336066801501a2067c05740d188d6034425140cd8016077406641e780fe079624982171ac202720eec259006a16c42a48239047a31dc11f8265190606d404e820903c62f141888ab081db03b44e040af89aa02ba0e6c23d047e099465b41c3847a099412f41c1943a28541898e2909aa030433c8a2082df08e411e823f04ca0262077c2490181002e00586c1002a03bc0cf88cc81df00540cf8e3681bf135446a40d181be11fa005c00b0d82288a04cccd519060824211400b8d822684360800b09aa26aa005c0d10d9a11b4342800b182e2b14605809917823a7c33c849e801707042aa85450c22330401c82910db219e412c8ed301de002c67581f9041230340b78c1e83830a4436c8ecd009106ae33c80c081a30344366419b862a0d5a0c1c5f30a4105be34e825e82cf0b0c2ff85f31c5a34ec695415d91c20b0c609414b91e20b0c60e400f801e299a09fcec515a5049600e899c82470c4c00a8700823f003c5c140f1803a03c2085c01510b904261d98dff0355041e0488b6881e3005446140ef88d616ea075c8d7065a239a057c4d311e9)))) (q (q (ReplayFast.packedGroup 6 0x3be701836281d70b6c62d40e9985e134461640dd9336006c49340db9236006c4c740c9859a264a053c97d0036245a03cc02103aa0164070822b022501360138075014e0584710403d920e31d44a440238496008c0a1804d00f200f40118c8b049607dc0bb825d0d4e09d201ec079009a00040668c8b009a00f413a40ad931601ae268898c807b01e41258023032a117422f804d02ea1a9c206803d02ee2434268890e807b00f403584d117e62fe426b8a2080d72fdc24e84d7143d008e1258239004601ac6d580ac80d701e4000806b131e01ac0268079032a322c12582390046117413a824f0c8a152c09883630706266c26888c901ba3072035c04d00f2065422f8c8b049608e4011845d04ea103412780011b9e152c09880c900d6036c287406b80d6134461c40c986c20d941b1838301ca0bb400b80eb01920bf443240e59cae0acc161814b09a223ba070cda10325037e17e8d6d0bda17bc63c860b0d521d7c17240c3852a149a056c25b01863bda03cc079009a03b203cc04d05a901ae0ba8c3703290136026806b07ce03a46b4406b809a16c4026824b07da02b40bb80231dee01ac1458079018711142a540ad86a60382026c0df01e2000407780fb032a117422f80230496322c2008ef704ca3c1c07e8107021e0744061818f03ea08844cf804d12fe16ac18780ad01c9041e000885c81fb065422e80fb01de03c41258239049e008c00080db134503c607780fb032a008c1258239049e03f406d80f1032a0134011824b191608e4783824f04ca18b4226810703a2063c0fa82210212134c4c587270b2a08341e88b4e8213093c4c187270b56083406b830f1a9a30c2083c30110c103c612580f109a62f7c6398c4c81e303c45ec40db8c06036c2d640fd88ba396c4dc40ef81f6008c0778001177a092c2008ef700c6041a07dc0df0216042407d83db032a013407e840102a6164c1b280eb0c3e0e0c18440fd832a11744c2819508ba03ec1ed81090216008c125840102a601341cc854b03a2063c0fa80fd1389042e125898118e626ca084c0fb0046092c2008ef700c625f4083c239049e0e6408b81d1031e07d4393820d133103ee08380fb01de065408482c1009a0a6c4df410988ba271a083c9b501f7065407780fb009a117426989bd137204061608d0681f7134c5ec824b01e331cc62140ef86fe092c5e08c73182d03ae3098dea81d30f6c0ca824b08be1b6c27382388073082c76b4017802e00e430140e5809a00044d289a3120607644d3408d811a17f430784b281c3322c137898281bf09bc645404d85fa013206dc1bd058e057a06cc20d062604ca06bc20d1d81034e102822681a300ec15a40cd935613444d440cb85aa03b2063c35115c1031643581bd1391030624883368173114c13040b7824a259a04cc17112d5025601d811e80f30a4c03c4091867a002a033c0670a02002c5ae80c504c5023e1388a6a80cf000401d895880a7355c2b2404380020ad201cccc7030500d618a8042802b1be40c0400b802a002c01a89f913e600044fa819f0d4a21b201ac015001600d401c8b7700022dca01cc03504b211ac00a800b0072000405b819f072e12e40298b6903e6156429c8d7280a709640058015006a00e411e82650002097c5c140398d822e0201ac00b0075005600583c5069e024400a834f0122096404d819f047a00e425c82651706097c08381f305a100563608b728017002c12c823d0136000c6f78165033e13e405b803504b208f40298def019602740da819f002a053c16c4053801605940cf8015042a35540298259047a09946f7823f033e00540a7809880a7000450e8a13142a048c438404b88860c3200ac00b09f2002c00a8def013609640cf80b702ca000c11e80359c0e031a00ac04b006a002c27c8def04b2067c05b823f047a0e0c132806707822a54448801504f2014c5718ae50636040456c8ae9011e2b22033c00b016e0e0c12c823d1bde08fc0cf84f9009600d403380c1012a032c04e81b501722af4448855904f22b8a05cc12b017217d42cd81c88197085c13a40b9958634c45654095833e0d3c09f8215156203ec445801d0129019e12c823d02ca35540f380cd02cd012e00580e1009637bc04d8259033e02dc11f81651c0e000c11e826500ce02e41ad813101b6126404c4067801602dc1c1804b006a096411e82650782067c06580c100ce034400a88c481a3002c01a804b016e0e0c06580c100ce0342065c259047a05940ed8d5504e901861ea8c928097038401a800b1bde026c12c819f02ca000c11e8061016e381c025806704f6031e05c813106b6036c1264067803a02dc1c18259047a09946f7823f033e0e4c2aa8c831c7e0f242f981b506c202741b28209072239a446e404b801602dc1c1806101c2019c02540b784b2133411e4067801609641248035177e2f140b28c95079202e2025c00b000201841978def047e067c12c80e1006a365c06084f302b20e0c7038067016e2f7445c8315002a1c14154804b190502de1198e3e80cf0e5c10a85590a72017a030c00b04b208f40b280e11aaa079c065827480a7073411c40358016000402980d70016031c02980d300c2028401a82df062e08443f1827b09f2037a029c0c700c2014c01a82df00160004033827b134e038400e8165016e02e2063c06100a6) (q (ReplayFast.packedGroup 6 0x1460288ea48073134c01c40338066002402c801703ea01b406a805903ea11740118079004e035c43f40479b9e096c1dd80470312061402d82650a22146c1dc83a31a92105c07f844b02d2133c05f833b046900ce00b802301ce0222004c017006600247588bd880130024011801700660dac0ba805300923374269865917ed014e5378be51782006c3fa4033802e008c01980530d9629fc00d80ba80a700cc029802300c2021626980dc80a700cc00b805305fe01d600d843880a708c432c8196809f008c7524033802e008c0198a7d188602146054033802e008c48f80c905fe1554019404d80c2086c12140338be6314c62a87eb182d00b6542803314e90026004835300e90026004807500a6008401181d1009e07d4115802d009a10b2016c02d006e3882026c023009a134c52f8a8b14f60f4406c404d89a6273432c899a8013014c017802304e2083c0108dfb03a2013c110822b009a388400481271abe366c264808f0882114c7374075802e260c029806d002e008438989bc80db005c01180c880a7008c029806d00ea396203ec02300c101d6269898b0026154c2d684d3138e1b4c4e8406d8602014a030c2ff1d49014e00b89ad002e008c029899280b702e411e4053937626fc73a891e80a3266443389a7050e24da023c46302a9011638f8680806b134c26a8c60805f032c00bc023002e00d4017805b085607fc7758219026a05aa01ac27119ca0fac63e857f1af600d2017c02f01f900f622f8124806b01d409d402f805e00d44c5801707d204d403e802306c235ec029813906ca0d8c1da8383081a0d9c00080dd01de37d469f82ef061e028c15780510bea17e4010857b0b9e0b5c01e82ed01ca008400b81350046074c023812909c212fc11c8061047e23cc5458ee915cd00f606e8116806b00d4017898a806b00bc01e80450046037401a845f040a013c0368c49189a0ae446f406d840203ac62e4035802e01b40108c75136a00d43728a5680db26d41008c5901be23ba01ec99b005f005c0008023005e00f41f4836700fa0d8c1b080ef087e0e0c6fa8d7b1a7e14e409c82ef061e0ccc05182af00a217fc0108cc71ae6134412780c5034500f6036845f005e0814027803c80db02b426d801709a201b40108c75136e00d4487406d89a2273c43580df136d00be00b80010046117402283e906ce01f41b1836101de10fc1c183b51bea35ec69f813905de0c3c19980a3055e00bc03c85f905ae173c0e98485097e01ac03084d113a5018610684ba808b03ec22e800108c6034c102802103a6132c241812909f60b5c22383470a560dca01ec4d1139221ac4db898d06aa274a00bc001002e250c00b803d004601142d8849119d209bc0f98945000a002412781ff03da08241118225034a16b41cc85fd1c4201844a04045808a005c4a7406190a638b4189894c808b11ec00bc03d0002008c00b80db008a124413781f3049e0182022c0fd002f00f40118017008a124413781f3049e0374030c1ff063a07b2022c017004601144cd80dd0402271a022c03d008a117401e8ec9002e26d401e801700c221a40a389d080c311747648023035215543088c11133a0cb44cc4017807a008c00b8061092233a413781ff03a207b409e839901610186011808d00da00f400b8045052a00841f7801b00c201fc0d08181196609941e48201120e0e4c499406180da0dc400d8023007a0a5400b802107de011406182df050a0e0c030808d06e2134406789c880db00f414a801700420fbc01180a705be0a141c180611b3e0472030ce5100c20672022c45d0811005e0228023007a01b400b40c3850a0bac4d740178352043c0f9824f0186213c00b89208187072c297818302050116011803d008a029e4c885b109b501b6011803d014e043c036408d89a224a2036c03d00da0232053c2951b0d023622e8ec9132101b601180458352145c4cc403d807a00044bf80c3004600f4053804501c60234036898081c700f405640c3804600f4053818c811b08044c2404592fa00f6022803d0002250a01ec045129e0114083800100462504061803d128a19ec040c3e71a8203bc6fa8df71a7e0ccc341403d806a008c0be8021011a00f4160808112990236010845d011a2532061c47b008b0114011800101b6048a022c0450046037408f4045820e04240718045022501b614a8130808b008c061806d124a2474022867b1ad217f408888f680db008406180011ce604cc17f852f05ee07544d982bf0d3e19ec17d8d69084e01b419940c38aaa0bfc37281831396271424480c282671554739818305ee26bc34f83051ad1044e083810901c6044a092c205009d038e0118125003604cc49082c1124a01142fe8deb05560e0c1898d6901c504ce00d8021052a008c22e8925011a038c098c48f0a4d049601181b1132219ec6b4819d07060bd44cc4111870604aa084c1070212136c088855503061c62088c05903ea0bfc2a985bf0a9e274a084c02309a23942083c1070222041c4c58107004606a44be86a302122202083c107004606a4091c2ff0002269a08fc2ff13a1045e17f8c20820f008c0d48107022b008c0d4811385fe2662088c00112fd043e0d4852f0586170a085c4db133504260e585f31c662162083c2ff0d4a219a07ec001019903ee14a84950a4d03c60d381150701) (ReplayFast.packedGroup 6 0x3400281a104ca124c03f8d590792192c00080171662301c00e8399001e2b541c98064802f003c00b800102f1005e032849300560104000801709a2014a00bc4d10141003e249807f1ab20f8432580250065003601580410006010a002c02b00060104249800500ce0254000804f1db10016002800f003200c4015824f0b8e082402d40058056000c002802d00ce003400280010056010400b402d8d2e00b2006c00d0056001400084930082192c0eb400d800a00d408d802d0056010400640358056003c00c8ebd049e00c604c8238805b0004015804100950016002802b00820332012c44903020f6405f808e800b003c0158003007600641518041000a009434b82191dda07d41268dcf04720434127817f037200b2012c02b00821a5c040400583020f64015804100fe10fc29c8003001e00ec00c8493000a00d40328051004a106402b830d04fa35d40528eed03ea093411c824f035e05fc01881b90092218a02bc18107b2124c09b807f087e112421b834b011d01462498137045201fc21f802700a2112421b80bd064237c41a380a907fe03d40384051830209f40438056806b06041ec82a300fe124c0158083006a0264224823900a237c204cc02b00060932047c07f04320ca4055400f8056000c007808f09a2249a047c03f1251011e6e58ead06c500ae02381910055018e0318df0808f011c015c07712e200044b68979005625bc047809392ee0c4c04c8700811f25ac015896f12ee0c4c0478975039e117c4b98195058a2452047c295005625bc17e810112e6361c047403187b2113422482e10061023e268897a805700ac2d8808d80f625ea015c191008d004e009802a8117084418983fb0e8a0a6473d404b89260c9c02586048113000c01f803a810f08946a54085807e031a040c07f0926027c045804b9aea0fd4203804a806303c423e400b8062002a03ec4ab094a0d246b1403790ae25dc01b896a80f713444bc40798dd2002a03bc4d312f101d601d8b5880cb24342688065121d01a60328a0f09a22832032c0690016017e0e28259013a01940bd805e80db0004040406991fa0186001803f00cd017622f8194807300e45d0405b80fe123201ac30d0069015e114816d00c601c2029c137166601fc0d082891ab10146127838307ed013e03b83e3064e181434b841f07e20adc212805d1b5101060018040809b024c1b083631bee015a024c29509ed011e10e800a808b000c5b9803f181100e60018b69007e2f5a01bc313024100ce23e82e106f200cc225403585e63634178403384fa355a011c03f01d1006e01f80ac801b00040194007801a001c01f82d4800f001c006803f000203b2006c0070006000428c4007800e003401f80cc801b001c0018958800f006c0118007001900ce18186ce800f00740018041000d008e00d8023005f00fc4db84d11369008e006801b004600fc065402d815e0a7a011c01d007e145c002401b800600ea00bc03513790036085803f0006255a003c2ff000b274c26889d0800700bc001845f0912001413782031b8a088c6ea4005800600f40028353000e006c18d8002800b003401181a9005e000c00b800506d622cc5378be90cc617cc7098e3317c60d745e64005804606a4001802f002e008c2aa82ff0be6239c62a8a851c660414002400d804606a400681150091003600b802d1781001e001803d000600bc003800c805b005c0ad40078912117c293800701a50036006801b06a5003601180170036000c01781510019006e00d80230352134c03082ff016600cc610401b802e008c0d482ff000a2a12006cbd914de2f9c5e68be311660c4c3454003805e000c2d8800d06a6005c4c1800d802e008c006801b006e011c030401b802e008c0278a84801b003417f801700e900360168003001a008400d80f309a61bcc52c401b803608c2016c023002e0df40018293005e123c293802d006f032417f402d891e0fb40cc8c5118aa305c59d8371005a00dc19a816315ba035c10f8481149500b600d80451861003600b8023001a013401c800d005a0bfa01cc003052600bc2478527001a021c11884d300673a6462d402d8036004c11b400d80060a4c017848f0a4e005c011800d15062a040168886801b000c149802f091e149c00b802301ce0bfc002cc5118aa305c74a88e6800700bc0018023092209bc28683bb0066003467481f3047600141278187031607b410482251c4206a42e34033818213940f940038006005c011835317b20dac029400988ba009c03c400380a20024001805903ea00cc06a802300b207d422e854918ee077c03c802700710146019804780460212001c033000601b400180090066117400b802300d2011c389866c808f086c0098a728007016c0048463005e00cc22e8017004601f4008800500060fe41be8307029a011c37982ff00f60c3c02883a108ea199203ec00908ba01f41dd81d3032607d413280230352326203ec05b0066008c004846308ba074c05a819303ea08840d482ff0a92326463b826503be08f401c807b061e3534028407b9c522532036c0110175016e0048033005e37ec02d801105fe008c0178271000a049c0ab8011041e093c059807d09a601ec573405b805e083c0e98dfb08c611740c981f5045a120c26f8023005e083c127808f08ae1c9c10680390a8e))) (q (ReplayFast.packedGroup 5 0x3e007808c800b0054003801f0022010400b8003007600145e480f9003a006c45e401f8022001c0208017000600ec00284d1178e03e400e88bb003716cc006823d008e08e400884ef049a0e0c00f812b01e6019200bc005004500564bb808d001a08f413280110cf635a4032838307820062006c00d000e001400a8011003600ea006c00b0032002c03d800d05be002c008897b002e123c1f38d6900ca25dc1c184e700a9003600880150076003401f800f800e0092006c011002a00ec005800512de00345cf801d00410036005896b001625bc0088015007600340074021801a00140f0401580160054001800112de11740ca800d12ee00640a4802903aa016401081f51b8601a4013800901c203dc0314029802200340a48036803300144b4401580021174001800b08c611fc046401180160042009c17b00f1004600a8007002500060058001000e0044009400180220004002897e8023002c00c801112d500660038005003200a4001800500610066008800b000a2f1c0028969007e01aa008c011000a2614003800b12e500460168019000e004401a802f006500d6003800b12dd00460168019000e00d40088200806b006400382c100ca0ff4019c00b12ed00660028989003200c600589688033000c00c803a805f0bf4080402d801a00b4001800b12e900b60068005005a2fb4003800b176900b601d801d04010036006802d000e00ba008c011078603cc08c402f80160232016c00d004b0014056402397fa13445fd400b8136017c0054015800a00040378038802700044b6400d852a003415e800d040a122414a8cff0732017400a800300460b7c012802d059e08f411d824f047e215c48a8013125d00b622f807c804b0d8c0268096804713fc4b7801700d9005601e800d8122003400a803f12d500560068091000a0052006c0910002003403a8005000e2552006c03f01220a546e3801d000225b42aa800c802f25bc33d897a802b2d5c0038b66801f001c0978974801b060c4b94005802a003c015800d007e00140008017008a145c6114017802a003c002800109a2301c28b8c20802b00ac002800d002a17c400786e50a2e272c0e789c4802b00ac006803f01f9003e006802b007e000c011400d8056000c033800109da0342002c02b0006003401d802b0006005c020800500460e6401284d1002e00ac0078065054a01044a8802b002e010400a893a804b005c152894f0056000c00b8041000a008c1cc800f00ca005449c4023803a02dc268899a803306ec1608e110d1a17d40968632802f00ac001801700e6019a00bc02f0055003600680010056000c0118b7e801b) (q (ReplayFast.packedGroup 2 0x401580051381000e1a98001001a2dac001800b17490036000817501220214004c077000225c2002c4ed00c10006000800d000a119c009400587320014008800f011225bc0008015002e11740ca8059001207d403289770032022c4b54017800a00440078089012625ba00ac0050022003c044802912dd) (ReplayFast.packedGroup 0 0x400580088003001c00180010056001416a4001801a134400089be801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22317 : (runProg 6 (evenMask 217) (s22317,get4 s22317 0) p22317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h88 h89 h98 h119 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u88 Z1645 88) 96)
  have u94 := (R u96 (R u88 Z1649 88) 96)
  have u92 := (R u96 (R u88 Z1652 88) 96)
  have u80 := (R u96 (R u88 Z1655 88) 96)
  have u128 := (R u96 (R u88 Z1656 88) 96)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s22317 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R Z6045 u6 6) u70 70),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u88 Z1125 88),Z7094,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u48 Z2361 48),(R Z7733 u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3654⟩,⟨⟨(R Z244 u70 70),Z6752,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u32 Z1576 32),Z7272,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2675,Z4152⟩,⟨⟨(R Z560 u73 73),(R (R (R Z6891 u6 6) u70 70) u98 98),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1953,(R Z7413 u98 98),Z1953,Z1953⟩,(R u57 Z3106 57),Z4927⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z6974 u6 6) u70 70),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z2188 u98 98) u122 122),Z7532,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3425,Z5094⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6193 u98 98),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 (R u88 Z1229 88) 96),Z7117,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7763 u98 98) u119 119) u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3733⟩,⟨⟨Z343,Z6798,Z343,Z343⟩,⟨(R (R Z1737 u33 33) u50 50),Z7315,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R (R Z2757 u50 50) u53 53),Z4746⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z6911 u6 6) u70 70),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z2007,(R (R Z7449 u98 98) u119 119),Z2007,Z2007⟩,(R Z3156 u121 121),Z4946⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7002 u6 6) u70 70),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u123 Z2232 123),Z7569,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3495,Z5203⟩⟩,⟨⟨⟨Z153,(R Z6613 u119 119),Z153,Z153⟩,⟨Z1325,Z7147,Z1325,Z1325⟩,⟨(R u112 Z2473 112),Z7797,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3824⟩,⟨⟨(R u88 Z398 88),(R Z6840 u98 98),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1821,(R Z7353 u98 98),Z1821,Z1821⟩,Z2841,Z4769⟩,⟨⟨Z671,(R (R (R Z6936 u6 6) u70 70) u98 98),Z671,Z671⟩,⟨(R u112 Z2061 112),Z7474,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3284 32) 48),Z4967⟩,⟨⟨(R Z1014 u24 24),(R (R Z7021 u6 6) u70 70),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u112 Z2281 112),(R Z7645 u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3525,Z5258⟩⟩,⟨⟨⟨Z184,(R (R Z6724 u6 6) u70 70),Z184,Z184⟩,⟨(R u32 Z1424 32),Z7202,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2574 u98 98) u122 122),(R (R Z7850 u119 119) u122 122),(R (R Z2574 u98 98) u122 122),(R (R Z2574 u98 98) u122 122)⟩,Z3877⟩,⟨⟨Z512,Z6862,Z512,Z512⟩,⟨Z1873,Z7382,Z1873,Z1873⟩,(R u123 Z3035 123),Z4908⟩,⟨⟨Z761,(R (R Z6954 u6 6) u70 70),Z761,Z761⟩,⟨(R (R Z2134 u73 73) u121 121),Z7496,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3339,Z5020⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7063,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2332,Z7666,Z2332,Z2332⟩,Z3614,Z5379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6065 u6 6) u70 70),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z7101,Z1148,Z1148⟩,⟨(R u112 Z2377 112),(R Z7740 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3663⟩,⟨⟨Z310,Z6765,Z310,Z310⟩,⟨(R u32 Z1630 32),(R Z7283 u119 119),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u113 Z2712 113),Z4216⟩,⟨⟨Z565,(R (R Z6896 u6 6) u70 70),Z565,Z565⟩,⟨(R Z1974 u70 70),Z7425,(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u57 Z3118 57),Z4931⟩,⟨⟨Z926,(R (R (R Z6978 u6 6) u70 70) u119 119),Z926,Z926⟩,⟨Z2202,Z7539,Z2202,Z2202⟩,Z3434,Z5107⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6293,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 (R u88 Z1238 88) 96),(R Z7131 u98 98),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u112 Z2433 112),Z7770,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3759⟩,⟨⟨Z348,Z6805,Z348,Z348⟩,⟨(R (R Z1787 u3 3) u33 33),Z7320,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2784,Z4751⟩,⟨⟨Z647,(R (R Z6916 u6 6) u70 70),Z647,Z647⟩,⟨Z2018,Z7454,Z2018,Z2018⟩,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4951⟩,⟨⟨Z979,(R (R (R Z7006 u6 6) u70 70) u122 122),Z979,Z979⟩,⟨Z2242,(R Z7589 u98 98),Z2242,Z2242⟩,Z3501,Z5215⟩⟩,⟨⟨⟨Z160,Z6685,Z160,Z160⟩,⟨Z1333,Z7153,Z1333,Z1333⟩,⟨(R u112 Z2481 112),(R Z7805 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3830⟩,⟨⟨(R Z484 u9 9),(R Z6847 u98 98),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1843,(R (R Z7358 u98 98) u119 119),Z1843,Z1843⟩,(R Z2866 u24 24),Z4774⟩,⟨⟨(R Z697 u6 6),(R (R Z6940 u6 6) u70 70),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u112 Z2070 112),(R Z7479 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3321,Z4972⟩,⟨⟨Z1019,(R (R Z7026 u6 6) u70 70),Z1019,Z1019⟩,⟨Z2295,(R Z7651 u98 98),Z2295,Z2295⟩,Z3533,Z5270⟩⟩,⟨⟨⟨Z188,(R (R (R Z6728 u6 6) u70 70) u122 122),Z188,Z188⟩,⟨(R Z1489 u25 25),Z7214,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u123 (R u113 Z2615 113) 123),Z3884⟩,⟨⟨Z531,(R Z6866 u122 122),Z531,Z531⟩,⟨Z1899,(R Z7394 u119 119),Z1899,Z1899⟩,(R u123 Z3045 123),Z4913⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z6959 u6 6) u70 70),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z2145,Z7503,Z2145,Z2145⟩,Z3357,Z5058⟩,⟨⟨Z1082,Z7077,Z1082,Z1082⟩,⟨Z2339,(R Z7670 u122 122),Z2339,Z2339⟩,Z3620,Z5480⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6081 u6 6) u70 70),Z35,Z35⟩,⟨Z1164,(R Z7108 u98 98),Z1164,Z1164⟩,⟨(R u112 Z2387 112),(R (R Z7745 u98 98) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3670⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z6775 u119 119),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7297 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2725 113),Z4733⟩,⟨⟨Z595,(R (R Z6902 u6 6) u70 70),Z595,Z595⟩,⟨Z1988,(R Z7430 u119 119),Z1988,Z1988⟩,Z3140,Z4935⟩,⟨⟨(R Z931 u81 81),(R (R (R Z6993 u6 6) u70 70) u98 98),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z2219,Z7545,Z2219,Z2219⟩,Z3447,Z5138⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6409 u98 98),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 (R u88 Z1245 88) 96),(R Z7136 u98 98),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨(R u112 Z2437 112),(R Z7778 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3794⟩,⟨⟨Z352,Z6821,Z352,Z352⟩,⟨Z1796,(R Z7333 u98 98),Z1796,Z1796⟩,Z2796,Z4759⟩,⟨⟨Z654,(R (R (R Z6922 u6 6) u70 70) u98 98),Z654,Z654⟩,⟨(R Z2027 u119 119),(R Z7458 u122 122),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3211,Z4958⟩,⟨⟨(R Z986 u81 81),(R (R Z7011 u6 6) u70 70),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u48 Z2260 48),(R Z7608 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3510,Z5226⟩⟩,⟨⟨⟨Z172,(R (R Z6715 u6 6) u70 70),Z172,Z172⟩,⟨Z1368,(R Z7159 u119 119),Z1368,Z1368⟩,⟨(R u113 Z2509 113),(R Z7819 u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3859⟩,⟨⟨Z501,(R Z6852 u119 119),Z501,Z501⟩,⟨Z1854,Z7365,Z1854,Z1854⟩,(R u57 (R u49 Z2898 49) 57),Z4779⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z6945 u6 6) u70 70),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z2084,(R Z7485 u119 119),Z2084,Z2084⟩,Z3325,Z4976⟩,⟨⟨(R u88 Z1027 88),(R (R (R (R Z7031 u6 6) u70 70) u119 119) u122 122),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2313,Z7655,Z2313,Z2313⟩,Z3568,Z5313⟩⟩,⟨⟨⟨Z192,Z6736,Z192,Z192⟩,⟨(R u89 Z1511 89),(R Z7235 u122 122),(R u89 Z1511 89),(R u89 Z1511 89)⟩,Z2647,Z3984⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6873,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1920,Z7402,Z1920,Z1920⟩,(R u123 (R Z3049 u121 121) 123),Z4919⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6964 u6 6) u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2156,Z7511,Z2156,Z2156⟩,Z3388,Z5065⟩,⟨⟨(R Z1093 u81 81),Z7083,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2344,(R Z7675 u122 122),Z2344,Z2344⟩,Z3639,Z5544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6129 u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1177 88),Z7112,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2401,(R (R Z7751 u98 98) u122 122),Z2401,Z2401⟩,Z3706⟩,⟨⟨Z330,Z6786,Z330,Z330⟩,⟨Z1725,Z7308,Z1725,Z1725⟩,Z2748,Z4740⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R Z6907 u6 6) u70 70) u98 98),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1996,(R Z7445 u98 98),Z1996,Z1996⟩,Z3147,Z4941⟩,⟨⟨Z936,(R (R (R (R Z6997 u6 6) u70 70) u98 98) u119 119),Z936,Z936⟩,⟨Z2228,(R (R Z7561 u119 119) u122 122),Z2228,Z2228⟩,Z3455,Z5195⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6557 u98 98) u122 122),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z7140,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2467 48),Z7786,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3816⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R Z6825 u119 119),(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1814,Z7337,Z1814,Z1814⟩,(R (R Z2809 u51 51) u53 53),Z4763⟩,⟨⟨(R Z666 u73 73),(R (R (R Z6929 u6 6) u70 70) u122 122),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u48 Z2041 48),Z7469,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R (R Z3261 u95 95) u119 119) u128 128),Z4962⟩,⟨⟨Z992,(R (R Z7016 u6 6) u70 70),Z992,Z992⟩,⟨(R u112 Z2274 112),Z7622,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3519,Z5238⟩⟩,⟨⟨⟨Z178,(R (R Z6719 u6 6) u70 70),Z178,Z178⟩,⟨(R u123 (R u89 Z1401 89) 123),(R (R Z7167 u119 119) u122 122),(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7834 u122 122),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3866⟩,⟨⟨(R Z506 u73 73),Z6857,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1867 u98 98),(R Z7373 u119 119),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u57 Z2950 57),Z4904⟩,⟨⟨Z735,(R (R Z6950 u6 6) u70 70),Z735,Z735⟩,⟨(R (R Z2105 u9 9) u33 33),Z7492,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3331,Z5004⟩,⟨⟨(R Z1039 u92 92),Z7053,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2326,Z7660,Z2326,Z2326⟩,Z3594,Z5374⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6741,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1530 32),(R Z7261 u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2665,Z4064⟩,⟨⟨Z555,(R (R Z6885 u6 6) u70 70),Z555,Z555⟩,⟨Z1925,Z7406,Z1925,Z1925⟩,(R Z3077 u59 59),Z4923⟩,⟨⟨Z895,(R (R (R Z6968 u6 6) u70 70) u122 122),Z895,Z895⟩,⟨Z2169,(R (R Z7527 u98 98) u119 119),Z2169,Z2169⟩,Z3397,Z5070⟩,⟨⟨Z1102,Z7088,Z1102,Z1102⟩,⟨Z2348,Z7681,Z2348,Z2348⟩,Z3645,Z5666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6053 u6 6) u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,(R Z7097 u98 98),Z1128,Z1128⟩,⟨(R u48 Z2362 48),(R Z7734 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3656⟩,⟨⟨Z300,(R Z6754 u98 98),Z300,Z300⟩,⟨(R u32 Z1578 32),Z7273,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2676,Z4160⟩,⟨⟨(R Z561 u73 73),(R (R Z6892 u6 6) u70 70),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1958,Z7414,Z1958,Z1958⟩,Z3108,Z4928⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z6975 u6 6) u70 70),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z2189,(R Z7535 u119 119),Z2189,Z2189⟩,Z3427,Z5096⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6205,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u88 Z1232 88) 96),(R Z7128 u98 98),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R u112 Z2430 112),(R (R Z7765 u98 98) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3739⟩,⟨⟨Z344,Z6799,Z344,Z344⟩,⟨Z1765,(R Z7316 u119 119),Z1765,Z1765⟩,Z2778,Z4747⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z6912 u6 6) u70 70),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z2010,(R (R Z7450 u98 98) u122 122),Z2010,Z2010⟩,(R Z3157 u121 121),Z4947⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7003 u6 6) u70 70),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u123 Z2234 123),Z7570,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3496,Z5208⟩⟩,⟨⟨⟨Z154,Z6625,Z154,Z154⟩,⟨Z1327,(R Z7148 u119 119),Z1327,Z1327⟩,⟨(R u112 Z2474 112),(R Z7799 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3825⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z6841 u98 98),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1822,(R Z7354 u98 98),Z1822,Z1822⟩,Z2861,Z4770⟩,⟨⟨(R Z692 u6 6),(R (R Z6937 u6 6) u70 70),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u112 Z2064 112),(R Z7475 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3317,Z4969⟩,⟨⟨(R Z1015 u24 24),(R (R Z7022 u6 6) u70 70),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u112 Z2285 112),(R Z7646 u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3528,Z5259⟩⟩,⟨⟨⟨Z185,(R (R Z6725 u6 6) u70 70),Z185,Z185⟩,⟨(R u32 Z1426 32),(R Z7205 u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u123 (R u113 Z2603 113) 123),Z3880⟩,⟨⟨Z518,Z6863,Z518,Z518⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7384 u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u123 Z3042 123),Z4910⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R (R (R Z6955 u6 6) u70 70) u119 119),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7498 u122 122),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3341,Z5035⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7068,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2333,Z7667,Z2333,Z2333⟩,Z3615,Z5422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6073 u6 6) u70 70),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1160,Z7102,Z1160,Z1160⟩,⟨(R u112 Z2378 112),(R Z7741 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3665⟩,⟨⟨Z320,Z6767,Z320,Z320⟩,⟨(R u32 Z1634 32),(R (R Z7287 u119 119) u122 122),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u113 Z2713 113),Z4220⟩,⟨⟨Z567,(R (R (R Z6897 u6 6) u70 70) u119 119),Z567,Z567⟩,⟨(R (R Z1975 u70 70) u98 98),Z7427,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,Z3121,Z4932⟩,⟨⟨Z927,(R (R (R Z6979 u6 6) u70 70) u122 122),Z927,Z927⟩,⟨Z2204,Z7540,Z2204,Z2204⟩,Z3443,Z5109⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6321,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 (R u88 Z1241 88) 96),(R Z7132 u98 98),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u112 Z2434 112),(R Z7772 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3761⟩,⟨⟨Z349,Z6811,Z349,Z349⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7322 u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2785,Z4754⟩,⟨⟨Z648,(R (R Z6917 u6 6) u70 70),Z648,Z648⟩,⟨Z2021,Z7455,Z2021,Z2021⟩,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4952⟩,⟨⟨(R Z983 u81 81),(R (R Z7008 u6 6) u70 70),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u48 Z2243 48),(R (R Z7593 u98 98) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3503,Z5216⟩⟩,⟨⟨⟨Z161,(R Z6697 u119 119),Z161,Z161⟩,⟨(R u89 Z1341 89),(R Z7154 u119 119),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),(R Z7808 u119 119),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,Z3831⟩,⟨⟨Z496,Z6848,Z496,Z496⟩,⟨Z1850,(R Z7361 u98 98),Z1850,Z1850⟩,(R u88 Z2879 88),Z4775⟩,⟨⟨Z704,(R (R Z6941 u6 6) u70 70),Z704,Z704⟩,⟨(R u112 Z2071 112),(R Z7480 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3322,Z4973⟩,⟨⟨(R u88 Z1021 88),(R (R (R Z7027 u6 6) u70 70) u119 119),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2304,Z7652,Z2304,Z2304⟩,Z3540,Z5271⟩⟩,⟨⟨⟨Z189,(R (R Z6730 u6 6) u70 70),Z189,Z189⟩,⟨Z1490,(R Z7217 u98 98),Z1490,Z1490⟩,(R u123 (R u113 Z2616 113) 123),Z3886⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6868,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1912,Z7398,Z1912,Z1912⟩,(R u123 (R Z3046 u121 121) 123),Z4915⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R (R Z6961 u6 6) u70 70) u98 98),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z2146,Z7505,Z2146,Z2146⟩,Z3359,Z5059⟩,⟨⟨(R Z1089 u81 81),(R Z7078 u119 119),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2340,Z7672,Z2340,Z2340⟩,Z3632,Z5511⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z6085 u6 6) u70 70) u119 119),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z7109,Z1167,Z1167⟩,⟨(R u112 Z2389 112),(R Z7747 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3677⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z6779,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7298,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2726 113),Z4734⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z6903 u6 6) u70 70),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1989,(R Z7431 u122 122),Z1989,Z1989⟩,Z3141,Z4936⟩,⟨⟨(R Z932 u81 81),(R (R (R Z6994 u6 6) u70 70) u98 98),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u123 Z2223 123),(R Z7548 u119 119),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3451,Z5140⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6429,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 (R u88 Z1247 88) 96),Z7137,(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨(R u48 Z2460 48),Z7781,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3799⟩,⟨⟨Z353,Z6822,Z353,Z353⟩,⟨Z1798,Z7334,Z1798,Z1798⟩,Z2797,Z4760⟩,⟨⟨Z658,(R (R Z6926 u6 6) u70 70),Z658,Z658⟩,⟨(R Z2028 u119 119),Z7460,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3234 u59 59),Z4959⟩,⟨⟨(R Z988 u81 81),(R (R (R Z7012 u6 6) u70 70) u119 119),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u48 Z2261 48),Z7611,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3512,Z5227⟩⟩,⟨⟨⟨Z173,(R (R Z6716 u6 6) u70 70),Z173,Z173⟩,⟨Z1377,(R Z7160 u122 122),Z1377,Z1377⟩,⟨(R u113 Z2511 113),(R Z7823 u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3860⟩,⟨⟨Z502,(R Z6853 u122 122),Z502,Z502⟩,⟨Z1863,(R Z7366 u119 119),Z1863,Z1863⟩,(R u57 (R u49 Z2901 49) 57),Z4782⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R (R Z6946 u6 6) u70 70),(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,⟨(R u57 Z2086 57),(R Z7487 u122 122),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326,Z4978⟩,⟨⟨(R u88 Z1028 88),(R (R (R Z7033 u6 6) u70 70) u119 119),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2314,(R Z7656 u119 119),Z2314,Z2314⟩,Z3569,Z5330⟩⟩,⟨⟨⟨Z193,(R Z6738 u98 98),Z193,Z193⟩,⟨Z1512,(R Z7249 u98 98),Z1512,Z1512⟩,Z2648,Z4052⟩,⟨⟨Z544,(R (R Z6878 u119 119) u122 122),Z544,Z544⟩,⟨Z1922,Z7403,Z1922,Z1922⟩,(R u123 (R Z3051 u121 121) 123),Z4920⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6965 u6 6) u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2158,(R Z7522 u98 98),Z2158,Z2158⟩,Z3392,Z5066⟩,⟨⟨(R Z1094 u81 81),(R Z7085 u98 98),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2345,Z7677,Z2345,Z2345⟩,Z3641,Z5545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6133,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1180 88),Z7113,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u48 Z2402 48),(R Z7753 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3708⟩,⟨⟨Z335,Z6787,Z335,Z335⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7310 u98 98),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2750,Z4742⟩,⟨⟨Z618,(R (R Z6908 u6 6) u70 70),Z618,Z618⟩,⟨Z2001,(R Z7446 u98 98),Z2001,Z2001⟩,Z3151,Z4942⟩,⟨⟨Z941,(R (R (R (R Z6998 u6 6) u70 70) u98 98) u122 122),Z941,Z941⟩,⟨(R u123 Z2229 123),(R Z7563 u119 119),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3488,Z5198⟩⟩,⟨⟨⟨Z139,(R Z6585 u119 119),Z139,Z139⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7142 u122 122),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2469 48),(R Z7787 u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3820⟩,⟨⟨(R u88 Z385 88),(R Z6826 u122 122),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1815,Z7338,Z1815,Z1815⟩,(R (R Z2810 u51 51) u53 53),Z4764⟩,⟨⟨(R Z667 u73 73),(R (R Z6931 u6 6) u70 70),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u48 Z2047 48),(R Z7470 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4964⟩,⟨⟨Z993,(R (R Z7017 u6 6) u70 70),Z993,Z993⟩,⟨(R u112 Z2275 112),(R Z7623 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3521,Z5240⟩⟩,⟨⟨⟨Z179,(R (R (R Z6721 u6 6) u70 70) u98 98),Z179,Z179⟩,⟨(R u123 (R u89 Z1402 89) 123),(R Z7169 u119 119),(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u113 Z2549 113),(R (R Z7837 u119 119) u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3868⟩,⟨⟨(R Z507 u73 73),Z6858,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R Z1868 u98 98),Z7377,(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2962,Z4905⟩,⟨⟨Z738,(R (R Z6951 u6 6) u70 70),Z738,Z738⟩,⟨Z2110,Z7493,Z2110,Z2110⟩,Z3333,Z5006⟩,⟨⟨Z1042,Z7054,Z1042,Z1042⟩,⟨Z2327,Z7661,Z2327,Z2327⟩,Z3595,Z5375⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6742,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1533 32),(R Z7262 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2668,Z4068⟩,⟨⟨Z556,(R (R Z6887 u6 6) u70 70),Z556,Z556⟩,⟨Z1929,(R Z7407 u119 119),Z1929,Z1929⟩,(R u123 Z3086 123),Z4924⟩,⟨⟨Z900,(R (R Z6970 u6 6) u70 70),Z900,Z900⟩,⟨(R Z2184 u98 98),(R (R Z7528 u98 98) u122 122),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3412,Z5072⟩,⟨⟨(R (R Z1116 u6 6) u24 24),Z7089,(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,⟨(R u48 Z2349 48),(R (R Z7682 u119 119) u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3647,Z5764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6061 u6 6) u70 70) u98 98),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1134 88),Z7098,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u112 Z2375 112),(R (R Z7737 u98 98) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3660⟩,⟨⟨Z308,Z6755,Z308,Z308⟩,⟨(R u32 Z1579 32),(R Z7274 u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2677,Z4168⟩,⟨⟨(R Z562 u73 73),(R (R Z6894 u6 6) u70 70),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z7420 u122 122),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,Z3115,Z4929⟩,⟨⟨Z923,(R (R Z6976 u6 6) u70 70),Z923,Z923⟩,⟨Z2193,(R Z7536 u122 122),Z2193,Z2193⟩,Z3428,Z5098⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z6221 u122 122),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u96 (R u88 Z1235 88) 96),(R Z7129 u98 98),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R u112 Z2431 112),(R (R Z7767 u98 98) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3756⟩,⟨⟨Z345,(R Z6802 u119 119),Z345,Z345⟩,⟨Z1770,(R Z7317 u122 122),Z1770,Z1770⟩,Z2782,Z4749⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z6913 u6 6) u70 70) u119 119),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z2014,(R Z7452 u98 98),Z2014,Z2014⟩,Z3181,Z4948⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7004 u6 6) u70 70),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u123 Z2235 123),Z7571,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3498,Z5212⟩⟩,⟨⟨⟨Z158,(R Z6639 u119 119),Z158,Z158⟩,⟨(R Z1328 u25 25),(R Z7149 u122 122),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2477 112),Z7802,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3828⟩,⟨⟨Z459,(R (R Z6844 u98 98) u119 119),Z459,Z459⟩,⟨Z1828,(R Z7355 u98 98),Z1828,Z1828⟩,(R Z2864 u24 24),Z4771⟩,⟨⟨(R Z693 u6 6),(R (R Z6938 u6 6) u70 70),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u112 Z2065 112),(R Z7476 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3319,Z4970⟩,⟨⟨(R u88 Z1016 88),(R (R (R Z7023 u6 6) u70 70) u119 119),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u112 Z2286 112),(R (R Z7648 u98 98) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3530,Z5261⟩⟩,⟨⟨⟨Z186,(R (R Z6726 u6 6) u70 70),Z186,Z186⟩,⟨Z1466,Z7208,Z1466,Z1466⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨Z519,Z6864,Z519,Z519⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7388 u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u123 Z3043 123),Z4911⟩,⟨⟨(R Z772 u80 80),(R (R (R Z6956 u6 6) u70 70) u122 122),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2136,Z7500,Z2136,Z2136⟩,Z3351,Z5055⟩,⟨⟨Z1076,(R Z7072 u98 98),Z1076,Z1076⟩,⟨Z2334,Z7668,Z2334,Z2334⟩,Z3616,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6075 u6 6) u70 70),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,(R Z7104 u122 122),Z1161,Z1161⟩,⟨(R u112 Z2385 112),(R Z7743 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3666⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z6769 u98 98),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1637 32),Z7293,(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u113 Z2714 113),Z4228⟩,⟨⟨Z591,(R (R (R Z6898 u6 6) u70 70) u122 122),Z591,Z591⟩,⟨(R (R Z1976 u70 70) u98 98),Z7428,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,(R u57 Z3124 57),Z4933⟩,⟨⟨Z928,(R (R Z6981 u6 6) u70 70),Z928,Z928⟩,⟨Z2217,(R Z7542 u119 119),Z2217,Z2217⟩,Z3445,Z5111⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6323,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 (R u88 Z1242 88) 96),(R (R Z7133 u98 98) u119 119),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨(R u112 Z2435 112),(R Z7773 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3763⟩,⟨⟨Z350,(R Z6819 u98 98),Z350,Z350⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7324,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2786,Z4757⟩,⟨⟨Z652,(R (R Z6918 u6 6) u70 70),Z652,Z652⟩,⟨Z2025,Z7456,Z2025,Z2025⟩,(R (R Z3208 u94 94) u128 128),Z4955⟩,⟨⟨(R Z984 u81 81),(R (R Z7009 u6 6) u70 70),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u48 Z2248 48),(R (R Z7594 u98 98) u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3505,Z5217⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z6713 u6 6) u70 70),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R (R Z1359 u92 92) u94 94) u122 122),(R Z7155 u122 122),(R (R (R Z1359 u92 92) u94 94) u122 122),(R (R (R Z1359 u92 92) u94 94) u122 122)⟩,⟨(R u113 Z2506 113),(R (R Z7812 u119 119) u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3832⟩,⟨⟨Z497,Z6849,Z497,Z497⟩,⟨Z1852,Z7362,Z1852,Z1852⟩,(R u88 Z2882 88),Z4777⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z6942 u6 6) u70 70) u119 119),(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,⟨(R u112 Z2074 112),Z7482,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3323,Z4974⟩,⟨⟨(R u88 Z1022 88),(R (R (R Z7028 u6 6) u70 70) u122 122),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2310,Z7653,Z2310,Z2310⟩,Z3564,Z5272⟩⟩,⟨⟨⟨Z190,Z6734,Z190,Z190⟩,⟨(R u89 Z1509 89),(R Z7228 u98 98),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u113 Z2617 113),Z3976⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6870 u119 119),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1918,Z7399,Z1918,Z1918⟩,(R u123 (R Z3047 u121 121) 123),Z4916⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6962 u6 6) u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2150,(R Z7508 u119 119),Z2150,Z2150⟩,Z3384,Z5060⟩,⟨⟨(R Z1090 u81 81),(R Z7079 u122 122),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2341,Z7673,Z2341,Z2341⟩,Z3633,Z5542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z6089 u6 6) u70 70) u122 122),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1173 u24 24),Z7110,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u112 Z2390 112),(R Z7749 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3684⟩,⟨⟨Z328,(R Z6783 u98 98),Z328,Z328⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7303 u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2731 u119 119),Z4736⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z6904 u6 6) u70 70),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1990,Z7433,Z1990,Z1990⟩,Z3145,Z4938⟩,⟨⟨(R Z933 u81 81),(R (R (R Z6995 u6 6) u70 70) u98 98),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z2224,(R Z7549 u122 122),Z2224,Z2224⟩,Z3452,Z5142⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6541 u98 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1250 88),Z7138,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u48 Z2463 48),(R Z7783 u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3800⟩,⟨⟨Z360,Z6823,Z360,Z360⟩,⟨Z1812,Z7335,Z1812,Z1812⟩,Z2807,Z4761⟩,⟨⟨Z660,(R (R Z6927 u6 6) u70 70),Z660,Z660⟩,⟨(R Z2029 u119 119),(R Z7464 u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3235,Z4960⟩,⟨⟨Z989,(R (R (R Z7013 u6 6) u70 70) u122 122),Z989,Z989⟩,⟨(R u112 Z2269 112),Z7618,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3515,Z5228⟩⟩,⟨⟨⟨Z174,(R (R Z6717 u6 6) u70 70),Z174,Z174⟩,⟨(R (R Z1383 u25 25) u59 59),(R Z7163 u119 119),(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u113 Z2513 113),(R (R Z7827 u119 119) u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3861⟩,⟨⟨Z503,Z6855,Z503,Z503⟩,⟨(R Z1865 u98 98),(R Z7367 u122 122),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u57 (R u49 Z2910 49) 57),Z4785⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),(R (R Z6947 u6 6) u70 70),(R (R (R Z723 u70 70) u80 80) u94 94),(R (R (R Z723 u70 70) u80 80) u94 94)⟩,⟨(R u57 Z2089 57),Z7489,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3327,Z4994⟩,⟨⟨Z1031,(R (R (R Z7035 u6 6) u70 70) u122 122),Z1031,Z1031⟩,⟨Z2315,(R Z7657 u122 122),Z2315,Z2315⟩,Z3572,Z5342⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6739,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z7250 u98 98),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R (R Z2651 u50 50) u51 51),Z4056⟩,⟨⟨Z545,(R Z6882 u122 122),Z545,Z545⟩,⟨Z1923,Z7404,Z1923,Z1923⟩,Z3052,Z4921⟩,⟨⟨Z883,(R (R Z6966 u6 6) u70 70),Z883,Z883⟩,⟨Z2162,(R Z7523 u98 98),Z2162,Z2162⟩,Z3394,Z5067⟩,⟨⟨Z1095,Z7086,Z1095,Z1095⟩,⟨Z2346,(R Z7678 u119 119),Z2346,Z2346⟩,Z3642,Z5546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6149,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,(R Z7114 u119 119),Z1186,Z1186⟩,⟨(R u48 Z2403 48),(R Z7758 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3710⟩,⟨⟨Z340,Z6793,Z340,Z340⟩,⟨(R (R Z1735 u33 33) u50 50),Z7312,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2754,Z4743⟩,⟨⟨Z622,(R (R Z6909 u6 6) u70 70),Z622,Z622⟩,⟨Z2002,(R Z7447 u98 98),Z2002,Z2002⟩,(R Z3152 u121 121),Z4944⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R (R Z7000 u6 6) u70 70) u98 98),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2230,(R Z7565 u122 122),Z2230,Z2230⟩,Z3489,Z5199⟩⟩,⟨⟨⟨Z141,Z6597,Z141,Z141⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z7145,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2471 48),(R (R Z7791 u119 119) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3821⟩,⟨⟨Z386,Z6828,Z386,Z386⟩,⟨Z1817,(R Z7339 u119 119),Z1817,Z1817⟩,(R (R Z2813 u51 51) u53 53),Z4767⟩,⟨⟨(R Z669 u73 73),(R (R Z6932 u6 6) u70 70),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u48 Z2050 48),(R Z7471 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4965⟩,⟨⟨Z999,(R (R (R Z7018 u6 6) u70 70) u119 119),Z999,Z999⟩,⟨(R u112 Z2279 112),(R Z7643 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3522,Z5242⟩⟩,⟨⟨⟨Z180,(R (R Z6722 u6 6) u70 70),Z180,Z180⟩,⟨(R u123 Z1406 123),(R Z7171 u122 122),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u113 Z2552 113),(R Z7841 u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3875⟩,⟨⟨(R Z509 u73 73),(R Z6859 u119 119),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R Z1870 u98 98),(R Z7379 u119 119),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2965,Z4906⟩,⟨⟨Z741,(R (R Z6952 u6 6) u70 70),Z741,Z741⟩,⟨(R Z2130 u121 121),Z7494,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3335,Z5008⟩,⟨⟨Z1044,(R Z7058 u98 98),Z1044,Z1044⟩,⟨Z2328,(R Z7663 u119 119),Z2328,Z2328⟩,Z3596,Z5376⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6743,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1534 32),Z7265,(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2669,Z4080⟩,⟨⟨Z557,(R (R Z6888 u6 6) u70 70),Z557,Z557⟩,⟨Z1930,(R Z7408 u122 122),Z1930,Z1930⟩,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4925⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z6972 u6 6) u70 70) u98 98),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7530 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3417,Z5088⟩,⟨⟨(R (R Z1121 u6 6) u24 24),(R Z7091 u119 119),(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R u48 Z2352 48),(R Z7684 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3649,(R (R Z6029 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6063 u6 6) u70 70) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z7099,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u112 Z2376 112),(R (R Z7738 u98 98) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3661⟩,⟨⟨Z309,Z6757,Z309,Z309⟩,⟨(R u32 Z1581 32),(R Z7279 u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2678,Z4176⟩,⟨⟨(R Z564 u73 73),(R (R Z6895 u6 6) u70 70),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R (R Z1973 u70 70) u98 98),(R Z7424 u98 98),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,(R u57 Z3117 57),Z4930⟩,⟨⟨Z924,(R (R Z6977 u6 6) u70 70),Z924,Z924⟩,⟨Z2198,Z7538,Z2198,Z2198⟩,Z3430,Z5105⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6237,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 (R u88 Z1236 88) 96),(R Z7130 u98 98),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨(R u112 Z2432 112),Z7769,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3758⟩,⟨⟨Z347,(R Z6803 u122 122),Z347,Z347⟩,⟨(R (R Z1786 u33 33) u51 51),Z7319,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2783,Z4750⟩,⟨⟨Z646,(R (R (R Z6914 u6 6) u70 70) u122 122),Z646,Z646⟩,⟨Z2016,Z7453,Z2016,Z2016⟩,Z3184,Z4950⟩,⟨⟨Z970,(R (R (R Z7005 u6 6) u70 70) u119 119),Z970,Z970⟩,⟨Z2237,Z7573,Z2237,Z2237⟩,Z3500,Z5213⟩⟩,⟨⟨⟨Z159,(R Z6641 u122 122),Z159,Z159⟩,⟨(R Z1330 u25 25),Z7151,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2478 112),(R Z7804 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3829⟩,⟨⟨(R Z483 u9 9),(R (R Z6845 u98 98) u122 122),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1834,(R Z7357 u98 98),Z1834,Z1834⟩,(R Z2865 u24 24),Z4773⟩,⟨⟨(R Z695 u6 6),(R (R Z6939 u6 6) u70 70),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u112 Z2067 112),Z7478,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3320,Z4971⟩,⟨⟨Z1018,(R (R (R Z7024 u6 6) u70 70) u122 122),Z1018,Z1018⟩,⟨(R u112 Z2287 112),(R (R Z7649 u98 98) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3531,Z5269⟩⟩,⟨⟨⟨Z187,(R (R (R Z6727 u6 6) u70 70) u119 119),Z187,Z187⟩,⟨Z1486,(R Z7211 u119 119),Z1486,Z1486⟩,(R u113 Z2605 113),Z3883⟩,⟨⟨Z522,(R Z6865 u119 119),Z522,Z522⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7392 u119 119) u122 122),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u123 Z3044 123),Z4912⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z6958 u6 6) u70 70),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z2144,(R Z7502 u98 98),Z2144,Z2144⟩,Z3352,Z5057⟩,⟨⟨Z1077,Z7075,Z1077,Z1077⟩,⟨Z2338,(R Z7669 u119 119),Z2338,Z2338⟩,Z3617,Z5477⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z6077 u6 6) u70 70),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1162,Z7106,Z1162,Z1162⟩,⟨(R u112 Z2386 112),(R (R Z7744 u98 98) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3668⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z6770,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 (R Z1642 u24 24) 32),Z7295,(R u32 (R Z1642 u24 24) 32),(R u32 (R Z1642 u24 24) 32)⟩,(R u113 Z2724 113),Z4392⟩,⟨⟨Z593,(R (R Z6900 u6 6) u70 70),Z593,Z593⟩,⟨Z1977,Z7429,Z1977,Z1977⟩,Z3135,Z4934⟩,⟨⟨(R Z930 u81 81),(R (R (R Z6992 u6 6) u70 70) u98 98),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u123 Z2218 123),(R Z7543 u122 122),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3446,Z5114⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6385 u119 119),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 (R u88 Z1244 88) 96),(R (R Z7134 u98 98) u122 122),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨(R u112 Z2436 112),Z7775,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3793⟩,⟨⟨Z351,Z6820,Z351,Z351⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7327,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2795,Z4758⟩,⟨⟨Z653,(R (R Z6919 u6 6) u70 70),Z653,Z653⟩,⟨(R Z2026 u119 119),(R Z7457 u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4957⟩,⟨⟨(R Z985 u81 81),(R (R Z7010 u6 6) u70 70),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u48 Z2253 48),(R Z7596 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3506,Z5225⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z6714 u6 6) u70 70),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1360,Z7157,Z1360,Z1360⟩,⟨(R u113 Z2507 113),(R Z7814 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3854⟩,⟨⟨Z498,Z6850,Z498,Z498⟩,⟨Z1853,Z7364,Z1853,Z1853⟩,(R u88 Z2885 88),Z4778⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R (R Z6943 u6 6) u70 70) u122 122),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z2083,(R (R Z7483 u119 119) u122 122),Z2083,Z2083⟩,Z3324,Z4975⟩,⟨⟨Z1025,(R (R Z7030 u6 6) u70 70),Z1025,Z1025⟩,⟨Z2312,Z7654,Z2312,Z2312⟩,Z3566,Z5274⟩⟩,⟨⟨⟨Z191,Z6735,Z191,Z191⟩,⟨(R u89 Z1510 89),Z7231,(R u89 Z1510 89),(R u89 Z1510 89)⟩,Z2628,Z3980⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6871 u122 122),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1919,(R Z7401 u98 98),Z1919,Z1919⟩,(R u123 (R Z3048 u121 121) 123),Z4917⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6963 u6 6) u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2153,(R Z7509 u122 122),Z2153,Z2153⟩,Z3385,Z5063⟩,⟨⟨(R Z1091 u81 81),Z7082,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2343,(R Z7674 u119 119),Z2343,Z2343⟩,Z3635,Z5543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6113,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1175 88),Z7111,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2399,(R (R Z7750 u98 98) u119 119),Z2399,Z2399⟩,Z3703⟩,⟨⟨Z329,Z6784,Z329,Z329⟩,⟨Z1723,Z7307,Z1723,Z1723⟩,Z2734,Z4737⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z6905 u6 6) u70 70),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1993,(R Z7444 u98 98),Z1993,Z1993⟩,Z3146,Z4940⟩,⟨⟨(R Z934 u81 81),(R (R (R Z6996 u6 6) u70 70) u98 98),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u123 Z2227 123),Z7551,(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3454,Z5144⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6555 u98 98) u119 119),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u89 Z1281 89),Z7139,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2464 48),(R Z7784 u122 122),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3813⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z6824,(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1813,Z7336,Z1813,Z1813⟩,(R (R Z2808 u51 51) u53 53),Z4762⟩,⟨⟨(R Z665 u73 73),(R (R (R Z6928 u6 6) u70 70) u119 119),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u48 Z2035 48),Z7468,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3236 u59 59),Z4961⟩,⟨⟨Z991,(R (R Z7015 u6 6) u70 70),Z991,Z991⟩,⟨(R u112 Z2273 112),(R Z7620 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3517,Z5237⟩⟩,⟨⟨⟨Z176,(R (R Z6718 u6 6) u70 70),Z176,Z176⟩,⟨(R u89 Z1400 89),(R Z7164 u122 122),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u113 Z2516 113),(R Z7829 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3862⟩,⟨⟨Z504,Z6856,Z504,Z504⟩,⟨(R Z1866 u98 98),Z7369,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u57 Z2949 57),Z4816⟩,⟨⟨Z724,(R (R (R Z6949 u6 6) u70 70) u98 98),Z724,Z724⟩,⟨(R u57 Z2095 57),(R Z7491 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328,Z5002⟩,⟨⟨(R u88 Z1034 88),Z7047,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2318,Z7659,Z2318,Z2318⟩,Z3589,Z5373⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6740,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1521 32),(R (R Z7254 u98 98) u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2652 u50 50) u51 51),Z4060⟩,⟨⟨Z548,(R (R Z6884 u6 6) u70 70),Z548,Z548⟩,⟨Z1924,Z7405,Z1924,Z1924⟩,(R Z3075 u59 59),Z4922⟩,⟨⟨Z894,(R (R (R Z6967 u6 6) u70 70) u119 119),Z894,Z894⟩,⟨Z2166,(R Z7524 u98 98),Z2166,Z2166⟩,Z3395,Z5069⟩,⟨⟨Z1100,Z7087,Z1100,Z1100⟩,⟨Z2347,(R Z7679 u122 122),Z2347,Z2347⟩,Z3644,Z5548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6165,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1200 u95 95) u119 119),(R Z7115 u122 122),(R (R Z1200 u95 95) u119 119),(R (R Z1200 u95 95) u119 119)⟩,⟨(R u112 Z2428 112),(R (R Z7759 u98 98) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3713⟩,⟨⟨Z341,(R Z6796 u98 98),Z341,Z341⟩,⟨(R (R Z1736 u33 33) u50 50),Z7314,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z2755 u50 50) u53 53),Z4744⟩,⟨⟨Z634,(R (R Z6910 u6 6) u70 70),Z634,Z634⟩,⟨Z2004,(R Z7448 u98 98),Z2004,Z2004⟩,(R Z3153 u121 121),Z4945⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7001 u6 6) u70 70),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u123 Z2231 123),(R Z7568 u98 98),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3491,Z5201⟩⟩,⟨⟨⟨Z152,Z6609,Z152,Z152⟩,⟨Z1307,Z7146,Z1307,Z1307⟩,⟨(R u112 Z2472 112),(R Z7793 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3823⟩,⟨⟨(R u88 Z389 88),(R Z6839 u98 98),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1818,(R Z7340 u122 122),Z1818,Z1818⟩,Z2840,Z4768⟩,⟨⟨(R Z670 u73 73),(R (R Z6933 u6 6) u70 70),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u112 Z2058 112),Z7473,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3283 32) 48),Z4966⟩,⟨⟨Z1005,(R (R (R Z7019 u6 6) u70 70) u122 122),Z1005,Z1005⟩,⟨(R u112 Z2280 112),(R Z7644 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3524,Z5248⟩⟩,⟨⟨⟨Z182,(R (R Z6723 u6 6) u70 70),Z182,Z182⟩,⟨(R u32 Z1420 32),(R Z7199 u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2555 113),(R (R Z7843 u119 119) u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3876⟩,⟨⟨(R Z510 u73 73),(R Z6860 u122 122),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1871,(R Z7380 u122 122),Z1871,Z1871⟩,(R u123 Z3032 123),Z4907⟩,⟨⟨Z742,(R (R Z6953 u6 6) u70 70),Z742,Z742⟩,⟨(R (R Z2133 u73 73) u121 121),Z7495,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3337,Z5013⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7062,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2330,(R Z7664 u122 122),Z2330,Z2330⟩,Z3613,Z5377⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6750,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1574 32),(R Z7269 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2674,Z4124⟩,⟨⟨(R Z559 u73 73),(R (R Z6889 u6 6) u70 70),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R Z1950 u6 6),Z7410,(R Z1950 u6 6),(R Z1950 u6 6)⟩,Z3105,Z4926⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6973 u6 6) u70 70),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z2187 u98 98) u122 122),Z7531,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3424,Z5092⟩,⟨⟨(R u88 Z1122 88),(R Z7092 u122 122),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u48 Z2359 48),(R Z7686 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3651,(R (R Z6037 u6 6) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22317 ok22317)
