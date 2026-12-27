import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24104 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 954870335466537012) (lf 1138821) (lf 1138821)) (node (lf 32439284441139) (lf 7822194198753371848744) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 882794047985975322) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117028513516011702) (lf 1044919782925025306) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 113811198713999) (lf 7895909108658213191704) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124061) (lf 9150485875051465343020) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 141303754604662) (lf 16711885015) (lf 16711885015)) (node (lf 2105599) (lf 16779165746) (lf 2105599) (lf 2105599))) (node (node (lf 1269787) (lf 9371873814539030609944) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9372080995515052818484) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 1044943972181000200) (lf 6375989279) (lf 6375989279)) (lf 3359031)) (node (node (lf 99517413531813) (lf 8043618171436002656284) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432139) (lf 10805583880) (lf 14027432139) (lf 14027432139)) (node (lf 138554572898476) (lf 130855440859150) (lf 138554572898476) (lf 138554572898476)) (lf 3309941))) (node (node (node (lf 581647) (lf 1144052856904466556) (lf 581647) (lf 581647)) (node (lf 134702322458773) (lf 7379535391378320605224) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 141300801503268) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302006923448) (lf 130855440957466) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 82209907429036952849055752) (lf 6641602569237720039448) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091053) (lf 9298140892434703007788) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 1108019656671526945) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440913) (lf 130855441317958) (lf 3440913) (lf 3440913))) (node (node (lf 8043618171440365453450) (lf 7379409283991684235292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 9298086854736732602422) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 639588116256112652) (lf 761945) (lf 761945)) (lf 3293509)) (node (node (lf 12416524453) (lf 9371900838335818137628) (lf 12416524453) (lf 12416524453)) (node (lf 12322848423588720590862) (lf 141300532297736) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175194321) (lf 7748371182666264117268) (lf 16175194321) (lf 16175194321)) (lf 3391869))) (node (node (node (lf 13624369291) (lf 6862963493724590800912) (lf 13624369291) (lf 13624369291)) (node (lf 3825655849) (lf 9371927866530652176424) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907539) (lf 1157533969039278148) (lf 65427317907539) (lf 65427317907539)) (node (lf 1711438235534524508) (lf 1071964474460110884) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 46732801187861) (lf 7822230218754297856024) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292319) (lf 6863008549512073887796) (lf 12819292319) (lf 12819292319)) (node (lf 9224362949183415074970) (lf 137448483045384) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391773) (lf 16779165898) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 8043537106642709839900) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120437257) (lf 9298113878533520130106) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810593) (lf 909808498118918158) (lf 1810593) (lf 1810593)) (lf 3277139)) (node (node (lf 12684992677) (lf 7822203200455068467230) (lf 12684992677) (lf 12684992677)) (node (lf 8191291231262545068174) (lf 1098966829160628236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407239156768852) (lf 1071964473386369044) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 878288799225069596))) (node (node (node (lf 112711552966797) (lf 8043681215233716191248) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622809) (lf 7527091331768779194412) (lf 16711622809) (lf 16711622809)) (node (lf 16577716439) (lf 1157552660871446598) (lf 16577716439) (lf 16577716439)) (node (lf 1720445434923499614) (lf 891820483057057842) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 12282224787) (lf 7822257240352062128152) (lf 12282224787) (lf 12282224787)) (node (lf 1564857) (lf 9298059832039456702516) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1044925280483049480) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 122606218076303) (lf 7527082315773431414812) (lf 122606218076303) (lf 122606218076303)) (node (lf 1044953874766045380) (lf 9372081006510169096264) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13282196226605859799080) (lf 130851413573646) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3490145)) (node (node (lf 7583703087) (lf 9150422816960100646942) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 738678859507204116) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 9003056024455457079316) (lf 69827109511255) (lf 69827109511255)) (lf 1135014319085289502)))) (node (node (node (node (lf 1597579) (lf 918841538850160698) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 7527055300772736909352) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 111061010227226) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 137449288646682) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 927837190414786698) (lf 6641539518842936737816) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107765) (lf 8043699245025388494892) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 130855977885778) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 9002902928456405270596) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 9298113859841822457880) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459212463857270853) (lf 7896044233139708969014) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 137452241600520) (lf 17114587355) (lf 17114587355)) (lf 3522875)) (node (node (lf 98967322140804) (lf 9371783744745506291740) (lf 98967322140804) (lf 98967322140804)) (node (lf 14832738507) (lf 88520081375240) (lf 14832738507) (lf 14832738507)) (node (lf 132507191861423) (lf 1071972169565224974) (lf 132507191861423) (lf 132507191861423)) (lf 3309943))) (node (node (node (lf 4899086345) (lf 7895891089861657165840) (lf 4899086345) (lf 4899086345)) (node (lf 9002857885867424645268) (lf 8043681228427855724584) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 1107975676205760545) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067229403) (lf 1071972170370531354) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 936845490254913678) (lf 7822194189957278826520) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8523341883) (lf 7896017207143898185774) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356819) (lf 111060069744648) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277077) (lf 1071972173323321414) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025429) (lf 8043492070646436053020) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393167559) (lf 9371909859828724056118) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 1071938084570038284) (lf 1056857) (lf 1056857)) (lf 3424585)) (node (node (lf 1044936280432255140) (lf 9150566931048665137180) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 131405666967751) (lf 141302814277640) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464106941382832) (lf 1125990076728508436) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 8855211853688846254096) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639449) (lf 6862999537914772619308) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856315822162) (lf 1157540566109143108) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16980599029) (lf 1071965573971755044) (lf 16980599029) (lf 16980599029))) (node (node (lf 86321931657349) (lf 9371756720948718764056) (lf 86321931657349) (lf 86321931657349)) (node (lf 17114325151) (lf 7822239241346715402292) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 111060606681096) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 1126027464285159506) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939724) (lf 7379472334386467536924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99135754527527676485861384) (lf 8855419042361449857082) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105553) (lf 7305604285601620901902) (lf 2105553) (lf 2105553)) (lf 3424597)) (node (node (lf 1433647) (lf 7822230222052832739358) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 738678859104550926) (lf 5436465229) (lf 5436465229)) (node (lf 136905641320629) (lf 7748524305053594992660) (lf 136905641320629) (lf 136905641320629)) (lf 918841536836894748))) (node (node (node (lf 7527046286980976582794) (lf 8043735258429244735504) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11584834534455804051482) (lf 9371765739143089799212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401685) (lf 1107994370789785670) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889951) (lf 945864778902454322) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 117658348617874) (lf 9371783742546483036184) (lf 117658348617874) (lf 117658348617874)) (node (lf 1548473) (lf 9371864822732938641460) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 13556400136) (lf 16980353229) (lf 16980353229)) (lf 3391789)) (node (node (lf 270365) (lf 9297969746852769595420) (lf 270365) (lf 270365)) (node (lf 981897982156300482) (lf 9371909871923351961676) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835670185) (lf 7305793436785970806798) (lf 136904835670185) (lf 136904835670185)) (lf 3260777)) (node (node (lf 7583703081) (lf 8043681222930297585694) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 891801246838079508) (lf 14027399313) (lf 14027399313)) (node (lf 1684412239320891446) (lf 137454926594068) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 954870334661230632)))) (node (node (node (node (lf 11074117765) (lf 981896882039767116) (lf 11074117765) (lf 11074117765)) (node (lf 33538661720085) (lf 7896017203845363302440) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 1098966830100152346) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 909835986715328538) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9346855575561) (lf 8043492068447412797464) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 8043735273822407524396) (lf 12685107381) (lf 12685107381)) (node (lf 9150562459341049888920) (lf 137453047005217) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3482023) (lf 137452511068228) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 9371909843336049639448) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747322053) (lf 7896107283534492270646) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 134153975529480) (lf 14967038111) (lf 14967038111)) (lf 3440961)) (node (node (lf 1491112) (lf 7896125283639350624284) (lf 1491112) (lf 1491112)) (node (lf 14832738501) (lf 88521021014024) (lf 14832738501) (lf 14832738501)) (node (lf 131957436039342) (lf 137454926544910) (lf 131957436039342) (lf 131957436039342)) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 7379400270195359711248) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515703) (lf 7896125290236420390952) (lf 1515703) (lf 1515703)) (node (lf 9003002018649834406084) (lf 17248632882) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204578660539) (lf 137454926643226) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14161191059) (lf 7379481339386699038744) (lf 14161191059) (lf 14161191059)) (node (lf 4228243487) (lf 7600959373956556062766) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855819) (lf 78068681129992) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408153) (lf 137454927003718) (lf 3408153) (lf 3408153))) (node (node (lf 85835946946058649289785356) (lf 9371657643955939688476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 117661570228418) (lf 8043681238323460374586) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827037) (lf 1126008767889588236) (lf 1827037) (lf 1827037)) (lf 3457357)) (node (node (lf 163831125229612) (lf 8043537107742221467678) (lf 163831125229612) (lf 163831125229612)) (node (lf 113813078204559) (lf 16778534920) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846348531) (lf 945837291111596052) (lf 16846348531) (lf 16846348531)) (lf 3408255))) (node (node (node (lf 1207006484530167821) (lf 7822230214356251344912) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639145) (lf 7822230229749414133804) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 1098986072023400516) (lf 14564384967) (lf 14564384967)) (node (lf 16980598973) (lf 130855441039396) (lf 16980598973) (lf 16980598973))) (node (node (lf 7822122132367603810436) (lf 7600878297068635340824) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499769) (lf 7822257255745224917044) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 891797393312530440) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 137455329984628) (lf 3473695) (lf 3473695))) (node (node (lf 52228882915343) (lf 8043555121041219354652) (lf 52228882915343) (lf 52228882915343)) (node (lf 128107668906183) (lf 7896161336625625464904) (lf 128107668906183) (lf 128107668906183)) (node (lf 1982658) (lf 738668407570071566) (lf 1982658) (lf 1982658)) (lf 3424599)) (node (node (lf 131403519221903) (lf 8043600158137004769310) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 141300801323022) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 1044946174157324308) (lf 139104933028021) (lf 139104933028021)) (lf 981891931620196380))) (node (node (node (lf 2080514063) (lf 6198808653873847435288) (lf 2080514063) (lf 2080514063)) (node (lf 137451705696443) (lf 8043618180232095678508) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385289) (lf 115462278226002) (lf 5973385289) (lf 5973385289)) (node (lf 140204310388959) (lf 137452241600562) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1253401) (lf 8043681219631762702360) (lf 1253401) (lf 1253401)) (node (lf 1515697) (lf 8043735278220454035508) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 134148203626504) (lf 6376087639) (lf 6376087639)) (lf 3457327)) (node (node (lf 1319069) (lf 7527091322972686172188) (lf 1319069) (lf 1319069)) (node (lf 981897982089117834) (lf 8043744303011894837332) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355079848104) (lf 7748524301755060109326) (lf 136355079848104) (lf 136355079848104)) (lf 3375473)) (node (node (lf 11879702673) (lf 8043744273325080887326) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 945837294265974804) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775538359) (lf 909817295017377818) (lf 136905775538359) (lf 136905775538359)) (lf 900827139401121836)))) (node (node (node (node (lf 13221798021) (lf 1135023667417153620) (lf 13221798021) (lf 13221798021)) (node (lf 101716973625493) (lf 7379517376979811090472) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 90170758414372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641107641) (lf 9076689881661633511450) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82208726765350394861289480) (lf 7379454317788934766616) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058221) (lf 8043744281021662281772) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154291458074) (lf 141304023285864) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3178765) (lf 1108016363371151428) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 6198817663272125448220) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 918844288368394372) (lf 7600977392753112088630) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 778333) (lf 130857453813768) (lf 778333) (lf 778333)) (lf 3547567)) (node (node (lf 57727112224777) (lf 7896161312436369653788) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 141300398063624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657395039200477232) (lf 1071941383641841684) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3539321))) (node (node (node (lf 10403029131) (lf 7379409277394614468624) (lf 10403029131) (lf 10403029131)) (node (lf 16577454263) (lf 8043735271623384268840) (lf 16577454263) (lf 16577454263)) (node (lf 9003002017000365523092) (lf 135247849472033) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144052860663316666) (lf 945846087204618276) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1220629) (lf 6715425574329711493144) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 9298113871936450363438) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 1044913185854963720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 130857454616680) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736230924) (lf 7379454319987958022172) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259987013) (lf 9371864826031473524794) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 137454926528524) (lf 1826977) (lf 1826977)) (lf 3457359)) (node (node (lf 97318390243469) (lf 7600833264370896437278) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491847) (lf 1157515273583230988) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007157) (lf 137448885993492) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 112709673787525) (lf 7379535378184181071888) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416622745) (lf 9150395803058917769260) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 111063963279430) (lf 14430134471) (lf 14430134471)) (node (lf 139104664395965) (lf 9002956954059747770404) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7822230220957885309060) (lf 9297978751853001097240) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1056825) (lf 9371783757939645825076) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 882795691481792520) (lf 8389369885) (lf 8389369885)) (lf 3260709)) (node (node (lf 10551960982613844549646) (lf 8043564128240474112028) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 972891882211819716) (lf 9298113886230101524552) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129453998121) (lf 1071946880797409294) (lf 62129453998121) (lf 62129453998121)) (lf 3375457)) (node (node (lf 1071961176731410574) (lf 7822257243650597011486) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448525) (lf 1157559254183215118) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 137452510674964) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 918841536971112478))) (node (node (node (lf 43433863667727) (lf 7379400274593406222360) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451705688218) (lf 7822320301741961707564) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973286937) (lf 17248927946) (lf 5973286937) (lf 5973286937)) (node (lf 1056895) (lf 135253487173682) (lf 1056895) (lf 1056895))) (node (node (lf 10330573028833030774792) (lf 7822338305145354944536) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105521) (lf 9298122882434240004148) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1044942872669356040) (lf 6376054863) (lf 6376054863)) (lf 3309875)) (node (node (lf 29140078370853) (lf 7379535384781250838556) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249052440094493409292) (lf 9372081013107238862932) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980222125) (lf 9076689875064563744782) (lf 16980222125) (lf 16980222125)) (lf 3506545)) (node (node (lf 16174686381) (lf 9371927861033094037534) (lf 16174686381) (lf 16174686381)) (node (lf 133605361361107) (lf 1107974028952256532) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204310421719) (lf 9002749782979330211866) (lf 140204310421719) (lf 140204310421719)) (lf 1135014320024813612))))) (node (node (node (node (node (lf 1204357) (lf 900827140072210486) (lf 1204357) (lf 1204357)) (node (lf 168228903354419) (lf 7895981175048344272936) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929188018558074372242) (lf 891801247240732698) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144050111280234678) (lf 130852218880026) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 113811198828687) (lf 8043483061248158040088) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107771) (lf 9371846803936382615596) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 16778870945) (lf 14564384921) (lf 14564384921)) (node (lf 2105597) (lf 909835989533900868) (lf 2105597) (lf 2105597))) (node (node (lf 32437673631771) (lf 7896161310237346398232) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728707) (lf 7379535399074901999670) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 130855171833864) (lf 8523603999) (lf 8523603999)) (lf 3424567)) (node (node (lf 95119098552453) (lf 8855274910680699322396) (lf 95119098552453) (lf 95119098552453)) (node (lf 121509793849541) (lf 88520082333708) (lf 121509793849541) (lf 121509793849541)) (node (lf 16913105068) (lf 1098989369283215374) (lf 16913105068) (lf 16913105068)) (lf 3211639))) (node (node (node (lf 144040720973832) (lf 5756068777307456864272) (lf 144040720973832) (lf 144040720973832)) (node (lf 846777897163456660) (lf 8043618178033072422952) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 134704738771141) (lf 945846087204503585) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854496202495295672) (lf 1098989370088521754) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 97316511015053) (lf 6715389545532692463640) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091037) (lf 9371927868729675431980) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 1108019659557224564) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457297) (lf 1098989373041311814) (lf 3457297) (lf 3457297))) (node (node (lf 8043618172539877081226) (lf 7526983236581629083676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5302198343) (lf 7896161326730020814902) (lf 5302198343) (lf 5302198343)) (node (lf 761937) (lf 7305550241306580729868) (lf 761937) (lf 761937)) (lf 3342661)) (node (node (lf 15637749925) (lf 9298122869240100470812) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300615) (lf 13557309448) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194289) (lf 1071946881200062484) (lf 16175194289) (lf 16175194289)) (lf 3416479))) (node (node (node (lf 909811796654784651) (lf 7379472327789397770256) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 3825655833) (lf 6641611587432091074604) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 141300801765444) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711438235534524476) (lf 9002893903664964468772) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 1243039680132481045) (lf 7896017195049270280216) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325175) (lf 7379517383576880857140) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956382669815962) (lf 693635708220506120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 1108019662308687988) (lf 3440925) (lf 3440925))) (node (node (lf 121508719730843) (lf 6641602571436743295004) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259970569) (lf 9371900854828492554298) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 7748299121773691174926) (lf 1777873) (lf 1777873)) (lf 3293523)) (node (node (lf 11611185293) (lf 8043564129339985739806) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 137449759145996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675405039931916340) (lf 9076680871163843870740) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 878296495806578716))) (node (node (node (lf 6346382602072256233604) (lf 9150485859658302554128) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1531963) (lf 7822239236948668891180) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 141303217700934) (lf 16577650887) (lf 16577650887)) (node (lf 1720445434923302974) (lf 945863679390810162) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 14429708435) (lf 7896044216647034552344) (lf 14429708435) (lf 14429708435)) (node (lf 1564849) (lf 9371846808334429126708) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 130852889853960) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 8191210140627843104910) (lf 7822230220953321111580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 120410416455883) (lf 7896161338824648720460) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 1098956382189010958) (lf 136905372803273) (lf 136905372803273)) (lf 3514795)) (node (node (lf 3288703017) (lf 9297996769550045495326) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 88520618557460) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 9076843000750429503508) (lf 69827109511223) (lf 69827109511223)) (lf 878300894658461736)))) (node (node (node (node (lf 1597587) (lf 981891933633462330) (lf 1597587) (lf 1597587)) (node (lf 29140480991253) (lf 7379508369780556333096) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 945844442769276954) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 7305793443383040573466) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 927837191354318991) (lf 6862900447727854010392) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094009373) (lf 9371864818334892130348) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 141303217799250) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 1126008771647684676) (lf 3318163) (lf 3318163))) (node (node (lf 1270064576834289691) (lf 9371900836136794882072) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 178125984563269) (lf 8043618185729653817398) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070879) (lf 115462277578760) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 98967590576260) (lf 8043681221830785957916) (lf 98967590576260) (lf 98967590576260)) (node (lf 13758980237) (lf 88520215609352) (lf 13758980237) (lf 13758980237)) (node (lf 140203773255855) (lf 9002956941965119864846) (lf 140203773255855) (lf 140203773255855)) (lf 3342711))) (node (node (node (lf 2751668233) (lf 5829873768000938803216) (lf 2751668233) (lf 2751668233)) (node (lf 1499191) (lf 9371846801737359360040) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 107762944606258) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067229371) (lf 1071984264998617114) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 936845490254913676) (lf 7895981166252251250712) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4228309039) (lf 8043591159733843034158) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 130851279044616) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 1126015368851767366) (lf 3293461) (lf 3293461))) (node (node (lf 51129237069845) (lf 8855148809891132719132) (lf 51129237069845) (lf 51129237069845)) (node (lf 963883583378350274) (lf 9371927874227233570870) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056849) (lf 891789696731332620) (lf 1056849) (lf 1056849)) (lf 3490121)) (node (node (lf 3959808045) (lf 9298140883638609985564) (lf 3959808045) (lf 3959808045)) (node (lf 114912858267791) (lf 15973228552) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 882786895388885012) (lf 16577896691) (lf 16577896691)) (lf 3539325))) (node (node (node (lf 42334217707533) (lf 9150359758868735950864) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541145) (lf 7379508371979579588652) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856315822150) (lf 1157552660737228868) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139105067245789) (lf 9002902910864219226148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99516339658901) (lf 6863008534118911098904) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 9297978767246163886132) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 130851815981064) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 1099009165055918162) (lf 3359007) (lf 3359007))) (node (node (lf 8117414157133615890572) (lf 7527046286976412385308) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912455614661) (lf 9150566947541339553850) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 909811796653850638) (lf 1712289) (lf 1712289)) (lf 3490133)) (node (node (lf 1360121175547961358) (lf 8043591150937750011934) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465225) (lf 88520215904270) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576213) (lf 9002902902068126203924) (lf 139104664576213) (lf 139104664576213)) (lf 927848736091652124))) (node (node (node (lf 7527046286980775231620) (lf 9298113855443775946768) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 138001394393243) (lf 7379535393577343860780) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 1157560357452955718) (lf 5973401673) (lf 5973401673)) (node (lf 140204578889919) (lf 1044943972181000242) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 117659959230610) (lf 7527172385566955733016) (lf 117659959230610) (lf 117659959230610)) (node (lf 1548465) (lf 7896134304032744914996) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 115454224252936) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 270361) (lf 9371756723147742019612) (lf 270361) (lf 270361)) (node (lf 8043708269824413548682) (lf 9371927886321861476428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880520) (lf 909834886398377998) (lf 136355549880520) (lf 136355549880520)) (lf 3309929)) (node (node (lf 7583703057) (lf 8043699237328807100446) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 111061480144916) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537855774774) (lf 9076897043945958047764) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1135014319756378152)))) (node (node (node (node (lf 13221601413) (lf 1135019269370642508) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 8043591156435308150824) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1107974029354909722) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775456473) (lf 8560181047596826542106) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 26939175854089) (lf 6346436649659320827928) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107373) (lf 8855392013067104190508) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 141303217979496) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 1071972173189103684) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776331) (lf 9298140881439586730008) (lf 102815008776331) (lf 102815008776331)) (node (lf 112713432342661) (lf 8043681236124437119030) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587343) (lf 135253487173640) (lf 17114587343) (lf 17114587343)) (lf 3473729)) (node (node (lf 1491118) (lf 8043699236229295472668) (lf 1491118) (lf 1491118)) (node (lf 121509793800333) (lf 90170758299656) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017433774) (lf 693635709831168020) (lf 139654017433774) (lf 139654017433774)) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 7822122127965194256400) (lf 40134926016521) (lf 40134926016521)) (node (lf 16577405111) (lf 8043699242826365239336) (lf 16577405111) (lf 16577405111)) (node (lf 8117540287063797563540) (lf 115459526115378) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 138005018534075) (lf 882795691481907236) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1269907) (lf 7895990173451506008088) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 8043699246124900122670) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 882783596853706760) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424537) (lf 130855978221650) (lf 3424537) (lf 3424537))) (node (node (lf 85837127537679366701088780) (lf 6346436651858344083484) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 9371846811632964010042) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 130855440842764) (lf 1827033) (lf 1827033)) (lf 3490125)) (node (node (lf 1417261) (lf 6420241643651337650206) (lf 1417261) (lf 1417261)) (node (lf 131406606491851) (lf 725157614727577612) (lf 131406606491851) (lf 131406606491851)) (node (lf 16577880275) (lf 1044916484390141972) (lf 16577880275) (lf 16577880275)) (lf 3441023))) (node (node (node (lf 112709673787531) (lf 8043591143241168617488) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416639129) (lf 7896017206044386557996) (lf 12416639129) (lf 12416639129)) (node (lf 16577667287) (lf 1107993268392067105) (lf 16577667287) (lf 16577667287)) (node (lf 139105067049149) (lf 1098989370759610404) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7822230220957885309074) (lf 7822239225953552613400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499761) (lf 7896044232040197341236) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 111061009383432) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 137455464202358) (lf 3490079) (lf 3490079))) (node (node (lf 52231030431771) (lf 9297933718055750565916) (lf 52231030431771) (lf 52231030431771)) (node (lf 128107132035269) (lf 8043735289215570313288) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 7305649321597894688782) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 12819226767) (lf 7379535385880762466334) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 945844441963970574) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 130855440908308) (lf 136905641074869) (lf 136905641074869)) (lf 1135014318951071772))) (node (node (node (lf 25840603766799) (lf 6346382606463792283672) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126004373065261210) (lf 8855274919476792344620) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901717) (lf 141301338685522) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099733975230) (lf 115462277578802) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10330428900450345582600) (lf 9298059816646293913624) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515681) (lf 9298113875234985246772) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 135247849472008) (lf 6376087631) (lf 6376087631)) (lf 3162419)) (node (node (lf 1319065) (lf 7822239228152575868956) (lf 1319065) (lf 1319065)) (node (lf 1679437) (lf 9298122900026426048596) (lf 1679437) (lf 1679437)) (node (lf 16980517069) (lf 8560181040999756775438) (lf 16980517069) (lf 16980517069)) (lf 3408241)) (node (node (lf 16174686383) (lf 8855419026968287068190) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 1044923634168954900) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672215) (lf 7748371185964799000602) (lf 140204444672215) (lf 140204444672215)) (lf 918841537910636588)))) (node (node (node (node (lf 882795696851353733) (lf 1135024766928781398) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 134702591025317) (lf 7527091329569755938856) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 90168610930724) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812360920) (lf 1126008768829112346) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907356971112272592904) (lf 7822176175558769311768) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058205) (lf 9298122878036193493036) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 141303620681844) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 137454926987332) (lf 3293453) (lf 3293453))) (node (node (lf 8043492070650799079562) (lf 6346391615862070296604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 954873085387358340) (lf 7822338321638029361206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 778329) (lf 134156391448584) (lf 778329) (lf 778329)) (lf 3178821)) (node (node (lf 10920940896786848227336) (lf 8043735265026314502172) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695823) (lf 108856349040648) (lf 1695823) (lf 1695823)) (node (lf 13577380161131920359472) (lf 7231862348601457147924) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3187075))) (node (node (node (lf 13624254603) (lf 8043492064049366286352) (lf 13624254603) (lf 13624254603)) (node (lf 2023607) (lf 9371900844932887904296) (lf 2023607) (lf 2023607)) (node (lf 9003002018649834291348) (lf 16778534962) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135045111048782010) (lf 1098968476816916516) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 29139004497941) (lf 6862999526919656341528) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 9371900848231422787630) (lf 12819325087) (lf 12819325087)) (node (lf 8191345281055680184474) (lf 130851413278728) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244315) (lf 1099005865984163944) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 7527028272577902870556) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 8043708259921224646714) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 6051198666989325418510) (lf 1810649) (lf 1810649)) (lf 3162451)) (node (node (lf 11879686309) (lf 8043555122140730982430) (lf 11879686309) (lf 11879686309)) (node (lf 122609439662223) (lf 88520081686540) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867093) (lf 7305793440084505690132) (lf 68727597867093) (lf 68727597867093)) (lf 927848735286345744))) (node (node (node (lf 112710479126669) (lf 8043618164838932889616) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622837) (lf 9297969755648862617644) (lf 16711622837) (lf 16711622837)) (node (lf 16577650899) (lf 141300801781830) (lf 16577650899) (lf 16577650899)) (node (lf 16980353213) (lf 9076743930354720194596) (lf 16980353213) (lf 16980353213))) (node (node (lf 10671562899) (lf 9371765728147973521432) (lf 10671562899) (lf 10671562899)) (node (lf 1056817) (lf 7822320306140008218676) (lf 1056817) (lf 1056817)) (node (lf 14832853205) (lf 891802890870751240) (lf 14832853205) (lf 14832853205)) (lf 3309861)) (node (node (lf 10671579279) (lf 6715425576528734748700) (lf 10671579279) (lf 10671579279)) (node (lf 1044949476249747652) (lf 9371900862525073948744) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621361844068098088) (lf 1125990076325855246) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3408225)) (node (node (lf 3288719405) (lf 7896044219945569435678) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 141304022548494) (lf 14027448521) (lf 14027448521)) (node (lf 1135041812513849524) (lf 8560235087493820203028) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 927848736225869854))) (node (node (node (lf 87420906365067) (lf 7526974227183351070744) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548349) (lf 7896107278036934131756) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 134153975898228) (lf 8120901657) (lf 8120901657)) (node (lf 1056893) (lf 16778870834) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107194376) (lf 9371864807339775852568) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9445588753034933305504) (lf 9371909858729212428340) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 130855037599752) (lf 8523604055) (lf 8523604055)) (lf 3326259)) (node (node (lf 160531650773029) (lf 7527109337371195686940) (lf 160531650773029) (lf 160531650773029)) (node (lf 1495245659191222284) (lf 9298140915524447191126) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16913400012) (lf 1126008768023805966) (lf 16913400012) (lf 16913400012)) (lf 3539313)) (node (node (lf 11879653521) (lf 6641602578033813061672) (lf 11879653521) (lf 11879653521)) (node (lf 120410819158163) (lf 137449759211540) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204310192311) (lf 9076536759274302636058) (lf 140204310192311) (lf 140204310192311)) (lf 878304193596047406))))) (node (node (node (node (node (lf 1597573) (lf 918841538581725238) (lf 1597573) (lf 1597573)) (node (lf 168229171789875) (lf 8855211866882985787432) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929206032956583854226) (lf 891797397272313882) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2039929) (lf 1098962979258777626) (lf 2039929) (lf 2039929))) (node (node (lf 783713206245908618) (lf 9297861658262689251352) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094074925) (lf 7822338316140471222316) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 17249026250) (lf 14564368585) (lf 14564368585)) (node (lf 2105593) (lf 8560181070686570725444) (lf 2105593) (lf 2105593))) (node (node (lf 50029859676187) (lf 8043735262827291246616) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 7527109351664846848054) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 1098987168514752520) (lf 14967070935) (lf 14967070935)) (lf 3522871)) (node (node (lf 98967590600869) (lf 9150422815860589019164) (lf 98967590600869) (lf 98967590600869)) (node (lf 13758980293) (lf 134151224172660) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735759) (lf 1107996568537972750) (lf 140203907735759) (lf 140203907735759)) (lf 3252619))) (node (node (node (lf 1677860873) (lf 7379382255796850196496) (lf 1677860873) (lf 1677860873)) (node (lf 1098981675520925860) (lf 7822320299542938452008) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311307415701) (lf 141303217422372) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204713140467) (lf 1107996569343279130) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 936836693155233932) (lf 7379472332187444281368) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4228341815) (lf 9150666019036560490540) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 639588113840177160) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490065) (lf 1107996572296069190) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 7600770212876601507868) (lf 1286173) (lf 1286173)) (node (lf 5839069255) (lf 9371900852629469298742) (lf 5839069255) (lf 5839069255)) (node (lf 761889) (lf 909805199449767948) (lf 761889) (lf 761889)) (lf 3211591)) (node (node (lf 15637815465) (lf 9371909845535072895004) (lf 15637815465) (lf 15637815465)) (node (lf 131405666967755) (lf 17248632840) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175145169) (lf 9002749779680795328532) (lf 16175145169) (lf 16175145169)) (lf 3441021))) (node (node (node (lf 1155085) (lf 7895981161854204739600) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 7600842279266732589100) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907527) (lf 945863679390810145) (lf 65427317907527) (lf 65427317907527)) (node (lf 1711438235534327868) (lf 909835987386417188) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1243039680132513813) (lf 8043591147639215128600) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819226783) (lf 7527091336166825705524) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 882786895388639240) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 137455329689716) (lf 3473693) (lf 3473693))) (node (node (lf 6936696433977169445004) (lf 6715389547731715719196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99135164195684672269221896) (lf 8043744288718243676218) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105561) (lf 9002677718788222386190) (lf 2105561) (lf 2105561)) (lf 3342675)) (node (node (lf 12684992653) (lf 6862999530218191224862) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125265038) (lf 725160913396727822) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675407238955171892) (lf 1126007668914814996) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 878304192388087836))) (node (node (node (lf 7526974222789667537028) (lf 9298059812248247402512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228341787) (lf 7896026213243641315372) (lf 4228341787) (lf 4228341787)) (node (lf 9076798002144061571270) (lf 1098987171535028294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093889002893308837950) (lf 1044942872669356082) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 14429905055) (lf 8043618169236979400728) (lf 14429905055) (lf 14429905055)) (node (lf 1564833) (lf 7822338320538517733428) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 107756703334408) (lf 16980353237) (lf 16980353237)) (lf 3309867)) (node (node (lf 1318945) (lf 7896017197248293535772) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 8043735291414593568844) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905372803241) (lf 1107963581577969678) (lf 136905372803241) (lf 136905372803241)) (lf 3539297)) (node (node (lf 3288702993) (lf 9371783745845017919518) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 882786895388745748) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 1126027460124409876) (lf 66528440148023) (lf 66528440148023)) (lf 900827139132686376)))) (node (node (node (node (lf 106662426919044) (lf 954873085252239432) (lf 106662426919044) (lf 106662426919044)) (node (lf 64324987412517) (lf 7527082322370501181480) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 1157540563290570778) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 909834887203684378) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 927837191354310794) (lf 7379409281792660979736) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107757) (lf 8043708252224643252268) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 1098993765584617505) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 130855441301572) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 8043744270026546003992) (lf 102815008792731) (lf 102815008792731)) (node (lf 178126521434181) (lf 7527172402059630149686) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038159) (lf 127556905664520) (lf 14967038159) (lf 14967038159)) (lf 3375425)) (node (node (lf 12282355881) (lf 9371846795140289593372) (lf 12282355881) (lf 12282355881)) (node (lf 14027432133) (lf 88520618311688) (lf 14027432133) (lf 14027432133)) (node (lf 139654084813006) (lf 1071984264193310734) (lf 139654084813006) (lf 139654084813006)) (lf 3375481))) (node (node (node (lf 4899151881) (lf 6641530507245635469328) (lf 4899151881) (lf 4899151881)) (node (lf 11437512784544570728498) (lf 7600977385056530694184) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 134705007206549) (lf 108862456250418) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067032763) (lf 1099009161297821722) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1220755) (lf 8043555118842196099096) (lf 1220755) (lf 1220755)) (node (lf 4228309023) (lf 9297969756748374245422) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 693632409685573640) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326229) (lf 1126027463479853126) (lf 3326229) (lf 3326229))) (node (node (lf 33537051025421) (lf 9150296715071022415900) (lf 33537051025421) (lf 33537051025421)) (node (lf 113263121064130) (lf 9372080996614564446262) (lf 113263121064130) (lf 113263121064130)) (node (lf 663585) (lf 7305793435686459179020) (lf 663585) (lf 663585)) (lf 3539273)) (node (node (lf 385069) (lf 9371927859933582409756) (lf 385069) (lf 385069)) (node (lf 122609439695047) (lf 17248927752) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846332147) (lf 891794094777843732) (lf 16846332147) (lf 16846332147)) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 7379481334988652527632) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639513) (lf 7527082324569524437036) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 141303217684548) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245757) (lf 1126008769500200996) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117108257235077) (lf 7379517368183718068248) (lf 117108257235077) (lf 117108257235077)) (node (lf 516153) (lf 9371765743541136310324) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 1098959680723648520) (lf 6241869853) (lf 6241869853)) (node (lf 3408159) (lf 137454927102034) (lf 3408159) (lf 3408159))) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 9298140900131284402234) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 8559982882616152113166) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539285)) (node (node (lf 11879702671) (lf 6863008537417445982238) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 891801246435426318) (lf 5436465169) (lf 5436465169)) (node (lf 134706483601589) (lf 1126008768426459156) (lf 134706483601589) (lf 134706483601589)) (lf 954870333855924252))) (node (node (node (lf 7527046286980976582788) (lf 9371900831738748370960) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 138001528610971) (lf 7527109346167288709164) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901719) (lf 137452242346054) (lf 8120901719) (lf 8120901719)) (node (lf 140204578824383) (lf 130855171833906) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 117659959279768) (lf 7822320290746845429784) (lf 117659959279768) (lf 117659959279768)) (node (lf 1548449) (lf 9371873829932193398836) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 127550328553480) (lf 16980353181) (lf 16980353181)) (lf 3506477)) (node (node (lf 270353) (lf 6863008536317934354460) (lf 270353) (lf 270353)) (node (lf 927853687049044106) (lf 9298122896727891165262) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355549880488) (lf 1071964472983715854) (lf 136355549880488) (lf 136355549880488)) (lf 3342697)) (node (node (lf 11879702701) (lf 8043735266125826129950) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 945837291111456788) (lf 1728595) (lf 1728595)) (node (lf 140204444672243) (lf 738675004639838234) (lf 140204444672243) (lf 140204444672243)) (lf 878300894926897196)))) (node (node (node (node (lf 11074183301) (lf 981897981551394894) (lf 11074183301) (lf 11074183301)) (node (lf 93089501971846011145191444) (lf 9371756729744811786280) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 137449759260698) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775325369) (lf 1071965573300666394) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 26939175837705) (lf 6641584554839210524696) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107357) (lf 9298113870836938735660) (lf 12685107357) (lf 12685107357)) (node (lf 12765570287955625000986) (lf 1157559260223012968) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3547567) (lf 1071984267817189444) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820747) (lf 9371927857734559154200) (lf 120407194820747) (lf 120407194820747)) (node (lf 954875284611965122) (lf 9298059833138968330294) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14966972575) (lf 16778870792) (lf 14966972575) (lf 14966972575)) (lf 3506497)) (node (node (lf 1384489) (lf 9371864809538799108124) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 10804936712) (lf 13758931085) (lf 13758931085)) (node (lf 1974385) (lf 7305604288900155785236) (lf 1974385) (lf 1974385)) (lf 3473785))) (node (node (node (lf 40134926082057) (lf 8043483056850111528976) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564855) (lf 9371864816135868874792) (lf 1564855) (lf 1564855)) (node (lf 9003002018649834406036) (lf 17248927794) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144052860663513306) (lf 891802890870865956) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1728659) (lf 8043564126041450856472) (lf 1728659) (lf 1728659)) (node (lf 8523341855) (lf 7896161322331974303790) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855771) (lf 111060203978760) (lf 138003407855771) (lf 138003407855771)) (node (lf 3473689) (lf 1098993771356258386) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736280084) (lf 6641584557038233780252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120453701) (lf 7896125300132025040954) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 137452510609420) (lf 1827025) (lf 1827025)) (lf 3539277)) (node (node (lf 3020201997) (lf 6641602572536254922782) (lf 3020201997) (lf 3020201997)) (node (lf 122609439694991) (lf 725160913262510092) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846315731) (lf 130851816226836) (lf 16846315731) (lf 16846315731)) (lf 3473791))) (node (node (node (lf 112711552835723) (lf 9150395787665754980368) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711622839) (lf 8043591158634331406380) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 1157560357318737988) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549853) (lf 137452510806052) (lf 16980549853) (lf 16980549853))) (node (node (lf 7822230218758660702340) (lf 7896026202248525037592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466993) (lf 8043618184630142189620) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 130852218683400) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 10551960982613844549658) (lf 9371720694350722990108) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 128107668906181) (lf 8855392028460266979400) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 909817294212071438) (lf 66528037642313) (lf 66528037642313)) (lf 3391835)) (node (node (lf 16040583343) (lf 7527109338470707314718) (lf 16040583343) (lf 16040583343)) (node (lf 5436416017) (lf 1157540562485264398) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 1098989369685868564) (lf 139104664330421) (lf 139104664330421)) (lf 878304192522305566))) (node (node (node (lf 43432789811215) (lf 6641530511643681980440) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126004373065261210) (lf 9297996777246626889772) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 127556906131560) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099197104318) (lf 15973564466) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10330573015638421438472) (lf 9371846792941266337816) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 2105529) (lf 9371900851529957670964) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 891820483057057800) (lf 8523604059) (lf 8523604059)) (lf 3195187)) (node (node (lf 1319057) (lf 8043600157037493141532) (lf 1319057) (lf 1319057)) (node (lf 44535388872717) (lf 9371909876321398472788) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517037) (lf 1071965572495360014) (lf 16980517037) (lf 16980517037)) (lf 3457393)) (node (node (lf 11879686313) (lf 9150566932148176764958) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 1098959680723755028) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672183) (lf 8560027925209495666714) (lf 140204444672183) (lf 140204444672183)) (lf 954870334929666092)))) (node (node (node (node (lf 122889) (lf 1135026965952036954) (lf 122889) (lf 122889)) (node (lf 103915996881045) (lf 7822239234749645635624) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785989) (lf 882795697723179044) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812360888) (lf 945866982757646362) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 82209907429036952849072140) (lf 7895963151853741735960) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 9371909854331165917228) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 141303754899574) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375377) (lf 945866985710436422) (lf 3375377) (lf 3375377))) (node (node (lf 8043618172539944263826) (lf 6641539521041959993372) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 954875284410613892) (lf 7896125297933001785398) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 778321) (lf 135255903092744) (lf 778321) (lf 778321)) (lf 3195205)) (node (node (lf 89464347826477860678565896) (lf 9150539909450900865052) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1504253957957607494) (lf 108862456250376) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 13577380161131920359472) (lf 7305649324896429572116) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3219847))) (node (node (node (lf 10403045515) (lf 7379454313390888255504) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 8043744278822639026216) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 891820483057057825) (lf 1761367) (lf 1761367)) (node (lf 1144052310303523002) (lf 7305793448880598712356) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 46731190542357) (lf 7379508360984463310872) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 9298122879135705120814) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 1098956382188716040) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293467) (lf 137454524383336) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186389) (lf 7822176177757792567324) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729796874311) (lf 7896161328929044070458) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810641) (lf 666610813532012558) (lf 1810641) (lf 1810641)) (lf 3195219)) (node (node (lf 11879686285) (lf 6862972508620426952734) (lf 11879686285) (lf 11879686285)) (node (lf 131405532684431) (lf 882782501436162060) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 909834886801031188) (lf 68727597867061) (lf 68727597867061)) (lf 963877532305375248))) (node (node (node (lf 112711552868493) (lf 7600959357463881646096) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416524441) (lf 9371756731943835041836) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 945864784204152902) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 1099009161968910372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282224793) (lf 7379535382582227583000) (lf 12282224793) (lf 12282224793)) (node (lf 96718788214909369626001440) (lf 7896107282434980642868) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 111061680553992) (lf 14832853197) (lf 14832853197)) (lf 3326245)) (node (node (lf 12819095707) (lf 6862999529118679597084) (lf 12819095707) (lf 12819095707)) (node (lf 1044953874296258756) (lf 9150548940839411433544) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1621357445551554600) (lf 891790796242960398) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3440993)) (node (node (lf 3288719401) (lf 8043618172535514284062) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 725164212334313492) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982617780) (lf 1071972169967878164) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 954870333990141982))) (node (node (node (lf 96217938927759) (lf 7600761203478323494936) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124085) (lf 8043681230626878980140) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 141303620386932) (lf 14564384981) (lf 14564384981)) (node (lf 1056889) (lf 1108000964973576242) (lf 1056889) (lf 1056889))) (node (node (lf 14564139161) (lf 7896134288639582126104) (lf 14564139161) (lf 14564139161)) (node (lf 1614019) (lf 9298140896832749518900) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 111063962533896) (lf 6376054815) (lf 6376054815)) (lf 3391797)) (node (node (lf 160532187643941) (lf 7600896313666168111132) (lf 160532187643941) (lf 160532187643941)) (node (lf 12249052440094493409292) (lf 9372081014206750490710) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16913399980) (lf 945866981952339982) (lf 16913399980) (lf 16913399980)) (lf 3178869)) (node (node (lf 16174686377) (lf 6715389554328785485864) (lf 16174686377) (lf 16174686377)) (node (lf 133605361377491) (lf 738678859909857306) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144050661371822294) (lf 891797393312727066) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 900827139937992756))))) (node (node (node (node (node (lf 1204363) (lf 900827140340645946) (lf 1204363) (lf 1204363)) (node (lf 168229171806259) (lf 9371720700947792756776) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929206034056095482002) (lf 111061480194074) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393833) (lf 1107970178647736346) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 927828394321764490) (lf 9371648634557661675544) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094074909) (lf 7896125292435443646508) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 1157552661676752978) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 1071965576119238724) (lf 2105585) (lf 2105585))) (node (node (lf 50031738724379) (lf 9150539907251877609496) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 7822257256844736544822) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 1107994367903711240) (lf 14967070927) (lf 14967070927)) (lf 3391803)) (node (node (lf 94569275629700) (lf 9297996768450533867548) (lf 94569275629700) (lf 94569275629700)) (node (lf 112713566560397) (lf 16778535041) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735727) (lf 137452510625806) (lf 140203907735727) (lf 140203907735727)) (lf 3277175))) (node (node (node (lf 2751602697) (lf 7822104113566684741648) (lf 2751602697) (lf 2751602697)) (node (lf 1098981675520925844) (lf 7896107275837910876200) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771093) (lf 1098968479837356068) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204713140443) (lf 137452510724122) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 7674638256168252850316) (lf 7527046284777389129752) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341791) (lf 7379508373079091216430) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 891789696731021320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522833) (lf 137452511084614) (lf 3522833) (lf 3522833))) (node (node (lf 15944730714125) (lf 7822131141761518780444) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762757857351) (lf 8043744286519220420662) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 1071934786035105804) (lf 729169) (lf 729169)) (lf 3260743)) (node (node (lf 15637881001) (lf 8855419025868775440412) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300559) (lf 115459526115336) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145137) (lf 9076536755975767752724) (lf 16175145137) (lf 16175145137)) (lf 3473789))) (node (node (node (lf 24740957921293) (lf 8043555114444149587984) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639465) (lf 6715425585324827770924) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151174) (lf 945863682545041476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020102025498824769596) (lf 7748524313849688014884) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 99516339626131) (lf 9297969744653746339864) (lf 99516339626131) (lf 99516339626131)) (node (lf 17114325167) (lf 7600878312461798129716) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 891794094777597960) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 1071984268756713554) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939732) (lf 6862963500321660567580) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99135754527527676485877768) (lf 9371909862027747311674) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 1125981280232701966) (lf 1777825) (lf 1777825)) (lf 3391829)) (node (node (lf 846773498580074636) (lf 7379508364282998194206) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 725164211931660302) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 909835986312675348) (lf 139104933028083) (lf 139104933028083)) (lf 900827138327379996))) (node (node (node (lf 7527046280383705464964) (lf 9371846788543219826704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840795) (lf 8043600165833586163756) (lf 3959840795) (lf 3959840795)) (node (lf 1777753) (lf 1157559257941311558) (lf 1777753) (lf 1777753)) (node (lf 140204578889967) (lf 111063962533938) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 100066162573458) (lf 9297996766251510611992) (lf 100066162573458) (lf 100066162573458)) (node (lf 2105535) (lf 7896125296833490157620) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 108856349179912) (lf 14832803997) (lf 14832803997)) (lf 3326251)) (node (node (lf 270367) (lf 8043591149838238384156) (lf 270367) (lf 270367)) (node (lf 120410416439435) (lf 9371900864724097204300) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789159081) (lf 137448483340302) (lf 132506789159081) (lf 132506789159081)) (lf 3211625)) (node (node (lf 3288670225) (lf 7600959365160463040542) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 882794047583322132) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 1099009160895168532) (lf 69826975031351) (lf 69826975031351)) (lf 918841537642201128)))) (node (node (node (node (lf 10000375941) (lf 1135017070347386952) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412501) (lf 7822230227550390878248) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 130852689494042) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 1071964473789022234) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187857) (lf 7822131139562495524888) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 7896161321232462676012) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 1098993768604794962) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 1098989372907094084) (lf 3449251) (lf 3449251))) (node (node (lf 120407194837147) (lf 9298122867041077215256) (lf 120407194837147) (lf 120407194837147)) (node (lf 178126521466949) (lf 7822320307239519846454) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587351) (lf 15973564424) (lf 17114587351) (lf 17114587351)) (lf 3408193)) (node (node (lf 1425576) (lf 7822338307344378200092) (lf 1425576) (lf 1425576)) (node (lf 14027432077) (lf 81372517662728) (lf 14027432077) (lf 14027432077)) (node (lf 139654084812974) (lf 1099009160492515342) (lf 139654084812974) (lf 139654084812974)) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 6862891436130552741904) (lf 22541666230281) (lf 22541666230281)) (node (lf 1396180759832100919) (lf 7822338313941447966760) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 134704470204565) (lf 13557309490) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204578857179) (lf 1108016360552579098) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10403094675) (lf 9297933715856727310360) (lf 10403094675) (lf 10403094675)) (node (lf 8523341879) (lf 8043618181331607306286) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356763) (lf 738668406630367240) (lf 138003676356763) (lf 138003676356763)) (node (lf 3375385) (lf 1099009164250611782) (lf 3375385) (lf 3375385))) (node (node (lf 51129237069837) (lf 9297870667660967264284) (lf 51129237069837) (lf 51129237069837)) (node (lf 117661167575234) (lf 7896107285733515526202) (lf 117661167575234) (lf 117661167575234)) (node (lf 106390194915959185433296928) (lf 1071964472849498124) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391821)) (node (node (lf 483373) (lf 6862945487022662680606) (lf 483373) (lf 483373)) (node (lf 131405532717255) (lf 134151224066056) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 111060606926868) (lf 16443662547) (lf 16443662547)) (lf 3383707))) (node (node (node (lf 1207006484530069517) (lf 7379508356586416799760) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416639157) (lf 7600869300864496861228) (lf 12416639157) (lf 12416639157)) (node (lf 14564384979) (lf 1098986069003108385) (lf 14564384979) (lf 14564384979)) (node (lf 16980599005) (lf 945866983428735012) (lf 16980599005) (lf 16980599005))) (node (node (lf 6641530511650192507012) (lf 7527091320773662916632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516145) (lf 7379535397975390371892) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 84665750994952) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 137454927282280) (lf 3440927) (lf 3440927))) (node (node (lf 34636696870927) (lf 7895981168451274506268) (lf 34636696870927) (lf 34636696870927)) (node (lf 128106595147973) (lf 9371927876426256826426) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 1071941383239188494) (lf 1990851) (lf 1990851)) (lf 3359063)) (node (node (lf 16040468655) (lf 7527091324072197799966) (lf 16040468655) (lf 16040468655)) (node (lf 5436448841) (lf 111061480095758) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028053) (lf 945866982354993172) (lf 139104933028053) (lf 139104933028053)) (lf 963877533110681628))) (node (node (node (lf 1171471) (lf 5829873772398985314328) (lf 1171471) (lf 1171471)) (node (lf 104466222637210) (lf 7896044227642150830124) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401625) (lf 141304023007302) (lf 5973401625) (lf 5973401625)) (node (lf 140204578693311) (lf 1098987168514752562) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 117659959279762) (lf 7896107267041817853976) (lf 117659959279762) (lf 117659959279762)) (node (lf 2105533) (lf 7896161325630509187124) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 15972319240) (lf 1826911) (lf 1826911)) (lf 3359023)) (node (node (lf 1319071) (lf 7379517370382741323804) (lf 1319071) (lf 1319071)) (node (lf 981896882577490058) (lf 9372081009808703979598) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131957033337000) (lf 909835985910022158) (lf 131957033337000) (lf 131957033337000)) (lf 3285391)) (node (node (lf 11879702697) (lf 9371900839435329765406) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 945844442366623764) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538391) (lf 7305649328194964455450) (lf 136905775538391) (lf 136905775538391)) (lf 878304193461829676)))) (node (node (node (node (lf 13221666949) (lf 1135020368882270286) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593222676) (lf 6863008542915004121128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 90163309215777) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641238745) (lf 9002902905366661087258) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 44531361882121) (lf 6715371531134182948888) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091067) (lf 9371900847131911159852) (lf 16980091067) (lf 16980091067)) (node (lf 12765570287955625000986) (lf 1157560359734657128) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3358983) (lf 1099009164116394052) (lf 3358983) (lf 3358983))) (node (node (lf 120409073901723) (lf 9372080980121890029592) (lf 120409073901723) (lf 120409073901723)) (node (lf 7822338331541218279556) (lf 9371846809433940754486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 130855977238536) (lf 17114587295) (lf 17114587295)) (lf 3522881)) (node (node (lf 57727649128485) (lf 8043708243428550230044) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738445) (lf 107762944606216) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200673872) (lf 909811797056503828) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3506553))) (node (node (node (lf 9597722763) (lf 6862900443329807499280) (lf 9597722763) (lf 9597722763)) (node (lf 16577454263) (lf 7896161319033439420456) (lf 16577454263) (lf 16577454263)) (node (lf 9002984002601856041108) (lf 134151224066098) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144052860663513274) (lf 111061680668708) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14161240211) (lf 9297942723055982067736) (lf 14161240211) (lf 14161240211)) (node (lf 12819325111) (lf 8043735274921919152174) (lf 12819325111) (lf 12819325111)) (node (lf 138003407790235) (lf 945833992576417800) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490073) (lf 137453047988306) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 6862945485923151052828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964805) (lf 8043699252721969889338) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 1071972169431007244) (lf 2105567) (lf 2105567)) (lf 3359055)) (node (node (lf 11068316686594672459788) (lf 6862963501421172195358) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131405532717199) (lf 738678858970333196) (lf 131405532717199) (lf 131405532717199)) (node (lf 1126035163149394130) (lf 1098959680723894292) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3506559))) (node (node (node (lf 86321394720901) (lf 7527091316375616405520) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622761) (lf 8855247897879028072492) (lf 12416622761) (lf 12416622761)) (node (lf 14967038163) (lf 141304022990916) (lf 14967038163) (lf 14967038163)) (node (lf 16980549821) (lf 1071972171041620004) (lf 16980549821) (lf 16980549821))) (node (node (lf 7822230220957683957892) (lf 8043600154838469885976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466977) (lf 9297996781644673400884) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 137449288450056) (lf 6241755165) (lf 6241755165)) (lf 3178789)) (node (node (lf 86441664369572614550798350) (lf 7379481341585722294300) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8560262142083443769540) (lf 9150539933640156676168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 7748371179367729233934) (lf 66528037642281) (lf 66528037642281)) (lf 3318163)) (node (node (lf 16040452239) (lf 7600896314765679738910) (lf 16040452239) (lf 16040452239)) (node (lf 7583965201) (lf 1098966829294845966) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 1107996568940625940) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 900827138461597726))) (node (node (node (lf 43433863553039) (lf 6862891440528599253016) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451571470490) (lf 9371783753541599313964) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901705) (lf 141302815080552) (lf 8120901705) (lf 8120901705)) (node (lf 9445881518900173848766) (lf 134153975529522) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10330573028833030774804) (lf 7600977376260437671960) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1450145) (lf 8043744285419708792884) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 111063828299784) (lf 6376087583) (lf 6376087583)) (lf 3277107)) (node (node (lf 1351717) (lf 9371765730346996776988) (lf 1351717) (lf 1351717)) (node (lf 51132458639373) (lf 9371927890719907987540) (lf 51132458639373) (lf 51132458639373)) (node (lf 16174915757) (lf 9002902898769591320590) (lf 16174915757) (lf 16174915757)) (lf 3482023)) (node (node (lf 11879686289) (lf 9298140884738121613342) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 1098966829697499156) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 1071946881602715674) (lf 136905775308983) (lf 136905775308983)) (lf 963877534184423468)))) (node (node (node (node (lf 581641) (lf 1144034165206794330) (lf 581641) (lf 581641)) (node (lf 134702859460773) (lf 7896026211044618059816) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785941) (lf 111061681578020) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445854497302812229816) (lf 1044946174559977498) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849072136) (lf 9371702677753190219800) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 8855419034664868462636) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439131) (lf 17249026286) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408145) (lf 1044946177512767558) (lf 3408145) (lf 3408145))) (node (node (lf 8043618172539944263818) (lf 6862900449926877265948) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630279) (lf 9371864823832450269238) (lf 1630279) (lf 1630279)) (node (lf 1056863) (lf 16779165704) (lf 1056863) (lf 1056863)) (lf 3260741)) (node (node (lf 11879653541) (lf 9298113862040845713436) (lf 11879653541) (lf 11879653541)) (node (lf 12322848423588720590862) (lf 108860308766728) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175194345) (lf 909817294614724628) (lf 16175194345) (lf 16175194345)) (lf 3375485))) (node (node (node (lf 13624270987) (lf 6641602564839673528336) (lf 13624270987) (lf 13624270987)) (node (lf 3825655861) (lf 9371909852132142661672) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254355) (lf 891820487016497220) (lf 65426915254355) (lf 65426915254355)) (node (lf 2072701) (lf 7748515306650433257508) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 7527082313574408159256) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 9298140893534214635566) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029609626) (lf 1107963581577674760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375389) (lf 134156392153204) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186381) (lf 7895963154052764991516) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 8043735281518988918842) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 7305577264003856629774) (lf 2105565) (lf 2105565)) (lf 3227987)) (node (node (lf 103915460010125) (lf 7379481342685233922078) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 945844441829752844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329169461) (lf 8560172037099036901396) (lf 68727329169461) (lf 68727329169461)) (lf 1135014318145765392))) (node (node (node (lf 112711552835717) (lf 7822320286348798918672) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622825) (lf 7379517379178834346028) (lf 16711622825) (lf 16711622825)) (node (lf 14967038151) (lf 1157540566243360838) (lf 14967038151) (lf 14967038151)) (node (lf 2089087) (lf 137454926725156) (lf 2089087) (lf 2089087))) (node (node (lf 14429708441) (lf 7527109335172172431384) (lf 14429708441) (lf 14429708441)) (node (lf 1564861) (lf 8043681235024925491252) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 945846087204503560) (lf 16980353243) (lf 16980353243)) (lf 3522857)) (node (node (lf 14966579355) (lf 7379508363183486566428) (lf 14966579355) (lf 14966579355)) (node (lf 1044953874766045382) (lf 9298122893429356281928) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621361843598065704) (lf 111060204273678) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473761)) (node (node (lf 3288719377) (lf 8855274911780210950174) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 693635715132768276) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 9002956945263654748180) (lf 2023543) (lf 2023543)) (lf 981891931754414110))) (node (node (node (lf 113810124972175) (lf 7822122132363240767512) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124077) (lf 8855337969871575646252) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 135253487526006) (lf 14564384969) (lf 14564384969)) (node (lf 1056881) (lf 135255903092786) (lf 1056881) (lf 1056881))) (node (node (lf 972878685320454292) (lf 9298086838244058185752) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1630403) (lf 9371927873127721943092) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 945864778902454280) (lf 8523604047) (lf 8523604047)) (lf 3424565)) (node (node (lf 160532187676709) (lf 7822257242551085383708) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912724082885) (lf 9372081016405773746266) (lf 114912724082885) (lf 114912724082885)) (node (lf 16107798700) (lf 1044946173754671118) (lf 16107798700) (lf 16107798700)) (lf 3277173)) (node (node (lf 16174686353) (lf 7527046293573482151976) (lf 16174686353) (lf 16174686353)) (node (lf 133605361344659) (lf 88521021210650) (lf 133605361344659) (lf 133605361344659)) (node (lf 1144050661371822262) (lf 111061009580058) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 918841538447507508))))))
set_option maxRecDepth 524288 in
private def p24104 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101e181840686d30c041b440ff82e603fa1b5c30106d50dbe180836e8c471a1431146778d0219da310c6850c41187e342861e8c3b1a1430e461b8d0a186a0b1c16f02c519d634086748ce71a04339465d8d0619721aec17506b9031e27080c68f230a7c794471785ba14bc3c887168e1b1c3416e4fe385ba1c6438b433185fe0cc27aac0b31ea90cc61de83309f8f00f47e346ef8f5e1bba7f0c01f17593f7e1eb87758a5e1d7c3bb87750b393f76640844318e53f6e18185509fb300845ed4fd786063f562da85509f531a0c3408fa89eab056c7aa4fd38d061a0425b85b10c693f4624982631dd117a630385e89f9f1a0c34084b10c691e1e3b787869f9b003406680e89f973f2c64e4c9798c2325c2218c869f97318c2218c8a9f9302cc0ad80ee9f8f056c046485d86720c2a396c9bf10b91ae607d83470e5a1ae27e2c03103ca011c7c545cb8b9615427e1c1f7014d3f0628486769f7f143c232435d87d607fc054435b86b6150c1ae4fbd87c213742a6459b8cfe166a7ddc68304b6174430f414b82e2052a06cc28f0c89034e06c800301a53ee623f850d07b615327dbc307079e0df27c1c52f1f060562704c109040238227dac1690502041c09a4fb388de03da7d8c16d0092135c09c4faf82d20a2c02381389f5b19ec26885bf0c8d3eae126847b0d4714bc35180f69f5316c431b4f719ee20c327d3c00f1eed3e961c3803b00c91cb638c872c9f4702f426987828d4b1d8c3524fa183d60f5c04e4f9f82d20a3c7abc4d91eae3d8a7acc1691eb13e7622c80e89f3702bc78049f98f521b1e3b186c693cb16ac2a8493193ca26b44c48109126127964fc89e5020a2d3a1b8c2ff07620dc22acc2ff016a16bc2ac46d58d061a0431c46958d2a1b524fcc107020627e27ccc5490a7e0e647a54f9785fe15427cac16901f61b0409a4f9387ee10ca7b5c03d1ed53e460b584d901763d8a3c1c16b0f051c4616e80f90e221ace3c986b29f1f1c4416e4f8d8d0e1a042c74f8b82d603ec050874b8d661e4c3504693882e1a4c3a547058d2a1c12380c7af0e013cae0b4810509ee3cac09b46b78ec61ada7c4c03f00193d3e0578f4e9f0f0dcc2bd4f63851e04e25d0c5bd1ec52e665d08b989f0b1a1c341857c9f071b2c3ac4f818a5e1a8e35987930eb91a4634886a28d971ebc3654f7f822a00327aecf5d0e913df617e8f7c97333104625833f17313df600b831c8f0703ec36081388daf1e743c146898d121b5c0bd4ee787e23b9c101432587e20c941864ba197420d0c19d8c609ef71a1c34285490a8a0d642b54f79861e3d7e7af817c8d4f1a543534f7780723daa7bac6870d0a068c2b64f7386163dc67af817a8d831b043d186b097531a443ba4ba197422e6419c8ba89edf02e421d46df8d2a1b7a7b6c6870d0a15aa7b5c0b300193da601d800c9ecf01040064f6580aa00322cec1eb07ae16727b1c2890c8d3d8614784d90c1a191c3c787a18f461e827afc6db0e431d5c3904f5d8f261e927adc6950d713d6626c828f026a3d5e36386930f52191a7aac03d02453d4e0ad811a9ea311647a14f4f807a00327a6c21302fd3d2e34386830af53d2634085130a993d1e2b286229e8b13342788f4092a73d14141827f12a53d164a3828d130d0aae236867d048a0aac2f282dd0c161a3c3884f4385fe0cc208fc3e1023d3d0679581388e8f14bc3a384189e7f19e42638f3d8a5e3c243c28758818f0a6c0b880c70222051a3d6c7ad0f5e1e7a79dc171052a0adc17d49e793ce12ea79cc5ad0aa1047e1888358823b047c003811c9e6f0bf41ed85071e662ac42a68363090a0c72799c4db09ba0c72387c70f05b92ac61ed8f330a99279e20084030b6a12fa4dfc9e700ee01d44df49e793ce01cc5584f3585fa0c6a790cf2105b93cce1a683c09e630bfc0064f2f8f0a1afa796c46d1e551e4634a87648d1f1a3c3c84f2b8a5e1b043d1875a9e4f131c79341319e3204c2374c7a30dd13c9e2788f26842b0a9410a4f2982e213ac03081489e4f11a41f7852f082a1d1e3ad87a30e8d1d8634987610a5d1cce14687329e4b14cc1e0473389aa06dc1be86ed0ec61cca791c23f0bce0b747848f218e1a1e163d787ac8dfb0d8c25d421584fa08fc10082dd042a1bf43d1870e8e7f122c31046bb82161cfc3c286ba885f10bc1124bb98ad2188a5dbcbb9176e0bea78fc1f5053206040e346ff8f261bfa78ec5b10aa13c6e14c81f505f53c6636382dd0d261c5278bc2b704dd3c5610c8f1383420622783c28f1e0d3c4618083708ccb19e427d86649e1f199c301432b85fe0caa786c7310eee1b12785c67909fe1992784c6790cc93c1e33d84d905ba04e43878f058f461b023a7c67f0e87166c16e87750eee1c4a39bc7af0e9d1b9e3d787368d171d0c2e2868b0f011a3634686e69e0711640774f01802a003277fc6870d021632392c7250f3a1cf236ec68d0db93bf61b9830e9df71a1c3418eea9df30fcc77bc30f1deb1c6c39d4ef3802e0032778c2051dce0fca777c7570e851d063b787409ddb0d3c2b54eeb870a15ea774c3f5040e3b9e3a187570df13b9609380c49dc7083476e8ee182fe1bcc76fc79b0dad3b7610682048d331e6c34c46f78ede1bda76dc0131dad1c6e3cd871a9db3099c1034ed7806e003276ac79d0e49156622c840683d30f4c0f485590b35) (q (ReplayFast.packedGroup 6 0x155e77d8bd9184a3dec5ae8bdb1732312462085571936327c1db8fd88c1341bc2cc455797322f6c5d68c250a8a152477d8f7b06ae2f642dc86870d0a1a0429f8537086211945ea8b5116b62d5c5aa84fb0c0e18242ab8661144a1ecc0c68703161e0abc1174bd597b6309477d8bd91ef62d745cc8c491882102c64583b700422f52624c5450a920d5c2dc86850a7e31bc6308c6b1936181c2188c4b18bd2e666128f7b1df62e62620c5450a920d5c77f8c4119260ce46314c419dfe16e42a2853f0a6e327c64d843108ca322c7e58c4897b72f6c77f8c5497b731541db8c2518822f6a62acc41193d312e2058b5698830bbc1738c409893102c5a84c419f523f4c1374b5d97b23bec6128f7b189631042a2854906ae0c0434285370aa2315c64d85b11892119462a84430c0e2e645ae4c9b8b6a3f3a61ac459080d30965d68c9b1df615242a282f905ce30d40ec83b11eea309261ac6870d0615f42bd838b1869326e3438681075e16325ecc3010d0e1a045ec8f39193e16341db83af17b72f6c0108c6e98cf0c042a84bd98d0e1a0464d858d076e0ebc5ec802118cd3e160e18f849f1b03940464f798f421c525d6cfe105fe2eb42a842f585f20bd418d81a8992b0d8c25c4c87990e102c64a4c9d88c63d0a626c463065d30d617c82ef038d30961b0832c975b3e347f086830d0e15ec2be8c791df631347f6818f175a32742d88c9e975b30d45d68c9b0b5a327a5d6c19503660dcc17f8bad19163d4405a845906c60d94200800d0812060c612820d1ef12eb60ca840b061e3f1438e8c250ebe3dd45d68c930686411a045c0e5011541be5d487b4a0db00ec1c5836c9fc33e347f04f7b9df63dea7f0cfe118c541ae12a8620a0d305b43ad87590d221acc04f82d501f5419e041905ea0cb058c0568f88a0c7006418c506183b207bc0c8505f858a058a82ec25d01fd156e303855aa0b7023482cc08703e307c40555057890603fa82ac7a10e1d4076115901ca0a708ac0c8505183460642827ce6d209b007c677504b853207b417d5049803e3aa2606cc0d18160bea823c6070abd411623280e8a087007465350418862034281fc209031140f680e8188a077039c2418464a0730f7419650378346063a790cf210cc501460928050a06b0fc4199843d065d32be21e85ea80db0084657406980da000403450338752404a818c63b0c6e0b0c7e0502f84aa187a816c01f19d540ae22c832e89534094202449d893a12a42a6502981621012813c01306314096001831ca04716d42035021834e407e1188190827f04fc08c501d8412080a80dce492033007c6715017834a063a0a0c11b02e205042a65015881e0fc2809c34b065940461a7832c862f005c18b500f8da60b72806c34f065d402e240861ea0130bf42a850079ec6198a7fccff90635401630385c2a007181c10785c2a00305cc0b780e88c9b3c4c3264fff82b602127fcc40907e13c4e1358ff88c9b16b431e863b0cda193417d421b84363c4a7fec20f04053fee1f280a89ff309b417d4ff7843a062a7fac6250aa13fce27682a30295073e0e78ff1833e063a7f7c5c30eba1bca1c9c39306393fb611581929fd73bbc36d4fe983ae063a7f3c40f041e3b9a325c5ad0c9618ea7f2c1d71f8d3f362068f449f8b08347e1cee104053ede01c801305fa00327d9c2fd1e713eae17f8f389f47102c1f84f638ec21eda7b0c01906393d5e303840f0b853d0617f8f409e8f00640c54f459dee0fc27a0c0111eed3cfe2cc8ba90eb53cae0f880a89e470abc7914f1b815a3f3235cc4790d713c1e0b48f40826305a40984bb982d23d125d0c2a91e7d1ebe1ea8fc48f4705ac7d5479d82d23d5a3cdc67b1ec11e4e2668f2a8eff11d47d1477d82d23c1a3bbc16b1f651dbe2678fb681b319ec06c47678cfa2e823b1c1691ec51d5e3428f468e57095c78d47198d0a2ee2306c67d0c19182e33e860a826f05a409b413582d204d2099c169026504e60b481388cc719e433146618cf2198204cc16d0131026e0b6809a8c8719ec32140a182da028204ec16d0139165e33f859681f705ac07d40f582d603d207bc16b01ed03ce0b580f281f305ac07c46478cf6191a320c67b0c81191633d86448b3319fc2cc47098e321c22364c7190d911c2e3b1872a8da71d8c36946fb8e161bea356c70b0d591af63ab86bc8d571d5c355469b8eae1a6a39cc7770e711cc63bb87308de31ddc37846eb8eee1baa3a8c7930ea11d263c987488e531e4c39447038f261c0a3aac7a30ea91cbe3d1872e8e0f1e8c38340238f5e008a3a9c7af0ea51d963b7877e8d531dbc354475f8f3a1d9a3aec79b0ef914be3b2852e8eb71d7c29747598eba14ba38ac75b0a5d1c4e3ac852e85bb1c5416e46978e260b72011c69700453b6e17e8eda82ab059c0aa415782ce055a04fc16d013d05660b381589f831a047e0473f8d0a1cfa7dac1751f853e960098fa48637006418d4fad85123eb27d0c16d1f413cce2668fb48b3b19fc2ce4f2985fa3cca08fc485023d3c5600a8f14815705d405540a582ea0292054c1750151051e0b8814686330bf418c40a782ea029a0a2c171028905260b8814886db0c041b645a98d0e16a218bc2fd062d0c7617e831c88070c0c2014401860610020f4c67f03d10c5617e8314865f0bfc197432d85fe0cb2202c3030809) (ReplayFast.packedGroup 6 0x24e40c680851712255a458c17302de2e4c073802f02ea02ec4588a0b138e06340428aa7171301cc5e448b185e60bb4111483d9162000c000817502de05cc0739099171200740158bb3107a426e0c68084a13322c40128b88976f00bc5c448b182ea05bc0b98825111a42645db88cd1162063444c802717114266001816f02e642625eac0bd01762f525dbc00102ea05bc5db4f938a8e15047c950998456039a5dbc1c900e602145d94bb5800600040ba816f02e205cc0098b89176a20c44908879005e24e4073818d010a426c4ab4bb580262e245da819521312ed60098017176a0064001800105e605d40b782ed02e62edc05d80e70446213c4e38a0b031a0214553909b80e62eca5dbc013002e00645db50998026006400b909921362ede5da82e505ee0bcc1768bb702e6088c5dd820b1179426e5da82f302ea0bb405d802f0446213a84ccbb505e60bb40b988990176088c505509784ae093c0c8509585320a742c150938822157a016c6ab0e42030c016830c8abf0d0c303830d0ed6157a848c0110386062a847c1d304dd423601e815b1eaa02cc845c11909c2052a2e4c56d04b617241135089849e0622843c2ff060216141ee83be8e97093423d80f90e96027a842c47f08c9420e242847d065d4206298853d078506fe0e081bb04f106e60dc81bf04f141fe205907d87e23bd4186507b87560eec18d82fb20f30d34197476b8e421daa618c03f07620db218dc2ff065230c483184e3063540e67dc90390b5141de1968f4308fe0d8283ac1f31e6e3ee41965073876e0db2838c235032541be0c882bf049e06ba825c1a3207f09540c850278a1218c4339501d858619ca7fcc50505f611fc23e831a986330c4286831b08fa0bea7f6c019063a0dbc83184850a0e136c1ed82fa9fc30cb47a18f7b8a0a3dea7eec0ad1e013f66288905e9fa73de432344eb89d6052a7e7c18b04ae061a7e5c3f317b240127e2c34306153ef601f836d0afa0e042d44fb987ce16a2735c1d703253996735833b1cc93ea627182fa8bff17fc30184810c453e6612e80e69f0f0ce41864f858962408a7bdc47f1881326664c906a9eeb13741cc4f6d87060d3417d41f583ea0a4c13c4f5f834615c27a5c74507e13cee13881189e6f0f742c481f30b513c4e2c1857d1dff0f8c2d44efb88fa143417d4c9f89620dba64dd02f193317c42a84c978bee40ba649c0b508b616cc201471984be1c62645c0bb0eed321e152823f0e1d321626c8c818f4219124fcc9f90c8931f628782c30bf619ca63cc38506d931de247826101fd31ce0ff80aa98df11fc24680ea98d71b0407b4c63891e188a630c895141e02f449a4c5f86aa15c262dc4b10b6a0dbc003840498af0e548134c558b3e1642625c4dd09c61012624c06b00ca07dc05441a7834e08cc0c841af835e412a326c1af0c9905060d78140893b06bc24e4c43835e3c4a620c1af1f7930c60d78fb8984b06bc79b472b835e1caa558c1af1e7515360d78ab085f706bc2a64279835e0bea13bc27705be09e2610c443064d1b8637089f692d32bcc46380bd12d1261e082898697b71c843c045c58b8a0fcc5ecceef0f012f567af830c97a30ad43314bad845610f47f34ba58f0a198a5ccc99313d6040c59b49b7816e12d408d491b923626ec08389b696bb3e845abc6910d892d56126847b0c16166c3cacba90f2926ae77783f28dc32d3408189aa8d0f063407346838d1e1d62340c40b061917f637b82028a9300e409d806a81af003c09d80af01ad151601f808c8a7f0104259836e8a6f00ec1c3836c85f30d8419742f58bbe3c22177c01706310b9e0aa86950a5d06be29b85fd18ee06bc19986870d061a042a4853f190a0b9c64082f90c6e18e42a785ad0b6a124c2bd857d18fa30c463985450c0e0fd439e873b0dae1d742f4822b16aa0bbc0c8839904020bd420485c285f3098c29b8c850d0e1a0c370854f0b6a15ec2be82ef8a8a06cc29b8c73035e0ccc5d681c90a9214fc17c82ef03622d543728399038e3bbc7fc454585ce06bc1998537087a0cbc2a246e1a01214dc2fe8c770dc206ba5aac5370bfa31dc0d783950dc3310c1a18ba48bfb06bc1998f6c835f1a1c34182f905de17f40d7857d0af60e547ba81c68cc3084c0be41af835e198236ac1b51e991a163a290148bfb06bc2fe86618a6e31da2fecf4b06e63dd434386850ada065429b86830afa06cc6218f73184106be0d782e78cc20b9c7d4853719090b9e29b86850d061a0417782e704c609c413785b10c6a17f42ff8493096a10f41158ee918e5198629b8c308aaf16bc7ed41af8a6e198464285371886155c7c28c210dc21c8c36e86fb186214dc34186810daa098c0d7863702fe16b41068c7c8dc31a1c3418f8706151b5629b86850d06081476e820918fa16b42ec46618a6e3214340868319020bf4343857d0af60e5479c8c7d0c0e198431b8c310b6a1b5424982f905de071c00c8c791dfe2d5439e87450ebe1bec3704b5598e60fd42a283bd17a200745d246e3a0a6080a370c55f032a062480e81908cc314dc34386830afa15ec1ca81b3175a072417c82ef04c6071c00c81b10dc21b8c618875f0dee157c1028195207d155e29b8f988a8b3f7462d453797b62d742a285491df630947bd835717b216e429f85371732155c64c8c9b0862119464b8c8716a1))) (q (ReplayFast.packedGroup 6 0x20f41b783690002001c633816f02e616d42d880e705ca0bb417982f7181a2ffc60885470a7205bc0b8854102e608ac074843d08ca0ca47f3831920822f7241ec30102de05c408e8c1512ae304417982ed05ee0b941b98385180240a4187871f0e8243042da85b1107a30346098f1107e2110c60183af181d430631d8ff50c7920f600382f302de0bb417b82e502e616d4606883d07e140a617982ed05ee0b94204840b082230345ee85b5205142fe4f28672a17b167c2c750bb83d6166279fc1eb07ae3cfa85cc03b07160dba60ac16f02e2047460a4b5796ae028285bc03114d52f1e0388bc68b7f092c2df509b9eb61a9c84d50b582de0ca41d789d30aaa31d25e8c50317a127d64fa83d703d61c5c16e812b0d6e03da4fac1eb13e942ce0f5847b049a0a3c85989f582a6054416e86a50d6e27d2859c28f09b20f5c0f5847b049a1c5c297814f0d4e3e8409387a2855b202c0b789dd02e20ad41568931214e2c2a858c6b70d4a11e484e50af8a8e05bc12582491362272c2e98718a13f151c179816f0f721eac78485df0c3e16e42e7909ea15b151c29c82f305ca17cc625cc4b0c3d42ae8538930a133092c0f3802f05ba16fc3529098a05f05bc081817510760a042a382f31f7618848178f9d13ee154c2dc86470f4e42a65d4859ca14f151c29c82e50bea312c81750a58a720b94851c6770cea42862d8863aa13f191c4fb509d80620f5484dc0fb2133049c05045bf805e079c2df80faa11f174c4cd47018e0208b2813c17502de20dc0f589dea01f05bc0b889e1020a26124c3c16f02e2261a800c17502de20dc1eb83cd13be16144eb487782de05c40b98877020a222a4facfa1024e03da4d4c9a9020627d27cec10309b227da448c16f02e205cc448810311051a0e33e824d08f61a0c3054f9384863d4e807815893c7118c11d80ec930f261c4f14537870e004c29b836f1862309418c4efba1060bea325c4dd0c95390e1968f43066610f483e4d9b9b3636942068e429b37102c2078d9a9dc306d40bd42f997120be261cc48901fd30a661c820d1851312e79c867297fb11ac27c852e979301842754bb584b6174c31141f783ee02aa214c42308520bea5c9c38506dd2e4611d8e6a97130cbc1ed8f42954f0a6411141ed854207b40e349f98b6218f24e3c36f07b23c424abc5ad0c9218ea49cc3dd0b5123762108f7c9163000c0008f529133145c339488d881640121c9c013072521e61a68f3490cf0f642da8c4b0b6a408c77d840490cb10341f946a9836a3b940bf86a90db1218e63c850706dd217e1a7856e90b3000c032484f82e205cc45080bd128520f621e80e8906305bc0b980b3104b08ec0734763832a15c2343c17502de0ec4043462d9dc20812011c33b004512d60b78173016a3e72165c60f0bb1009e09a81550d961afa011c54702ea05bc0b8854102e600040018bb5107a004400780231062209441c8027017a02ec42f884f0876174c2ea85b910c62194126847b051e13648008f9302362184082813718022e445fe86c317aa1a3c0cc860c804f05d40b78023107205cc4128171106220f40078bb5000600041728b8d2002009c7c9885f09a611d40738275096a18b40aa8bdd0a06046416588668c5b05d40b7883902e220c4172810310b20b2c4338503003a05622dfc6b31f1d12d636686cf1e0a1acc09c82d101ed0b2e2fd902684eb0b2c166813398d604e2013c17502de20e40b88831023621840828bdc804720f40078023171a009441e800f176a000c0b7817102e621e44468027020a23c409984d3107a003c0118bb517ce009c080817302de22340b88879020a040c46e84b511e200442df82750c5a1a1c47987a90d8e1d8a13ac17302e221e40b7888d004e040408188dd05da0b9413a45bf85e60bb42a081730b72102c1148bef117a12c42df865d11e512d60b988f102e221e429c8541097e18b44798763051e27e2013c17302e221e441e800f00462ed4001800102de2f7408d813309a6009a099c17302de23b47c980e8804f05bc0b88003000220f4007802317ba046c01384b500220bcc176854102e604cc2dc82290cba22f42df88f28267008c0b9817110f204cc36286910d861d2435f86cb004e0fb40b7888d082e146c293889902ae0b3c04e489982de05cc038888c804f0004001817102de20f4007802317ba046408d817310f22ed45f385470a7215045f7843311da134c20581330d8e1ea4343802709711a1e31688f301330a3c3234027804605c441e800f0002000c0b78bdd023612dc5fd4023907a2ed4011817302de22340b88879000600040ba8099023223740818b91004e01c444c8bc72136039a04cc00100060044007817302de22340b888790132046c4788105000205d40b782ed00e22f1c8478084813305cc0b8887905e605bc17680e91f2623b406082231179008e5da8023004a2e5a011c001000620f4008800f0d0e22c405e80bb061a1c7476a800302e605bc41e80e9001e004400082f305da008c0388223138d008e21e802f03ce05d40b78b8b0132021c34e839b064e008a458c001000620f4008800f0d0e00bc45882f302e20bb45538b948d0f22c40b7817102e62f5449c868702e205bc49088b105e605d4176808512ae01cc5e58aa78446082c4af48b182ea05bc0b88173172600bc07388b11242) (q (ReplayFast.packedGroup 6 0x4be0ba816f107a0274081883b02ca1d841eb8f09134e177c430412d8a8e0bb42a08fbb0ba227e432e412982ea05bc41e809d020620ec14088910a8e05940b8854b0d2e3f8c38782dd0dd61cc45d487ab1e0a42c44f48129213204b438b8f9d09ae134c5cc89ed0ae60c444d383610aa61d0a096c83d013a0a0428c8599134e04b40ba816f107a0274081883b050222440b885750ae6246c4f58047036e3ebc5ea837c825b1914370412982ea05bc41e809d020620ec140817107a20f5c5cc89a70ae63214370409d907a05d40b7816502e205cc40589dd11ca216c094815304ea0ab44d4867d08f604b44ab8b4b12620ad44fa8b490b76154c04e8b3b1e6e2abc0ef80730d2e1bc40e5409d82ca20f40b789dd02ea216c0b988e5055a26a433e847b04ea04a40b8812d1016255c5a58931056a27d45a4850302a60f3403a809d03ca29c42ba86e109b23f4a04ec6970e2e1a44097809c825b05cc47282ad135211ec33e8275025205d442d816f13ba202c41e816502e20bb42a0812d169242cc4fa8b4d056a19742decff5126104b60b789dd101620f429c817105ca04b415a82b112622abc2c382d18cea3c7433b412d82e6239415689a908f619f413a8153025205d442d816502e2152c17b85bb0aa616a41688fe3025a1eac5388047178201a42b986e109b2191a168c17311ca0ab44d4847b0cfa054c094817510b605bc4ee883d02ca05c40f281df14e22abc16885770b0e1b8459b893109b2191c1e885031ef116ee33e879b0c1a2d343cc85751fc6079453842ad84ea054c094817510b605cc472883d0a8e0bcc0b282ad0b762e1431185530e862d243ab8a23005e2eba2ddc83d055a09d40a9812902ea216c0b988e502de2774405816502e2255c5a589310cf216ec5a481eb13ea3f8c29084750f562cfc32385cf169916ee4058957182509d60a9812902ea216c0b988e502de2774405883d02ca05c416c8243049a09244e689a915aa429c498850304ea17442e986e1167e136423a80bd0c8e1e743d4804700921d845388b9907ae15dc5a4427582e6239412689a90486273440585471935054e0b988e51016151c2dc8153048609344e68c9b1351054e17685410b72054c5a6865d02e62394405854704ea02e405e8b3f1faa10d213ac17510b6305453881e5025205cc472883d02ca09d4294852108f63ebc4d486c7055a0b7213ac2ed0a8216e40a98b4d0cba05d442d8c1514e205cc472880b107a151c0b781710f5e2cc413a84d709a62e6459f83111faa10c213ac17510b605cc4728c1514e231ac7d7415382ea216c60a8a71008e07940b988e509b21ccc4d4847b049a054c05c82750ef9054e39989a90b762cfc2de8ad502e62394126815302ea216c60a8a71008e07942dc8129107a151c17982ed0a8208a421d8177062206dc59890b10dd91cce2dc817510b6305453881e5176a2d2433d812902e6239441e854705e6059431182ad0eae158c5118b31049642c416e41538b7205d442d8c1514e207945da8b49008e05cc472854705e605c459b806902a626a43ab8bb71445054e0ba885b07a23054538804703ca16e4094817311ca05bc4ee883d0a8e0bcc17685410b7a16ec23d824d15aa2cfc0a980b9045210ec0bb83050e65054e26c867b0efa054c7834c158b7204a40ba885b02e623942a382f305da0b4437084d9025a0b540f381eb14462d243ab857713522cdc2de847b00922b540c08229017204ca096c2d10dc213640ba885b176a2d242bb8b3707a201240968c149f1716241e14c1582ea216c16886e1176a2d242bb8b37009204a40b988e505e60bb43628fb11f2202e41138ad4976b136433d812902ea216c0b988e502de2774405883d0a8e0bcc0b2817121660f5c4d48623055a154c2ce87790ef62ea43528fe3182a090c51189cd0e32429c598893108f2140c3ad42d1825205d442d817311ca15d42bc8b49166e012426b82d10d8a04e405c8bb501762b525dac2f305da089a168c17510b60f5c096c73106f504a641e82d105a60a2c096828702520a3c5388ad5169a15d45a490c102ea216c1eb817311ca151c0508f8b0d4a11d423d8779167e26a42cd8553176943060ba885b02e6009447250bf8c8e0f447bc474383d60f5c3a1504182e205d441a8981107a07940f589510aea269a397c3d100921c54397837aa05305bc0b8883d12ae27cc4d8810510ee05cc2e785d101a6276405e8bfa936320f44f9887712ae16e40b7817102e61f145a589312052173c2e880d312fe26c44ae502982de05c448f82b509ee261c26590290c8127ce4ab85b9107a05bc0b8810702121f045a5893109ea0aa44f9892f0506190c814cba50f3d27ce0b7817302e221bc2e785d101a6249c48e89b1817e2fea4d3c16f02e2269c08189f290c320f42a382f30c4222440ba85650ac626c45d8802f006a21824d8c16f02e2250408189b0982727946094c15805e092c050812d1fc5304e2a382f30c4205d442d817311ca1594511802f17612d2e29c82e5217d26a641e89a916951b8641e816f02e21b82607c2a91e1130362a382f305da150405c80bd0176089c21a8ad0980f040c4b349a982de05c44d449cd907a05bc0b88b0b139a04144b6468b841a1a2c1f84c0182de05cc00180e897bb00ec1b7483d82de05c408e8c0702de05c408e8c1512ae) (ReplayFast.packedGroup 6 0x247c0ba8837049a151c2a590b521761de4858819b86be274a0a8c54b05ee16142d440f382de13c44ed851d0faa14e4172855301e6166c4ef859f0cee053e2fc855081e705bc0b8891f099a1f5417685410ee61e8404ec0d9130e3fd432e409380e620f42a382f302ea05bc0b2817102e6024c08284cd020e20dc44587d513c203cc0a787190c461d5c4e98553013a277c81384790cfe16743bc90b10ec2090c27a90ab1399053e039883d012604140b7810713c21f5426681710b72255c5a590291262261c27a828f0c8e1e7c3c2814f059e198a0a7c5b9012620f40398107020a05bc4f09029130e0a3c26686470f4e2ea43cf878502e2255c3ea8b4b126213d40798175106e151c179814f059a3c242ef86210aa6159404e859b13bd053e2dc8093107a01cc083810502de27848148987051e133432387ab0f5205c44ab87d5169624c433c80f302ca3f8c0a782af1399053e0b787d502e6222c0ba88370a8e42c44e98569193103ce039883d012604140b7810702e6222c0ba8837135e00bc0798957176103ce41e80730126041c0b9816f020a27843ea854705e6187c2a885f10bde03b204ec3d707aa277c2b189d2812701cc41e854705e605d40b88151136202743118093033621dc41780f3029e0f5c1ea89830ac625e20a7c17502e220bc49b802f03ce09d404f40f382ea05c44178937005e079c125816f123e0bcc2a386230aa60594176806f00ea053c4be82ad130619fc2ce87430ef21dec35b86df01e6067405c8177042208a44ae42ad8a72152c2b1859f189a0f1213ac17502e220bc49b802f03ce092c0b7891f09ee0bcc2a386230aa605942a086a10d4a1a9c35987290ef2166c4c1856312f22e0423c83490a5e03ec18284c7017210ec4bf419b85e6151c03989b10c46154c41e817502de05c40b98109105621bc48c802f033624ac2cf8baa833705bc0b98171107a01cc084886f02ea20ac01781e7049616743bd86df0335024e41e807302a20bcc2a389b10c46154c049871904ea05d40b7817110ee20bc48f898312f207ac1eb859d00621de43528071013d09d6179854700e626c43118553107a05d40b7817102e60424415886f125624840f583d70b3a11e401887790d4a1c2c04f8021068d05460b78171201e0424496409d80e6151c17989b10c3d024e039854705e605c4049898513621d5a049c073107a151c179816f02e2042449689f30ead01ce41e854705e605d40b8809d0fa2260441a807303ce07ac4a089a7012626a43ab8565025f27943104093813a01cc41e8171130205d441a81eb134e024c16a8173110611ec07c809d00e64104370817102ea20d40f28951107a26040f589a70aee264c26a82d319021ac204ac1511f0203e2049c17102ea20d40f3894103be25640f2895102e6220c179854b05ee00c404a80931316159c0d485a90386075c5d9412d88f6093438841298a720b942c58ff50ce901ce0b88175013a20d40b7892900e205c404e8173110605d441a802500e604a40b8809d130205bc49482a702ea20d42a382f302ca027c352812d04ea26a430f812f1f76255c4b38b8704fa0b7213ac17102ea027441a812902e61d2c441412d82e205d404e88350252027c3528173110604b43a589a8825b01cc0b8809d130205bc49482a70fa20594097827505ba09f44b38153025909d60b8809d0fa220f40b786790b7a2e1a097c17302e2027444187d1048609244ba8967214e04b2039c12902e202744c0883d02de24a41538175106a04bc28c8275126201cc295809f0d3a0ab43c282f48a5705cc0b8888302ea009441a42ad82e202744c086e1050619ec0b78929054e05cc441854705e6059434f86a50f420b74321824d0b72187c4d4407382de05c404e892902ea20d417b82e500de01cc4ac81d9013a05c40b7892902ea20d403a899700e6256441e8275126204a44c0858917a218244d3427582e205bc04e892902ea20d413a8997055a01cc4ac858b21490ab604e81710dc204bc0b7851913020a0c33d8929054e05cc44187d102ca3e4c4ba90a7135209347a9427582e20274370812f09a2266c0b7883d09aa2e6428c8981050619ec0948929054e05cc4418175106a1f440b280751f2625d485389a9049a1a5c3488739013e00c44c5811f063e0e7a097c12f0dc1054e2f68550825f05c404e8981050619ec094816f12520a9c0b988830fa220f42a382f302ca19143cf87a90f561e147f18243049a09244ba89a912ce429c49885031e121d842ef8475211e187a094c171013a26040b78929054e05cc4418175106a1f4441e854702ca14ac29183d107ae2e644d385770ae61b844a986450f563f8c1258243049a25044ba89a90aca326204ec83d013a04bc0a982650251054e0ba816f107a0274081883b02e219fc33d89a713ee15cc2ba89eb00d201245c1412f82ea05bc41e809d020620ec29c817105ca07940ef81eb1236270c4d38575025e161c851412f82ea05bc41e809d020620ec0f589a702e2079448d85750c72099c61d412982de20f404e81030fbe0a04448816502e204a428d852108de11d423d847913e227b44d489e9215a42bc4988fe3213d04a60b7883d013a040c3ef889102e204a4121824d049227444d489cb214e24c409686e11f3a18e406c87a90f3e1e1409784fb13e217dc430902f134d)))) (q (q (ReplayFast.packedGroup 6 0x16c478742f584be1d5a169c29f17910b4601f8686859f144c84342cd85922262156c26118c509d62408c9684cb0fac6394229891a4172108c37306d9066e1a1830c82cb167c2b64151843e0612096c4c30a621302094c23b032503ce23b85550c15036614e825b013b197429d8622812b137c32e4093890e1d5a03bc2970c561972039c0110386061a025c1e10b3500be29c816f02e20b9441e8073005e041c08480771262012c28c851d09e62494049892f050619143d38ba9214605c40ba816f1056161485d892a812705bc0b8883d00ee24c4039802f0212041c3e08ff505da15045a5865c809720f4017826502de05c441e809300e600bc0838173021221bc23d8175105619f404a877b013a246c13f81e50096148c26584c9125e248c2b985991255012e3d5816f02ca05c42978645009624ba04ec17102ea05bc4158165013a14bc1e883d7124615dc495409d82de05c406c4095812620f4039802f020e05bc0b98171021221bc1268175105619f40b2809d1236025406cc4cb099224bc2bc8922812b20f40b8816f00e600bc0848165012619f40838175105605cc437824d013a246c23d8095125e15d479f892a813b09fc0f28fe2812b024c41e8073005e041c0b7817302e20424437824d08f605d4415867d02ca0a0c3228fe30f5207ac0f287611256246c1e88577124501de049883d00e600bc083816f02e605c4084886f049a11ec0ba882b0cfa059427a82a900ee24bc26582830c8a1ea43d587611fc60f441eb81e5124624ac2bb891a80ef00bc154807309ea024c41e810702de05cc0b8810910de09340ba882b0cfa059403b84c9124615cc2bc892b123607ac13f8f2080ef20f4039802f020e042402584f5012605bc0b9817110de093423d867d02ca14bc7ad816f02e605c443781751056009407c404b82e205d40b7882b07a20f5c4918573125500be039816f02e220f40178957009604143ea8b4b126213d40ba8837099a024c43b847b0cfa05943978073107a012c082816f02e200bc4ab87d5169624c427a8175106e13340498877049a11ec33e89d500ee02542bb891b0516011c3c180bb138a1dfc2a885cd13b102560b78175106e05944ef902707ae03ca03bc16f02ea009441b404b907a01cc43b817502e220bc012816f02e220f401789570f8a2d2c4988073123e13dc0ba882f0b72024c43b824d08f619f40b2804b00ee260c04a82d303ca251c2bb857512f642fc4c3409582e2059443b8175105e05bc48f84f700ee260c15a809d01b101de0f583d701b1012e0b78171123e20f401789570f8a2d2c49882b500e605d44178877012619f40b284cb0992131c0cd898712f625fc4c185790baa07ac4a3895d050a04b2017c073107a01dc0828877025220f4039804b00ee04140b884c912f6131c4bf8175105e00bc4c1809310ee01c404a412982e205d4012882e812b05d40b8882f07ae07ac126847b0a8e150404f86a10d4a1acc3bc80fb0b3a02e42aa843b062225e2025c17502e201cc41e8077020a20bc017898307ae07ac27b809310ee093423d867d02ca14bc3538025012a027a017c17100e620f403b810509ee024c43b847b0cfa05940cd802f126e04a4297875b0ec21a9c7ad87310f5208444a3804b02a225ea108c19b02ea05c44178877049a11ec17982ed05ee15d44c3876712ba060411480b901f600c40d4856712f1012e0ba8171105e151c2a581e5009602841be8031060a25e42b3836082a3066c0b885770ae6254c3228986825301cc41e8077020a05c4017893702ea20bc0498877049a19f40b783d1079a0f544bd897d12f215dc2b3894702a2079449882b5013900be41e8073012621dc126847b0cfa04140b88175105e059443b84f7033604a41e8897b0ae6261c2bb8953005e19143d2819d8d6603e20cdc171099613244c3857312f504a601781e701b3025429786a7013d02760ba8171105e059429183d112f615dc2b98953130e3f8c3d5864480ef024c41e807310ee093423d854702ea05bc0b88541106e247c2668077135e00bc04e80d907a20f5c4ea89df0aee15cc48d86390516011c5e1877f0f060e547b789d8813b05bc03b89af02ea20dc0498073107a14e4172809d07a20f5c80089d513be19dc33a85732141027643b816f02ea20dc01781e702e2247c26687d5049a11ec176854121361eac04e407782de1f540ba8837107a05c42a582f700ee409c0f281df123626f42bb89d507a2036409485870b5101de039816f02e2247c2668175106e024c41e8877049a11ec33e816500ee24c427a819d13a6066c06c83d107ae0f344ea89df13ae15dc2b98f371236261c4de828b0c8a0acc82a40d9907a01cc0b78171126213d448f84cd012621dc23d867d02ca0bb42a087610f5203644c3865d0c7a16d460687a2833705bc0ba883702ca154c2b3819a833b00c41ea80f3a13614ba03bc07302de05c448f84cd0faa05d441b8093107a21dc126847b0cfa059407980770aa604a40cdcfdf13bd04a629c82e50b3e0b4203bc16f02e2247c0ba88370a8e05942a582f70252277c2d481512002161c4eb87130a5e26f437386a71eb601dc1d0909d063e066a094c1651e7d03ce0b787d5107a01cc43b80930a720b9428e84f309e2275c4ed80f302a2277c0ce86770cea17e42fd863b0252064a0cec16f02e2) (q (ReplayFast.packedGroup 6 0x2b46f24bb3859219da4f8c68d1d8524a62cf89f08d1b002c79c45d5982a2ecc3468c351252002c133802d0aa2397c2d68e5c861317541844c359252216a60acbb3186a2ecc3468c151252318e0058267005a394c2a885ad1ca93056494898497672ecc346830b00162f542a8883b0b5a2cec431430b800e0ebc788836d09260dcc1854bb38d1a002c2a8897b17ba2cee20589db13891a7e3a2869e90cb10341b68f1106e6124c43249f58c92176a4eec6290b051a36346892313ea27745a583af03922cea4fac68d001602b405989f513d2366479c81c9182a379a4f4c00b0aa20c142e489ca90cb3bdc432468d93d22d2c4ee8bb303931bec346800304ce06c61038205045608240c9818b039206cc0d84bb38166334c71083bd003a352a4f4c9e9176626c400e80ad1a81313625d802e9877082c3714c35875e2d2a2e4c0030b3e17224e8c5470a8210c44e84c1588162712609c3a3075a0bec1c48c0d89460dba417c40b105d301e0168eb48d3b0b942a082ed04e61a72095c0ad016604aa496c00b1e3917f62fe892c97fb0ec47a149f3816a27ca5fdc0ad1a8d2f764c085ad166d2f560568de8979302b45fd4bc3815a37aa5dbc0ad1a890c2e1968f43066610f4185408b877a3fa404589f10ace0cb25dacf5b0f712ece0568dd2976302b46f14bab815a375a5d0c0b31c0d2e660568da6970f02cc6fd45c993f2068c17685c903112cee59d801d016633525c2c0b3015a330a5c1c0b31c412e060598e1e969b27e40568bea969710347214b49815a36e259fc0ad1a792cee0598d4e966f02b46ec4b31815a36a256ac0ad17dd2abe7638e57191227e2511cd57003a337a1b5c4a306d527e681b81a3031241bc0c349f7a12e06ba4fac00717f61a0c6f449f3815a37724f8c3bd03ae16424efc01d1b1104ae4ef81290256327428a905e93db1bcc3ae900486f70074674412b993a277c0418128818b007467740c3816602d4714402d8822083c10286f90de61aac390802d0eba3b9406180c5061a0c3c2e1812b08f20f3c12680f906f627ae39886b493d302b466449df8476118c4ef8c4c86170fd477a830a93c3007467149df832208a407649dd881a27122aec75f0ab90e5e1c7839693b71b7437d873287570eec1d582fa88bb11744ecc3bb1e85270e25b90b88217042c1034929938624a24ebc3b91e85275625b836e93a7084c7724125871604924e8c17305da05c4179822501a52736106872e9247001c358408b86620ef40eb8e6b1fd2248c04547899dde1e2235dc6bb07e51cbe4de872e8d630b4435849cb800e0ebc341854b20ed27163a28723105d270e2068834937b001c3908eef0bef0c3c2fb83f29363001c19881d71cd60ef47c649af9e323ec2344c73b032a1a22358cc3107621ac248fc0ad123d26a600f8ce8934f02b46d74997816638024c5c0b5016637ca4c3c0b31bf126160598df08eb71cc43ad49378e3624da4c1c0b5016638724bac0ad12e926060568dd492fb1d2420b497b815a367a4bac0b51b9d256619d8d0c92a702b46e8494781663812108c3b7042124de2058f868d7b1e7c3a984988d3f1c8c34f88648217042c35e86f89263083c3cd492f896e3c42496c20b02f924ae12782229253082c3974925832609440c7492383f620f2490c0ad1bc1247e0598d92923b02b46d242338466064a48cc0b31bd923960598df4913302cc7014891815a36d2445c33919d9218e0568de690c30ce4670485b816637da41ec18f032608c40d4483b815a368a1c3c01f015a3332088c0b51ae1016e1c380ad00b5019e00f8cb280b7000c0038bdd06da019c1ef80a918920bac088805a8e4b08ec0c844e18e4a0c9a033c003000e20ec0338065053e138241dc003000e2f740888064877f14c429e83be824b000c0038213024913860a3806109c1016e0a3805b09c313845ee483788fa10ca1cbc39705f520d63908eef105f40d4186482b97b6170a3eac0631ff601aa3e2c17102ea018a063c0c700d51f0600f8cb68f5f08dc3d3c1d503251e8e15b82788c8717ec321477b856e1dea3cec79d0f46247408389ca8f470424603479d92ba2b5408289c48f37099c102479984623e640c8477d9e2e09bc3bdc2b903251dce298853308751d9e29e854308751d5e33386348e970ea42d085908e8705cc0b880ce8db305f42fec5fd0db1071608c84be837b07140de82788dc71b7437d86e28e670834371472f8db61be4371c17d032a1b8a38cc44d065d1c2e1a886f188a20cba375c6db02f91a7e249869e8dc3136c271836e8dbf0ebc7a146b9875e3d42358cfe11e211a962588c9f10ce3c4221ccedf0de63b7221bc4390a7610da350c20d02f91a7e77e836e8d3b12f40174697815a34ea343cbd90b851a0e1d78645865a3d0c1b68f7b1e21190e6a184111b1518f61d7906c8c1b14cc25e460986da3c441b984931df117ee205840d1a8917de24985d586e60dba092c0c51e9a04940d9806a8ba719e479145bf82da16fa2e6c30120c9050601c81408b7b05ac35c45bb89ea2e822ccc16b0d0514de01d85368af30f2c5fe456984fa321a2a4c2fd1ff114ae1a58f6c8a3b3fb41b6451388f21eba26cc67d0f451356128908889870e1443144c18492322a1e8c67b1eb103662e880d88127097c049409989b202621d0c00f0a910df605a8c348693) (ReplayFast.packedGroup 6 0x2e41858b490422154c4968ba108860fc439d8edf0e360c34199889902f624620d8c1b1081a17245a5868b064a00b45c08387186917260d8840d16961a2c192802d00161ab42a880b9186a110c1f88745187617244c246ad864a00b45c1468b864a00b41858b30864b0c2c01683251692247c2068211000e24b45d0844320fa3d1419d837313aa333a192c3250362103405c8211005a001c432868b0daa1ab422183871f9a0dcc01089d51a9a0edc71546ad836200b43458b4b000e219435683b70042007c65f46d58016000c372468b8362103410889bd0f020c9405c802d0616002c496868b15aa154479c85c90166384c8018e168d5b02cc717468b81663862192c1b1081a0844016800b1e3a1a2c1928b8708860e1c1f888e50e761c6c3ae8f39130e083c2e1830d0c0a216c199869f8b3e15aa192c1b1081a0c92345c1b1081a00b41858b37064b082c39741b1805a0c2c34f8324805b06c4016868b081a269a345c02d0d1606c4108800b1e3a39e4221907d067633a2345c30b005a399c0d8c68b0172002c10886ad0362000c372840d0016084478e802d000e21941cd8021003e33b419c830d0e3a3b546108e7f076e3592345c68b0d59031e0018007018d1ab6185802d1316001c4328e6d076e07266ae801d19cd06c60e4802d000e1b540d88021003e21946a883b719dd06c60e486d50042007c108840d000e21944e9802d0dba1ab43468cef076e06c40928d628dab0724345c211005a002c0038021167e22440eb83b7170a15420e4c30b005a38d4185802d1316103410889d303921a3473741c98dba1ab436a81251a5506c635680210e9500b60d8868b039202e420682110616002c0018f1d0dca099c016879b10760e1c4f8483b9e723aea3cdcf391d4506c634581c9081a099c0d846e593f2068c81082ed03123ce411341b1800626f437286f903611a5e324857c8d171a5c3458c6303911a5e0e4840d042226f437c800710ca1a5c3458267040a083c010801f19c60edc3468cbc8d2f1a2c18582670422072420689bd0df20814107868d1c951a2e34b81c90d1608441858267005a1a3475146978d160724108869708861e6a34bc1c90416103434b479b80163c74133802d13e11a5e1f887450df61e6a345c1c9041610344de86f90f35072634b868b0392260c005883b12a60e1c2058bdd0aa11a5e4c1868b0886072434b483b80062d3234bc97b001615445ee840b13b63d2a345c1c90422002c78e8baa839308440058f3903910e1e19c8309888641f20e4c68b13060c242218697070e248420583f103921d1234bc68b000627e40d180ad20420bb411381888d17260c184868b0422002c13386971e72247234bc44308160fc43a2883b0df6081c1158e6b00421a5a184c21100163ce434589830422002c0038863126e27342058f1d1762072419c87450e460c241f949378016000c78e89f9015a2fe2431c00b1e3a2e621c3c38708160fc449b873a8613124c184468b84221a344c182110d16102c0108bb70016001c2a8886303ae0edc5c2c5930c5e3c42345c983170a110c00389d31e8a1b74010837306da2f0c106868b02fe18fc5df4bc3976e0edc4314b858422099c5c2868d13992e162058edd0df6274a4e6c00b1e3a2f0a4c1c30b170a0c2c4e68bc90422002c0038f390392260c5eac7450e46102c2fb4bc9815a36724e6c30b139a2e125dfc1b30b052736108830b139a1a344c14b85815a371a5a5c00b1e3a08424a3c6490b050846108830b128e007c0598cd6928f02cc70d417b801615442cf856f0ad60654330817b128e06cc2e3857c969302cc6fe4b37816637ba598c0b31c212b560598e14955f06240c581a103711aa611b81d303251a7e00f8b84864b02cc0568d9484231aa4003821116923a0473d8865076e00846b342118d52000c1928211081a1a7c6418e5513f2072475e87230336345234fc6a9064a0844206800710ca288c1db8aaf03921a7a557c0211ab5288e00f8d1e8423000c0038bc916622f5459b89f903923054391821093db110c1f8432584ce1aa44f6840d0416081437c87211dde0c924f6c6a904ce001c5ea8b3713da305451187210423008442e821117f5288e37c8207045639ac0108bfa93db00845fd81d7076e3152354c30b015a37342068e7118da000c3548e4d039227e43918ead03363422354c26704161aa47788ea71a6227a624990b8939b102c4e649d38e461d1400385f693973cbc784460f8b56183c2eb498b815a36b24c1c0ad1b950c2e1f6830a8e97358c6a889d31a41031e85c838b0386031c84843bd877a0cc40eb832d08fe1d2c1b0430b8616248e2ea8cef1cea00744918d6086170c2c2ea8b4b075e0ef41bdc37b1abd24660058551123217244cb430b8baa0c2c4d3484f8b3e15ba31ec01d1a2d175656a85d51316082c18289830c7a288c061463d82ee02e400386830c7a0bdc2a082ed05e6151c5df81c7044610cc0da884f14a1260e4c18eb70d1a27a24d8c9ed1ff9262e2ea80031316154c4d88aae9317272c4c58ad50baa288e0058ecd0aa216b4133802d1d95272e4c583051396175456a8eb71f5627a61338c0693632b5405c85d5001615444d885c91445262e2ea898b0baa030c2ea8ad5017227a44c14c738716160a56ac5d5000e27cc4ba8ad50d0530d60598e24982b))) (q (ReplayFast.packedGroup 6 0x4243a286fb04060e1403c4141804a0c7c0a0873c80e3009418f817502de151c29c84650e7a001c0438541012202b421a8c010a961cb4038802d0ec700845e9472d86be3cd2084c3f507e6110c651840f17f10246012831f012202cc39e883101231a74012831f01221cf434e809102de05cc4124091864a0502038c01f172d0096012807101661a3434e407182de05cc073809106020424012872d02de05cc11580e9087a01c479c869c8e7b151c29c816f02e64112048c09118b1042604880250a8e14e40b78173001203a44f2846481232d24012407997ce082c60e407182de05c408c8fd10235017e4df80e6804b1cb40b88173004a02b44e8801701a21d0c204820902de05cc07380e9045610f477340258e5a00945f4805f171a00745e282d107fd017e5fb82ed05e6089c0b781730166039c0748079045610f413a8bf900be2f841068b3b04062f9c37a86d70bd22fcc36c834f0ec5017e5fc816f02e201c41f883f50816124c5f3811b00322d2c020805f031501c60b781710e7a1d1436b86fb0bd2081c5f98263034604640008188804b1cb40b782ed02e6009405980710416083c6138c651e820bfc5e080e701d208ac21e8baf01220fc43a286fb040e098c8468108812305d40b88173081a02fc0608c51104600640488f6b17ad01c6059872d02de05c40b9807118ca039c074822b087a080c37c8eef07ea124c08d8b4b175e042600e8bd680e302cc0b7817301ce2eb4074402585da0bcc11385410a8e10d4396817502de00946018c11041e103c42889c907fe0b445e340258a82151c21a872d02de0bb41728173004a083c632807101760304447810304de2382038c20f0416309c2a08547086a0bb4172810900e21df62498ad480e305c40b7892702ea20cc29c8541133612ec168807117ad04262a08547086a14e40ba816f02e205cc20680bf18a2208c4378f610212220c25d836305a221f403a8bd6821305cc0b8816f10de0bb4084877d10ed009617682f3044e15042a3843502ea05c40b98ad1081a103c6288baf111221d4012882c911314e40ba816f02e215040b980bd024e22245e081051f4a12ec4624ad182de05c44b189c9020a040c778472d8e5a31724aec20f181605c417682e502e609bc13388bb15a202f44ae472d8e5a2f4c1688c7096970b4401e83fe93a3151c2a0843102e205cc068801513a12d267d588598d3a05bc0b882ed05ca2164138804102312cc67d9869d8a721a724f1cb311e3901e60b7817313c5017e02f8b49206e30bc003800102de05cc07380e9045610f45e78ba318ea01e462c84b5031e216463881811f561d0c63d8fe717d52d26003816f02e6039c02f8b490dea30bc000822b031a40f25a4cb3f05ee0b940ec80070a8e0bcc0b781730dae316463f84b501ce03a442c822b031a10f47d58c7b0c3e17a40b28c74967f008400f8b8a80f3151c29c854b063e0cfc1e0835f00f12cde0048550936f02cc08d4141816a050242cc53905da15041728271097200ba1ffc53905da15041728b36838b05bc0b882ed05ca02dc4db8f3a828314e4176854105ca02cc59b405f85da0bdc0e3805f028205d40b8800710b1050602f82f705da071c0ba8171038a019400480390aa20ffc29c85410b6a05020e2c2f705da071c00081c5109b00142a84141897605021ffc5390a8212fc1ff405f8a720bb42a082f705ca071c02f838b166221347bb80b5166f09bc6264b318a8e14e40b7817305fe002c18180e701d226fe11d8464909b017c7b24839803a2f2a3abc5b10ead1cb600e8ba680f305d40b7807887ff00bc17682e504e101560e1805480f326fc1ff884d00f220e21ffc17502de1cb202ac05500be0dcc1c5857707fd10ae2498263005d071629c816f02e20bb42a082e5028210ac2da8271038910ae29c816f02e2150425d84b90c6604620a0c5470a7205bc176854b05ca00bc0a0826e87ff06cc60f82ed05ca10ac17f8f97001a00b463880b707fe2b56137802e88572e8c18285470a960d6462c833b1ee606540cc856f18e91096212842b05f52abe0cd8bdb2009052e276814a93e306840c849ed83de064c162827883df06440f7819293b707ec05549d588fa139417d49d3807200ec25f49cd858203aa4dec3d9073213a42be499786023d9a4c5c4c909331c543aa8498930f0fbc24b4985816a1002495c3eb1255260e4c18c4517da1044646498393062f942078c4e9307102c2068bf48f47139c21a424f849e1e8a4bdc1cd1fe1052632489570c6e142426d84ba81ab075483840cf819e03542738148926f136c28482fa925f3bec1e2492d80320622386c4dd06c612fa306c4db0c1a10d2123c27d048d1c1638287b8848f091c386492b83fe029a490c2bf03e609e248fc48b0c35247626d847d0a0a0bea48ccf1f0add239612a80ea91330f9c2bd4891852224aa431cf35063211f47d445d389f6174a42dc011155d20ee0208c128f370c047ea474b8cf63e7a397c04113a91b96020892e827704ec08c46dd85fe3b5a358cfab1d7d1ab6149826e8d17192431a45f7998e005466d45c987ce11fc1ac432586023ce2185c00513f10b2e3a287230bed08461808f88836300fc358417b8b560b2a016c02d0362247c206830b16920844005817b132e0ce4186871f0e823c744f68ba082f700b40d8891f081a) (q (ReplayFast.packedGroup 6 0x22261e787151e0a04dc0228049014e20fa441c87d114202f4528487d818202ec454487790ee21f44c784c7132521f626484cf133521de26984d7099a2d92437c167079a01d4437487581fe084c129850d01dd21be2808f8280bb150c02c805d04ca15f2433c8b11ed5218e1f08212906f138c08f831107c2084c22a883690c30f9402e485b891e098430f48598bce3c22425c67b099613d47e9484982d611ec3b048478a96136c1fb83e3097a12e408a836c90870c84225484189fa009a2dec5f30902143c62543d787ae16f236ac2490da920ee2658646907300640c78191125a008e0c382bf004520ce2cf858c85cb31e45c982e500f120c61ef89da905b271c22c84b507620eb420086e10a9120961ed821290470f8444c47c588be084a3beccdb10c233623b1c76319ca222c67347639cca0cfc1a18e6085030a0408180268e87117c7a1474185020a2c1438a488e7b28dc2678a3087530ea4109472d87de311c793472b939a058a37bc29704e11b666cd8e3f1cb210446d046d5817e03ea352c15b023118d627883ef08d225f43ac444589e60f244c542d98b0a18d2040c0a905b201fc04089b285b326e403e8a4481e3119c2a1816b087a03c405d80bd14aa29245288a5709e2041c243867f0a5e29643648f5b049a04dc02286a501f103c62338543088a0b640788a9f0db219fc05480ab008a3c1c27e84f9137601fc54640f188ce150c0b584f101e22ee429780450d9202ac79990b7108103c62a180f10cfe29cc5528a7f020e121c01a803101a62a4c502884917be0fbc4ed803917e202dc09042d988ce05ac36a84f10dee14bc33f82d914e61c9e0838f948def1b247ad8f3301f6092452446d588ce14cc0b58a7114aa29f454f82490cfe3e5407d810102061ad47ad891b0d2215e40b18a8d00de01fc42385bd83d6027a222c46702d619f412686d501f61adc35987970eb213c453e8a9f0aaa03cc22285bc8dab19f4302843d08ce150c35280451e0e2ee427e84f913761b64546807f01511a9605586a50daa1b6426684f10dee136405d8a4b006220fa37bca810062212a36cca7d0062211a36ac6d514fe0f5c42146d580620f4c42446a594f600c4422469d85d60bc411340cd860616cc11d845b192603ac0778407019a3dfa341c15b01d1051e27682a3028d095e1ec83530631033e1748257019d193623e84648047008c4fb46458046218a212c023084917f601189d48b8b008c490454d804624da2a5c0231239093e011824e8a93008c4974547804627b2185c02306151506011885a872f008c1cb4539804627e229bc023107514ae01186448757008c1d5451d80461a9225ac0230d0506f601181bc8853008c214449d804614da217c02320f506e601181b8837f008c0df431b80460c6a215c02310cd07d601181f487ff008c2a4434b804614aa193c0230a3906be01181ae85f7008c32642f780461272179c02318850bb60118c4085cb008c61242d180463d2215ac0230e5509e6011854c8427008c17d41f7804609e20bac023075a0ebc17d84e502e907160118385063a0c54000834f069a0d2c261868317260bec26f81758af6160c0fc8fb882e70ec463c41718cf20abc7c7405d80ba07da0b7c1bb03fa061a0b0c03f0985050601e816120b5042e0ad8fc9021303a412980fe80e30e1463c8001063101967c284b1000e3c4202ac03f20e500be10686d8804b103483e4023804a008c017816f02e20bb4172826f021226da011c0230166009425984b710b100960128c2e804700940ba817102820ffc038804500763e946158055172a008c61682d11071008e2a3854b063e008a02ac17502e21f1402a806480e300940a0810b185605cc0128c33005a01c439e4173804a05040e283fe821700945dd8141186614e42a084bd07fe124c0b9810b185a07161688bcb003a2e520b9c1b3036a306400c838503163d842c18209081218fc32485c5186d042e0128173183200641ff83851ec22cc401285470a8210d40568211021505ce0128bbb05da0bcc0b882f702e605dc0e381c5015a005c3a1842f01a107160bb802517fe0bcc0b882ed17c6088c093894304262cc461b4159928621cc05f894c8283009425a8c2d003e2e52011c3590045042e0108bca804b050401284b5016a05bc0b980e7047603a4634822b021600745ce410b887a0bb41728bcd038a300c1378267005e081c24986f502161b5c2f58503056a056436987b717a1071601e81c4828300940a0832718020ff47ed43278282009405a83030a7205bc0b882ed0a820b940b9832701d20fdc068800d13a609c459f853905da15048468211097d0c9e7eb802482830bb401782e504de05bc01280b502e2046c01e8b3e82130bb4172804104dd024610585fc80f30e1418c4071906201c2012c02510620094038c9e30d3900960488025063e151c29c816f0a8205cc2328c0101da08ac39e80b3015a10d4038839b00f200b40a08ca318a2110c79a8333064e1c9c37b8741040e10ac084414180f215042a384350a7205041038ffd04c62f9c01786fd0639050617682e50df23bbc3be810880f30bb417982270a82151c21a8c8f12ba2fba038c025063e05bc39e800702ea021c3b18025063e01c40b9816f0a8e14e423280ed0e7a02cc34e80ad000e08ac048802d02821b541b68f110926) (ReplayFast.packedGroup 6 0x15cc52683cf1e7a13ec2298a5280eb013c08f82a1053a01ac52582a3128605a43f682e900ea025c32b857314ba188c156861d149a119c24384811142220c2a885f1079e294c52384fb04861a8a03ac2a1053a1fb403a8550813f185c109407585420a743f6804f00ea29742b289fb023e01ac52582a3128605a414b8a490b8e027c2ef86130bde084c52984e909ca137c2358153949a294452a83cf0b75027e1508297053a292415482a312860ba413d861f10b6119c24388a11106294401a824b0b7e1dfc41f804504c901d616f809f00e9047e14e82a10fda0b7c33c867d14ba296403a8097013f184c7fa8672812f0ba432b85510bda187203ac2df0426194c0a98672809f0a8414e806b14960a8c4a18297149209ec17585310a660eec0278a4d012e01d433c8a5d0a2e0b44284811d06d2302204bc53305420a74174847108ee11ac5288a5914a6118448e4075879e0eec2778169111214bc0378695089626d4285898b14a9013e14e82a1052e29241518943077613bc0358a4b02d209ec1b98075107e013c4da82a7012e1ee404f811f0a5e0f4c07c411f853a0a8414b8a490546250c1dd85330a62292c33c8a5d05a214242878a4f023a294c190832b1809027e29984ef05420a74174847108ee11ac5288a5914a6247428785df1e12297204bc27b05d61b2434a81370896011403780a6809f0eec27781690a2e14542888a5d149e294c33c82a9079615e423587610e121b243db8269026e2164101804f0d321bca03ac29d05420a5c52482a312860eec277806b149605a4174827b07aa025c08f88a108f201d44da850b0a2e295452e8679093101d629984ef0a620a9c04f8075149e0b4452e867905cd027e0ab86d10d961a4438982db013d047e13d82a305420a744a18297149201ac52582e9012e0f5427781690d6a26d4445811f07ae1b4235ac4ef0a2e144406e8a5d14a6291c33c82a908d60fee7b18858823f0f5429984ef0a6205a403a888b149e1b2c168850d14ba294c33c846b0e25025e5248943077614cc2778031114203fc05c811f026901ae15182a1053a250c14b8a4905d209ec32d806b107e025c10983bb07f604d409b80b90092293407f88830622195c3b943fb9492250c10983bb09de047e35f87850d960fec08f89b487f713bc28b8a5d0552198a04bc29d054201ac41f82a312860a5c524827b05be119c245848d07f62964450824d0e1a01bc04b878301f6012435a8a4d07af1a441eb80f88e1b117426ccc6b026911760808898812f0a74150848d1142122c52c824d08fe294c151894307f614cc14b8a4904f61ddc0248097149a117409a8f330202295426c84f909f6293c52e86270e191dde24688a10916296412683fb08ce04ca035c2a305420a744a187ed04f60bac44788a100d6122c23f83fb14b2294c12680ab008a04e422ec6c30d661dda035c2eb00d602aa1ddc103020e26d42858a54823f0a9c0aa406b8cb6084c14e82a10fda223c151829705d209ec17580a9077601ac037821312863b6c1ac88370a22141422a845d0f3a10cc3668f050d9d01ae32d8213077600dc0378045053a0a841518943052e09ec001806b023e220c09c86bf0d9611741ca883793b20d6222ec4ef1492144428289b50f3a112e1538156823f20dc4ec811e877700dc27782a1053a0a8c17480d3001e01ac08f845d077624745278f4314b2112c28889b4911f0ba4175848d015603fc054886f815a1b4e0078ed68d9f04d4290c0b901fe220a1fdc485091a220a07cc57314ad014e150829d05da112c527829714920a9c151894302061fb417584c50a42134c26b84cd14a2293452a850706c6084c24484851142292c12681550d9e1acc07c8031107e02ac02c8053001a0fec32884b885db0a8414b829d14920a9c1518943020614d42a186d309ae13345268a5505da0f941f183d9149620fc52b8a4f0aaa01d40ab90a90da11b4e1e382a1052e0a7452482a31286040c33e81690da6222c365871308ee292c1f0891b14991b4e33e816914a211cc496444b85420a5c14e8a49054e0a8c4a1810305d6112c43786bf0d96055c0378075015220fa225c29d0542112c52982a31286134c369847d14a121be14e82a1052e292415382a31286040c33e827b026a248452884731116223c437883e92430a74150844b14a60a5c52482a70546250c08182e904f6139423e85fd08ae2482225c2a1052e0a7452482a70546250c081867d02d209ec175846d02aa1b343658f05089604dc3898045079a24be055883e88970a7415082a312860a5c5248103054e0554367875108da0b7c26984cd14a229543698533090a292c190844b0bbe178452e86270ce51b4e150829d0546250c2668a55098a084c1508297053a292415382a31286040c282850914a629742f08f0b0f6e1b4c0aa492d8e261b2c445492182aa1b2c33e8169004e02e421989210e2611ec493c0ff114124861e583c914960c44526491d8b9e187a48dc2a1052e0a7452482a702aa1b3478286950d96150c1e3853d0546250c0b4827b09ae009c09b80b9009220fc1f583e907be295c5258a4f0cfe15e43898a5308ee11e452c88a10b9e216c458c45b086922660818107136a29542858162911f09ec3668f05026e0114150829d0812220c05c82e905d603fc2a180aa91172924153810302a9))))) (q (q (q (ReplayFast.packedGroup 6 0x12541f685cb0869036e33f8169009204dc782871501be11ec4504097899a05a405c8f331e0a1c54236847b012d01ae150829d00d6297414b8a490546250c0298a55020e133433f804b0a860f1c29e81690fda0ba413d82df0b9e24742de85f50c4617b45298a47054a03c405c8f3310823c144da871508d611bc52588a106a6036c203843081e3150c29e84350876101c1a98003063101ae1508297053a2924151894300a6295408384cd0096150c29e82e9055213d40358a590b9e24742ef8f090f623c143aa8f33092e02e41f6843480d713d41508297053a292415482a31286133433f804b078e05a417689b500d61edc3b0884908da025e45080df14a501ae78485e10bc601ac52940538ca2014a035c0e5148d014e150829d00a629640258535078e14f416f806b07ca0f841ec883f1496293c0f584770aaa0e042cd84b90ee20fb41fb873714a60c8427c84470bbe17843398a5c80eb037c4da406b854216542bf40538b2a012c14e82a10fda014c2bf85350a7a0e0425c83f90aa1014e174804b0a862474150829d0fda3c72027c3d9149d012e14e82a10546250c14b8a4905d2012c28c852309a6135c5288a4d00d62974154805314b2121c2e7891d0c46177c2a9857314ae3c2402787b480a70a8414b829d00d6297415189430096133452a84d314a2152c26b8a4d0a32131402989b50a16084c2428489114203e41268a4b14a6178452482a901e61e343c28f0880d70a8414e82a31286012c2668a5509ae29342698a510a9a121424384891496296445080f9049a0b7c150829d0546250c2668a550a12189c33985df0a4615541dd80f2809f2ea42cb404b85460a8414e8943052e2924174827b05be01ac525804f023e01d452b81e901ea297407882130ca6139432c84df0cea188c52a8a590aaa012c04b8a4e81e30a8414e80f514ba01ac525807514ae0f4c02782a312860a5c524827b05d60b7c2338157049612042478a531142220c07886270cea19cc2fa8a47048639ac386424b85420a740ab8a5108ce03d452e81e900d6292c03a8a5707a6013c08f82a3128605a416f8a590aaa092c3b0852f0e261e5c3bc86c90ea60a9c52982ab0ce6177c2cd82d50c150aae15182a1053a250c14b8a490c4e29540838986854f0a8c150829d12860a5c52484831106034c7998de50c4e2952125c2a1053a01ac525807514ae29642aa815701ea29740f4804f023e0a8c4a1829705d6092c52984831106034c6f2862714aa13cc153424b85420a745258a590aaa0a8c4a1816904f60b7c21e84f109f213f42488a55149e26d431386750b16290c0f082ab01ba291a0abc2a1053a03d452e806b149601d452b83d3009e0b7c2fe8487049612245298a590c4e22842aa86750ce6177c5aa859903c213e4521858b149d03d6150829d00ea295c027806b1496055c10980f5090e29642aa82d081eb013c0ab821308ce07a4150829d00d6292c03a8a5707a6047c151894304f60bac07a8a590aaa194417384fb14a6120c44180d31bc90eee3ca859685cf05a417340f588ce05a4240848f14a6228444184fb0eb23c1c359804501ea00c449741e985420a740358a4b00ea295c1e9804f023e0a8c4a182df0aa607a4328865b0cea084c52e856b08ce05a42408a5309f60b9e3b087790b2d055e027811f05420a740358a4b0546250c14b8a4904f60bac27484e509be29345288a5508e2055a168c2a1053a01ac525807514ae0f4c02784e50bfa084c529848909f617842cc88a083d30a8414e806b00ea295c027811f03d2137c10984670aa60a8414e8a4b07a60a8c4a1816905be194434f85970c2612043bc867314a61d8427d8a5c83d307a41cd855300ea013c08f806b05420a7414b82a305d62954025824b054e123c34f404b85420a740358a4b00ea295c1e9804f023e0a8c4a1829714920ba413d82eb042613a42728a4d14a211c40ab8a5d0b16290c02587790d8e148479942a788ce29244a18a551496295c1e9816911063ccc3628f0517521c542ce804b09ee020441f424b85420a740358a4b00ea295c1e9804f0546250c14b827b05d60b7c2fe824a83d30a8414e806b009e1fb40f4424b94a6122407888a083d30b7c32888330aa21a7c2f68672812f294423883d302d2041c27987610a5e1de436481e90b3a04dc4fd883f008a276a03ac04f05420a74035809714ba092c2c2807505420a745288a4f14961fb416f86510ae619cc52683150aa20c1c2fc8a5306560c84745407585420a740358a4b012e2974027824b0b0a293c1e5807514b211dc08f82a3128605a416f85fd14a613e432887590ce61d442ef884284970b7c3288674812f0a8414e80970ae6293204bc04f0cb6084c04b82a1053a01d452c806b14960a8c4a183730496140c27d89b514a617f42418a511106034c18380e5148e178c18a8dc284970a8c150829d128605a4027811f00d6292c03a8a5908ee0f3c389878506e6196c109829714920aa478485e114a617f4241865114a2220c0698315060e37120abc3cf02d2041c22284f51112293c297806f0d921a542258137136a012403f883e82a713d4803409785420a740358a4b00ea296423b804f0546250c0b482971492177c04b821309d2139426f8152812f177c1508297053a2924154806b149601d452c8477009e047c151894302d2) (q (ReplayFast.packedGroup 6 0x90c07b4105820a04d216fc6471eba105a127c291049d0b6e28383d904250b56245861e85a3143432242cd881641fc106830d138a1c7c37d8765040617942e142ab86161542153c03b0a390a3e22f83ad065509968069011069e07b628681ec82e7000c003817305c90936091811b052a13aa125c20d036a3f0a122c32d1e860d343e242418ea21eca0f6c01706323cd41ec842483d70cb419783d9063507a684a818a83cf1284317821307ce16320f0c085106202320efc82b061d055e2c98f430cbe32ba099c5270a4604ca0aac6c1027104c60fe825103ed047e05e84d309b103e67d7804716ad0266333858e804f0a3c0aa80270d9a02e43d084370b72026207ac67904fa3c82079c5070785037e163867281b7107418a80db1ec214f429d832907260c74254809b000216d42d9836f077e037c2c480f18af607b42bf40df8a7a0ca429883bf0782037c13280ab0b1e0b8c33940df810a0b3485e40dba04a1002050ceed10be097c805900c81370d7c18a4097966e12d2047c47f042501ee15b81f480eb0c0472a406b89fe01a61e5876080a711c41838746809f158c39f404b85420a7415182e91286012c2a180530a420a8414e804b009e20fc1f48a4b00a629441f28a4d060e0fac52b867f07be0b7c13d82e9052e2924151894300d6134c29a83c70a7a05a4034852f0eb21b243a481351e661054080810308ba29541f689b500f60db425d406985420a74025804f107e0f7c52783e914960fac52b82a31286014c52884d30a6a0f1c0b4829714921fb4174827b05be13fc27c84f30a0229745298a55136a189c2de8c7d0ce6296452385df048a155415280f30e9e1e3c0f08f05148604d403e845c809f014c025829d05420a8c4a1829714921fb4174827b05be01d4027851f00d2292c1f083db07ce29345278a5700923ec427f84f909e607ac3628a5d14a6295434886270b7a3e8463e8a5900de291c122845d054a04c2034c2df04f60ba4151829d05420a5c524804b00a601d4027894314a2134c034845d026a1b0c362868f0e62025c52b809b149e0f64047409b809614d414e82a10fda0ba416f84ff09f213cc2808a5d14a629544da86270b7a03943398a59148e177c12280f2812f09ec15182a1053a250c0298a5109a60a5c025807505be2924034845d026a1b1439883e3011f2934024876e80d30b7c13d82e905460a7415082971492012c0298075009e147c29a83c70a7a250c0b487ed00de01a452784ff09f213cc52e8a5314aa189c2de8c7d0cea29645238245054a023c52b83e30b0e293402a8a43009212fc0ef81010261023e0f585550e9d01a61ec83dd149a295c0248b5d1f61013e4a1806b14a2134c1e38169012e034c0348a570cfe3c1c389852f00921b9c3648a4d026a0f84081845d149626d403780df14a6013c190839e80d3023c4a18a5109a60f1c1f383e314962934034830700923c1c18b8bbc812f250c0358a5109a6150c07f88a1012e19fc5c78a5700620f9c52540978a860f1c0b48f070a5e01243648a4d026a0f8422e8a4b00de036c834407585d2250c2a1852080d7294426985430fda146c238847308ea11a45258a591142294c1f483e70b7a20fc52b8a5d055201ac367810300e901ae35f86c50f0a2ea4784859d0bbe154c310405380960a8c150829d128605a414b8a4905d209ec0298a5707ce0fac1f18a4b107e2934035852908ee11ac23c8a5914a622842e78275012630e452389fb01720a940f38241135d01ae15182a1053a250c025805314ae0f8c52684d707ba293c1f5883f07ce292c29a83c702d209ec03580b91f621b143648691012e14bc2bc84ff09e614045298a5d14aa26d43138846812f0a8c150829d1286012c0298a5707c629341f5883f00920f9c52583c70cfa0b6c52c80a10b9e024c01989fa80d70a8c150829d1286012c0298a5707c6293426b83eb107e01241f38a4b0a860f1c14b8a4905d209ec16f80db00d61cd404b830506f1025e16f827b053a0a8414b8a490546250c02583c700a6295c1f5883f07c6293402484d705d2150c1f38a4b01b601ac1ee8a4f0a7a05a43b384330b9e296433e852f0af213cc52983f714a901ae36486a7026e026c037845c80a7012c2a183c705460a8414e894302d20a5c52482e90cfe014c52a84cd00d60f941f083d9107e292c52784f3012e294c2bc846b06421b243ac8f330e5202e406d8345068e0c142aa87670b9e296206dc031124d025e150829d00a62954025806b07b2293c27983e114960f9441f82a31286133433f83c702d2025c52c84770aaa1dd204bc2a1052e0a7452482a31286014c52a80971e6602e402585430a7a0ba42e788b11239025e150829d00a62954025806b07b2293c27983e114960a8c4a184cd0cfe150c1e38169052e29243f682e905be1afc78287850e2a11dc52c891d0b7a177c6078a5c80d70a8414b829d14920a8c4a1805314aa041c266804b078e09ec526806b09e213cc27b8a53149e26d41ef83db107e292c02481eb026e1b1434880df014200c4450406b85420a74526829714920a8c4a1805314aa041c266867f00960f1c0b4827b00d6296417689b5012e20fc02480db026e3cb45294097853a0a8414b8a490546250c02583c70a8619fc0298a5505da26d404b8107099a14f40b487ed07d2292c23b87130ea6) (ReplayFast.packedGroup 6 0x2a744a78a53151e2a645328679055e0a1c441847509ea3c2479e85bf0f621ee41e488451e0a3f8c08281dd0101041e237810714ba250c523814b110604ca083c0d3020e25344a88159026f0fbc09b410788de0a1c4418137020e047e5318147152d041e08383ef14cd041e23782e7023e1abc080878504e6052c551810714ed054e4fd8a0713fa280c4998893140221f42348147829604ce5da82e681f715cc2ba80950cba131427284ed013a08f40c280d30bbe03ec0998a15126a28445078c61112a19e4145804d09f611a40a341338266250449f893d10e20fbc05f81379b42377c1068db082670a140268133018204e435f86c30f0a1acc09b8897113a227c0a5c2af0cc904de23a80f6826705a451c8a1d146e28ec44d84f5055e11bc33c80bb02663cf207dc5730aea025432e84c509ca13b404e823d030a034c0f180fb0cf204dc1428179029605a402681b70dda1ba4363870f02720abc06080bb11a5052e0bc828503c6052c36c897310fe0fa44cc414b863a000c07541378bbe04dc4b3896512c6256c27a846907de0abc7848241089104de33c823d05c2177c0b4828b009a052c09b8139020209cc1fb81531fc602f43dc8af109ea3c220a9c8c5020e22ea0a5c679047a0b8436382dd0dee0fda07dc0d301f62bfc57a8afb12d6232423483ef09e20a2c02680bd17e2051e0998f0681f7078c0bc80fb135a26844d2888707de02fc6d040fb850a01340db86ed0d8e04e406080bb121502760c280d3013a2da451a899515d22a2c5b58b6702f2051a04ec23d030a03ec04e83691e6e08ca07dc0d3149a252c5428a8913fe21f45438a6102d20a1c1f785d31b42065c6ed409d813a03ec0a58961132221ec4b8828507d1052e0b4828b02962b9c5628ae5117e05c423480bd0d660b9a0a5c1791ca9051e06083ef1b4103ee5188a0d143624ec14281690ba5027606981e3146228345198a2f127603041f78dce80ef0bac178809c806b00d430e85c70aa100d631f860505d208f4130825b04be09542b985750aa206142e3891f0c3614ec2338481090e197403b83150c4a16d431480fb006a052c0a38ad9142a2b8c5748aff159a2bd457d827f054a078c1e784c9060e13c41f78c470e2d051e0ce8147162e2c7c5958b2511b6054c594419d946a290451d8a2b147e227c0a9c3cf060e02fc396414783c605e40a9814716862ccc5a78b4716720fbc1838e3e828f08041528c1b1c6638ec13482150822040405c80bb028e26820a9c8f511f623a44858201060e38ca0a5c16b11b6232444f88e902f2080460b40358296054c01a819d048e179c6148ca0848f05ac44b88d311ae05e41f78c22833b0a1427d8679033a078c2e9824716162c1458388cb079e0c1c05f8f26848f19e41548ba5048d067633c819d0cc61edc3dc8fe303b60fec20a84c9099e28e220aca33098e28ba1fdc6790ec201ac1e78a2d1e6e28220cec2a9055e285a01ac4fb0cf20fdc33187b7033a00d45098a0d09920f3c3b0419d82d6149429688b9117e230418383fa806b078c27d83f70cc61ee433c8fe304fe22ec01a819c87ef0aa41578ac0833b13ec331819d0f65054e33c815303c60fdc57b8ae711862b4c27a84c9079e05ac154827f0e2d054e33c8a1f14621cf444e8a3d055e0f3c0b5815287ef0a140f1817907ee2c2459388d5055213d40b580f487ef19e415783f7168a2cd447184f509920f3c0b5871687ef08047198e3b1c72102c1f88bd90b81052e33c814b16222b745a888ef165e289c0b580bf03c605e410a414b8cf213ec0a58ac3159e282c45e82af04fe078c0b58f208297052c5108a19144a1054514414b850a078c0bc83f702962c3c1f488ec87ef2c4c47883e982d6174a0a5c4fb07de396c61185e716060aa407a40fb888a052c43b83e907ee220c3a0816901f622ac5018a9914de00d439340fb8cf213ec21483cf08761d644548a010d6600d407d444594d229745518a9d151629dc5418a9704020fbc1838e628297052c1fbca5f14f2292c53d8a6b082a29f20a5c679029622ac5478a03150e2a64529816b006a133c1e784f51f021b520a5c67909f610a41e7814b01720fdc21dc3cf0cf20c1c26783fb1146299c0b58f2687f713ec33c82af0bce314c79e414b829601141fd4429950a2a245308a6d149a10561f785e7040239f21fdc4fb0cf20f3c1f583f794c622a454882af0bce05ac2648f3c87d70f3c4c1876f099e1d6a1f4c94512962524069895510ee253c4a682af079e260c33c84fb07f50f6600c85388777084c299853505ee16d41dd437f86fe084a012c33900490f5e2d689f487a716b434543c786d2152c7a143bb88ae02d420343a98746404a0b0c161007e10a41d38c78873f00fc28e41e588aa107410940f983ca03e21c9c3db07d2021a168c3a706d9095e197832d04ae0b421c3c0eb18ee18021bcc3b907510dc618082ff19f90d762058386804706440c48023031d0d4e35481ef03ed0d1e0e99070868b0bfc780432b843a07da054c35d01520f942bf431b81ce114c07f41d18a863c92096c50b03a212f4096803f010613741b641d18a16417a09fc03f06e1028e01b815b0166028c0fb82f3027d028e01b81d10146021218bc4031e862e2428384db2106084a134c27d040215a43838268860b123424482ed8a8614ec79a839885cf))) (q (ReplayFast.packedGroup 6 0x2942018c0f502d600c207ac90b023e2422018c5b901ea2a5c5bc8af5157619ec41d824903b61eac7f182b1006227ba07ac4f103fa19e408f8a9515e62ae412482b303b60b7407a86b716822ac4260899e823f13c42dc883b0f3e1e145e88663056600c44e0410796e62a3c5778b7512062ad45b8828d02d6092415981db09ea02ea02ec5330a763252018c1fd058207dc13d85a90b26160c2dc84670a6614ec0d48f470316424402e839906c60edc0b18101006205b40b588268063041c09984fb025e04d408f890516a600c4434413596b22424018886a82672de45bb886d0cf613c4265883b0f422d6c1ea8714825f19e427d8133023e2a44482812f156d04ce33c8a9512122ae4097c2490566076c388411f89961af441d410795e62b6c57a8af110a20f54425407783fa16a4735819301da01dc82f410386420f2c1ce409d8b0e40740c9409384be04bc17a407f817e09247d682890f4a1bfc0d48177042d01f60fe825f0b5204e406a81f680eb0da41b680410979012627a84fb16f5009e0fe85a904be00d42a780270bb618740a3823b0139009e12f84870c4208ec0fe85a9020e097c2438621028e024c099842d0a62002c01380ff01ce01242c982c500fa06f47da404985fe0c0403f83c0804f04cc12f84870c4207f42d48107028e00d426d87570a62131408f87af0aee0024005840903660bf417f830103fa06540df81f703ea09ec09081931cd6058c79b8075026a009c7488ea71ee20cdc19a8323102e1eec3e587db0cf601243c9402786060bf440e880b0fa2207c40a87df026e13fc0818026828f17d42c381928267097c0fe85a9020e121c310821303fa097c0998139838206a209bc80b0552207a099c1fd03ee075409941358ffe1f6440888091c122012099c6710a9e164c28682370c05047e14f87af03ed041e00281fd04be04d206cc7c70e96203a04ec54f0bfe187201ac035052e027412f81fd0ef607da04ec035052e064412a85c5031d00d606c8153006a1954109403581b2054c2dc803505fa15cc18181470272041c2ba811f013a00140c582ff026605540ac81370ef9056627782fd060233dc17e82ff03320cfc3f487e30fce30f461f820b00a5055667c801f1d09054e06c8107207e188a0a3c5cf09ca10c209cc0d9020e40fc31180d90c9200d404e811f020e15d409c8005031601d2083c25f03fa0bd431081050b5207540838192827304e40a3817910020c1c3ff41478fea0c1c3f941398fd20c1c3f3413785fa0bfc19f83431c7904ce17e82ff0ec5047e06c811f02660bd40c84133806a0bfc17e80d906ae02743fe8807023e200c100813304be07f408287a70b5104ce17f82fd06ae1ff4002830103121f942ba87f102f238da08fc0d904aa41ac3118107023e07cc0c7411f84aa047a083c25503fa047a06cc0d9006a123c2408137020e1864099413781b2186404e8035000a07f42ba8135831606a2099c18f03e60afc0824107801603aa06cc0d9006a002c247848111ca187206cc0350016123c24086110c2a041c2a7823b0bfd027601a8005053a096c06c85d1013a188c24085750266061c112413383fa16a40fb82390691047e11c8104820f17d407541058cae07da07dc67909fe14ba05ec4750da9014e1e784cf00a502ee33c8f20813b096c2e8861c8103123c130862080ef02cc075404d830e061400a869c809733ec66584111a3500d601a8f1d006a177c06c85510b5616cc2f785ed0be20ab42b9857500ee09ec17482970546196c311853308ce121c24580d3062a0204025804d013a030405f8880813b027405d8201165e02f459a40bb963a02f4588409d9b6236dc2058daa809b260c04e80c10176013405ec3071b7e0cbc662833f1b75013626980bd150623d458b804d02aa0b9a05ec4d309f602f452f8b03009a0aa44e58138817b134c0a587b10f663c14359813901f6013445240bb818202f405d88eb028e2c3205ec8fb163e2ce412482e7054a080438086ae8177134c060867909f602ec53088cf160a092415485131e123cf414088570f620f2c4e78f05163201fc09c8045125502ee33c84d30182052c2e987b10f661edc78286b300d604d407d88f70202229c46f8f37097a076c7998ab2813b02ec04e899510f625c405f8146817726344b7810712f1027626783cf060e02744438977131202fc1008daa813b19e427d8f3d05520abc4b6404b93060a8c14b827b009602ec04e810515d223245668ae3009a03ec4f5876e81772b9c4b288c315ba133c02680bd0ede3c3409c408181a602ec0408aee817702ec4b98999134225fc083c23f02960abc10087b30e0608b205dc107026e02ec099811e826f05a4476890b11f223841e7867909f6135c1548f3c826702ec0998b67028e2c6a099c0bb09ae013409c86c30d661302083ca8f16c6240c5a88b23167a135c0268249017608043c18db3068636aa04ec96b12c2257c33c84fb07ee0272082c4d30cf213ec1fb8f090f621ecc78286b3020a02f407d8139009a2b12082c8bf117a01341f540fb817a0b9a040c8c115ca258c5648af515b605ac26b82af0cf213ec040409d899e02061e78f3c80ef01dc2ba8573055a03642ef865d012a131429d84e509da0bd431180d3030a0b8411e809d01f6054c0408873114222ac45488ad110604da040c16b020e) (q (ReplayFast.packedGroup 6 0x14ec29e84dd0c4215ec333806183f216a2022c823018100160198047000a0aec35640058b5a19241eb85d70066011c00280450af607e41278c770016039a022c25b008a0c0c00582fd0602014c1e982bd037e224463b80e680a7137425d85350731011614c81c30445001602785ad0c920f5c2eb8033008e0c0c00582ff000a0a642dc822104de3c5c17182bd038e01140298791071e034406386030101014e05c800b00c6059c07380cb01b2018440c8821102619e4281805280c31d2c3e680610f91018e3ee87e10fb21f5c030c471060e02f2027c5ad0c92175c027859f0c2e183c181800b05fe018431d8637206214247df8bb301dd0186019804f0c92011c1eb82990b5a175c12d81f903ee185c307830300160c0415e82bb049e0f4c03080bf09750186181800b05fe14c423280ee809f19242d685d70c2e00cc1eb857b009e15bc15a8f1f072e1dec3378636809f0bf417f83e106b1011e1eb8033053216b432485d704b6011c2bd804f00c6024c0c78299056a06040304093858e06ba030c00b00120b8c15e82c9038e018408c406385fa0c0432485ad0c6e0f4c13684dd037a0e62027c6490b5a175c1eb825b00660a64023857b071e013c31b826d1e3e018a027c57b07c20e3c2a1825b009e0ad4031c1af031d013e12d866b12321882023c6490b5a07e417981f70c7618dc336866f0cd6129402385430b4a1882023c09f0b5100ce2d686490bae251c2be83e31e720c04004800505fe0bf40058303018e013c0498517059200cc31d864b0732084c25d848f0c221a0c0878fc100c6168c0544033809e251c79c83010606024c16485170c9215f416785ad0bae0f8c17f80c700160bf400483d704b616e4148863103ee169c2d181fd03e607fc0608bb3011218442fa8163042603ac080810d098a31dc05c804700661f443e687c30fa61f1c1f78471051a0b7a019c3d1101e205c3fc87eb0f7e0f3401980f8808f1fdc40d87bd008e1f3a049c6490b5a18dc1e984dd0a16045c25d404f8b5a19242eb89470afa0f8c79c82ff0606031c00583d707c619242d680ef01d2123c027863707a60a4412784dd0b4e168c10984af014d013e12d82c30bea013c83580930b3e19da063c481018e0f4c2f98fbe818f137428282128183122c1ab40bf8a0a03ba023c0470e9502f626884191eba190205dc4dd0a0e1bf2053c5a905c609ba049c6490b5a024c25785090c6e02761488f16812714cc1e989570cd2093c83585a7034a15ba03fc50709420e8c109407d8956084a03bc4b106d101be1c28079090a0c72035c38518f2130c02440698e423bbc41740499efa0bbc1ed8424806b00ec00880c7001900c61a78256804f07f42d48027012614cc240848f006200d40c681d503ae03b407580b302c500d612f81290c3900c60fe85a9004e024c245848f090e1204233853300fa097c01a85b90c22176c1eb85830b5e0274018806900de012446188ef121e3eb4268879f0f521e140358f3700ba22cc03b890c80d719e42c988fd03ae01ac0b68f2b105101260fe85b900de160c23385330a7601fc54d8af916be02fc024859316da063405384c709a62dec4d184bd021e03b2053c3cb049205ac05380fa8093092405f828502d619e42338f3700ba2af45bd80490566076c2638fe305ba1c5c3a686b708320d0405e407f82d619e423381fd09a201fc5298add051a03d43cf87a90f0a01ac5758f3700ba2aa457b8077856613d4331406f96fa2bec03f891080d300d412f802700fa07f42d480930902121c247848b0c2200c429983d70bb6027419785af0b72119c302859500de3cdc0c681d503ee09ec05d8077018201a45b08b0116de02fc27c810305cd01a60b5867b09a203d403f80d30f522bb427c806881832b3403f8b2c80ef07dc13d84fb00ee03040838acb164202fc12480f702071abc3738102820f19e40b584d101ea01fc3d4806b158d030658a807f158501de2f382af048601dc382822e817702ec06088cd11e601dc3d680f4818313ec060879f01ea236403b87b50e72040c47f40f589a2191a060c4fb0f0a1b9c03b810311a102ee48b80d31202134432384f906420f2c3cf86e7073901de2f3814a80df160c1b98467032a164c0c9805d00de131c1f78077017620ec3d287a90e92030420940d395c601fc47a40c18cf613c46488eab1d921d8419e85610ed6217205dc3ef098e02ec5708b01118e19e40b580c11562034c4b4812e81832ab452d81ab15ad02ee07a807707de131c05d891711e622dc33c811f05ae0304558810681830fbc26380d3110a0304097c6351bb60cf46e4411f898e02ec45b81db056619e408f8ab1110a05a4060869305b9047e45b81078356239a07ac3ef098e22bc05dc0bf0492105c3a680a79eb603da03bc27b03ee0adc03b80a7050a09f453a40a780ee296c13f8ad680ef0a341448283149101be0378077051a0a2452a407795420a1457e406f80de2afc4898b7f154202ec57e406f88ce19ec26886470f3e1e843c286ef00ee2b7c4628aab15fe29540b582b303b613ec38a81cb07aa01bc42981d10716029a03bc07f116a245415984fb0cc500c60fe85a90a660f5c2ed809d0b5e160c03b818d0b26017408380f500622a444828af116ee2adc05dc16b049213ec15981db017503d607a8a95050a2bca07ac28d0512) (ReplayFast.packedGroup 6 0x692079c3fd1e862e24079410781a63a0408382ff021e390422c80b5171240ac7a8812f132e003419983ad06ce39746fb81db08121524186841f0e46368c37d8930821f041c06980b5132e04cc7188d39025e099c0da8ee31da1041e0698ec0816307bc0c8810720c101f603e845913ae058a03ec0b508b22e248158f5102c6043c03e90810a2a02c443a80e88143167c05041639ea240ac05a8459021e01f40e880b10356058c07f423f8656062a11ec48d03a1065e20d819682f3106c0bc4095870a0252067c25d019d03460688f50835f3ee40d741cb87ba3e2a0bac3850b0504d6057813481b70f6c0ba407d88b2043c03e88dd0396145406d4239836a3b8a06dc279093e036a05cc5b5017108de2d083988467102420780051d1d08b6059802a81ef3edc1a782fd007a056c07b84a5049a219c273831482d7056c0b5422389c610ca028c051024108864378caa842f10244d54215a116048a100cf1d19e503362d680cc83f310342058dd480ef02d41cf406580ca01dc2278457029d07b60c0834b0de1079e05a851c82c70b840b1416188a241e20acc161062901ae01f806b02b1070e00f8cac825704a411d812b193a070c28a906683cb167c2be41e3839a405a0eec01f19a9055e2d89008829308342058ef08163237417e845901623d42097c45903c5034e2da804988b20df405a831680570804713823b1c4a080411581dd00563ecc6698e231bfe052470f81551b2e079c70f80d3040208ac41c8195031a38840978333069a411c3b4878702ae0ee41bc839100910556207820f136105261ec80d280573894100822b03ba38340f28e1f03da388c0a484431c22055410081dd0456387c7068149087a110c708832f0c0e102c66982f90abe420c246802b120d07b62d68f9703d90796069830b1e72334c7118dff03ce034c100822b03ba01a429c86f9002a0792069c0d304760802069cdff03f2387c100822b042a388c6f8820d04061bcc76f80d319a508067108e6b1a96007466941f99be2080466981f9042b389c7d9820199a608046f88e0d03ce0bfc10a89e51c4508060ee8e0d1be2389410b82231c4608b47118e2503ba05541008e1f00d21e04110888c840307747128233032a0802119c1dd0ae20ccc1668dfe845f102400242179c1a37c40ee8191032a088c7118217045b38440a58cd2844b039c7ec80ea8447334c0f382ff1e72389a0f5c1eb20c507e60f38e2303ba40341a78265087a365c085819503f108861068dfe842f0774100c2011bfd08560ee80690db61be43998dfe8403102c10688350dd507fe00786dc83f340842b8870b0c3d07d6340876b208d052e19d814a83e7068c2b685c91ebd07c6115905083db384400f8cd283bb334c0ee81e7803e38420f2cffd1b2d078e2d780b5062e15620eece1d1f2e16d471341db88b226120eacd03004232ea047c505011d074639580e88397116405a80b6835703fc12981aa8387118c077410d86d20e9408641b78c7e15ea038c3dd07ce01c204aceeb172602542bf4117874e045a0b6d0631ec20f64242835e812b0a8404a410982da04220d7c93900e106ae05a8f02833b004c01d82e482f3107403a821306de05e4003840682db106c1a6831482130ea40ce8075075a05b205bc10901dd01f605b81af07c20c441a6807d080102c60d584210162137428389e6835f1374271840080b307ec1f28059015506ae21080b10801069620384010b5e1dca0ccc19908aa11340c083a30652079418a4199a02611542268181033106761d4819980ea0da20cbc181083a01dc412831883030e0c1bf417d838a0e141d4854b17260da4000832900f105e6282850d06d105c601f82d082df06fc0f4816882db036c109416b807a41647e340f7a0221c2c1d540978b6a4022031c6b900c501d625380f680c7025c1d7816b06d20cb436f847f0a0a01d429e84db00c607141b0414f87120e041094097875e0cb436f847f012e05b40a7836882db0ebc19686df08fe12b40f3416b875e3d0c228814f87120cb47a1845f10c5018e1d78c551066167c031814f01be025c312857b07020e2419683510425053e1d788330602053c36f406380c61b7a0b4c19f034207da0b3c19f0342150410f81f682b300fc1c2806f17260c7479481610869055613a825505aa0cba0a9c40b0d0e3e8a0a5c40b061105267d187890bd1051e02080b70a39050601e808c8277176c2c184091df904e600e8cfe826f10e40694135807204ea099c3011ed104be19681ed065d047e328857c822f0ed4109410f869a1c62086c3b30425042e3308feb2029041e17081a882071d742e14101803a33da07dc01d19e903e60598e0a81ef126c10940d3841a034a07ac5d90bb6121c83540ed800e03aa06cc23b01dd034e0cc817c81a302d441640cd82920012063c0b30215030629a8140817f02bc06640a78602279201ac3010069017602e80a6804f159401340bd81661a0a05cc00b0aa102a600c816e80f7094403d40a789ba0b6a04fd075031d024e17e8ef2810f000c01840458006001c0468087012601140f84093800e0e4c82d40638a1a143c2c6404f884e2a9a023c6510c6d01161f2831880670bdc81140059e720f5c01985ad0c92175c12d830105fe0bf41818047009e01140028062810314ec2a1839880c718ec31b85090976)))) (q (q (ReplayFast.packedGroup 6 0x16685e865f00b2344a05bc5ad019a192403d809d0afa167c07a40558146015400d40a3808a046a049c409000a07e41198dbc80ab056c0eb80550259018622185e880b3110c2f5405583ae249406a80a2808b011402c821100aa3aa202cc0450422015405b404580c20114108805500360164736821100aa00fc1808093017a3ce4757409384220154743405984220154826809300c201141088055007e016400781170137007c67d405980aa00fc00d83011e72026c02c40bd841a1b8c5ea409b8602099c00f82210472346a02cc3011e72099c04d80591bce08e4694409b9d2e08e46974093808a084402a809300360c044e18f391e3a026a049c2110036015404981dc8137383c7178cd5029638b2049c4b7025d018610880552032084402a8e48808b084402a901b0036084402a803f20122e4c1c284c30c52124c250817102ea3bac0cc81b300c20d5418a8409090e0fcc3448c5e8037024c00d8045004a3ada049cecd008b011400d80930179011600d809b020a2ff40718044817b00b4748409b81263a9c04d8093803600940168e9b0036000c035402583ae39ac1db80e10a89006e00d81050362006e06480bd004a0304015801b1fd20654735822b03ae024c3698277124a39ec13387fb01aa06b40de87ee819302f472a40c19d8202f6108805514463ac2049ce7b04ce081c3798edf1dc234d201bc0550421009601b80251d6d01768168e68804b00dc0124057a032391a01bc057006e041202bc093003602f482781d700be24940f1815b00ae0d1c7f2813503ee017414983a0817b024c0c0904e8127015c0498493003600f40ad879904762e4406c812906a610f409e83f502321d141318291052e1bec0bd901b1dba3b42049c0570926006c0498fa7060209040ad83471f9204d4115826304e20a4410380d7042e1be2049c1811d62060402b80c1003607440498141097214f40b54093846a08c40ad8493007a024c10881a704c6046409e80c903ee02f40e681e3087a3f1c76783f507363a6c19c84e0834f08ac77484431da506060eb815982b604b20a0c3bf04a1030628380c0825b00f40a080851062063a094c1290e4a1e640e681a8814f26a4733401b8036029c082c08b1d81029e0d8801a806f0ec41968bfd049a00da00dc01b020a029a08dc01f1a1d04167608e6b1fd208ac0ca8e7b01223762053c01b1ca9015e0ad803d00ae3d5204dc01f1a29017e7f481d7007a20f40fd8ffe8037084402a801b1d61009610880551d99006e10880551d9a006c02f821100aa406401f8e811bd2016404d8e9a8037009435481a703c607dc02f8211014e006c85c906d037a31cc1da865b0979029e01f8b93070a029c04a860d062a159c392402584220154758821100aa009405bc01f1a2d00961088055016e041476984431d363b3c0128de8820b02dc02f803f013502de05b8104822f016400f8cca820b0d1c810821102b20e2c08240b780be3b6c01f8b9309860e1425e80b709be136c0968eeb062a159c0c7405f8422015475882531d023b3402f9019007e3a6c02c8de880bf017c01f8edb09860e140d78117023606020acc01b04210166105840d0dc60b2a02ac03f076e075c02c805480bf094c108805f20da0e2c1da902103a208d4082c1bd0b0615fc42685a7020a16da08dd0850355017e01f815b02364084108801b04a6017c08b900906c60d540ac85b68303108c18a4117807e095c1da81170302303212bc03f018206041b6405f84a605ac2a1805e84ab0ce44ac4059811201640c74123837e15fa08dc12300af015c08d41fd82462ac408d40b7816e07f425e40fd846203f407341fd807e14d41da905a816f14c429d8465016d01161d8849d0089065e05a8196813f027c0fe9038825f00f40ad87991eaa04bc0e682f284a7056c11d80d90f320c6a128c5070971093e29b852a82fb05f4806424d80820c04059800d07523d0c196845108be0c4c1b58212811f007466d4037860200f40ad80370726128c0474249860602d47c442478a66143428a80b6848731e4261809500e20f12120c505097214ec23240379ed6056c7aa8867006e0a54138801b056e03240734057852a1dec138403782b600dc7aa8867052a015c13882b90109076e020872f096e09320e8c15b20763f220cbc5b30476116c1c34179803e3372063c3850b6a327c62d8179000214d40cb405f82b603fc05b805f076a119202fc15b018e030402f41af80822e4c04a84a300e206bc03082eb0cba05d20d5c48d017901b600f806c834b000c003806b05c900ce20d803281370e145c984c3097a14ec29e86e1013504ce0098132833300fc08b814f06d9058e00e8d8e815f00746b64093815e024a097c1e1031d04267f7820481a71ac4760404988b201245fe80d3009211641988ec081a3083c557407d8286048203ac08b1d19012603e810900fa012422c80b5034a01d45c48f51205614fc29c8361075a08f203ec0d1025d0126024810900fa0122084c19902c604220d2c0b51e8601d41b28f3082c70cbc7a183ad069503ce00e8d0e8093012403180f3025f034c6c3410f803a3372083c01d1a2903ce024806301a300740698d148093041c03a80030002116417f804880eb000c0008459171240ac7a883ad01a212cc11e8074809301245c48f5101e60f0c0ed85151e36) (q (ReplayFast.packedGroup 6 0x157438e4059837e08fa02bc021196d0146819802f210621e2005c2e9001500c605986a4804b009400940098012004e018806d002500de02082e48063004c03080310026014402d8036808f02fc0cb4037802600dc0188050806f016400980470042051c01b4047808e016400980310082015c03380bd0f81011e009805900820c7c023805f0485016602c801300c300c400f8cb080bf31e404a85a30b3e162441e4059802600c40e180310026014402c805b80260c9401d40598062004c02c8267003e32f405a8ee3036a32941538cc080b3099c02c801f197a32dc7718149036a124c85c8ca480b3007c1338cb3197a3b8c0da819d1949015e00f8cbc80a3007c65a403b804200de00f8cc080630084009c031002635ec0098031003a3422018c0310026361c0318d908063004c083801300c6007468f40298082093a009c02900260722017c379048900a6009802900c60dea014c0131ac20314009c029002635bc00980370053004c0148d53005e044401783ed034a017a017c02f064a35da017c02f1a460a9c01d8d71033a02f46b4402f841a06d40bf86db0d363b8c13182671a9212dc397804106e60142014c013005200c405c8e47005a00bc71e403186023ce401480130062016c02b879b0271015e01680fa80ab099c08440318052004c02a8031005a3a24696820d036a18b413380f880ab00a4017c003000e0b92014c013011e0c940178013005100c67eb8138805300a41538138805300a400e8cff028e3342017c325002600c402a802f003a334467a8041017901561338029003a341467a89e9029100c6018801d19a2011e1c2872e806304cc014c267005e3b8c0da90428027004c01480311aaa3eac0148057010e360c65a8d7f026e099c1164031802600a40878029006201242ea810080633eac0248029010e000c00380f3206600c462b8395015a0d3418e87a3189100c600e8074805301242ea806302e635b4024817300c617547208e9302e601aa009c04700aa355402c8fab0052004c7db80310056099c65a8d83026e35fa014cd811b0634948198157041a092c0528d850dc608ac3b6819103de02840ca8cb51afe06a48238607212e097c014885480ab011c02a804900c6362202ac04700aa018c6ac4055808e01547d580631ada2cec6c7405580c612740be8fb300c208ac6c7824b1a4d011e023805500f6043a02ac04700aa01ee03d806b00c62782035c01d00c60c9468d8b3b19f5011e024806b008e01ee03180490c7901ae035807b021d01f61078f5680f700747d98d11041a01ec132900d199210f4371868480f73ecc688820d1a1a01d40098fb70056099c0ab83951dba344c18e86f30c0e102408140759a1a344410682ff195206d4125822b032207bc0d48f1d05d2425c12f8d13038e181c52c406b80c605f4030822b1f6612744f0801d1a36092c65540618162064a02fcd71005a35a202ec17d07520174000838500f2071403780db078d017629583ad03da0dbc0b0807e80b33eac02bc0491b0635ac59d8d7c80ab3eac00e804919ee342c59d8d10809f00746b74047803a342a01bc01d19f900be00e8d04804b00947eb8008804b002401b8025006e011c73580090aae08ac7f481951caa00bc7624047806e3b02022c01f1b8d00de00480770012006c0248eb10036288a012c049014d006e0128036801300240d8801b01163aca00dc0090116011400d81b11cea2cec069401b801206c40458e75008a006c0238009011606c417f801704ca3d3c027802a8037002402281b101160bfc023801b0006021c0278f6b0055013e13380d31a1e04dc75c4047801206c403a401b9db600240d880450116006c015826701a63b8c0da8d3280373b6c004801b2012022c01e815901ee056c097809f0c6618a4078811905a615f2022c009011606c4728400b894a0bcc03e400980160174004800b008a011c7f481951cd608ac012809112e9011e0128e4e808b002c00480571d66000c02280c300d6099c4f9820b040a1be437986ab1dbe05fc7658e93036a10440928d36808b0c9400d400b8012006c0228025008e399c0128e371fd206540058f1d0d1a009473c8e770886042c4d340478012006c02280471fd20654735822b0d1a0094722802f1d45011e00d800b1e3a1a347f481951cd608ac01281d7008e02cc0158267040e1bd436b801f00b202444a9898100c22eaa023c02502f101160228ea102360116004802d008a06947434045805a069404d4009808a0154739804f008a01540238fe9032a39ac1158009005e3ad2027c055008a393a023c055008a3aca004c1d7124a3fa4735801b0b5a1544002864901320024023815b010a02340fd83df05e60bec31b80a30b0a153407a804f0d2d015602a8045014d0156022805500be01ec06040998b5a033432480b7013a02642ec85a1004d01ee7f481951cd608ac00d802b1c8a099c10386f90de61c8476f807b0d423a8a03dcfb30b5a03343248e83013a01ec09d405f8036017c060404783ae24947f48e6b0b621aa404c8667008d017e73581d7124a3fa401e815b00bd030602a80451d41011e2d1813105e6011a02fc08503f607f402f80a3a17a167c313857d10c215ea02ac045014601545c8801b00563fa473580b71cd608ac0eb8267040e1bd436b801f00b2344c68880611a19) (ReplayFast.packedGroup 6 0x22405589db0099016e01f8f11060200340e6805b1f790176023806506da00fc0258d88808f0034005805d000201d41b7804718cd017602e80090492004a02ec1870a7215fc0cf893880b718a42a840478176277201cc4b10b6a02d40329023080a10ac1d983a50bfa0b642c0400d8f36003401f8013038200f401b8039004202bc006803f0026070401e80370042277c01f8005800a000401f80130a720084023873b0e36066c00e8d8c808f00fc0038001001600841f8801f003a10f46ba8f43065e03ac077819103260eb411482c50b9900160108409081600140b14039807e004c000853906023c74003800b070a017403c806f063a0d7c204853507b619341b480ef092605340109049004200e400e801f1a9100e601086bb003a007c1338d5c801b079c0068035001100c60ec822505c20b14045400d807200c4180800d0306064401ec231013500e601881c10006028c01b80030a720c0478e800b015a051403d8f39032210dc0d0861d0072248c0468e9280730084043802d209100de06a8169032100c601880b5001100c628e80088017002c01240298092004600f8eb0801700a401b803d0062002c0df834700d1002e01c8037001600440cf818700fe0132008c0b305e607dc11a815d01ce0464077848301fe0054065818a801700a401c80b305d6002c328826b0afa160c1f18010806300a401c8037016603540e781bf05e607dc00586510afa160c2d08011806200640088398806302cc006818b05fa0a6c0188398807b00a401c80370166008476080d5039e06fc0fb803d001a14e40c582ff05fa0c0c75e821d043e0d6c7488eb7086e0d0c762840b101900f60148ec101aa00dc0e781f7037e008400c8e91007a0a4414b81850afa160c0f281950b2a0dcc75e834300b63f1201ec0291d8200dc06a81bf039e07dc01e8011003200e405981190242057c03e812309ba26f425c85910b1a011c06f407d807202cc0148ec1006e03540df81cf03ee00f408c815f0022048400c85a11eea160c32d84b90092010601d8ea6807b004400a80191fe6050c2be82370b0500a6020803906023e6c0598997006a00dc25b86e5007a076c4e3815b02be057403e83c500523e5c04f857d1fe618ac090407d839e0bcc0fb86510afa161431c4041804200ec0208063003601de00e8d7a8083008475881b100cd00c601887d4807b004400a80b30376070404281be807300e401e8041000200dc29c8077032a067c03e823b046a028c0b480990316425410f829d05360a442be8eff0b420284040839100a2008400f804e8103020417c8021014a007c74f40a5804200ec752801d1a8235a48498d76814300e402080e5023a13741ff839880fb01dc0cf80010a7200e401e8041006e02cc010807d01da039c08a815f022605740df816903160a742c1857d1dfe16840c98587039618e40508213072241dc00f8ea6814331bc23e82ec80fb01dc01c8041000200dc059807d01fe0c1424180ef02ba05ba03ec077007a010400080370132035403440778002008a034c02100bf00746c040578022086c0b3805e80970074010403b803e008201bc1a1203d008603e80210012004c03b807d0042004c00d8d1e804301f4025801b18ce018c010838500320c74037803702da14f429a8071074a04342c683f90c5e12f2010c07d0096018c0108d0900fa012c010801b0075008603e804b00c60c047eb80611e7200846728ceb040233c4673835d19d9008603e83011e3a012c03080351e72018c7eb802117362e7c6838ca71a0a33fc67a8d010c0e102c06a805703be054c0848fcb06ee0dd421f844104ce126202bc1770412083c66385f70141008603e804b0036015c0108cb280af018400d8057004232e202bc3011e3a3f5c00d8057004232fa02bc3011e72015c1ae80211979012e03e8d1f064a01f468f80a7009601740ea404b814e012c0d1819500fa0c0468f8f1d1a3a346c67d8069014a345a034cd190c0e102c1ae81f51a060ccc04f8069065e0a3c3c084510b82053c0db40a78096068c03e83011a3e3c740d8803f00f6347468d8cfb1a0634641ae80771a2d012e03e83011a3e3c7402581b1007e01ec6778d030f3633ec68d8d1d0046345c00a835d0886332c68c81f11fcd012e41c804b014b01240ea404b80fa008c000801519de346c68b8cfb1996012c16586fb20a63ff2030c2ab0b620182051c4d5013708d40df409982d206fc7fb4095802a01660e780d500b101f604a8d1500fa3f5c004407d9a1e344c7eb8d0b00c2343404c837119fa3ce46888ce901aa026c67b840b106a1e04446807d0412332400a80a19e2a06fc0c5409b81aa006441c805103420e4432781bf0b05026604c80211969018615581a30b5a059482580608133343c7eb8d0b088639ac7f4822b0346343404c8cf705fa3ecc00c8d1119d205542f48cc90f163d3c37d8ed900550266686825506ba0c241178d10812b34546878f1d06e200845c88cb4806716d40198402810b0bcc04240918b0e18e2047c25d030902367078d2f1d2e370474a8e99024e103c303899c80bf004402f408ba0ae03ba043ccfb003e3a1a042c15d042901fe2d6884c80f70e1419340758002000c28e406d8102088a014c70b005101ae00a8219019e0622033c01d1b21018642782d502c9017e0dc818680b7))) (q (q (ReplayFast.packedGroup 5 0xc175804680230024007800b037606fc0c981d30061000e004800f0a8e000a004c00100420044004400f8002005400780131e2a016401080ad00763a840ff805e80270024009830310dd00560058019000202b400b83ed001201ac00a803b1d420d140118043068e026200cc0ad004a01ac04a401780020084759801180920042006c00b0002006400b80ad001a0e441c68029005e006c1ca8021001201ac02c80108033006400d8001008a008200cc00d07220e34014802f00360bf4000800b0066006478e8539005600d40038fb30382062c104803700763a8c7528e671d3e103c3038054806f008400f8e9c806b0004010801b002100ce0068391071a00a4004802f816a0eec22780328053006c00080408037006c02481eb0011006e0068391071a006c024800100420d34109845f00123d0c217805e8037014401783130de10036000801b001a3b0200dc01b001b009400c800c8037025c00480010042006429c801f1d4220e404f81a1003a048c1a38d808023007c750400d800e07040f440058012001c0e085828003000400d80048003001403180010042007c03b4005800200840338001004200a4000800b001a0e2401d8eb1027e001425e400d800200846188010800b0eb43a1400381ce03bc82b8259011d0006006832500020e140ba80c70afe194400480710152001c1ec85a88003003418080210006018c00d80d50072004c78e806100023f740028021003e012c6bc8d771aba190c6b980d11a7d001e0e780d503ee08c401b40018036004c0e7806106023c74031802100023f3c0c5818703ee065404c8651212a15f41b98595000e00d400e8642806b008400f830f0e3a00743af8d791aee156c6b940078042001600f801d1ad1000e010803f07da00240018007006a005410880af007e0fb400480351e2a00540068187013208d41808003000e3c041088004806b000c01f83ed0012003401a804d00022194304840b1bcd01367e7818b0a721a7411380478ca23c4a01ac021010e06c40574007800e00b42958086800700fc1f68009001a00d400180ad1f9e062c29c869d00c900d6023836507020c0401f83ed00123c7401a800d00163c0421b8247029e013422881b1047a0cba026c247078a0134041903706b6064c11880e501ba1874248404d81fa01a4240848303e6039c02d8235009901a607e80e901de123442d82351ebe016c026c04d1272017608f81f680b706340f0403f80ba00fc1b281e700b5019649c811f044d016e010805b0362277a02dd049004100fe0108065001200fc29c80010a56412201fc05d071601940048381001a012c6c4803f00b6) (ReplayFast.packedGroup 3 0x213484a829d0b6e014c048857c802706540d1804f025600746be85fb1b0635fc2af8d84802301247eb8ea6800b000c012800703820354000800f001a155c02b8657043e0544002857d07c601b401385dc8013000c01280070002003c0068021172239ac7f48009032a068c01d8e831b8e3a9c7528e9f0ca2424c75185ad043e03d2004c9290779000e00680011d1a000c05a802d1d65000e0008e75001200347468ec10042003c001822b007a00447eb81a31d66061404982090406007c37c88351d4100460008003046a08c4004803d1d82008401d801d1d42360404f897b00b9000e00489f1000200248288ec10022)) (q (ReplayFast.packedGroup 1 0x340108003003a35aa001c00100160044001800500120094010800f0025000e0028003004a001c0e0800b0002003403987250322063c0c38185013a) (ReplayFast.packedGroup 0 0x8400f80090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24104 : (runProg 6 (evenMask 217) (s24104,get4 s24104 0) p24104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h68 h75 h83 h85 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s24104 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4444,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1255,Z5320,Z1255,Z1255⟩,⟨Z2131,Z6310,Z2131,Z2131⟩,⟨(R Z3049 u115 115),(R Z7438 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z336,Z4915,Z336,Z336⟩,⟨(R u32 Z1522 32),Z5470,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),(R Z6624 u37 37),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7729 u55 55) u61 61) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z618,Z5035,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5652,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),(R Z6850 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3572⟩,⟨⟨Z920,Z5143,Z920,Z920⟩,⟨(R u118 Z1953 118),(R Z5875 u68 68),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7148 u37 37) u55 55),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3848⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4732,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1353,Z5363,Z1353,Z1353⟩,⟨Z2171,(R Z6372 u37 37),Z2171,Z2171⟩,⟨Z3103,(R (R Z7464 u37 37) u55 55),Z3103,Z3103⟩⟩,⟨⟨Z379,Z4953,Z379,Z379⟩,⟨(R u96 Z1560 96),Z5501,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,Z6701,Z2329,Z2329⟩,⟨Z3394,(R (R Z7772 u37 37) u55 55),Z3394,Z3394⟩⟩,⟨⟨Z669,Z5063,Z669,Z669⟩,⟨Z1770,Z5685,Z1770,Z1770⟩,⟨(R u48 Z2461 48),(R Z6890 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3639⟩,⟨⟨(R u83 Z1017 83),Z5177,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R Z2002 u55 55),(R Z5996 u68 68),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 Z2869 118),Z7208,(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4802,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1418 32),Z5411,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2201,Z6536,Z2201,Z2201⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7527 u55 55),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z478,Z4984,Z478,Z478⟩,⟨(R u96 Z1604 96),Z5587,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2346,(R (R Z6747 u61 61) u68 68),Z2346,Z2346⟩,⟨Z3452,(R (R (R Z7814 u37 37) u55 55) u61 61),Z3452,Z3452⟩⟩,⟨⟨Z706,Z5083,Z706,Z706⟩,⟨Z1831,Z5736,Z1831,Z1831⟩,⟨(R u112 Z2480 112),(R Z7045 u37 37),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3703⟩,⟨⟨(R u118 Z1139 118),Z5228,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2025,Z6090,Z2025,Z2025⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7253 u55 55),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4124⟩⟩,⟨⟨⟨Z293,Z4863,Z293,Z293⟩,⟨(R u96 Z1458 96),Z5445,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2234 75),Z6580,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R (R Z3232 u55 55) u61 61),(R Z7688 u89 89),(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨(R u75 Z550 75),Z5005,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1644 96),Z5615,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),(R Z6800 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3519⟩,⟨⟨Z765,Z5118,Z765,Z765⟩,⟨(R Z1870 u68 68),Z5788,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2653 u51 51),(R (R Z7124 u55 55) u89 89),(R Z2653 u51 51),(R Z2653 u51 51)⟩,Z3762⟩,⟨⟨(R u32 Z1210 32),Z5265,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),Z6178,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,Z7280,Z3005,Z3005⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4520,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,Z5331,Z1307,Z1307⟩,⟨Z2136,(R Z6319 u37 37),Z2136,Z2136⟩,⟨Z3067,(R (R Z7443 u61 61) u89 89),Z3067,Z3067⟩⟩,⟨⟨(R Z349 u67 67),Z4924,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1532 32),Z5476,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R Z6638 u55 55),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3318,Z7738,Z3318,Z3318⟩⟩,⟨⟨Z634,Z5040,Z634,Z634⟩,⟨(R (R Z1734 u2 2) u33 33),Z5657,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2430 112),(R (R Z6855 u61 61) u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3596⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5147,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u118 Z1958 118),(R Z5954 u68 68),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2823,(R Z7154 u55 55),Z2823,Z2823⟩,Z3856⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4745,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1359,Z5377,Z1359,Z1359⟩,⟨Z2179,Z6393,Z2179,Z2179⟩,⟨Z3137,(R Z7470 u55 55),Z3137,Z3137⟩⟩,⟨⟨(R Z404 u68 68),Z4959,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1576 32),Z5515,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2333,(R (R Z6723 u37 37) u68 68),Z2333,Z2333⟩,⟨Z3417,(R Z7778 u55 55),Z3417,Z3417⟩⟩,⟨⟨Z677,Z5068,Z677,Z677⟩,⟨Z1796,Z5697,Z1796,Z1796⟩,⟨(R u48 Z2466 48),(R Z6913 u55 55),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3654⟩,⟨⟨(R Z1041 u68 68),Z5184,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2009,(R Z6008 u68 68),Z2009,Z2009⟩,⟨Z2891,(R Z7214 u61 61),Z2891,Z2891⟩,Z3878⟩⟩,⟨⟨⟨Z262,Z4809,Z262,Z262⟩,⟨(R u32 Z1425 32),Z5432,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2212 u11 11),Z6544,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u118 Z3189 118),(R Z7535 u55 55),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z496,Z4990,Z496,Z496⟩,⟨(R u96 Z1608 96),Z5591,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),(R (R Z6756 u37 37) u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3458,(R Z7822 u61 61),Z3458,Z3458⟩⟩,⟨⟨Z721,Z5092,Z721,Z721⟩,⟨Z1844,Z5743,Z1844,Z1844⟩,⟨(R u112 Z2484 112),Z7073,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3710⟩,⟨⟨Z1148,Z5240,Z1148,Z1148⟩,⟨(R u48 Z2032 48),Z6114,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2976,Z7258,Z2976,Z2976⟩,Z4156⟩⟩,⟨⟨⟨Z297,Z4884,Z297,Z297⟩,⟨(R Z1489 u61 61),Z5453,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2243 48),Z6594,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3249,(R Z7698 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5011,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1648 96),Z5624,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z6831 u37 37) u68 68) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3528⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5125,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1918 u117 117),Z5806,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2674,Z7128,Z2674,Z2674⟩,Z3797⟩,⟨⟨(R u32 Z1219 32),Z5272,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z6198,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7289 u55 55) u61 61),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4604,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1324,Z5346,Z1324,Z1324⟩,⟨Z2156,Z6338,Z2156,Z2156⟩,⟨Z3081,(R Z7453 u37 37),Z3081,Z3081⟩⟩,⟨⟨Z354,Z4932,Z354,Z354⟩,⟨(R u96 Z1546 96),Z5489,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2292,(R Z6649 u61 61),Z2292,Z2292⟩,⟨Z3335,(R (R Z7747 u37 37) u61 61),Z3335,Z3335⟩⟩,⟨⟨Z651,Z5046,Z651,Z651⟩,⟨Z1749,Z5666,Z1749,Z1749⟩,⟨(R u112 Z2434 112),(R (R Z6860 u37 37) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3616⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5159,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u118 Z1967 118),(R Z5970 u68 68),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7169 u55 55) u61 61),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3860⟩⟩,⟨⟨⟨Z159,Z4758,Z159,Z159⟩,⟨(R u83 (R u75 Z1394 75) 83),Z5384,(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨Z2183,(R (R Z6504 u37 37) u89 89),Z2183,Z2183⟩,⟨Z3147,(R (R Z7485 u55 55) u61 61),Z3147,Z3147⟩⟩,⟨⟨(R u65 Z441 65),Z4969,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1580 32),Z5543,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2338,(R (R Z6737 u68 68) u89 89),Z2338,Z2338⟩,⟨Z3433,(R (R Z7793 u55 55) u61 61),Z3433,Z3433⟩⟩,⟨⟨Z692,Z5072,Z692,Z692⟩,⟨(R (R Z1817 u67 67) u115 115),Z5712,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),(R Z7008 u61 61),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3675⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5203,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2016,(R (R Z6026 u61 61) u68 68),Z2016,Z2016⟩,⟨(R u113 Z2930 113),(R Z7241 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4831,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1444 96),Z5436,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2224 75),Z6558,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u118 Z3193 118),(R (R Z7542 u37 37) u55 55),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z507,Z4994,Z507,Z507⟩,⟨(R u32 Z1632 32),Z5601,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),(R Z6784 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3464,(R (R Z7850 u55 55) u61 61),Z3464,Z3464⟩⟩,⟨⟨Z739,Z5097,Z739,Z739⟩,⟨Z1852,Z5768,Z1852,Z1852⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R Z7084 u89 89),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩,Z3719⟩,⟨⟨Z1184,Z5253,Z1184,Z1184⟩,⟨(R u48 Z2045 48),(R Z6140 u37 37),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,(R Z7266 u37 37),Z2985,Z2985⟩,Z4172⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4905,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5459,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),(R Z6602 u37 37),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3254,(R (R Z7704 u61 61) u89 89),Z3254,Z3254⟩⟩,⟨⟨Z565,Z5016,Z565,Z565⟩,⟨(R u96 Z1652 96),Z5633,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R (R Z6836 u68 68) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3540⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5129,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1923 u117 117),Z5838,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7138,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3826⟩,⟨⟨(R u96 Z1235 96),Z5298,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6207,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3029,(R Z7403 u37 37),Z3029,Z3029⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1347,Z5353,Z1347,Z1347⟩,⟨Z2162,(R Z6358 u89 89),Z2162,Z2162⟩,⟨Z3094,Z7459,Z3094,Z3094⟩⟩,⟨⟨Z374,Z4942,Z374,Z374⟩,⟨(R u96 Z1556 96),Z5494,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z6672 u61 61),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3372,(R Z7764 u55 55),Z3372,Z3372⟩⟩,⟨⟨Z665,Z5057,Z665,Z665⟩,⟨(R Z1761 u114 114),Z5672,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2456 48),(R (R Z6870 u55 55) u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3620⟩,⟨⟨Z1005,Z5172,Z1005,Z1005⟩,⟨Z1972,(R Z5992 u68 68),Z1972,Z1972⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7198 u55 55),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u75 Z1405 75),Z5398,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2187,(R Z6525 u89 89),Z2187,Z2187⟩,⟨(R Z3155 u117 117),(R Z7515 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z459,Z4979,Z459,Z459⟩,⟨(R u96 Z1600 96),Z5570,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2342,(R Z6742 u68 68),Z2342,Z2342⟩,⟨Z3439,(R (R Z7804 u37 37) u55 55),Z3439,Z3439⟩⟩,⟨⟨Z697,Z5078,Z697,Z697⟩,⟨Z1821,Z5724,Z1821,Z1821⟩,⟨(R u112 Z2476 112),(R (R Z7033 u55 55) u61 61),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3684⟩,⟨⟨Z1133,Z5214,Z1133,Z1133⟩,⟨Z2020,Z6048,Z2020,Z2020⟩,⟨Z2946,(R (R Z7247 u61 61) u89 89),Z2946,Z2946⟩,Z3886⟩⟩,⟨⟨⟨Z286,Z4849,Z286,Z286⟩,⟨(R u96 Z1451 96),Z5440,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2230 75),(R Z6570 u37 37),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3203,Z7549,Z3203,Z3203⟩⟩,⟨⟨Z511,Z5000,Z511,Z511⟩,⟨(R u32 Z1638 32),Z5607,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),(R Z6796 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3493⟩,⟨⟨(R Z749 u11 11),Z5110,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1866 u68 68),Z5772,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2647,(R Z7091 u55 55),Z2647,Z2647⟩,Z3758⟩,⟨⟨(R Z1198 u85 85),Z5261,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2058 112),Z6160,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),(R (R Z7271 u37 37) u61 61),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4220⟩⟩,⟨⟨⟨Z320,Z4911,Z320,Z320⟩,⟨(R (R Z1518 u85 85) u89 89),Z5466,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z6616 u37 37) u55 55),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7710 u37 37) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z590 u11 11),Z5022,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1656 96),Z5641,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R Z6842 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3560⟩,⟨⟨Z894,Z5138,Z894,Z894⟩,⟨(R Z1946 u37 37),Z5852,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u118 Z2780 118),Z7143,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3831⟩,⟨⟨(R u96 Z1242 96),Z5306,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2115,Z6226,Z2115,Z2115⟩,⟨Z3037,Z7408,Z3037,Z3037⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4476,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5321,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2133,Z6314,Z2133,Z2133⟩,⟨(R Z3051 u115 115),(R (R Z7440 u55 55) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z346,Z4916,Z346,Z346⟩,⟨(R u32 Z1523 32),Z5472,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),(R (R Z6626 u37 37) u61 61),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7733 u37 37),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),(R (R Z6852 u55 55) u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3575⟩,⟨⟨Z921,Z5144,Z921,Z921⟩,⟨Z1955,Z5879,Z1955,Z1955⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7149 u37 37),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3852⟩⟩,⟨⟨⟨(R (R (R u3 Z113 3) u11 11) u19 19),Z4733,(R (R (R u3 Z113 3) u11 11) u19 19),(R (R (R u3 Z113 3) u11 11) u19 19)⟩,⟨(R Z1354 u89 89),Z5368,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2176,Z6373,Z2176,Z2176⟩,⟨Z3104,(R Z7465 u37 37),Z3104,Z3104⟩⟩,⟨⟨Z382,Z4954,Z382,Z382⟩,⟨(R u96 Z1561 96),Z5502,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,Z6702,Z2330,Z2330⟩,⟨Z3395,(R Z7773 u37 37),Z3395,Z3395⟩⟩,⟨⟨Z670,Z5064,Z670,Z670⟩,⟨(R u3 Z1772 3),Z5687,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2462 48),Z6892,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3641⟩,⟨⟨(R u83 Z1019 83),Z5181,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z2004,(R (R Z5998 u37 37) u68 68),Z2004,Z2004⟩,⟨(R u118 Z2870 118),(R Z7211 u55 55),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3875⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4803,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1419 32),Z5418,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,(R Z6540 u37 37),Z2203,Z2203⟩,⟨(R (R Z3180 u54 54) u61 61),Z7528,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4985,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1605 96),Z5588,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2347,(R Z6749 u68 68),Z2347,Z2347⟩,⟨Z3454,(R Z7815 u37 37),Z3454,Z3454⟩⟩,⟨⟨Z707,Z5089,Z707,Z707⟩,⟨Z1834,Z5737,Z1834,Z1834⟩,⟨(R u112 Z2481 112),Z7046,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3704⟩,⟨⟨(R u118 Z1140 118),Z5230,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2027,(R Z6098 u61 61),Z2027,Z2027⟩,⟨(R (R Z2970 u50 50) u57 57),Z7255,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4132⟩⟩,⟨⟨⟨Z294,Z4865,Z294,Z294⟩,⟨Z1466,Z5447,Z1466,Z1466⟩,⟨(R u75 Z2235 75),(R Z6588 u55 55),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7690 u89 89),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R u75 Z551 75),Z5006,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1645 96),Z5616,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),(R (R Z6802 u55 55) u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3522⟩,⟨⟨Z774,Z5120,Z774,Z774⟩,⟨Z1899,Z5796,Z1899,Z1899⟩,⟨Z2671,(R Z7125 u89 89),Z2671,Z2671⟩,Z3763⟩,⟨⟨(R u32 Z1212 32),Z5266,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),(R Z6190 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,Z7281,Z3006,Z3006⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1315,Z5342,Z1315,Z1315⟩,⟨Z2144,Z6322,Z2144,Z2144⟩,⟨Z3077,Z7444,Z3077,Z3077⟩⟩,⟨⟨(R Z351 u67 67),Z4926,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1533 32),Z5480,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),(R Z6640 u55 55),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,(R Z7740 u61 61),Z3326,Z3326⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5041,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5658,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6856 u37 37) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3613⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5152,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u118 Z1960 118),(R Z5958 u68 68),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2833,Z7155,Z2833,Z2833⟩,Z3857⟩⟩,⟨⟨⟨(R u3 Z149 3),Z4751,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨Z2180,(R Z6494 u89 89),Z2180,Z2180⟩,⟨Z3138,(R Z7475 u55 55),Z3138,Z3138⟩⟩,⟨⟨(R Z405 u68 68),Z4960,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1577 32),Z5516,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2334,(R (R Z6727 u55 55) u68 68),Z2334,Z2334⟩,⟨Z3418,(R Z7781 u61 61),Z3418,Z3418⟩⟩,⟨⟨Z678,Z5069,Z678,Z678⟩,⟨(R Z1812 u115 115),Z5701,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2468 48),(R Z6983 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3658⟩,⟨⟨(R u21 Z1044 21),Z5185,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2010,(R (R Z6014 u55 55) u68 68),Z2010,Z2010⟩,⟨(R u113 Z2921 113),(R Z7238 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3879⟩⟩,⟨⟨⟨Z263,Z4810,Z263,Z263⟩,⟨(R u32 Z1430 32),Z5433,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2214 u11 11),Z6548,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3190,Z7536,Z3190,Z3190⟩⟩,⟨⟨Z497,Z4991,Z497,Z497⟩,⟨(R u32 Z1627 32),Z5596,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),(R (R Z6760 u55 55) u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,(R Z7827 u55 55),Z3460,Z3460⟩⟩,⟨⟨Z723,Z5093,Z723,Z723⟩,⟨Z1845,Z5744,Z1845,Z1845⟩,⟨(R u112 Z2485 112),(R Z7074 u37 37),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3713⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z5242,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R u48 Z2035 48),(R Z6126 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2978,Z7262,Z2978,Z2978⟩,Z4160⟩⟩,⟨⟨⟨Z298,Z4887,Z298,Z298⟩,⟨Z1502,Z5454,Z1502,Z1502⟩,⟨(R u48 Z2247 48),Z6596,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3250,(R Z7699 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5012,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1649 96),Z5626,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R (R Z6832 u68 68) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3531⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5126,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1919,Z5810,Z1919,Z1919⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7129 u37 37),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3799⟩,⟨⟨(R u32 Z1221 32),Z5280,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R Z6202 u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7290,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,Z5347,Z1327,Z1327⟩,⟨Z2157,Z6342,Z2157,Z2157⟩,⟨Z3086,Z7455,Z3086,Z3086⟩⟩,⟨⟨Z359,Z4937,Z359,Z359⟩,⟨(R u96 Z1547 96),Z5490,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,(R Z6660 u55 55),Z2295,Z2295⟩,⟨Z3337,(R Z7750 u55 55),Z3337,Z3337⟩⟩,⟨⟨Z658,Z5049,Z658,Z658⟩,⟨Z1751,Z5667,Z1751,Z1751⟩,⟨(R u112 Z2435 112),(R (R Z6861 u37 37) u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3617⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5160,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1968,(R Z5974 u68 68),Z1968,Z1968⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7191 u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3861⟩⟩,⟨⟨⟨Z160,Z4761,Z160,Z160⟩,⟨(R u83 Z1395 83),Z5385,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2184,(R Z6506 u89 89),Z2184,Z2184⟩,⟨Z3150,(R Z7512 u89 89),Z3150,Z3150⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4973,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1581 32),Z5554,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2339,(R Z6738 u68 68),Z2339,Z2339⟩,⟨Z3434,(R (R Z7799 u37 37) u55 55),Z3434,Z3434⟩⟩,⟨⟨Z693,Z5073,Z693,Z693⟩,⟨Z1818,Z5716,Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R (R Z7012 u37 37) u55 55),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3677⟩,⟨⟨Z1095,Z5208,Z1095,Z1095⟩,⟨Z2017,Z6030,Z2017,Z2017⟩,⟨(R u113 Z2933 113),(R Z7242 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3883⟩⟩,⟨⟨⟨Z277,Z4833,Z277,Z277⟩,⟨(R u96 Z1445 96),Z5437,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2225 75),Z6561,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3194,(R Z7543 u37 37),Z3194,Z3194⟩⟩,⟨⟨Z508,Z4995,Z508,Z508⟩,⟨(R u32 Z1633 32),Z5602,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),(R (R Z6785 u37 37) u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,(R (R Z7851 u55 55) u61 61),Z3465,Z3465⟩⟩,⟨⟨Z740,Z5100,Z740,Z740⟩,⟨Z1856,Z5769,Z1856,Z1856⟩,⟨Z2628,Z7086,Z2628,Z2628⟩,Z3733⟩,⟨⟨(R u83 Z1191 83),Z5258,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2047 48),Z6142,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,(R (R Z7268 u37 37) u55 55),Z2988,Z2988⟩,Z4184⟩⟩,⟨⟨⟨Z308,Z4906,Z308,Z308⟩,⟨(R Z1515 u89 89),Z5460,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2254 48),(R Z6604 u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3260,(R (R Z7705 u37 37) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R Z586 u11 11),Z5019,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1653 96),Z5636,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R (R Z6837 u68 68) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3553⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5131,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1924,Z5841,Z1924,Z1924⟩,⟨(R u118 Z2774 118),Z7139,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3827⟩,⟨⟨(R u96 Z1236 96),Z5303,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6210,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3031,Z7404,Z3031,Z3031⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z4688,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1348,Z5354,Z1348,Z1348⟩,⟨Z2164,(R Z6359 u89 89),Z2164,Z2164⟩,⟨Z3099,(R Z7460 u61 61),Z3099,Z3099⟩⟩,⟨⟨Z375,Z4945,Z375,Z375⟩,⟨(R u96 Z1557 96),Z5497,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,(R Z6692 u55 55),Z2326,Z2326⟩,⟨Z3378,(R (R Z7765 u55 55) u61 61),Z3378,Z3378⟩⟩,⟨⟨Z666,Z5058,Z666,Z666⟩,⟨(R Z1762 u114 114),Z5673,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2457 48),(R (R Z6878 u55 55) u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3632⟩,⟨⟨(R Z1014 u19 19),Z5173,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1977,(R Z5993 u68 68),Z1977,Z1977⟩,⟨(R Z2865 u55 55),Z7205,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4779,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u83 (R u75 Z1406 75) 83),Z5402,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨Z2188,(R (R Z6530 u61 61) u89 89),Z2188,Z2188⟩,⟨(R Z3156 u117 117),(R Z7519 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z471,Z4980,Z471,Z471⟩,⟨(R u96 Z1601 96),Z5571,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2343,(R (R Z6744 u55 55) u68 68),Z2343,Z2343⟩,⟨Z3445,(R Z7805 u37 37),Z3445,Z3445⟩⟩,⟨⟨Z702,Z5079,Z702,Z702⟩,⟨Z1822,Z5727,Z1822,Z1822⟩,⟨(R u112 Z2477 112),Z7039,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3697⟩,⟨⟨(R u118 Z1134 118),Z5217,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2021,(R Z6058 u89 89),Z2021,Z2021⟩,⟨Z2958,Z7248,Z2958,Z2958⟩,Z4020⟩⟩,⟨⟨⟨Z288,Z4854,Z288,Z288⟩,⟨(R u96 Z1452 96),Z5441,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2231 75),(R Z6572 u37 37),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u118 Z3204 118),Z7550,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u75 Z539 75),Z5001,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1640 32),Z5610,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2375 112),(R Z6797 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3495⟩,⟨⟨(R u75 Z761 75),Z5115,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1867 u68 68),Z5773,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7094 u61 61),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3759⟩,⟨⟨(R u32 Z1203 32),Z5262,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),(R Z6168 u61 61),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2997 u114 114),Z7272,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4224⟩⟩,⟨⟨⟨Z328,Z4912,Z328,Z328⟩,⟨Z1519,Z5467,Z1519,Z1519⟩,⟨(R u48 Z2261 48),(R Z6618 u37 37),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7711 u37 37) u61 61) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z591,Z5028,Z591,Z591⟩,⟨(R u96 Z1658 96),Z5642,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),(R (R Z6844 u55 55) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3561⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5139,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5855,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7144 u61 61),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3832⟩,⟨⟨(R u96 Z1244 96),Z5314,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2116,(R Z6230 u61 61),Z2116,Z2116⟩,⟨Z3044,Z7409,Z3044,Z3044⟩,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4480,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5323,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2134,Z6315,Z2134,Z2134⟩,⟨Z3052,(R Z7441 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R Z347 u67 67),Z4919,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1530 32),Z5474,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),(R (R Z6628 u37 37) u61 61),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7735,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z622,Z5037,Z622,Z622⟩,⟨Z1712,Z5654,Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R Z6853 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3579⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5145,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u118 Z1956 118),Z5943,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2821,(R Z7150 u37 37),Z2821,Z2821⟩,Z3854⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4741,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R Z1355 u89 89),Z5375,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2177,(R Z6388 u55 55),Z2177,Z2177⟩,⟨Z3132,(R Z7466 u37 37),Z3132,Z3132⟩⟩,⟨⟨(R Z401 u68 68),Z4956,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u32 Z1573 32),Z5503,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,(R Z6713 u68 68),Z2331,Z2331⟩,⟨Z3397,(R Z7774 u37 37),Z3397,Z3397⟩⟩,⟨⟨Z671,Z5065,Z671,Z671⟩,⟨(R u3 Z1774 3),Z5692,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2464 48),(R Z6893 u37 37),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3644⟩,⟨⟨(R u83 Z1022 83),Z5182,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z2006,(R (R Z6000 u37 37) u68 68),Z2006,Z2006⟩,⟨(R u118 Z2878 118),Z7212,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3876⟩⟩,⟨⟨⟨Z247,Z4807,Z247,Z247⟩,⟨(R u32 Z1420 32),Z5423,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2206,Z6541,Z2206,Z2206⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7531 u37 37),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4986,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1606 96),Z5589,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,(R Z6754 u68 68),Z2348,Z2348⟩,⟨Z3455,(R (R Z7816 u37 37) u61 61),Z3455,Z3455⟩⟩,⟨⟨Z718,Z5090,Z718,Z718⟩,⟨Z1840,Z5738,Z1840,Z1840⟩,⟨(R u112 Z2482 112),Z7050,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3706⟩,⟨⟨(R u118 Z1141 118),Z5236,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2028,Z6102,Z2028,Z2028⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7256 u61 61),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4148⟩⟩,⟨⟨⟨Z295,Z4866,Z295,Z295⟩,⟨(R u21 Z1480 21),Z5448,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2236,Z6590,Z2236,Z2236⟩,⟨(R Z3236 u55 55),(R Z7691 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u75 Z557 75),Z5007,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1646 96),Z5618,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R (R Z6829 u68 68) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3524⟩,⟨⟨Z777,Z5121,Z777,Z777⟩,⟨Z1901,Z5797,Z1901,Z1901⟩,⟨Z2672,(R Z7126 u89 89),Z2672,Z2672⟩,Z3764⟩,⟨⟨(R u32 Z1215 32),Z5267,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z6193,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R Z7282 u61 61),Z3009,Z3009⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4564,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1316,Z5343,Z1316,Z1316⟩,⟨Z2145,Z6324,Z2145,Z2145⟩,⟨Z3078,(R Z7445 u37 37),Z3078,Z3078⟩⟩,⟨⟨(R Z352 u67 67),Z4927,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1534 32),Z5483,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z6641,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3328,(R (R Z7744 u37 37) u55 55),Z3328,Z3328⟩⟩,⟨⟨Z647,Z5042,Z647,Z647⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5663,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R (R Z6857 u37 37) u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3614⟩,⟨⟨(R u83 Z967 83),Z5156,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u118 Z1962 118),(R Z5962 u68 68),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7159 u55 55),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4755,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R Z1383 u11 11),Z5382,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2181,(R Z6498 u89 89),Z2181,Z2181⟩,⟨Z3141,(R Z7483 u55 55),Z3141,Z3141⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4961,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u32 Z1578 32),Z5519,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,(R Z6733 u68 68),Z2335,Z2335⟩,⟨Z3420,(R Z7786 u61 61),Z3420,Z3420⟩⟩,⟨⟨Z679,Z5070,Z679,Z679⟩,⟨(R (R Z1814 u67 67) u115 115),Z5707,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2469 48),Z6992,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3660⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5186,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z2014,(R (R Z6016 u55 55) u68 68),Z2014,Z2014⟩,⟨(R u113 Z2924 113),(R Z7239 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3880⟩⟩,⟨⟨⟨Z267,Z4816,Z267,Z267⟩,⟨(R u32 Z1432 32),Z5434,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2217,(R Z6556 u55 55),Z2217,Z2217⟩,⟨Z3191,(R Z7538 u61 61),Z3191,Z3191⟩⟩,⟨⟨Z500,Z4992,Z500,Z500⟩,⟨(R u32 Z1628 32),Z5597,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),(R Z6761 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3462,(R (R Z7829 u55 55) u61 61),Z3462,Z3462⟩⟩,⟨⟨Z724,Z5095,Z724,Z724⟩,⟨Z1846,Z5745,Z1846,Z1846⟩,⟨(R u112 Z2487 112),Z7076,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3715⟩,⟨⟨(R u83 Z1180 83),Z5247,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2039 48),Z6134,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2982,(R Z7264 u61 61),Z2982,Z2982⟩,Z4164⟩⟩,⟨⟨⟨Z299,Z4888,Z299,Z299⟩,⟨Z1508,Z5455,Z1508,Z1508⟩,⟨(R u48 Z2248 48),(R Z6598 u61 61),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3252,(R (R Z7701 u55 55) u89 89),Z3252,Z3252⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5014,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1650 96),Z5631,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R (R Z6833 u68 68) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3533⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5127,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1920 u117 117),Z5826,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7133 u55 55),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3800⟩,⟨⟨(R u96 Z1229 96),Z5293,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,Z6205,Z2083,Z2083⟩,⟨Z3026,(R Z7400 u89 89),Z3026,Z3026⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1328,Z5351,Z1328,Z1328⟩,⟨Z2158,(R Z6346 u61 61),Z2158,Z2158⟩,⟨Z3088,(R Z7457 u55 55),Z3088,Z3088⟩⟩,⟨⟨Z365,Z4939,Z365,Z365⟩,⟨(R u96 Z1548 96),Z5492,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2317 u37 37),Z6664,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3339,(R Z7755 u55 55),Z3339,Z3339⟩⟩,⟨⟨Z659,Z5050,Z659,Z659⟩,⟨(R Z1759 u114 114),Z5670,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2436 112),(R (R (R Z6862 u37 37) u61 61) u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3618⟩,⟨⟨Z989,Z5164,Z989,Z989⟩,⟨(R u118 Z1969 118),(R (R Z5986 u68 68) u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2840,Z7193,Z2840,Z2840⟩,Z3862⟩⟩,⟨⟨⟨Z161,Z4763,Z161,Z161⟩,⟨(R u83 (R u75 Z1403 75) 83),Z5389,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨Z2185,(R (R Z6520 u55 55) u89 89),Z2185,Z2185⟩,⟨(R Z3152 u117 117),(R Z7513 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4974,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1582 32),Z5566,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2340,(R (R Z6740 u37 37) u68 68),Z2340,Z2340⟩,⟨Z3436,(R Z7800 u37 37),Z3436,Z3436⟩⟩,⟨⟨Z694,Z5075,Z694,Z694⟩,⟨Z1819,Z5719,Z1819,Z1819⟩,⟨(R u112 Z2474 112),(R (R Z7015 u37 37) u61 61),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3679⟩,⟨⟨(R u21 Z1101 21),Z5209,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2018,Z6034,Z2018,Z2018⟩,⟨(R u113 Z2936 113),(R (R Z7244 u55 55) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3884⟩⟩,⟨⟨⟨Z283,Z4835,Z283,Z283⟩,⟨(R u96 Z1446 96),Z5438,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2226,Z6564,Z2226,Z2226⟩,⟨(R u118 Z3201 118),(R (R Z7545 u37 37) u61 61),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z509,Z4996,Z509,Z509⟩,⟨(R u32 Z1636 32),Z5603,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R (R Z6789 u55 55) u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3467⟩,⟨⟨(R Z747 u11 11),Z5101,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1858,Z5770,Z1858,Z1858⟩,⟨Z2645,(R Z7087 u37 37),Z2645,Z2645⟩,Z3735⟩,⟨⟨(R u83 Z1192 83),Z5259,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u48 Z2048 48),Z6144,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,(R Z7269 u37 37),Z2991,Z2991⟩,Z4212⟩⟩,⟨⟨⟨Z309,Z4908,Z309,Z309⟩,⟨(R Z1516 u85 85),Z5462,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2255 48),(R Z6606 u37 37),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3261,(R (R (R Z7708 u37 37) u55 55) u89 89),Z3261,Z3261⟩⟩,⟨⟨(R Z587 u11 11),Z5020,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u96 Z1654 96),Z5637,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z6839 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3555⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5133,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u118 Z2775 118),(R Z7141 u55 55),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3829⟩,⟨⟨(R u96 Z1238 96),Z5304,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6221,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3032,Z7405,Z3032,Z3032⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4704,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1350,Z5356,Z1350,Z1350⟩,⟨Z2167,Z6362,Z2167,Z2167⟩,⟨Z3100,(R Z7461 u37 37),Z3100,Z3100⟩⟩,⟨⟨Z377,Z4946,Z377,Z377⟩,⟨(R u96 Z1558 96),Z5498,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,(R Z6696 u55 55),Z2327,Z2327⟩,⟨Z3392,(R Z7769 u37 37),Z3392,Z3392⟩⟩,⟨⟨Z667,Z5060,Z667,Z667⟩,⟨(R Z1763 u114 114),Z5674,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2458 48),(R (R Z6879 u55 55) u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3633⟩,⟨⟨Z1015,Z5175,Z1015,Z1015⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z5994 u68 68),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R Z2866 u54 54),Z7206,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4789,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1413,Z5403,Z1413,Z1413⟩,⟨Z2189,Z6533,Z2189,Z2189⟩,⟨(R Z3157 u117 117),Z7522,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z472,Z4981,Z472,Z472⟩,⟨(R u96 Z1602 96),Z5575,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2344,(R Z6745 u68 68),Z2344,Z2344⟩,⟨Z3447,(R (R Z7807 u37 37) u61 61),Z3447,Z3447⟩⟩,⟨⟨Z703,Z5081,Z703,Z703⟩,⟨Z1824,Z5732,Z1824,Z1824⟩,⟨(R u112 Z2478 112),(R Z7042 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3699⟩,⟨⟨(R u118 Z1137 118),Z5224,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2022,Z6063,Z2022,Z2022⟩,⟨Z2959,(R Z7249 u37 37),Z2959,Z2959⟩,Z4028⟩⟩,⟨⟨⟨Z289,Z4860,Z289,Z289⟩,⟨(R u96 Z1456 96),Z5442,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,Z6574,Z2232,Z2232⟩,⟨Z3207,(R Z7561 u55 55),Z3207,Z3207⟩⟩,⟨⟨(R u75 Z544 75),Z5002,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1642 32),Z5611,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R (R Z6798 u37 37) u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3496⟩,⟨⟨(R u75 Z762 75),Z5116,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1868 u68 68),Z5776,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7119 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3760⟩,⟨⟨(R u32 Z1206 32),Z5263,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),Z6174,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2998 u114 114),(R Z7274 u55 55),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4228⟩⟩,⟨⟨⟨Z334,Z4913,Z334,Z334⟩,⟨(R u32 Z1520 32),Z5468,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),(R Z6620 u37 37),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7716 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 Z601 75),Z5030,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5645,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2408 48),(R (R Z6848 u37 37) u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3564⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5140,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1950 u54 54),Z5862,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7145 u37 37),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3842⟩,⟨⟨(R u96 Z1245 96),Z5315,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2121,Z6294,Z2121,Z2121⟩,⟨(R Z3046 u115 115),(R Z7435 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4516,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5326,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2135,(R Z6318 u37 37),Z2135,Z2135⟩,⟨Z3054,(R Z7442 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R Z348 u67 67),Z4920,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1531 32),Z5475,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z6632,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7737 u55 55),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z628,Z5039,Z628,Z628⟩,⟨Z1723,Z5656,Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R Z6854 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3591⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5146,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1957,(R Z5951 u61 61),Z1957,Z1957⟩,⟨Z2822,(R (R Z7151 u37 37) u61 61),Z2822,Z2822⟩,Z3855⟩⟩,⟨⟨⟨(R u3 Z147 3),Z4744,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R Z1356 u89 89),Z5376,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2178,Z6390,Z2178,Z2178⟩,⟨Z3134,(R (R Z7467 u37 37) u61 61),Z3134,Z3134⟩⟩,⟨⟨Z403,Z4957,Z403,Z403⟩,⟨(R u32 Z1575 32),Z5511,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2332,(R Z6722 u68 68),Z2332,Z2332⟩,⟨Z3399,(R (R Z7775 u37 37) u61 61),Z3399,Z3399⟩⟩,⟨⟨Z676,Z5066,Z676,Z676⟩,⟨(R (R Z1786 u33 33) u51 51),Z5693,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6897 u55 55),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3647⟩,⟨⟨(R u83 Z1024 83),Z5183,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2007,(R Z6002 u68 68),Z2007,Z2007⟩,⟨(R u118 Z2879 118),Z7213,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3877⟩⟩,⟨⟨⟨Z261,Z4808,Z261,Z261⟩,⟨(R u32 Z1424 32),Z5431,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2210,Z6543,Z2210,Z2210⟩,⟨(R Z3184 u54 54),Z7532,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z491,Z4989,Z491,Z491⟩,⟨(R u96 Z1607 96),Z5590,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),(R Z6755 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3456,(R Z7819 u55 55),Z3456,Z3456⟩⟩,⟨⟨Z720,Z5091,Z720,Z720⟩,⟨Z1843,Z5742,Z1843,Z1843⟩,⟨(R u112 Z2483 112),(R Z7052 u61 61),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3708⟩,⟨⟨(R Z1142 u85 85),Z5237,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨Z2973,(R Z7257 u37 37),Z2973,Z2973⟩,Z4152⟩⟩,⟨⟨⟨Z296,Z4867,Z296,Z296⟩,⟨(R u21 Z1483 21),Z5449,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨Z3248,(R (R Z7697 u37 37) u89 89),Z3248,Z3248⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5010,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1647 96),Z5619,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R (R Z6830 u68 68) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3525⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5122,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1912,Z5801,Z1912,Z1912⟩,⟨Z2673,(R (R Z7127 u61 61) u89 89),Z2673,Z2673⟩,Z3794⟩,⟨⟨(R u32 Z1218 32),Z5269,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z6194,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R Z7287 u55 55),Z3018,Z3018⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4584,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,Z5345,Z1317,Z1317⟩,⟨Z2146,(R Z6334 u55 55),Z2146,Z2146⟩,⟨Z3080,(R Z7449 u55 55),Z3080,Z3080⟩⟩,⟨⟨Z353,Z4930,Z353,Z353⟩,⟨(R u32 Z1535 32),Z5488,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z6642,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,(R Z7745 u37 37),Z3333,Z3333⟩⟩,⟨⟨Z648,Z5045,Z648,Z648⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5665,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R (R (R Z6859 u37 37) u55 55) u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3615⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5158,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u118 Z1966 118),(R Z5963 u68 68),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7167 u55 55),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3859⟩⟩,⟨⟨⟨Z158,Z4757,Z158,Z158⟩,⟨(R (R Z1385 u11 11) u19 19),Z5383,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2182,(R (R Z6502 u37 37) u89 89),Z2182,Z2182⟩,⟨Z3143,(R Z7484 u55 55),Z3143,Z3143⟩⟩,⟨⟨(R u65 Z437 65),Z4964,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1579 32),Z5537,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2337,(R Z6734 u68 68),Z2337,Z2337⟩,⟨Z3432,(R Z7791 u55 55),Z3432,Z3432⟩⟩,⟨⟨Z680,Z5071,Z680,Z680⟩,⟨(R (R Z1815 u67 67) u115 115),Z5711,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2471 48),(R Z6997 u55 55),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3672⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5197,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z2015,(R Z6018 u68 68),Z2015,Z2015⟩,⟨(R u113 Z2927 113),(R (R Z7240 u37 37) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4828,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1440 96),Z5435,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2219 75),Z6557,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u118 Z3192 118),(R Z7539 u37 37),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z506,Z4993,Z506,Z506⟩,⟨(R u32 Z1629 32),Z5598,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2359 48),(R (R Z6782 u68 68) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3463,(R (R Z7839 u55 55) u61 61),Z3463,Z3463⟩⟩,⟨⟨Z738,Z5096,Z738,Z738⟩,⟨Z1847,Z5746,Z1847,Z1847⟩,⟨(R u113 Z2518 113),(R Z7078 u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3716⟩,⟨⟨(R u83 Z1181 83),Z5249,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u48 Z2041 48),(R Z6138 u37 37),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2984,(R Z7265 u37 37),Z2984,Z2984⟩,Z4168⟩⟩,⟨⟨⟨Z300,Z4904,Z300,Z300⟩,⟨(R (R Z1513 u85 85) u89 89),Z5458,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6600 u61 61),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3253,(R Z7702 u89 89),Z3253,Z3253⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5015,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u96 Z1651 96),Z5632,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,(R (R (R Z6835 u55 55) u68 68) u89 89),Z2401,Z2401⟩,Z3536⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5128,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1922 u117 117),Z5837,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7137 u37 37),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3823⟩,⟨⟨(R u96 Z1232 96),Z5297,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,Z6206,Z2084,Z2084⟩,⟨Z3028,Z7402,Z3028,Z3028⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1333,Z5352,Z1333,Z1333⟩,⟨Z2159,(R Z6357 u89 89),Z2159,Z2159⟩,⟨Z3092,Z7458,Z3092,Z3092⟩⟩,⟨⟨Z366,Z4940,Z366,Z366⟩,⟨(R u96 Z1549 96),Z5493,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2318 u61 61),Z6668,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3340,(R Z7763 u55 55),Z3340,Z3340⟩⟩,⟨⟨Z660,Z5056,Z660,Z660⟩,⟨Z1760,Z5671,Z1760,Z1760⟩,⟨(R u112 Z2437 112),(R (R Z6865 u55 55) u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3619⟩,⟨⟨Z1002,Z5167,Z1002,Z1002⟩,⟨(R u118 Z1970 118),(R Z5990 u68 68),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z7194 u37 37),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1404 83),Z5397,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2186,(R Z6522 u89 89),Z2186,Z2186⟩,⟨(R Z3153 u117 117),(R (R Z7514 u37 37) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u65 Z450 65),Z4977,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1599 96),Z5567,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2341,(R Z6741 u68 68),Z2341,Z2341⟩,⟨Z3437,(R (R Z7802 u37 37) u61 61),Z3437,Z3437⟩⟩,⟨⟨Z695,Z5077,Z695,Z695⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨(R u112 Z2475 112),(R Z7018 u55 55),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3680⟩,⟨⟨(R Z1121 u54 54),Z5211,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2019,Z6046,Z2019,Z2019⟩,⟨(R Z2942 u89 89),(R Z7245 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3885⟩⟩,⟨⟨⟨Z284,Z4840,Z284,Z284⟩,⟨(R u96 Z1450 96),Z5439,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2228 75),(R Z6568 u61 61),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u118 Z3202 118),(R Z7548 u55 55),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z510,Z4997,Z510,Z510⟩,⟨(R u32 Z1637 32),Z5606,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),(R (R Z6792 u61 61) u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3488⟩,⟨⟨Z748,Z5105,Z748,Z748⟩,⟨Z1865,Z5771,Z1865,Z1865⟩,⟨Z2646,Z7088,Z2646,Z2646⟩,Z3756⟩,⟨⟨(R u83 Z1193 83),Z5260,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u48 Z2050 48),Z6158,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),(R Z7270 u37 37),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4216⟩⟩,⟨⟨⟨Z310,Z4910,Z310,Z310⟩,⟨(R (R Z1517 u85 85) u89 89),Z5463,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R Z6608 u37 37),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3262,(R (R Z7709 u37 37) u89 89),Z3262,Z3262⟩⟩,⟨⟨(R Z588 u11 11),Z5021,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1655 96),Z5638,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R (R Z6840 u37 37) u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3559⟩,⟨⟨Z883,Z5137,Z883,Z883⟩,⟨Z1942,Z5846,Z1942,Z1942⟩,⟨(R u118 Z2776 118),Z7142,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3830⟩,⟨⟨(R u96 Z1241 96),Z5305,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z6222,Z2110,Z2110⟩,⟨Z3035,(R Z7407 u55 55),Z3035,Z3035⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4708,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1351,Z5357,Z1351,Z1351⟩,⟨Z2169,(R Z6370 u37 37),Z2169,Z2169⟩,⟨Z3101,(R Z7462 u37 37),Z3101,Z3101⟩⟩,⟨⟨Z378,Z4951,Z378,Z378⟩,⟨(R u96 Z1559 96),Z5499,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2328,(R (R Z6700 u55 55) u61 61),Z2328,Z2328⟩,⟨Z3393,(R Z7770 u37 37),Z3393,Z3393⟩⟩,⟨⟨Z668,Z5062,Z668,Z668⟩,⟨Z1765,Z5679,Z1765,Z1765⟩,⟨(R u48 Z2459 48),(R (R (R Z6880 u55 55) u61 61) u68 68),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3637⟩,⟨⟨(R u83 Z1016 83),Z5176,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R Z1999 u37 37),(R Z5995 u68 68),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u118 Z2867 118),(R Z7207 u37 37),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1414 32),Z5407,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2192,Z6535,Z2192,Z2192⟩,⟨Z3158,Z7524,Z3158,Z3158⟩⟩,⟨⟨Z475,Z4982,Z475,Z475⟩,⟨(R u96 Z1603 96),Z5579,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2345,(R Z6746 u68 68),Z2345,Z2345⟩,⟨Z3451,(R (R Z7812 u37 37) u55 55),Z3451,Z3451⟩⟩,⟨⟨Z705,Z5082,Z705,Z705⟩,⟨Z1828,Z5733,Z1828,Z1828⟩,⟨(R u112 Z2479 112),Z7044,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3701⟩,⟨⟨Z1138,Z5225,Z1138,Z1138⟩,⟨Z2024,Z6074,Z2024,Z2024⟩,⟨Z2965,Z7251,Z2965,Z2965⟩,Z4044⟩⟩,⟨⟨⟨Z292,Z4861,Z292,Z292⟩,⟨(R u96 Z1457 96),Z5444,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2233 75),Z6576,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3211,(R (R Z7563 u55 55) u61 61),Z3211,Z3211⟩⟩,⟨⟨(R u75 Z545 75),Z5003,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1643 96),Z5612,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),(R Z6799 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3515⟩,⟨⟨(R u75 Z763 75),Z5117,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R Z1869 u68 68),Z5777,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7120 u37 37) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3761⟩,⟨⟨(R u32 Z1209 32),Z5264,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),Z6175,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,Z7275,Z2999,Z2999⟩,Z4236⟩⟩,⟨⟨⟨Z335,Z4914,Z335,Z335⟩,⟨(R u32 Z1521 32),Z5469,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R Z6622 u37 37),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7728 u55 55) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z617 u68 68),Z5034,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5646,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),(R Z6849 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3566⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5141,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1951,Z5868,Z1951,Z1951⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7146 u37 37),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3847⟩,⟨⟨(R u96 Z1247 96),Z5318,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2128,(R Z6306 u89 89),Z2128,Z2128⟩,⟨(R Z3047 u115 115),(R (R Z7436 u37 37) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24104 ok24104)
