import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s23109 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1080949679992627228) (lf 548875) (lf 548875)) (node (lf 16174686353) (lf 9372026952319524274228) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 7231925392399170682888) (lf 1761367) (lf 1761367)) (lf 114852675792886373586534460)) (node (node (lf 13892968591) (lf 1135024762163740739) (lf 13892968591) (lf 13892968591)) (node (lf 8254890043) (lf 747686057956655112) (lf 8254890043) (lf 8254890043)) (node (lf 8389369947) (lf 135249326424076) (lf 8389369947) (lf 8389369947)) (lf 3178773)) (node (node (lf 15944730714125) (lf 7822194192156302082076) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 88520753250326) (lf 1564849) (lf 1564849)) (node (lf 1621361844068098088) (lf 16509747220) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3293509)) (node (node (lf 100067236446375) (lf 9371765736944066543656) (lf 100067236446375) (lf 100067236446375)) (node (lf 990906280989769924) (lf 1157559257807093828) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727329169461) (lf 107763280150566) (lf 68727329169461) (lf 68727329169461)) (lf 3252619))) (node (node (node (lf 11342585993) (lf 774711499381112872) (lf 11342585993) (lf 11342585993)) (node (lf 93091568025198314593222676) (lf 8043735281518988918842) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108004270019068054) (lf 945830695786921992) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 140203773386943)) (node (node (lf 7674638256168252850316) (lf 7895909104260166680592) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126003273486450842) (lf 1157516373094875148) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 84671925010446) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 34636696870935) (lf 7896044218846057807900) (lf 34636696870935) (lf 34636696870935)) (node (lf 680003) (lf 141297579819034) (lf 680003) (lf 680003)) (node (lf 1639378441600868428) (lf 115458787917846) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3277139)) (node (node (lf 8560118009301034107016) (lf 9297996777246626889772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1071978771065200782) (lf 17248927854) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 66528440148023) (lf 11946262578) (lf 66528440148023) (lf 66528440148023)) (lf 3473789))) (node (node (node (lf 614411) (lf 981880382318731310) (lf 614411) (lf 614411)) (node (lf 65424633258007) (lf 9150666036628746534988) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384921) (lf 9395404812) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 1252030385236410391) (lf 7600959357463881646096) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685058205) (lf 747686058359308302) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 127552879132686) (lf 17114587351) (lf 17114587351)) (lf 3522857)) (node (node (lf 8191075032088930599054) (lf 8043537107742221467678) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035269) (lf 11141390374) (lf 128107132035269) (lf 128107132035269)) (node (lf 139654084812974) (lf 9076545766473557393434) (lf 139654084812974) (lf 139654084812974)) (lf 3473761)) (node (node (lf 103915460010125) (lf 9371765740242601426990) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 1126027460996972648) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393785) (lf 1098986069003436100) (lf 66528440393785) (lf 66528440393785)) (lf 837748700024881168))) (node (node (node (lf 112161730035853) (lf 1135009369000796218) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639543) (lf 9298239996915272777818) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 6567779557548658819084) (lf 121510733439179) (lf 121510733439179)) (lf 3178761)) (node (node (lf 32437673631771) (lf 9371765728147973521432) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 141297579147284) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 10334978068) (lf 1810649) (lf 1810649)) (lf 3309875)) (node (node (lf 160531650773029) (lf 9150422816960100646942) (lf 160531650773029) (lf 160531650773029)) (node (lf 13826097355) (lf 1157552659529269298) (lf 13826097355) (lf 13826097355)) (node (lf 1153054011328954544) (lf 91270471270436) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3260781)) (node (node (lf 3288719401) (lf 9298239972726016966702) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 76974940848136) (lf 1744981) (lf 1744981)) (node (lf 1702429936701104218) (lf 137453047332946) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 927825091357073432)))) (node (node (node (node (lf 1368201) (lf 774706001822973982) (lf 1368201) (lf 1368201)) (node (lf 168229171789875) (lf 9371864823832450269238) (lf 168229171789875) (lf 168229171789875)) (node (lf 12618104422856315822162) (lf 107761266884616) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2089087)) (node (node (lf 9346855575561) (lf 1135039055815114819) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341787) (lf 945844441561317384) (lf 4228341787) (lf 4228341787)) (node (lf 6241755165) (lf 945832894810177548) (lf 6241755165) (lf 6241755165)) (lf 3162391)) (node (node (lf 51129237069837) (lf 7895990175650529263644) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548465) (lf 1098966829831716886) (lf 1548465) (lf 1548465)) (node (lf 136905372803241) (lf 84672461881366) (lf 136905372803241) (lf 136905372803241)) (lf 3457353)) (node (node (lf 57727112241161) (lf 9372026945722454507560) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556239) (lf 13557309514) (lf 61028197556239) (lf 61028197556239)) (node (lf 1675407238955171892) (lf 11140956198) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3424633))) (node (node (node (lf 13490266249) (lf 1116985074618228776) (lf 13490266249) (lf 13490266249)) (node (lf 134702591025317) (lf 9150566947541339553850) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 5682236762817187397644) (lf 5973401685) (lf 5973401685)) (lf 9445881518900173848766)) (node (node (lf 46731190542357) (lf 6862900443329807499280) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 909815644810723340) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 91268994875406) (lf 6376087583) (lf 6376087583)) (lf 3227941)) (node (node (lf 52231030431771) (lf 9297996768450533867548) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463588810818) (lf 1157522971775352868) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1957999) (lf 134150485868566) (lf 1957999) (lf 1957999)) (lf 3424597)) (node (node (lf 3959808011) (lf 9371873825534146887724) (lf 3959808011) (lf 3959808011)) (node (lf 5436465225) (lf 17248993398) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537855774774) (lf 909824988512075826) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3383707))) (node (node (node (lf 42333143965709) (lf 963870381587324982) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015642841255) (lf 9372081008709192351820) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 1125976880844013580) (lf 16711885001) (lf 16711885001)) (lf 3260675)) (node (node (lf 14429905047) (lf 9372026932528314974224) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 17248141326) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 135249460641806) (lf 17114587295) (lf 17114587295)) (lf 3260715)) (node (node (lf 1318945) (lf 7379481342685233922078) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 1157540564095877158) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974385) (lf 107762474844186) (lf 1974385) (lf 1974385)) (lf 3162467)) (node (node (lf 103365704188044) (lf 9371783754641110941742) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027399313) (lf 135250735710316) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445145505848) (lf 115462277578826) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 963849490866397200))) (node (node (node (lf 43432789811215) (lf 1117002666804314179) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 9372063014101892137072) (lf 3825541145) (lf 3825541145)) (node (lf 122610245066907) (lf 9002749775282748817420) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 50031738724379) (lf 9372026936926361485336) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 1318932) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 882803388063301652) (lf 1777873) (lf 1777873)) (lf 3359031)) (node (node (lf 11544101029) (lf 8043681222930297585694) (lf 11544101029) (lf 11544101029)) (node (lf 59928551710733) (lf 1157560356110778418) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007219) (lf 111061680865316) (lf 2007219) (lf 2007219)) (lf 3285391)) (node (node (lf 7583703085) (lf 9372080992216517935150) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158293) (lf 801715503818244104) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114816699) (lf 16375513196) (lf 17114816699) (lf 17114816699)) (lf 1143997876692082712)))) (node (node (node (node (lf 91269532598408) (lf 927828389891956766) (lf 91269532598408) (lf 91269532598408)) (node (lf 12550840499) (lf 9372062982216054931510) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415315) (lf 115457848393736) (lf 135804250415315) (lf 135804250415315)) (lf 69827243663423)) (node (node (lf 82208726765350394861289480) (lf 1144052852273938499) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 67623924949019) (lf 1125988426656464904) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980353243) (lf 9529622542) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 103914386186381) (lf 8043591149838238384156) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515681) (lf 882794047985975322) (lf 1515681) (lf 1515681)) (node (lf 136355549880488) (lf 91269531746326) (lf 136355549880488) (lf 136355549880488)) (lf 3342667)) (node (node (lf 101716168335525) (lf 9297942734051098345516) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967755) (lf 14094180434) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104933028053) (lf 107764085456946) (lf 139104933028053) (lf 139104933028053)) (lf 3539321))) (node (node (node (lf 900812294652559497) (lf 900814488306475052) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1098981675520925874) (lf 9372026955618059157562) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120901717) (lf 8559928838321111941132) (lf 8120901717) (lf 8120901717)) (lf 1056889)) (node (node (lf 1243039678521868309) (lf 8043492064049366286352) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094009373) (lf 141296640294924) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 107761669537806) (lf 8523604047) (lf 8523604047)) (lf 3162407)) (node (node (lf 86441664369572614550798350) (lf 9371864809538799108124) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13691846853) (lf 141298250907684) (lf 13691846853) (lf 13691846853)) (node (lf 69826438094895) (lf 9076843001849941131286) (lf 69826438094895) (lf 69826438094895)) (lf 3473751)) (node (node (lf 163831125229578) (lf 9298239971626505338924) (lf 163831125229578) (lf 163831125229578)) (node (lf 5436448785) (lf 141301337915474) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 127556503011396) (lf 140204444672183) (lf 140204444672183)) (lf 3506559))) (node (node (node (lf 9887797121271134789642) (lf 900822184887869498) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7010591510958326464662) (lf 9372026966613175435342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978075) (lf 8781325796003048243212) (lf 67626206978075) (lf 67626206978075)) (lf 3326211)) (node (node (lf 84628054252200188107210760) (lf 7526974227183351070744) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341883) (lf 88520216379406) (lf 8523341883) (lf 8523341883)) (node (lf 761945) (lf 9076842997451894620174) (lf 761945) (lf 761945)) (lf 3391789)) (node (node (lf 270353) (lf 6863008537417445982238) (lf 270353) (lf 270353)) (node (lf 8560262142083443753096) (lf 1157559255793827878) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722695761) (lf 127553684439066) (lf 62129722695761) (lf 62129722695761)) (lf 3309923)) (node (node (lf 7449468967) (lf 9298086850338686091310) (lf 7449468967) (lf 7449468967)) (node (lf 1522263958689046594) (lf 1157560360137310318) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445854497302812229816) (lf 134153975529546) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1134986279256612880))) (node (node (node (lf 9961593105863934074890) (lf 1080977167783411779) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639129) (lf 1319041) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 9002812825677532119052) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 102815008792731) (lf 7526983236581629083676) (lf 102815008792731) (lf 102815008792731)) (node (lf 516153) (lf 141303619682324) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 13153894420) (lf 1712289) (lf 1712289)) (lf 3408193)) (node (node (lf 30239724216359) (lf 8043735266125826129950) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114897932) (lf 13154394180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056403) (lf 130852890460196) (lf 2056403) (lf 2056403)) (lf 3482023)) (node (node (lf 11879702701) (lf 9371783757939645825076) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785989) (lf 82472499068936) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732084797) (lf 137454926381166) (lf 68727732084797) (lf 68727732084797)) (lf 810733699330375708)))) (node (node (node (node (lf 40134926016521) (lf 1080950779504255006) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412517) (lf 8043699252721969889338) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 134149546344456) (lf 135804116164759) (lf 135804116164759)) (lf 115457138711704186097745982)) (node (node (lf 82209907429036952849055752) (lf 7895891089861657165840) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 855787295844221082) (lf 1157509776025010188) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832803997) (lf 1107963581577723918) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 8117414157133615939724) (lf 9371765730346996776988) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105505) (lf 945844442769276954) (lf 2105505) (lf 2105505)) (node (lf 68727060930637) (lf 8781532967083465801750) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)) (node (node (lf 128105521160357) (lf 9297969755648862617644) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717199) (lf 17248878696) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135043461982617780) (lf 9224254840246463135794) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3277179))) (node (node (node (lf 1812062219) (lf 1116987273641484332) (lf 1812062219) (lf 1812062219)) (node (lf 1499191) (lf 9372026963314640552008) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 9224011624975863758860) (lf 8120901657) (lf 8120901657)) (lf 2105593)) (node (node (lf 30238650343447) (lf 7896026197850478526480) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 88520215658510) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 9076680867865308987406) (lf 14967070927) (lf 14967070927)) (lf 3309863)) (node (node (lf 122606218076311) (lf 9150566931048665137180) (lf 122606218076311) (lf 122606218076311)) (node (lf 57729259970569) (lf 801732003941990438) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735727) (lf 9224480004834669281302) (lf 140203907735727) (lf 140203907735727)) (lf 3318163)) (node (node (lf 7315234829) (lf 9297969756748374245422) (lf 7315234829) (lf 7315234829)) (node (lf 14027448525) (lf 141302814310504) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 135253084520516) (lf 140204310192311) (lf 140204310192311)) (lf 711647910458277904))) (node (node (node (lf 112711552966797) (lf 963872580610580538) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 9298239993616737894484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 84671790792716) (lf 50033349713947) (lf 50033349713947)) (lf 3482023)) (node (node (lf 972878685320454294) (lf 8043492068447412797464) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228243487) (lf 1107974028549603342) (lf 4228243487) (lf 4228243487)) (node (lf 1827033) (lf 10066509844) (lf 1827033) (lf 1827033)) (lf 3162419)) (node (node (lf 1319057) (lf 7600896314765679738910) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 1157532868319674418) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192074417) (lf 135250265948186) (lf 132507192074417) (lf 132507192074417)) (lf 3260777)) (node (node (lf 855780697969049742) (lf 9150548926545760272430) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430150867) (lf 1126035157578367094) (lf 14430150867) (lf 14430150867)) (node (lf 69827377979483) (lf 14093746258) (lf 69827377979483) (lf 69827377979483)) (lf 774702703288090648))) (node (node (node (lf 13892722831) (lf 1135023662652096579) (lf 13892722831) (lf 13892722831)) (node (lf 16711622837) (lf 137449759055994) (lf 16711622837) (lf 16711622837)) (node (lf 8191345281055680184474) (lf 115458116829196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440913)) (node (node (lf 981886983952629915) (lf 6862945485923151052828) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466993) (lf 10805755926) (lf 466993) (lf 466993)) (node (lf 66528037642313) (lf 15570108436) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 161631833538599) (lf 9298140884738121613342) (lf 161631833538599) (lf 161631833538599)) (node (lf 112713566560397) (lf 1157552660737228868) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 945846088949710884) (lf 2007157) (lf 2007157)) (lf 3228021)) (node (node (lf 11879686289) (lf 9150512901047276126260) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 84671522357256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329366077) (lf 927827290380328988))))) (node (node (node (node (node (lf 17314627594) (lf 1116978477548462108) (lf 17314627594) (lf 17314627594)) (node (lf 1466419) (lf 8043618185729653817398) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 97865662087176) (lf 48934106587159) (lf 48934106587159)) (lf 1153060609606975708)) (node (node (lf 113811198828687) (lf 1080983764853276739) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624059232283) (lf 882794046778015752) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369941) (lf 137448349712396) (lf 8389369941) (lf 8389369941)) (lf 3277077)) (node (node (lf 33537051025429) (lf 8043555121041219354652) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564833) (lf 141297311383574) (lf 1564833) (lf 1564833)) (node (lf 1621357445551554600) (lf 16778215444) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342661)) (node (node (lf 1384489) (lf 8043618178033072422952) (lf 1384489) (lf 1384489)) (node (lf 990906280989769868) (lf 1157560357318737988) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1675407239156768852) (lf 111061815083046) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3277175))) (node (node (node (lf 13490069641) (lf 837761894164414504) (lf 13490069641) (lf 13490069641)) (node (lf 101716973740197) (lf 9371900854828492554298) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568621101206) (lf 1071931485487726600) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 9445881521099734106334)) (node (node (lf 7674638256168252850312) (lf 8043483056850111528976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004372998078618) (lf 1157522970164740108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087639) (lf 7748326143371455447054) (lf 6376087639) (lf 6376087639)) (lf 3490079)) (node (node (lf 52228882915351) (lf 8043618171436002656284) (lf 52228882915351) (lf 52228882915351)) (node (lf 1613893) (lf 1157559254988521498) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868396) (lf 127553416003606) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3293523)) (node (node (lf 3959808045) (lf 9371783753541599313964) (lf 3959808045) (lf 3959808045)) (node (lf 1071978770998050958) (lf 16375881844) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826975031351) (lf 130853829984306) (lf 69826975031351) (lf 69826975031351)) (lf 3506557))) (node (node (node (lf 1155085) (lf 837768491234181172) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 9372026965513663807564) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 909804095509004300) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 1252047979033067543) (lf 7896125277042280857616) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091061) (lf 882794047180668942) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 9530343438) (lf 14967038111) (lf 14967038111)) (lf 3162411)) (node (node (lf 8191210140627843104918) (lf 6862963501421172195358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455598217) (lf 11141128230) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957436039342) (lf 7231925402294775332890) (lf 131957436039342) (lf 131957436039342)) (lf 3490145)) (node (node (lf 103365905588388) (lf 8043618181331607306286) (lf 103365905588388) (lf 103365905588388)) (node (lf 16174948557) (lf 1157562558757945448) (lf 16174948557) (lf 16174948557)) (node (lf 66528440295513) (lf 1126007667170312260) (lf 66528440295513) (lf 66528440295513)) (lf 900799095143686160))) (node (node (node (lf 918828892453732493) (lf 1144016568389754938) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639465) (lf 9372026973210245202010) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139083) (lf 90169349013516) (lf 138003542139083) (lf 138003542139083)) (lf 3211529)) (node (node (lf 50029859676187) (lf 8043618169236979400728) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 91270269943828) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 1071941381091704852) (lf 1810641) (lf 1810641)) (lf 3326259)) (node (node (lf 160532187643941) (lf 9297996769550045495326) (lf 160532187643941) (lf 160532187643941)) (node (lf 14631403723) (lf 141299190431794) (lf 14631403723) (lf 14631403723)) (node (lf 2023669) (lf 7231925407792333471780) (lf 2023669) (lf 2023669)) (lf 3309933)) (node (node (lf 3288719377) (lf 9372026949020989390894) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045651) (lf 78074452492296) (lf 64327672045651) (lf 64327672045651)) (node (lf 1702428837122097210) (lf 135255500439656) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1080947480969371672)))) (node (node (node (node (lf 1237135) (lf 783713201077731358) (lf 1237135) (lf 1237135)) (node (lf 168229171806259) (lf 9371900852629469298742) (lf 168229171806259) (lf 168229171806259)) (node (lf 12617996333166656897046) (lf 8781532959386884407304) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 69827243729007)) (node (node (lf 44531361898505) (lf 1144046255204073539) (lf 44531361898505) (lf 44531361898505)) (node (lf 67624193450011) (lf 1157552656710696968) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369885) (lf 9003083041655174840332) (lf 8389369885) (lf 8389369885)) (lf 3277079)) (node (node (lf 85837127663781805736280084) (lf 8043564128240474112028) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 1157560354231730198) (lf 1548449) (lf 1548449)) (node (lf 132506789159081) (lf 8781343815899115896854) (lf 132506789159081) (lf 132506789159081)) (lf 3539273)) (node (node (lf 57727112224777) (lf 9372080988917983051816) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879407095882) (lf 13557047370) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16712114357) (lf 134151559610406) (lf 16712114357) (lf 16712114357)) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 1134999473396146216) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702859460773) (lf 9298140900131284402234) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401673) (lf 6051171644292049518604) (lf 5973401673) (lf 5973401673)) (lf 2105473)) (node (node (lf 46732801155093) (lf 7379409277394614468624) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 945844441829752844) (lf 8389107771) (lf 8389107771)) (node (lf 6376054863) (lf 97866064740366) (lf 6376054863) (lf 6376054863)) (lf 3260709)) (node (node (lf 34636696838159) (lf 9371783744745506291740) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857246274) (lf 11007172644) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 69826572574799) (lf 135249997512726) (lf 69826572574799) (lf 69826572574799)) (lf 3539285)) (node (node (lf 163831125229612) (lf 9298140892434703007788) (lf 163831125229612) (lf 163831125229612)) (node (lf 7583965263) (lf 17249026170) (lf 7583965263) (lf 7583965263)) (node (lf 17114800375) (lf 9002956961756329164850) (lf 17114800375) (lf 17114800375)) (lf 3408255))) (node (node (node (lf 42334217707533) (lf 1116992771199623222) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015642841239) (lf 9150539936938691559502) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564270233) (lf 82472767504396) (lf 14564270233) (lf 14564270233)) (lf 3285391)) (node (node (lf 963870386419859607) (lf 9372080975723843518480) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341815) (lf 909815644944941070) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 137448483930126) (lf 778333) (lf 778333)) (lf 3309867)) (node (node (lf 270367) (lf 8043564129339985739806) (lf 270367) (lf 270367)) (node (lf 1044953874766045380) (lf 1157552658723962918) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 62129856946281) (lf 9224254827052323602458) (lf 62129856946281) (lf 62129856946281)) (lf 3195235)) (node (node (lf 846773498580074636) (lf 7600959373956556062766) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948497) (lf 141303753916524) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955257345633878072) (lf 127556905664586) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 981863889644314640))) (node (node (node (lf 43433863553039) (lf 1135017065582231619) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639529) (lf 9372081028500401651824) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356811) (lf 91268860657676) (lf 138003676356811) (lf 138003676356811)) (lf 3293453)) (node (node (lf 50029859659787) (lf 9372080980121890029592) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325167) (lf 2105364) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 11945787412) (lf 2105561) (lf 2105561)) (lf 3506487)) (node (node (lf 12080971941) (lf 8043699237328807100446) (lf 12080971941) (lf 12080971941)) (node (lf 44535388872717) (lf 1125997774183022642) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 115459727441956) (lf 2056439) (lf 2056439)) (lf 3408241)) (node (node (lf 3288670225) (lf 9371765743541136310324) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 9126969352) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144052860663316666) (lf 16509747308) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 711654507528044572)))) (node (node (node (node (lf 1122313) (lf 954849988058832926) (lf 1122313) (lf 1122313)) (node (lf 102266796671155) (lf 9372080996614564446262) (lf 102266796671155) (lf 102266796671155)) (node (lf 119311441748119) (lf 127552476479496) (lf 119311441748119) (lf 119311441748119)) (lf 69826975227999)) (node (node (lf 82209907356971112272592904) (lf 5756068777307456864272) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8254873627) (lf 1157503178955145228) (lf 8254873627) (lf 8254873627)) (node (lf 14832853149) (lf 945833992576466958) (lf 14832853149) (lf 14832853149)) (lf 3473689)) (node (node (lf 121506572230797) (lf 6863008536317934354460) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 10805788698) (lf 2105529) (lf 2105529)) (node (lf 131957033337000) (lf 97866601611286) (lf 131957033337000) (lf 131957033337000)) (lf 3391821)) (node (node (lf 92919941079177) (lf 7822230229749414133804) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300559) (lf 14093918290) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028021) (lf 7748515314347014651954) (lf 139104933028021) (lf 139104933028021)) (lf 3187075))) (node (node (node (lf 1006739467) (lf 927836086473351212) (lf 1006739467) (lf 1006739467)) (node (lf 1098979476296319140) (lf 9298276008120105762874) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973385241) (lf 639588120148426764) (lf 5973385241) (lf 5973385241)) (lf 1056881)) (node (node (lf 1243039680132481045) (lf 7895981161854204739600) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107757) (lf 1157559254048997388) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 7748515294555805351950) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 86441664369572614550765582) (lf 8043708243428550230044) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14228717765) (lf 1157555957124677668) (lf 14228717765) (lf 14228717765)) (node (lf 1648379043718479918) (lf 1071939182069121046) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3490135)) (node (node (lf 1417261) (lf 9372026947921477763116) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 1157555960211685458) (lf 7583965257) (lf 7583965257)) (node (lf 136905775308983) (lf 13154222148) (lf 136905775308983) (lf 136905775308983)) (lf 3539327))) (node (node (node (lf 95118293082253) (lf 918836583665786938) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925158) (lf 9298276019115222040654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626341195859) (lf 9076473701182937939980) (lf 67626341195859) (lf 67626341195859)) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 8043483061248158040088) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309039) (lf 141296774512654) (lf 4228309039) (lf 4228309039)) (node (lf 1056857) (lf 1125977980356362254) (lf 1056857) (lf 1056857)) (lf 3457325)) (node (node (lf 1319071) (lf 7896026205547059920926) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 1107976778603741222) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991998988336) (lf 10335649818) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3342691)) (node (node (lf 7449468943) (lf 9150539919346505515054) (lf 7449468943) (lf 7449468943)) (node (lf 1522266157712302146) (lf 1126030759531855982) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302006923448) (lf 135253487173706) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1143993478645571600))) (node (node (node (lf 9961593105864873598986) (lf 1117005965339246659) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622839) (lf 17247862817) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855771) (lf 9224173754562449391628) (lf 138003407855771) (lf 138003407855771)) (lf 3244303)) (node (node (lf 120407194837147) (lf 8043492070646436053020) (lf 120407194837147) (lf 120407194837147)) (node (lf 516145) (lf 141303753916436) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 945863679390810132) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440961)) (node (node (lf 1324087980348211239) (lf 8043744273325080887326) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912724082885) (lf 17248583748) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 134151425392676) (lf 2056371) (lf 2056371)) (lf 3506545)) (node (node (lf 11879702673) (lf 9298077846437966217268) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319301) (lf 7748308125674411048968) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732019293) (lf 135256305746036) (lf 68727732019293) (lf 68727732019293)) (lf 819740898585133084)))) (node (node (node (node (lf 40134926082057) (lf 1116979577060089886) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412501) (lf 9371864826031473524794) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568621101266) (lf 135249057988616) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 115457138711701987074490430)) (node (node (lf 114908697059469) (lf 5829873768000938803216) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126004373065261234) (lf 738678858970333196) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980353229) (lf 82472901722126) (lf 16980353229) (lf 16980353229)) (lf 3440925)) (node (node (lf 990895282853224588) (lf 7379535384781250838556) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 1157540563290570778) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930605) (lf 9002893895968383074326) (lf 68727060930605) (lf 68727060930605)) (lf 3490127)) (node (node (lf 128104447385737) (lf 9297978762848117375020) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065200842) (lf 1319020) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2023543) (lf 111062620389426) (lf 2023543) (lf 2023543)) (lf 3391869))) (node (node (node (lf 122891) (lf 1135001672419401772) (lf 122891) (lf 122891)) (node (lf 65425170161715) (lf 9372081006510169096264) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564384981) (lf 693631310173995020) (lf 14564384981) (lf 14564384981)) (lf 2105585)) (node (node (lf 47830836387863) (lf 9371765723749927010320) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 141296773791758) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 9224254820455253835790) (lf 17114587355) (lf 17114587355)) (lf 3326247)) (node (node (lf 105014032031887) (lf 9298140883638609985564) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101532535098593321028) (lf 1157522971909570598) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132507191861423) (lf 90170288537626) (lf 132507191861423) (lf 132507191861423)) (lf 3375457)) (node (node (lf 59926403915789) (lf 7600878309163263246382) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 1157555961688080488) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371592886) (lf 137452107808836) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 774698305241579536))) (node (node (node (lf 94568470151309) (lf 981886979388497978) (lf 94568470151309) (lf 94568470151309)) (node (lf 9076653868811560468630) (lf 9372026969911710318676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694811) (lf 693631315676971020) (lf 67626072694811) (lf 67626072694811)) (lf 3514795)) (node (node (lf 7969822190145161576584) (lf 6641602569237720039448) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 1157560353694859278) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 945838390622994452) (lf 1827025) (lf 1827025)) (lf 3195187)) (node (node (lf 1351717) (lf 7896044219945569435678) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 11946696754) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011731804368) (lf 137449289236506) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342697)) (node (node (lf 1071961176731410598) (lf 9371909855430677545006) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586323) (lf 5239505895649074839560) (lf 14698586323) (lf 14698586323)) (node (lf 69827377979451) (lf 130855977467986) (lf 69827377979451) (lf 69827377979451)) (lf 783709902542848024))) (node (node (node (lf 113810124972175) (lf 1144030862041055299) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416524441) (lf 1157502079175065608) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 9396125708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457297)) (node (node (lf 119859250954395) (lf 8043537106642709839900) (lf 119859250954395) (lf 119859250954395)) (node (lf 96718788214909369626001440) (lf 17248206870) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642281) (lf 884756) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 100617059377319) (lf 9371927861033094037534) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849485) (lf 107762944933956) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867093) (lf 9002956954059747770404) (lf 68727597867093) (lf 68727597867093)) (lf 3277173)) (node (node (lf 16174686381) (lf 9298086853637220974644) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217476) (lf 8781343808202534502408) (lf 990910679573217476) (lf 990910679573217476)) (lf 114852675792889672658419772) (lf 954848888547205148))))) (node (node (node (node (node (lf 1171593) (lf 1134992876326379548) (lf 1171593) (lf 1171593)) (node (lf 32439284441139) (lf 9297996782744185028662) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232641470487) (lf 7453286321284087955464) (lf 52232641470487) (lf 52232641470487)) (lf 1153060609606779068)) (node (node (lf 927837191354318991) (lf 1135026961187029059) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341811) (lf 10805641224) (lf 4228341811) (lf 4228341811)) (node (lf 6241820701) (lf 9002920912068589207564) (lf 6241820701) (lf 6241820701)) (lf 3293461)) (node (node (lf 51129237069845) (lf 9297933718055750565916) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105535) (lf 1071945232067444758) (lf 2105535) (lf 2105535)) (node (lf 1621361843598065704) (lf 130849266565140) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375433)) (node (node (lf 22542605918217) (lf 9371846801737359360040) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989720716) (lf 1126007669787672644) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675407239156768820) (lf 115459861659686) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3375481))) (node (node (node (lf 11342651529) (lf 900812289283219496) (lf 11342651529) (lf 11342651529)) (node (lf 103915996995749) (lf 8043744288718243676218) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108007568553951382) (lf 639588114242846732) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881521099733975230)) (node (node (lf 7674638256168252833928) (lf 6346391609265000529936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 882794047046451212) (lf 4094124085) (lf 4094124085)) (node (lf 6376087631) (lf 6567779558648170446862) (lf 6376087631) (lf 6376087631)) (lf 3522847)) (node (node (lf 34636696870927) (lf 8855274910680699322396) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412161093) (lf 1125988427864424474) (lf 46734412161093) (lf 46734412161093)) (node (lf 1639371844329504812) (lf 10067214358) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3342675)) (node (node (lf 3154485259) (lf 9150503889449974857772) (lf 3154485259) (lf 3154485259)) (node (lf 1712209) (lf 17248977012) (lf 1712209) (lf 1712209)) (node (lf 1684415537923154006) (lf 134152364916786) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3539325))) (node (node (node (lf 15944059559947) (lf 1144013269854871604) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407855638) (lf 9298276018015710412876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 1071933684510261260) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 1252047979033116695) (lf 9371864802941729341456) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12684992669) (lf 1157532865903755278) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 130851414065166) (lf 17114587343) (lf 17114587343)) (lf 3195179)) (node (node (lf 8191210140627843104910) (lf 7527046288075924013086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668906181) (lf 17248337958) (lf 128107668906181) (lf 128107668906181)) (node (lf 1144046262788145326) (lf 97866870046746) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3514795)) (node (node (lf 96768634421388) (lf 8855274920576303972398) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027432081) (lf 141303216980076) (lf 14027432081) (lf 14027432081)) (node (lf 66528440295481) (lf 9003083072441500418116) (lf 66528440295481) (lf 66528440295481)) (lf 927820693310562320))) (node (node (node (lf 1171471) (lf 927851479636181059) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 9298276025712291807322) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 7453223273088327909388) (lf 122610245066955) (lf 122610245066955)) (lf 3293449)) (node (node (lf 32437539397643) (lf 9371864807339775852568) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819292319) (lf 141298384551956) (lf 12819292319) (lf 12819292319)) (node (lf 2105565) (lf 11006148628) (lf 2105565) (lf 2105565)) (lf 3391797)) (node (node (lf 160532187676709) (lf 9371783745845017919518) (lf 160532187676709) (lf 160532187676709)) (node (lf 14631420107) (lf 1157555958064201778) (lf 14631420107) (lf 14631420107)) (node (lf 2056437) (lf 97867541135396) (lf 2056437) (lf 2056437)) (lf 3342701)) (node (node (lf 7583703087) (lf 9298276001523035996206) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158341) (lf 7748272096877392019464) (lf 64327135158341) (lf 64327135158341)) (node (lf 1702429936633724986) (lf 137454523727976) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1116976278525206552)))) (node (node (node (node (lf 1368207) (lf 837756396606275614) (lf 1368207) (lf 1368207)) (node (lf 102816619602099) (lf 9372026953419035902006) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 9224254817156718952456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827243728991)) (node (node (lf 44531361882121) (lf 1135043453861691459) (lf 44531361882121) (lf 44531361882121)) (node (lf 3959840795) (lf 141296371859464) (lf 3959840795) (lf 3959840795)) (node (lf 14832853205) (lf 693632409685622798) (lf 14832853205) (lf 14832853205)) (lf 3293463)) (node (node (lf 85837127663781805736280076) (lf 6862999529118679597084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 1125988427595989014) (lf 2105533) (lf 2105533)) (node (lf 136904835670185) (lf 9076491721079005593622) (lf 136904835670185) (lf 136904835670185)) (lf 3244363)) (node (node (lf 89464347826477860678582280) (lf 7895990184446622285868) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12322920488879407095822) (lf 17248632906) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16980549845) (lf 135251071254566) (lf 16980549845) (lf 16980549845)) (lf 3473785))) (node (node (node (lf 110512261177481) (lf 783720897659125804) (lf 110512261177481) (lf 110512261177481)) (node (lf 846777897163571364) (lf 9371927876426256826426) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120901719) (lf 6567680478356856487948) (lf 8120901719) (lf 8120901719)) (lf 1056895)) (node (node (lf 46732801187861) (lf 7526983229984559317008) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 1157540562351046668) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 7453286324582622838798) (lf 8523604055) (lf 8523604055)) (lf 3309861)) (node (node (lf 52231030431767) (lf 8043681221830785957916) (lf 52231030431767) (lf 52231030431767)) (node (lf 117111747322053) (lf 17248321572) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826572574767) (lf 137449020801046) (lf 69826572574767) (lf 69826572574767)) (lf 3359063)) (node (node (lf 163830319906826) (lf 9371927868729675431980) (lf 163830319906826) (lf 163830319906826)) (node (lf 5436465169) (lf 945866983227408458) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 111063828348996) (lf 16712130743) (lf 16712130743)) (lf 3441023))) (node (node (node (lf 42334217805837) (lf 1135007169977540662) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418983) (lf 9298113889528636407886) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711884953) (lf 8559964867118130970636) (lf 16711884953) (lf 16711884953)) (lf 3293443)) (node (node (lf 13745439023113) (lf 6346382606463792283672) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341807) (lf 945844441963970574) (lf 4228341807) (lf 4228341807)) (node (lf 778329) (lf 9002956941965119864846) (lf 778329) (lf 778329)) (lf 3326251)) (node (node (lf 270365) (lf 7822230222052832739358) (lf 270365) (lf 270365)) (node (lf 972891882211803272) (lf 141298385125414) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129856946257) (lf 111061009776666) (lf 62129856946257) (lf 62129856946257)) (lf 3228003)) (node (node (lf 1433647) (lf 9298077843139431333934) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 137449758998636) (lf 1728595) (lf 1728595)) (node (lf 136905775554793) (lf 13556875338) (lf 136905775554793) (lf 136905775554793)) (lf 1080943082922860560))) (node (node (node (lf 43433863667727) (lf 1135019264605519939) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 9372081032898448162936) (lf 8120639513) (lf 8120639513)) (node (lf 122610245001371) (lf 97865930522636) (lf 122610245001371) (lf 122610245001371)) (lf 3326221)) (node (node (lf 50031738740763) (lf 6346391615862070296604) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 141302814277652) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 945853783786012692) (lf 1777825) (lf 1777825)) (lf 3350935)) (node (node (lf 12081004709) (lf 9371864810638310735902) (lf 12081004709) (lf 12081004709)) (node (lf 59928551661581) (lf 13153894433) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023635) (lf 127554355527716) (lf 2023635) (lf 2023635)) (lf 3441009)) (node (node (lf 7583703081) (lf 8043618184630142189620) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400518164) (lf 1098953083653881864) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2072701) (lf 16778215532) (lf 2072701) (lf 2072701)) (lf 774704902311346204)))) (node (node (node (node (lf 22541666230281) (lf 963857187447791646) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 8043681238323460374586) (lf 1482805) (lf 1482805)) (node (lf 135804653068499) (lf 9127690248) (lf 135804653068499) (lf 135804653068499)) (lf 115457138711704186634747966)) (node (node (lf 82209907429036952849072140) (lf 6346364587667236257808) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103916399648923) (lf 141296639574028) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804045) (lf 78072573493262) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 990879889489084556) (lf 7896026204447548293148) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1450145) (lf 17248239642) (lf 1450145) (lf 1450145)) (node (lf 136355079848104) (lf 107762206408726) (lf 136355079848104) (lf 136355079848104)) (lf 3457357)) (node (node (lf 128104447402149) (lf 8855247897879028072492) (lf 128104447402149) (lf 128104447402149)) (node (lf 131406606491851) (lf 17248698450) (lf 131406606491851) (lf 131406606491851)) (node (lf 136905641074869) (lf 882803390747803698) (lf 136905641074869) (lf 136905641074869)) (lf 3219847))) (node (node (node (lf 1812045835) (lf 981879282807103532) (lf 1812045835) (lf 1812045835)) (node (lf 1098981675319574692) (lf 9372062984415078187066) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120901705) (lf 9002650696090946486284) (lf 8120901705) (lf 8120901705)) (lf 2105599)) (node (node (lf 1243039680132513813) (lf 7379481334988652527632) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107741) (lf 1157560353560641548) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 882783599538503694) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 87421577519247) (lf 8043735265026314502172) (lf 87421577519247) (lf 87421577519247)) (node (lf 14228750533) (lf 1157559255659610148) (lf 14228750533) (lf 14228750533)) (node (lf 1648386740299874350) (lf 1107967979624955926) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539287)) (node (node (lf 3020201997) (lf 9372080991117006307372) (lf 3020201997) (lf 3020201997)) (node (lf 5436416017) (lf 1157559258746617938) (lf 5436416017) (lf 5436416017)) (node (lf 17114783927) (lf 130855037943876) (lf 17114783927) (lf 17114783927)) (lf 684626312694005776))) (node (node (node (lf 112710479126669) (lf 927843783054745658) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925142) (lf 9372081009808703979598) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626341195803) (lf 9224047653772882788364) (lf 67626341195803) (lf 67626341195803)) (lf 3416479)) (node (node (lf 828750302635278472) (lf 6862900447727854010392) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228309023) (lf 1157555955648282638) (lf 4228309023) (lf 4228309023)) (node (lf 106390194915959185433296928) (lf 9224480000436622770190) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506477)) (node (node (lf 1319069) (lf 8043600158137004769310) (lf 1319069) (lf 1319069)) (node (lf 12175202411205714526218) (lf 1157560355305472038) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 111225898279995991730552880) (lf 130852219371546) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3178857)) (node (node (lf 91277957943850287122137102) (lf 9298113871936450363438) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1522266157846519874) (lf 1157560360539963508) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445854496202495295672) (lf 137452510462026) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 702645109250031640))) (node (node (node (lf 10671497359) (lf 1135020364117164099) (lf 10671497359) (lf 10671497359)) (node (lf 12416622761) (lf 141303216980001) (lf 12416622761) (lf 12416622761)) (node (lf 138003407790235) (lf 107761535320076) (lf 138003407790235) (lf 138003407790235)) (lf 3293455)) (node (node (lf 102265185861787) (lf 9297870667660967264284) (lf 102265185861787) (lf 102265185861787)) (node (lf 1056831) (lf 747686058896179222) (lf 1056831) (lf 1056831)) (node (lf 2900034) (lf 13556596756) (lf 2900034) (lf 2900034)) (lf 3473729)) (node (node (lf 161631296618535) (lf 8855419026968287068190) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912724082829) (lf 909834887673495620) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 135250937036836) (lf 1728691) (lf 1728691)) (lf 3539313)) (node (node (lf 16174686383) (lf 9371864822732938641460) (lf 16174686383) (lf 16174686383)) (node (lf 134704738771141) (lf 8781325793804024987656) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727732019261) (lf 137455329034356) (lf 68727732019261) (lf 68727732019261)) (lf 837755297094647836)))) (node (node (node (node (lf 1188989886728896521) (lf 1134993975838007326) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64324987297813) (lf 8043708259921224646714) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917878962176150) (lf 137448081276936) (lf 999917878962176150) (lf 999917878962176150)) (lf 140204578889967)) (node (node (lf 6493974569610265067656) (lf 6420169578360718196752) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9224227824150620029082) (lf 1157515273583230988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832738461) (lf 9224047654872394416142) (lf 14832738461) (lf 14832738461)) (lf 3473693)) (node (node (lf 1302559) (lf 7600896313666168111132) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1044923634571608090) (lf 565315) (lf 565315)) (node (lf 62129722466349) (lf 9076680872263355498518) (lf 62129722466349) (lf 62129722466349)) (lf 3162451)) (node (node (lf 6789194545579406164104) (lf 9371765739143089799212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 999913480378728590) (lf 2105452) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827109511255) (lf 115460666966066) (lf 69827109511255) (lf 69827109511255)) (lf 3416479))) (node (node (node (lf 5033287691) (lf 1144008871808360492) (lf 5033287691) (lf 5033287691)) (node (lf 30239992635415) (lf 9371900864724097204300) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 738667307118788620) (lf 14564384969) (lf 14564384969)) (lf 3162371)) (node (node (lf 47832447000599) (lf 8043618164838932889616) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 725164211931660302) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 111060204470286) (lf 14967070879) (lf 14967070879)) (lf 3424553)) (node (node (lf 122606218076303) (lf 9371927859933582409756) (lf 122606218076303) (lf 122606218076303)) (node (lf 12101532535098123517960) (lf 882796797234806822) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 140203773255855) (lf 91269800181786) (lf 140203773255855) (lf 140203773255855)) (lf 3408225)) (node (node (lf 90673421238059478307602444) (lf 7896026214343152943150) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948559) (lf 1157559260223012968) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 9002956971651933814852) (lf 66528440393833) (lf 66528440393833)) (lf 810727102260609040))) (node (node (node (lf 112160656195725) (lf 1080966172667043898) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825655861) (lf 9372026971011221946454) (lf 3825655861) (lf 3825655861)) (node (lf 67626072629275) (lf 9002704739286475030540) (lf 67626072629275) (lf 67626072629275)) (lf 3547567)) (node (node (lf 972878685320454280) (lf 7527046284777389129752) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341855) (lf 1125988427059118094) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 1098960780235292692) (lf 2105567) (lf 2105567)) (lf 3227955)) (node (node (lf 29140078370853) (lf 8043618172535514284062) (lf 29140078370853) (lf 29140078370853)) (node (lf 119860593524939) (lf 17248436274) (lf 119860593524939) (lf 119860593524939)) (node (lf 1153054011731607728) (lf 945840591391571994) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3178861)) (node (node (lf 1071961176731410574) (lf 9298140893534214635566) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698602707) (lf 5534653800828964536328) (lf 14698602707) (lf 14698602707)) (node (lf 68727731871803) (lf 134154512400466) (lf 68727731871803) (lf 68727731871803)) (lf 810731500307120152))) (node (node (node (lf 11745353871) (lf 1080981565829988419) (lf 11745353871) (lf 11745353871)) (node (lf 16711622825) (lf 1157503178686709768) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 130851279847436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490065)) (node (node (lf 119859250970779) (lf 6641602571436743295004) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564861) (lf 1044923634303172630) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 15972810772) (lf 62129453998121) (lf 62129453998121)) (lf 3178821)) (node (node (lf 11745435815) (lf 9372026940224896368670) (lf 11745435815) (lf 11745435815)) (node (lf 114912724033677) (lf 141300398391364) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867061) (lf 9224317882944665042980) (lf 68727597867061) (lf 68727597867061)) (lf 3309941)) (node (node (lf 11879653521) (lf 9150666023434607001652) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716114) (lf 90169080578056) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 114852675792889672658288700) (lf 963856087936163868))))) (node (node (node (node (node (lf 1237129) (lf 1144000075715338268) (lf 1237129) (lf 1237129)) (node (lf 168228903354419) (lf 9371846809433940754486) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426781003799) (lf 9002812823478508863496) (lf 65426781003799) (lf 65426781003799)) (lf 1153060609204125884)) (node (node (lf 1187857) (lf 1117024657037197379) (lf 1187857) (lf 1187857)) (node (lf 67624193450035) (lf 17248092168) (lf 67624193450035) (lf 67624193450035)) (node (lf 8389369933) (lf 9224281840953506480140) (lf 8389369933) (lf 8389369933)) (lf 3326229)) (node (node (lf 33537051025421) (lf 6862972507520915324956) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548473) (lf 1157555956185153558) (lf 1548473) (lf 1548473)) (node (lf 136905372803273) (lf 6125012669280108625942) (lf 136905372803273) (lf 136905372803273)) (lf 3424585)) (node (node (lf 57727112241189) (lf 9371864816135868874792) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 13556596769) (lf 1695823) (lf 1695823)) (node (lf 1675405039931916340) (lf 127554489745446) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3408249))) (node (node (node (lf 13490135177) (lf 1080956277062393896) (lf 13490135177) (lf 13490135177)) (node (lf 134702322573477) (lf 8855419042361449857082) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 5534662810227242549260) (lf 1777753) (lf 1777753)) (lf 9445881521099197104318)) (node (node (lf 29139004497941) (lf 6420178585559972954128) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 10805673996) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 90169483231246) (lf 8523604059) (lf 8523604059)) (lf 3178789)) (node (node (lf 52228882915343) (lf 9150422815860589019164) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459208065542299714) (lf 1157562553523453978) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1639378441399271468) (lf 130851950936086) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3391829)) (node (node (lf 3959791627) (lf 9371864818334892130348) (lf 3959791627) (lf 3959791627)) (node (lf 5436465229) (lf 16510099574) (lf 5436465229) (lf 5436465229)) (node (lf 1684412239320891446) (lf 137450899849266) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 837769590745808950) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 9372062994310682837068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 1098955282677137420) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 12282224791) (lf 7896134284241535614992) (lf 12282224791) (lf 12282224791)) (node (lf 16980091053) (lf 10805690382) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 134149948997646) (lf 14966972575) (lf 14966972575)) (lf 3244331)) (node (node (lf 8191210140627843072142) (lf 8043555122140730982430) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502109321) (lf 945847192018108454) (lf 119310502109321) (lf 119310502109321)) (node (lf 139654017433774) (lf 7748434236359582302234) (lf 139654017433774) (lf 139654017433774)) (lf 3539297)) (node (node (lf 103365905588364) (lf 9297996778346138517550) (lf 103365905588364) (lf 103365905588364)) (node (lf 16174948553) (lf 141303619682412) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 9224444001326417690692) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 954842291477438480))) (node (node (node (lf 25840603766799) (lf 1080973869248479299) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 9298276037806919712880) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356819) (lf 7748371178268217606156) (lf 138003676356819) (lf 138003676356819)) (lf 3178765)) (node (node (lf 50029725442059) (lf 7896134288639582126104) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325175) (lf 141299189956628) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 11140382740) (lf 1810593) (lf 1810593)) (lf 3424565)) (node (node (lf 99517413531813) (lf 7600959365160463040542) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 1157559256599134258) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 107763145932836) (lf 2007251) (lf 2007251)) (lf 3244399)) (node (node (lf 3288702993) (lf 9372062977818008420398) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 9076437670186895654920) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114816731) (lf 15972810860) (lf 17114816731) (lf 17114816731)) (lf 1134990677303123992)))) (node (node (node (node (lf 1368215) (lf 900806791725080606) (lf 1368215) (lf 1368215)) (node (lf 12282405043) (lf 9298276005921082507318) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 111059801817096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 69827243663455)) (node (node (lf 44533509398537) (lf 1144050653250650179) (lf 44533509398537) (lf 44533509398537)) (node (lf 8254873651) (lf 1157559253780561928) (lf 8254873651) (lf 8254873651)) (node (lf 14832853197) (lf 882783596853755918) (lf 14832853197) (lf 14832853197)) (lf 3408153)) (node (node (lf 85837127663781805736230924) (lf 7822230220953321111580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 801729254693158938) (lf 1515697) (lf 1515697)) (node (lf 136355549880520) (lf 90170020102166) (lf 136355549880520) (lf 136355549880520)) (lf 3293515)) (node (node (lf 89464347826477860678565896) (lf 8855220876281263800364) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12322920488879339945998) (lf 14093533217) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443416757) (lf 137450094542886) (lf 16443416757) (lf 16443416757)) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 837764093187670060) (lf 110512261243017) (lf 110512261243017)) (node (lf 9002857885867424759972) (lf 9298239979323086733370) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 78074720927756) (lf 5973401625) (lf 5973401625)) (lf 1056893)) (node (node (lf 1243022086335823893) (lf 7895918111459421437968) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8389107765) (lf 1044923633632083980) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 801718806245687310) (lf 6376054815) (lf 6376054815)) (lf 3326245)) (node (node (lf 86441664234464075638292494) (lf 8043699236229295472668) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 116561924391109) (lf 1157552658589745188) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129856700463) (lf 9002956946363166375958) (lf 62129856700463) (lf 62129856700463)) (lf 3424599)) (node (node (lf 163831125213194) (lf 9150666019036560490540) (lf 163831125213194) (lf 163831125213194)) (node (lf 7583965261) (lf 1157552661676752978) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 115461874925636) (lf 140204444672215) (lf 140204444672215)) (lf 3473791))) (node (node (node (lf 9887797121270329483274) (lf 1144014369366499382) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 135801968418967) (lf 9298239990318203011150) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794139) (lf 675616917167456268) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 84628054252200188107210772) (lf 6862891440528599253016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 1157552657113350158) (lf 4228341791) (lf 4228341791)) (node (lf 778321) (lf 9076743918260092289038) (lf 778321) (lf 778321)) (lf 3375405)) (node (node (lf 270361) (lf 8043591150937750011934) (lf 270361) (lf 270361)) (node (lf 1044953874766045320) (lf 1157555957258895398) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 62129856946225) (lf 115459056353306) (lf 62129856946225) (lf 62129856946225)) (lf 3260771)) (node (node (lf 3154436111) (lf 9371864819434403758126) (lf 3154436111) (lf 3154436111)) (node (lf 50033618231379) (lf 1157559260625666158) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302812360920) (lf 130855440597066) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1116971880478695440))) (node (node (node (lf 9961593097067841052682) (lf 963883575726948419) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416639157) (lf 88520216551438) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 801717706734059532) (lf 138003407855819) (lf 138003407855819)) (lf 3162383)) (node (node (lf 50031738707979) (lf 6862900449926877265948) (lf 50031738707979) (lf 50031738707979)) (node (lf 9371806279240076607646) (lf 17247862804) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2105553) (lf 1098976173398310932) (lf 2105553) (lf 2105553)) (lf 3375425)) (node (node (lf 1368103) (lf 8043708244528061857822) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 13154656324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023603) (lf 11006738468) (lf 2023603) (lf 2023603)) (lf 3457393)) (node (node (lf 7583703057) (lf 9150422829054728552500) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530437) (lf 7231799291609604079624) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732084845) (lf 134156391448686) (lf 68727732084845) (lf 68727732084845)) (lf 783712101566103580)))) (node (node (node (node (lf 40133852274697) (lf 981871586225709086) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140480991253) (lf 9298059835337991585850) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631447) (lf 130851011411976) (lf 122609976631447) (lf 122609976631447)) (lf 115457138711704186634616894)) (node (node (lf 82209907429036952849072136) (lf 7526956208386795044880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001260109979) (lf 725164211797442572) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353237) (lf 1098956382188765198) (lf 16980353237) (lf 16980353237)) (lf 3522841)) (node (node (lf 990895282853224602) (lf 8043600157037493141532) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105521) (lf 909815645750247450) (lf 2105521) (lf 2105521)) (node (lf 1117024664621220008) (lf 7748515298953851863062) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490125)) (node (node (lf 128104984289445) (lf 9150395803058917769260) (lf 128104984289445) (lf 128104984289445)) (node (lf 122609439694991) (lf 15570575464) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664330421) (lf 9002893911361545863218) (lf 139104664330421) (lf 139104664330421)) (lf 3244411))) (node (node (node (lf 106507) (lf 1080958476085649452) (lf 106507) (lf 106507)) (node (lf 1098981675520925860) (lf 9371864833728054919240) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 9076437672385918910476) (lf 5973286937) (lf 5973286937)) (lf 2105597)) (node (node (lf 1237015) (lf 7895990169053459496976) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 1157562552583929868) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 9002893891570336563214) (lf 14967070935) (lf 14967070935)) (lf 3260711)) (node (node (lf 105014032031895) (lf 8855419025868775440412) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 1157560355171254308) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 9076870023447705403414) (lf 140203907735759) (lf 140203907735759)) (lf 3490139)) (node (node (lf 7315234853) (lf 7822230230848925761582) (lf 7315234853) (lf 7315234853)) (node (lf 7583965201) (lf 1157560358258262098) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 134153572876356) (lf 16577650871) (lf 16577650871)) (lf 702640711203520528))) (node (node (node (lf 112711552868493) (lf 954865381221621818) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076626847213796245654) (lf 9150666041026793046100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 67626072694859) (lf 6567734521552385032204) (lf 67626072694859) (lf 67626072694859)) (lf 3449251)) (node (node (lf 972865490711134344) (lf 7895918115857467949080) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8523341879) (lf 1098966829294845966) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 882787994900283412) (lf 1827037) (lf 1827037)) (lf 3506479)) (node (node (lf 1319065) (lf 9371765731446508404766) (lf 1319065) (lf 1319065)) (node (lf 12175256454401242972170) (lf 1125991177113255974) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 111225898279994892218925104) (lf 134150754304026) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3211625)) (node (node (lf 131404458745999) (lf 9371900848231422787630) (lf 131404458745999) (lf 131404458745999)) (node (lf 120410953392339) (lf 1157562559563251828) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 127557442535506) (lf 2056315) (lf 2056315)) (lf 711652308504789016))) (node (node (node (lf 11745239183) (lf 1117009263874179139) (lf 11745239183) (lf 11745239183)) (node (lf 12416622745) (lf 141303753916449) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 111060070252556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408145)) (node (node (lf 119857371906203) (lf 9371657643955939688476) (lf 119857371906203) (lf 119857371906203)) (node (lf 499761) (lf 1157516373765963798) (lf 499761) (lf 499761)) (node (lf 1908841) (lf 14093533204) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 161631833489447) (lf 9150566932148176764958) (lf 161631833489447) (lf 161631833489447)) (node (lf 121509793849541) (lf 945863684692525124) (lf 121509793849541) (lf 121509793849541)) (node (lf 1126035163149123762) (lf 137449960325156) (lf 1126035163149123762) (lf 1126035163149123762)) (lf 3178869)) (node (node (lf 11879686313) (lf 7822347327737772490804) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206597) (lf 9076473698983914684424) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329366109) (lf 137455463252086) (lf 68727329366109) (lf 68727329366109)) (lf 900805692213452828)))) (node (node (node (node (lf 1188989886728962057) (lf 1144001175226966046) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 93091568025198314593337380) (lf 9298086856935755857978) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 7748542312855034740744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310388927)) (node (node (lf 7674566190327676371080) (lf 6862891436130552741904) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126004373065261210) (lf 747686058225090572) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353181) (lf 6051225688587089690638) (lf 16980353181) (lf 16980353181)) (lf 3490077)) (node (node (lf 17044242358287) (lf 7822257242551085383708) (lf 17044242358287) (lf 17044242358287)) (node (lf 614467) (lf 1157552657918656538) (lf 614467) (lf 614467)) (node (lf 68726792233005) (lf 111060741341206) (lf 68726792233005) (lf 68726792233005)) (lf 3195219)) (node (node (lf 8560118009301034123400) (lf 8043618180232095678508) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1071971074416656526) (lf 15973228654) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 69827109511223) (lf 127555295051826) (lf 69827109511223) (lf 69827109511223)) (lf 3441021))) (node (node (node (lf 221195) (lf 837765192699297838) (lf 221195) (lf 221195)) (node (lf 65424633258023) (lf 9371927886321861476428) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 801717702841499660) (lf 16711885015) (lf 16711885015)) (lf 3187075)) (node (node (lf 47832447049751) (lf 9371783738148436525072) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 1157515273717448718) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 115458251046926) (lf 14967038159) (lf 14967038159)) (lf 3457321)) (node (node (lf 122608365592719) (lf 9372026939125384740892) (lf 122608365592719) (lf 122608365592719)) (node (lf 99135754527527676485861384) (lf 11140382753) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139654084813006) (lf 8781397861293667696666) (lf 139654084813006) (lf 139654084813006)) (lf 3440993)) (node (node (lf 97318390243469) (lf 9150404811357684154414) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448465) (lf 1157560359734657128) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393817) (lf 9224317900536851087428) (lf 66528440393817) (lf 66528440393817)) (lf 819734301515366416))) (node (node (node (lf 112161729937549) (lf 1116994970222878778) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825655833) (lf 9372081014206750490710) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961290) (lf 9224065668171392303116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3383707)) (node (node (lf 1269787) (lf 7822194189957278826520) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 141297310679060) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 801725399422943252) (lf 1826977) (lf 1826977)) (lf 3277107)) (node (node (lf 1315079681447624741) (lf 8855274911780210950174) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119860593524939) (lf 1157540564901183538) (lf 119860593524939) (lf 119860593524939)) (node (lf 9445818464106941382832) (lf 9076870025646728658970) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3244397)) (node (node (lf 8781505959783715618958) (lf 9150666020136072118318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119861130461395) (lf 6567671468958578475016) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827243499579) (lf 135254024044626) (lf 69827243499579) (lf 69827243499579)) (lf 837753098071392280))) (node (node (node (lf 13892837519) (lf 1117010363385823299) (lf 13892837519) (lf 13892837519)) (node (lf 1531963) (lf 141296371138568) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 134149814779916) (lf 6241869909) (lf 6241869909)) (lf 3522833)) (node (node (lf 1286173) (lf 6862963500321660567580) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 1157552657650221078) (lf 1564857) (lf 1564857)) (node (lf 66527500509225) (lf 16375513108) (lf 66527500509225) (lf 66527500509225)) (lf 3227973)) (node (node (lf 12282355879) (lf 9372080983420424912926) (lf 12282355879) (lf 12282355879)) (node (lf 121509793800333) (lf 1071964474259128388) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528305913909) (lf 97867675353126) (lf 66528305913909) (lf 66528305913909)) (lf 3211639)) (node (node (lf 16174686377) (lf 9298239976024551850036) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716100) (lf 91268592222216) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 114852675792889672121417788) (lf 981870486714081308))))))
set_option maxRecDepth 524288 in
private def p23109 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a8e7518918825b02dc31b8635142618ac26e8319060a122c15a84d5021a0bec09680df0286255a75fc6350c72284431d8a0d0c6e284c27784eb09ca0c641898b9d0a3614644ce8a091d923b1476083850086015c02c88bb123205440f7848b056a3af433b86550d3204340878ebf08722384761800701b13b2631a8639142213ac18c831304da3b247594ec58c6a18e45088a0b086218dc509857b0c7628345ce85191412146c4ce862b062e0c342e587890cae19e47628a8b1d622a3c45d81ef0b323af40e58ecb82ce1442762c6350c72284450584310c6e284c2bd862b0b961e3432c86bf0f12195c33c863b141a2e7428c8a090a36267427784e5062e0c347628ebd070a072c1a4815b177a063c2cc816713013af602180571176054475e4ec984d609b44c0802f11c13b1e2bc83fe9d8b07b40f78981005a22ea761c4eb06320c4c06e4ec18c6a18ec506863714260cb45048519151a0d245dc4ebf81be18d431c8a110c76283431b8a130c5613bc27584e506320c341ff81170af224642e58eb702021e2428d85190cae26745048679070a015c45d81ef1d7b0edc04c4ebb855e180275cc91900b2046a75bc2b50916172c30087871d6b1e743cd4eb381ba2382758c4ef06320c5c02b80a48e031ce43804eaf93d6059c11b46978cba1a5a579caf30b7a2bb2756cb61051e2f0a5ebcbd7051e2d9a37ec4f50dfa3aae3c987489d532ac40da8b309d4f13ac18c83131d4b036400380dc9d47139418c830d02353a8618f803d06a93a7e5e281d116991c861ea864980061c843b486488d630a5c07a401d803a1ac4330c7930cc13a7672681789d3708f472b4e99862e0c14007800b03b13a5e10e81649d2b06cc70049058c6a131427948ff83ee059c0ce42a791fe0aac153890491ff23fc15989289d1b0f047464e7d89ba18d473e4e93860a13740a24e9182aa045a747c4d50c2e1e9c39d496792ce11e20f8c1f1038d3a36196834c93970eec25c8e87139613cc1ad84430669158631d83c70ac13a2e2b582549d1318ec2b04e87891a123c19a4e8586b60e72741c6f105f5380627a8e01035914ce2a585329d0315d42b483fc93970eec1ce496787be15c423e494992ce01ac034894892cf259c03389ca9ce739cc17d4e7f8b7615b420e4e7d8a820e8273dc65d0e8d39e632b87889cef135434c879d0e7939d60be81d88e87055424e805902311c5e32d874309a91b56243851f037a0dc436a87450e2d39ce37787a78f521e9a738c50d0ba92a6e54e8a9b063539be0ab871f09d60c6a373c10f04421a6c3c586e69cdb059c15f822e81ab055c06a4ae5865a0d42571cae315ca0c6a735c49b0c0d39a63b486c88e3f055c06d46b38e3e1aca339c7810ce5186e31684ad0c35399e316861a9ccb18cc2aa82fb0ede1dc437a4e638f3a1daa730c7810f2d1cb63d4872c8ebb1e4c3ae463f8c7e1d742934e5f9c9a05d23a5c74b09e9293e35b868b8ed21a2a4e6c63b0c6e18d452a852d149d263e31b898f1399397601d81cf0361396e71c86b08d9b00140cf46538ca61b323a7c5730e9d389632786ca8d77194c35d474f8ad61d3a338c7950ce11d3e3a7863b0c6a389429f4e578c8605e2712c3050c6e18d41868e571c49390611f8e411c7d395e5ae874f1cae11bc1cc8b9517522c545648039051a0c8471f864b8dbe192c72cc6490005395e27284dd0ae211e238fc7950e3d389614c85ea8e9f18dc31a830d060a1d3c2f585730531270619586c78dfa18fc31ec63d0005191e36381610c8e1aa2357c6530d5d212670181aa8e9f21242b8844f02de0c5c1828e5703b615cc5b2832102de18e431a8313060a15ac2b98b6904a613d40e8874f1382192c3908e2507a9395e2b98b5e9cab0de419a43d386420f4a729ce390d851c76710871c9c27000c70981648d031e4c3404e51864215f42bd820917060f4a727c7390e45391e2bf8e4a976f0c842c08e4a941f1da439048498ae2080c26e816f09d60c4c18285650ad6094c5078b1b176e08fc20d88491c8d283e5078b2317aa0c84723c28d1c89283e723816f04060c141898253089e283c325874f064213d2507c3210c7218dc36f8721040e283c1e949c1864218e431a81d109ea27044df874f0b3a192c39083d49c9b13d435987950e95391e11f8bd50642113c7238e4b87a63926390864b1c79391e1f48af297071c8c39c86e0909f2f541f28b82909318e431a83211096213c424859d176d391611f8e2d89ea38b41054a0f8afe160450746438d66190c36d820a9c87040405a4e4182f237ec36d4e3f847e082a71ec74f09e938ee36c8e398f261a9a71bce351c5a13d271ac2190411199e3c986669c670c7c3864e31843638be27a82091c5b1d3c715c7690dbd38a601180a29c4f380c0d74e258b42388e2d189e69c3f0c7c0208356931f18ec31b8e1f131d1c3e39c870e8d8b1b1432186b302e91c361ab870d0c8e191632280029c431e4c37e4e1f8c7618dc28e851f13c138760bc8e0f9c1e1aca4c7c9910a32263a70dc31f1c3313d43a8864f8c9e19340014e1782c638560018e138d4e1e4c31e4e1182020142707c6430c8319040014e0d89ea38040d84e0b8f021b1a704c6471c0f1d3427a4e0583a22e82701c4f51c031b1c6ffc7810e9937f63628dfb8f2a1aca6fcc1d1160d2d265d981d11691) (ReplayFast.packedGroup 6 0x87a029c2f70c6a18e45238637149218ec52184ef09d60c6418b831300a615f44fa8167134e146c54680dd15de2394066805f1606002c051405385ee010c0ad86390c6a291c31b8a4909d60c641898287118a014c498806109160ad40b389f504ce04bc0538486825f0534373405389de0c5c18c80a300ca0bdc021815b0c6a18dc524863b148618ac27584e506260c3402989a703d2146c1598a73151a06f436786d30cbe196435087a101ba2bbc08b860111ca033406f84cb160604bc09a896c850f0bdc043828702ce017a143c63509d60c6418989f5090e087e31c8635148e099c31b8a49055e18ec52181ef02a2056c31584e506320c3421c86f1014e24c408b899d0caa1b943cd821f050e0bec37986570f122602143c2030c6a18dc524862b139e25b407880f3143628fc14384810bf9273e31a8313060a0b6416a89cf004a05f474c8250933b18e431a8a4704ce18ac3c389818b9613dc45d46f18c7218d4523843904ce18dc52482af0c76290c1db81ef02a20bdc021815b0c56137418c830504421b9432a86770d1e1bc404a80cf05f6019405b812b028e25b217bc317061a071c17b48bb89de13ac014834e85ef18d431c8a470c76290c17b84f9146e13ec4c388e1118a18dc52484e506320c344d3851b1562011c45d48e189de0c6418b802d014922ee08d893085ef238431a86390c76139418c830d023624c42888635117627d44708637149218ec52184ef06320c5c0b3819b134e029417b88c492af18ec31c81950a2122ee47086390c6a291c31b8a490c760c4c182857d11762f1c2b48b630ac614445e58195123324645a648bb8c6a18dc524863b14860c5c18688ba9233094c11f802491c30c3418b86350c76290c31b8a49177222ee28d81c7134d1dae37e832a8e931d2427a47098ace2ebc31a8aed0b1e0cd451e83e716f11c1e31c8635148e18dc5248313061a15e42be823713e91b3632c876e890f0374472443586260c342bc8236867f0c5c18681c285ef03fc0d9851b008e018c55841ed8ee21c22096c31706261b32012c63b0c7218dc31a862b09d613945098a0d14220bdc50383b3086a13e40128487025a26740f4851b0aae1db432b87070ed607b419f476b8ed6010c31a8ea711c20bdc50384ef06320c5c0098017014a22ea3b5c6350c76283417b8a07076618e450884f90c6e284c096899d0a3618ac0f485570ed619543688487178e15f44f582b306260c340de870b82b608da096c635090e18ec506863914220bdc50384f90c6e284c189830d12ae15f44f5812d141214645dc82370d8318ec31c81670a2d07b619183fe825b18d431c8a111d4e2384136814f05ee281c21a863b141a0ecc5be81ed0086016402b8919117607bc75e86770cf219ec32a86570cb21a6434886f50e8204b406841ed96fa18d431c8a110c6e284c4ab857d13d63a9c470826d0c76283417b8a0709f210d41d984ef09ca0c5c186838503960c8c0ad8167067e260438581ed031e197436049578c6a18e45088ea711c209b4243863b141a0bdc50384f9086a0ecc31b8a130c5613bc2728bc70b9614643c68a090cb21c245be833f12ae0c8c1c24b7d8c6a3a9c47082f7140e004c00b8eb111752a3e0cd8168890f121c31c863b05ee143a505c1670385255e02186350c76283431c8a1105ee281c27c8435076618ac13685cb0f12195c4ab814f0cf2246402988bb03de02624abc0430c6a18ec506863914220bdc50384f9086a18dc509862b1d6e255c28c88bb00ae2822243c6350c76283431b8a130c72284417b8a0709f22ee428c8a090a3626742bc843509d60c6418984870086015c02c88bb1232255c1368ea511c1121e31a863b141a18e450882f7140e13e431b8a131772146c4ce8317061a071a012c2f7066618d450582f70e2a139427786350c6e284c31d8a0d05ee281c2438a09070a010c31c8a1109f20c5c1898bb90a36267402b805911762464749826b04da099c4c088e113d6059c01281a08e2b18ec31c850e890f14641928b7c85ef13bc547801309d60d3c27b8ec1064618d431d8a0d1d6628241d78637142614642438639142218ac189830d1d46010c1b887130e2a195432c876b0f42155c17b81e903da18044ce89810af215f47574ea38c6a3acc5048a8f002613bc18c8317014a3a8c45d4ec1951e004c75fc4eb09de0d32759ceb317393ae619683fe9d672a3c00986350c76283431b8a1309de13ac272851b1d92267475888bb1d720e141a8804300b213dc48c8e9314163acc76389569d672a3c00986350c7228442758319062610e475949578c6e18d450982b5091618ec50683b703de054431c8a110c560c644ab4e938c6e18d450982b5091618ec50683b703de054431c8a110c560c642bd843112af172c3c387890caa195c34c86790e7e043404a84d501be049c0328e9312ad3ae631a863b141a18dc509851b133a3b2454780130c72284431584eb09ca0c64189830d06460cb4505857b0862120c75f84f70b961e1c32a872707da037447080a91d713afe547801309de13ac1a74a8f8c6a18e4508863b141a18dc50984ef09d60c5c1898ebf09ee13ec4c08ec1151a0d440d0851b0a3226745048167065a27ac2cc857d151d3a8e31a863b141a18dc5098519156201247514ec18c6a18ec506863914223afc27d80291301)) (q (ReplayFast.packedGroup 6 0xc1403280f0804318d431d80810042002c006807700f2278c2a280231bf22bda011c6350c76020475388e9004201d44be807914a212cc03b89e305b2001400689a709ee002c032863914d209b421c814f008618dc535862b09ca0c64189830d060a267405c859b004a172412887850f0e197c32a86a10d3204c406f8117127e122c07088e51462029c1068a00804318d431c863b14d213bc18c8317060a028c0048023004219fc28b8acf169603c60ec81cf13c5020631d86350102002418b8305000a07644f189190c7618d42778e7d0a89020631a863b11923a9c4748081012328e400b8a86810304ac07886350c76232431c8a691d4e23a41368439029e18dc535862b09ca0c64189830d117613dc1168065001600340408a51075a0acc4f1807d12fa12cc04882f303ce26cc47f8a010afa029c2e5893f0f0a045c32f80df0e11024631a86390c7629a475388e904da10e40a780430c560c4c18280950cf20a1432b82d501210ace31a86390c7629a475388e904da10e40a780430c560c4c18281e3012a19e4142865705a602463c480250b92166c12c4081845a0034032812b117613dc31a863b1d4e23a446480f10c7229a41368439029e010c31b8a6b0c5613ac03f808112fa278c16c81e3050a025404884cf0762033402981331d1a1a8452d865f0af61e142e542858c6a18e431d8a6904da10e40a7863714d618ac18986790cf6195c32c87890dea172c17d857d0566280447f89b2845b18ec09584ef062e0c141168e751cf908b609586350c762324528819d13c601ac564419d862e0c1473a412b8c6a18ec4648ea711d2053c0218989002a07ac095833f033a195c33c8099012201944c2419d83d6005431a86390c7629a41368439029e18ac27784eb0d221af43c480d1016e0d3c27b818d0b9205bc2cd899c825718d431d88c9131207ac75388e9002a18e4534826d0872053c021863714d618ac27784eb09ca137418c8313061a0c140028007001200c40a3897d0256026433c86570d221e24068899d017602e42cd8a5d004a17242e3841d04a213dc2bd857d0696296c500832d07ae083402e80fd022d04ae31a863b0c7213bc27584dd07620eb40298a51073a0de4288834a81e318d431d88c90c7229a475388e904da10e40a7862b09de13ac26e819d01e20ec41d683b500a6294451c822d131200540698a7f0d2a001400380090cb60e7456f878f06f22674095834a845b18ec31a84ef09d613740148985069a02041bc85410735067631a863b1d4e23a418b830503c607ac0f389e3131226cc0be819d14fe00140ec412b8b3613dc2e440f18c6a18ec464863914d23a9c474826d0872010c31b8a6b09d613944e78017002a28e44c488bb09ee06744d9805f00b603c42bc857b1d72296a078c30d09ca0c6408b86370c6a18ec53582b30c7229a475388e904da10e40a780430c562bc42e585690f1204ac573865712fa1bcc07882fb050a28c20cec01306260c5c31a863b002a26244fa819d02b6005c51c88bb09ee18e4534826d087218dc535862b13d623fc500857d045a08824fac63b0c6a137418c8305001a003c0be8abb028e278c033897c93d718dc31a863b14d6139418c8313061a0ad415782ab127e2804518811711fe03c4006817d12fa2aec03389e2939f053c0698099136b1a443c586788257053c3c4878f0cae196c33c86f30d2a025417d812b019d269e27784eb062e0c4c0cf834f067d267631d863509d613741898305084609644c3ca5d017a009222ec45d14c5261631a863b09de0c5c18c80a3119213ac26e83ad076a0ec45288a3900a60e743d4c37906991ba63d486e893030c6418984eb01b125b673b810c92631d1434a49199c0a2d12472c2b5021d1b3e2be8eba8aaf155c5b9467f8c7618d433f84f90d9d19fe31d86350cfe28e2462c7070e751e76348878b0e7d1dfe32c867a8e131a8409847078f521a82378c5a90db61b9e3ca877e8aaf2a1c19c8b9883d318ec31b863503d2155c53546d396c62f2c189830512311b4605288c88d9f13fc4c4467f89f6261233bc6390c6e18d453685a114bd155e28e89b483d318ec31a81e889970c5c189830d060a00240078e6e867f18ec31c85170c6a29a44748989147213fc00d8a8a83d3146428f89b280a7014c31a863b148618dc52481e90a360cfc4d3422d8b961b943ce878683d307a45b18053166218d411689f5042e2bba116c313061a08b2243c349066107a602987070ad22f1a0dec65d0cfd04be18b80530c6a18dc524863b14860c340e589a70a363aa2029c0530c7218ec288812f037a18e431a8a470c76290c029898709f61c220dec12f0c7218d4523863b1486014c4c384fb0c6e2924189830d037a07a45dc85ef050e2f0a1fdc317060a0bde0ed800d03b90a1e2b98230843f11d458f41e98c7218ec0298510837b18e431a8a470c76290c029898709f614445de412f82d6014e17b804302b618d431c8a470c6e292431d8a430c56014c51b83b309f204bc4d3816713ea0cc42be81bd0a1e2ef20dec6390c6e13ac27285990ace0fea097c1e90a360acc0de85571cc61b42029c2f70086056c31a8637149218ec5218053002600b4462815103de0edc04c86770caa1b4409789f502ce269c28d82b3037904be31a8053005e239401688c50c72291c31b8a490afa) (q (ReplayFast.packedGroup 6 0xe0c0974023812200ac31d8635011a298c2388023016e18ec31a84eb09ba0c641898305000a051c20e897d14ba02ec09640918046024431d86350056037c0b38a5b025618ec31a802b01be18e45348317060a0c341898023016e39bc474826d087213bc18c8021014a23240468a6308e211d431b8a6b056a122c0a6862b09d6137406680150216262434c86550f0e22ec27b85cb0b9215e42be859b140215dc20f820f130d059e31a86390c7629a418b8305061a0c4c01180b71cde23a4136843909de0c6401080a5119218dc53582b50916053431584eb0af602a40d0810b0caa1a6c34787870cae034c2e58729002e13dc1f68a3906460d42095c6350c7613bc18b83190042029446484eb14f60124746812e812318d431d8317060a0c3418980b71cde23a427783190042029404888c8811b008c05b86350c76137418c8305011a12942548a5112fa01fc0a3408d889e00ac07f80fb0056037c01180b70c7618d42758319062604ac0b380d9011a23a405382111401059e18683050535023601180b7004218ec31a84eb06320c4c06c8a95011a23a2095c02b004602dc31a863b09d6137418c8313060a0a5c2b5857104aa107c0128a5d017a04b2015c023016e008431d86370c6a137418c8313060a050c4be802b14c6038c2548a9903d223a405c8025011a029c500812b164e17ac1068e8a825718dc31a863b14d60c3418285d70bba28c4106829c811b18d431c863b14d209b421c863714d60ad4245814d004218ac2778319062e042c34c86550d1e1cf406984d500260234368402b804602dc31a863b09d60c64189812d0c6a18ec015812b14b602a4570402b8c6a18ec18284dd004602dc18c814312fa0c3409180e11462059c52d81e911d202a401585d7053d07a601180b71301059e31a863b004602dc18c84eb062604ac096c0d911d104ae31a863b060a137401180b70632050c4be84eb017602e452e802507ae16dc20f402b8c6e18d431d8a6b056a122c0a680210c7229a431584ef06320c5c2bd84310bfa1e6c3cf87a30caa195c32d868f0e7a1ca434f84d507da23941b5812f06b629441d683a9119228e405288e10056004c4c488e904d6034a011c023004218ec31a831706260c3418281cb136604ac09681b7153504b609586350c76008418683170046072c142412b8c6a18ec011812b0caa1e6c31b8a6b056a122c31c8a690c561b3c30084351401008e01182370256195439386370c6a18ec535848b004218e453484ef09ca0c5c186812d070a0c8c1968a5b0af610c41f680a911d200bc0e38168825b014c08bc021062e0c340968117156104b6010863b0c6a0c5c186804d0441045e0e381e8804704ac32a879b0c6e18d431d8a6b056a122c010863914d218ac27784e51472008c52d857b0c020ccc1c28053064a07a45c0859902ce04b2011c6350c76045c09680231402029c1164221838e26ca096c2370c7618d431c8a690cfe145c0038afe804708dc31a863b02ce064c0cd89b3025a18d431d802109de0c6418b80a11192011c55080231525045e11b815b0256195437286370c6a18ec53582b50c7229a41108a01056615e4169819b0c7218d427584e506260c3456f823107fa045c20c824f0b750b4e31d86390cfe145c57642b38c6a18ec31b8a6b0256195431c8a69056a1b940ad822114020acc36081670cfe2bb2159c6370c6a18ec53582b5025619543cd848b0c5618040a6869911ca0a160dc89b2844315f41338220846f04ac32a86370c6a18ec535863914d20b4c2bc857d14020acc14280210c6a18ec277831706320294464863714d6122c0a6812b0caa1a6416985790c7229a42be8a0105662394024812f0342296c275823715c90ace31d86350342296c27783170632008405288c90e2618dc535848b09d6139418982b301ba0ffc4748323065a014c02483b1067e0dc2169c63b0c6a04ac32a81a114b613bc18b831900420294464879b0d3218dc53582b5091618ac27583130c020b4c06e88e9014e2804159823706a20cb40298049067f07a453d8167002a2622159c6350c760c6418984eb01ba23a40538a0109de0c5c01080a5119228e419f82b302ce011c4d942d38c6a18ec27783170632008405288c90c6e29ac245814d09ca2394024812f070a0cb4142ca390c6a18ec27783170632008405288c909d60c4c06e8a7f002e23a20d0c6350c7613bc18b83190042029446487270d3218dc535848b029a18e453484e50af610c414288e507da012419181a0850b18ec31a84eb06320c4c0548284856718d431d84ef062e0c6401080a5119213ac1898a7b002e0a1606e88e8846f255c31a863b09de0c5c18c8021014a232409586550e261a6431b8a6b056a122c0a684e509ba3afc191832d00a601241d8810d15420dbc06f874f06a62adc23e845c83430e14097412b8c6e18d431d8a6b056a0534010863914d218ac27784eb09ca0c6418b868f0f0e04ac5008ea711d210e413680d1019e004c05480a514b6232400a8017131228e40d0815b02ce26cc023823706a20a141ff423783ce0c8c196805307621b520d0c62b062e0c4c186823703420a162bc84f70b9504ae31a86390c7629a4347812b045b3a9c474412b84ce053421c80a7019d045e5798af081e31dc435f40818f161a4203ac6f305f5008e31d8635062e) (ReplayFast.packedGroup 6 0x81a470c3c30ab9166610a8598919709540c045038a96140a089c0f702aa044c27948c987d20f4233ac6750d9523162e885109183194c0d648bb830a0582457c1d303591e7e12181788f3b1a8c17d479b889e0d623ccc1cf02f10e361c687190e111e5e1b387828f2b0ccc198843b092a13ca3c9c43f0ba11e2e0c28e5e8f13073c0d64787836e0592379c2c30de51e0e1f083348f03060c0b445878b7a161a39ec73d09e91dee06680c30d1639623bbc64f0dc2081a3b8c21b040d1dbe38a86d88ed30dfc19a476785ca051a3afc089009d1d5e2038d0e8eab0f9c195415f847208140c0818302bd1d4e0c181608ea319ac365474f842e081c3a6ce3b02c91d1e14686be8e8b0a343a1c209035e1d0610a81b302d90ae615c81c68e7f1c5c3d8473d9c9e0f4239dc33706ce0cc239cc71d06551cde020819d864238620a7c14f03390cfe219833e841b18bc10647338c7239c2195c31d0655172e31885ca8b9318c42e4410d829a0432085c14d0215185e31686168c3318b430c46158c5a1852049c15101250ca618e8328864f0c7419345c78c62171a2fdc62f0bf502660a8809881a7053c06940cf829e033a068c14f01a117f631785fc86ab0c7c1aa4357863e0d5a1acc31f06b1154e31985528e371d1439946ed8e8a1c6a351c7450d45000e37680028dc71bb437146878dda1a1a336c6ed0cd91a3639c868c8d0b1ce4342466b8e7219aa332c7390cc91c663b887188e5f1e2c39747298ed21dea341c7690d051c9e3c0875e8e471e543ab46638f2a198a38ac7930eed1c4e3c9875489eb1d4427a44d58e8e1352384c74109a91bee39f84d48def1cf426a46f58e76135217dc6f705f5194637a82fa80071944001445f8c7618d429f43d58c5e129c2ec848108bd0f4619083d082970c841ea4131829604c204bc151012d04ce0a58132850b12e414242b38c6e0aca192c1590649036e0ab80da812b054404a46f988863a32379c6371cd51bbe13a8e6c8dcb0dbc4e640a582b2029204fc159013d02760ac809c8147056405140a182b2028208ac155022904660aa8118828f054c0a3414382a6050a2afc63b0abd157631d855c8ab718ec2ad40dd82ae037206bc15701ad03660ab80d88c0f18dc30345d58c721752314c6350c51174e31c85d28ba318e42e845cf8c72173a0a0c153028105160a981448c4f18d431346258c6a1892311c6350c45181631b86048c0718dc30142c982b20b2236fc2c50e8506360c682fb0de61af63c586bc8d7f082c35f81ae8dab0bec26a8e7b0df11b4637782fa8d9f0bec37d86f88d83082c0d886bf9cd21b7a326c4f50ea21ce43268041063e000a353c0411c350ec627a8e2d0ea21d3439c87810e461e5c1d883d4874713d46ff8766873f0e8c26d839e8d3f1a7c5a746a58c161552350c5ef17791a7e5b2823f17a11a6e13f8e568d3308640af46758e7219d234ac32117291a464a980691171169e2de85a68d1f11c41b2467f8ed21e0a33ec7690f3119ee23a874e8cef2f445b28241160d197e035806d115d197613f8e5c8cb7380c72e4659836606b232bc31d16e519560b284f51d561a9a300c63b0c6e008453085db144d117e22f86170e6e1d143d845ff8bde13d42f18e610e9916de3c087668b3f1e4c35381608aab179470487968a6b2e542038afa899708e471644a59c920f5222ece4d02ed10d64e285db13c10c663058534804b18e431a8319004a167c2ce89bc804b18d431c8319004a16844ed441f8ea613d21d8c5a30bc90eae2ef85dd004d0dc64cf85db13550dbe298852f00410dae034806b12950d464a488c0867f0534054826901a50c960fc80a0863326fc71189d885a737f40d542c98796080405142b385921812142c3b91d0909ae1e0848f09e508de3198554845b18dc13c85930ba1046e0aa811a844307e40e3420d856a17fa0efc43d097e0eec27941a189aa2314099410f82a20124244810e833b09b421c84d50f3a033a06dc44101b1009e31a863706320c4c013800b09d6001406d88eb15d62bec0668a8682cf09ac0c7411786f20172013c0210c6e18d431c8a6d004e28ec27c8b990e2a009e31d84ef022e009c0ce8e7c804f045c0d08529004218d431b81df11960edc0f781510c7229b4315831909d613741828013000e00a40138147131623ac4bf84fb04d610e42aa876f0ee21e3434985c901a2166c0b3419d8c7618e427784eb062e0c141a78e750a21045e31a863703be232c52a8117033a3a6431b863514aa18ec4f4854500d62b520cec6370c6a2954106811703be232c31d831909d61374189830501b6051c475897f00d229f456a80150a8a06744c5420d822e00841d586350c6e077c46581ef02a218e4536862b063213741828013000e00a40a3898b12fe13ec0348555012e1dcc0f4c7450cf9077e18c84ef062e38a208bc6370c6a008431c84eb09ba0c5c18285290a5e27a40ef84cb02fe003c4758a131cfe045a0d0c4ef09ba0e8204ac1ef076e02520b3c0bb0846297a08bc423022d04be59781b71771045e31b86350cee045c52f412d8f4604ae3a2869e822f02f4585408d811a24f449580ed11ed0236046896501c628b2048c65d0d49023607480e112f500ae14981ae80472d2c5df823f16c1008631d863509ca0c6418680210046046c49f40238046008427784e5022e)))) (q (q (ReplayFast.packedGroup 6 0xa041f1c1d103a627445aa42818d3e2eac1f1830d060a182c1408bd50ad20a6c1908bcb0f520a3c218831705ee10d2218c51b0a5a21221f1cbab0c160a045ea85690f520a3c186830505362f2c31d8637062e1b4a140cbab0c162f2c34f83210c7618dc18b83050bde17fc13f828107c610c44d889dd034610d4522816888632f2c31d8639062e0c340d981c31d9623a21f1c69f079a15e42bb8bcb175617bc27584e51d0227ca140cbab0bfe0a0413f869f079a15e42bb860b179617bc308860f064218ec31c8637062e0c34296854d0a9e27c43a587490a2237ec38a818307c6084c11c817316aa255c0bd81c313ba26421f1c3cd0af215dc5e58bab0bde295453b86370c560c5c1868215041e16242c283e10862213c1f186d51caa09840e38a95133517fe34f83cd0af215dc5d5860b179617bc31d8637062e0c142ff82110da728bc2968aad03b6271a2ffc69f1756182c1e68321179617bc2bc85770da617fc31c8637062e0c144f9852d155a076c4dc89b70afe27924f9c63b0c7218dc53389ff0afe29622ffc63b0c72143c2bc8bcb079a0c845d58a5509d613941fc832d06c6113c2ff46d39756182c5e5863b0c6e27c44748a2f03662774108816c8d3f2eac3698b950ace15b44f9869f178a182c5e549f394a22f5234fc6d3172a15b45d585750f520a3c1868305053618ec31c86370bde28cc517869f13e22f442de8bba93e3152c50d47a995a62d9234fc30d060a2e542ba829b0ada1b4c31d8637062e0c4c51787a912ae076c12989c7140a14b434f47a9861a0c145ca857505361b4c2b68bab0c6e0c5c0e189a1036e27743058b328da72eac01386d30ac615b45da85ef17611b4e0138021175618d418b830d060a27cc3698bb10a3617bc5da856905362d7c14788631346107c0e1865312ae2d240d546d3804e2eac31c863506260c3418285670aea0a6c3d48b63178e1b4c1478957146a08bc2be89f08f530c3418285750536159c31d86390a1e144401380211756295431a84ef09d60c5c029851b0bde2f5c4d181c3038e066c3d449f3975627cc5508bb917762ebc2b385a495430c34182829b00422eac31c86351542159c56d8b63178e2f2c14785bd14692b6e01380210a962b562f78bce95432a845d849f3975615d42b48bb10b4a2eca4ccc63b0c6e26644f94ad38c162da2567ca8712f10ec61908bd107622d92562c0e312512aee10d8aee956f1e040d54ab5938e27242ec89c2935b18d41d585db13592ac60d98848955b2eac013860b0c6e0c5c186854b1436255c0e189dd035620ec70149d1801a2b6a372c6e513a110d621a802095570de42434a41863a386250cc63b0c722902345c4b505ba3a3a060c68b018125ae10d8a7a8a071d2c3918502925f24bc4b580e11431250e23980f68d3b23b44a380e91285043608680950efe1a72550c54b17652a760c1850480a71a840294a9b852606c254cc1b702c12a565e581b915692a4e32981ae951b385445d4a8b863a107a543ca2b01c224ea53fc03b1c1901c63388070948326945204999933214744ff4a4582fa076a4d2c6390c6e291428d89a4874739e437d431987460c6253ec1d31d3e00345694a7b9c7a29ce715820694db00ec03849dd979606dc59b49d1804e18ec31b89dd13a123a65df854b11d2148a350c0210a32009a2d2c021004e152c35044a5864212922ccc3210c7218dc305874b083e38f401386e70dc6283c2d2814b07a215ec1d583e1178e16641044a6b880e1292534c47106c519d633a807292a3256c4a880bd11a929961bc836086ab074c1aa4a638bf21b52530c28f1c59297e118816c94bb06dc4d74a5b9d5206dc0dc8a9c940328045d24a558d4e2e32528c60b179d29262b7829a92db0534158804d12d9291e2ba829a948723a42934a3f8e2a1d2251ece2513e928ee10e8162941b2834104435580820d523adc6bb0eb523060c188e486ab23041aa4a398c7218dc53285db145128de31d8635062e0c140ed81d9073214fa518c1b3035526de31c8637136d1bf637e832893ab07440ba46478c8e06ba21ac63b0c6e10d2300c6370c0214b44ea89c28def3ad437b49d58a5a2752516c1d11d39278622b814a93bb14ac4f0477b86421dea4eac5db13b9274e5b3828d16451d7e019875e936f274c4ea857d136d286e5e1860b177d284e1478a11806e1afa506cb8307a528263a587230a09281e7078176940316f45d449f5806e06b217cc2730ba505460a887090df61dfc040809705f2034a4f5c499057604624f4c2c5038d0ba6174814493c7152c474852493b72b0c56284f28a0316f428049d9898a0e6a4e6caff15fa0c6a3bdc4070ef5271622080dc937f074472f49bd847e05da4d9c24302ed1e060d9878093570c241878230934f07dc0e3499d8482082a4c5caad15560c6a4c4cb1b16320c6a4c3c3e50b1126162de8584930306b40d98169030605d24bfc3c31d11036622380d892fb0f0c4bdc1fb0ab9239610a816a8d6f08fc0bb818311c919fe33f86b691cb23940b549658bf2120436a49539ce618622b0c275033d08a62b081ff03f605a20ccc199045205aa192c3c5064924fe0dc804e91832304388493d86920cca12dc2730ba1095e12d82ff04ad24660c18e5e91ff0fcc19948f7831205da475c3f3066923a63ae87488d8f1b1c19348e5842a) (q (ReplayFast.packedGroup 6 0x940e1823b0346014c31d863916ca2ca42a58a5c804700940c9832100a608ec3a48e390c7618e40118b2916c206dc086c7530a21008e011823b03260c843a48e390c7218ec2888183021a0094596402383260094190802700a615ac3a48e391c7a38ac0d18b2f043e04bc71a802307f6057a123c31300a6009c2b2830d004a08bc18b81c303260c842b5823b0e9238e40d1863b0c722f445b489dd166e1a6410c8183132a14442a58bbe843f064c1908a55004e014c31b863516c238b413f828d043e17aa012c02500a6009c2b58313060a094c0078254804b08ec0d1863b0c72009412382510b7a09842a583fb13bd09860d18ba084a3009c2b58ba8848f068c013856b048e0f8c5e84247839a064c19080530476009c2b8856b0e961b9c39181a304a206040c1800f0a0214d42a586770b4d0096123802504a32d140d18e04804b091c0c98321004e15ac31d8639004a2d545df89190a21091e4ab8b98804b295401385710ad613ac26e8a370836009211dc23b0326014c5b180270aca2f1c1908e3d1c562aec104423b80a62d8c0138a550c6e18d413f828d0bd611d459041a388be29541cc8ac900a600ec5ae8a55004e18dc31a863b0a8207340c983211c0e382c0d8827f0bd611d41468b148327009c2b88b94821b06dc34c40538ae6009e52a863b0c6a04342a08a370c72009c0be8510804f014c5d5828f16ba15a45d28a55021a15d434a856f0ad22e745d58053075609fc31d86350a82073422f83990c7218dc2f780271c0e382c5cc8ac9140200ec5338a39035a14741ad81b31349014e02981930c7618d40868541039a295422f83991c0e382c0d8803b1591064e31d830d060a1a54523885c80a7014c5ce863b0c6a04342a081cd14aa117c1cc81931c0e382c0d581b1036e00ec55f4193861a0c5c0e183050d2a2cb42ba81b7053620ba029cb9d00a606cc52a863b0c6a04342a08a3702fa05a2029c05314aa18dc18b830d060a068c11d8193089e0d8c1bc81c7048e268211dc4eb09de295431d8635021a150451b8957069618dc18683050012155c50b829b042205f40b541a380a62eac31d8635021a15040e685d90476064e52a863b0c6a04342a08a3712ae13bc27584e503460cc419a8363069e0f6c0c9816b0b1e0ff20d1ca55021a117c1cc8bab0c6e0c5c1868305050a0de40e3824706e1014e52a8635062e0c34182802700a6146c0d18379038e268c123c16d04220a6a11dc6571091068e08686570c7618d42a081cd109104365d586390c6a18ac18b830d060a1a7c19081a30042009c12385630ad20a6c0868bc514ea2f445b280530a3617d42f9828f1c8a28d44d18b4f0386071c02b8957117e2eec0f783b71c5a0ec42e185c50476114c36a410d848e068c01380211756295431a8317061a0a0412880530a96146c130810d05ee070c4d4835b13590bde2b48ead1756255c0e8828f167504365d5869f0642091c2b481a3004e00841288e071cc209842f985f50a36014c1868305053618d418b89a30bca071c02b805908b6074c02188bf021a24aa128c2470ac61a7c1908bcb083e1b8c128428186de098612385630d3e0c84703841f0e92382c3718e2104c209445e54261848e15a40d1802700422eac52a863b0c721a84029854b0a3606ac4fa828f1d5a2a8c2878379066e0c9c5ac4251861a0c1412385690536068c34f8bab0c7218d45b1828f0b32082c2d08a34848f068c013869f06422eac52a830d060a0944123827f053615bc5d285ef179629f43528319089e0e1c1b242479756068c013825100421a7c190863b0c72091c5e386a100a6146c2d285110a1e060c19b8e07083e1d2470586af1c4209840e88b5112ae058459a426194aa27d4559832706f22e02123cbab0346009c1288247062e0c142f7828f16c615bc5e5826105ee2eac0d1802704a217bc34f83cd0642295431d86390c6a13ac27289e70af616f418c89d717720e1c1fc850f065a0d82130c1a3004e2eac2f78a7c84a32b545e242478346009c0108bab0c6a0c5c1868305048e2f1c28d85a51346070c4ab81db16a207444e442478c7218d40d18a35004e1a7c1e684eb09ca15ec1fe8a2283471a7c5d586390c6e0c3418282810ac615bc14d81a316c62f1c147843103462eac140856f16c60a3c34f8563178e0c34182829b0c720c4c2ec8e51176e08c44f741a38d3e0c84724869f050215bc2b18bab034617bc5b385d90bb60c8431c86350296100426585ba8347068c200824717560eac252869e83472954140856f048e10d434f832104a23ab42a58e070e4e16dc290852306ce0d841c381a30a65094614086350c7216ec2b78435060a13bc26e8317062609840ed82510dca002c1d042618c7218ec28882810c6a16ec2b1856f048e2f5c5d583ab086a0c34182829b0d3e0c8452a8637062e0c4c4ab817b038608bc372860106b6263c4cc852d1c8e299a123cbab086a1844307830d060a0a042b7829b0d3e0f3431d86390c6e0c5c517852d0a56152c4e38a1f03b607740b780650106258c123817b0a222e62123c6370c7228cc2cd863509d613742dd8a05083a098405b824702661a8c3754435861a0c14140856f0536158c34f8bab0c7218dc5e28bcf16ca17bc147843194660c8431c86351c5a107c11c86e30b760824200857f0e790a065d08bab0c16) (ReplayFast.packedGroup 6 0x28ac49188e3145218bc245826d087217243c6878f0d9a14745138537143a12cc1d687168127139c18585d70c0a05640a9814902aa13c418a8157011a18b434c869512ba22f4515892311c612d424581330d36079c0f781eb03c60dc45138983156a25ec74485090a1614ec5148a15143a10e400b83b500d21c240a8877f0202024a34dc1551246139c18585d70c0a28ac24582b502a6257425a82dd02ae238c0ac88bd0c5a052427883150d361b3c3d987911cce166c34f8a271d1213dc3508a290a0e28541da84370da91a86273830b0bae1814515815711c610e42e585ef17351a7e0a486cf0eea055c4718159117a13b418883b70a3a1b5427b84390ba628a234dc15312ba12d416e815711c6056445e862d09da0c440a4826904be09b41328983140628a44f68651144e0edc34d85d30c6e166c2d98a211cce2894214873e8d3713dc2868237142a1dcc21b87168ca313c418a85091d1104ce273830b0bae18140a98155011a1a6434a892314560ad44ae84b505ba056445e862d09e20c54294855d144e14b40f783b7156a055c4718159117a054c4ae8149062a0c0c0ed81dd00ca04cc501817b130600541348097812e1dfc32841338172097c3ce81328d33054c0aa85df0bb62b3a34ac15302aa176433dcac512c5070e18583150385124e24982608cef19241e94675836a058232bc03b0f1118ee13b844701b9046624981188c731594312405980b20f8a31bc2790b2a17520fcc1f9014918d61fa83f70219162e0db858a8c5700fc00146118cea06c2307c36307720d92300c4c90c4917fe24783330782117a2e2c37906bd170e1ad84348b770fbc19945b987ce0f4a2dbc31d0ed5169e24d86028b4b0c847254045808a01045c44599832a144a1c0c4f109ce0e041514045864e01141ad82a382b2055402e4045808a05640aa8327022e0a8c1e645578c3a14fa1e6c03f16250c9e01b8aa685472dbc151800506c20d9c27884e70a660c9c37f8e0b070a05640a9815501ea09fc04281cd1462016a022c15902a60a8c04281cd008a0554000803f006e2c7455780f500b609fc55842a380762b1a022c04509be155c1e684e70aca11ec2b482a28aef09fc07a42598836032a022c5a5008a002c2bb40458aae16642d28045001a15da022c303062209641e684ed09be106c0ac8155154e2e9c57c8b41080e090c02245a58b3213b418885d106c20d9c2ab815902aa13c4000844f022e16942a78005039a0d3400685150306169c72f8b3c8b4f0b1c5d145a58b4a0b1c01d8ad68b4b13b426f84f109ce00ec4ed45998aae139c26f83cd0ad611ec2b5856f0547054c0aa830b06060a8a2bbcaa700662b1a022c8b9008a24522abc57702a6055401f80370b32016c0d985a5163203d413f85568b4b00fc2388b128b330c4418583150606262c2388a9680b705640aa805a8b1f010401d8aca8b171d3410445778aee010401f8b168b0b010401b8aa88aef05540a980f502a60554185830300822eb44a18a468abf17bc521455786220c2c18a8303006e00ec238898b159a153c0e681ab0ca6000420f454f82b2054c0aa808506b601722a6c08100e904c625a82dd026114d615a85fc8a670ce4542452b81ea148e249811a8a431444289844904f207262c585d10ade08c20e2c1c50612072228ec1ef076e08da212c26d087203444da80968843109426c84208a0313a420d44f380ce0b6409944ef8992051a0e0c31d063e36b20dfc1bf0382014a275c39906c1139621f85ce877b0ef42ad44dd85da13240a242c787ca0b1a265c449088a0cca25cc21f0bd50b9e1738624894b14fc24cc54703eb07d4744445f896e043421e843b0665114e0a584bf066610ec0864435866a0d8c1988443097212341dd810c862712dc18944318a9614921fdc5ef0b110fe637b85fc87c7127408d43b18932046a1d5c16d04ea05a21b7c339064d0cae1e3855e863705a415f816a863306540b44317898a189a00fc0cd003d0c4e21e815e861b0fac1944305832a1452163c2c706550bde01d8002858f1c741e942a3853603d2150c15902a6055c473889900d2235a140c3c70ab509f6261814084d712fc0864267847a281a130c2c51d21094613e8732848f099c2be85c68477130417385b90c4908d6163860484670804052422f831214143ad8176843f159430341df837224fc3a889f4834711bc1b1419380c201740fc80a2804300843ca41138042044a0afc02104d5052e01081de825f00844e5410d804213ca029c0210635009e147829319bd009615082fd0545008e11a83070465008631c863b004e15940c983210476008c0128b35036e1d240108e39021a2ef2012c0270aca014c0118b6714aa15ac5ea81a3179e18dc31a802500422ef44ab8b510cf6074411f869b0bd5008601385650346008c5e7823b03260c8452a89e306ce0d8c0c9832100a62954013856b047613d472785650346008c5e7854b00422d9c5ea844f08ea052c4e985a31c5900961898053061a009c2b281b314bd008e11d81a3004e15940298a550ae218ec31c863709d6139418b8313061a00940e1822f048e008c2de812f1666152c4d789fd14ce296c28f85811432295c1bc83f8825f04bc12380230b7a0c4c02980270aca0c34012822f062e070c11d8639036e08644cb412f848e008c2de830d062e))) (q (ReplayFast.packedGroup 6 0x2144a583ad06d60b345378096859f0dc4134815902a6038445881eb002a0aa40a484f1062a18b416882870d9e0bec08087b303d2026426783b70c3225d4294855c8103054c04980e102b222c41b8808f0292055418584e7059e0204178825f04da09944aa8977129e19444ba83b7051202341f6859b0b6625cc25686170f621c5c1d1845b8b26181a1f6c15302aa0384144808d02b222c41db82a909da0c440a4822d0ba6096c1d189790bd613dc2bc8bd90bfa1e843d186cd0e2e184c28e428989da137c18185b10c72096a040c28901010aae26f8311060618942b9825282570c5418181da81cb13c418a85390ab9020604980e1059e05640a988b1011e05240aa830b09e2139c18a808103c607bc4a589750aba1154294853b0a7225a44b7808d09720ed425886050c320e8c39f408181260384167815902a622c41548371011e13b40a486cf00ea0bec3d2808103d210344b482ab129e03944bb82510af2164c1d1810f8bfa25e2072c09301c2054c155894f06e205644588149059e0aa403a808105f607a4206896908aa25d409586cf0e561e9440b80e50616139c22d86070af2165c4b884850152043c36383ec88b7024c15480e1011e054c0aa830b062a0e8c4bc820d0bfa15f428d894f14161a7222ac4f1062a142c744440d802e0ed4069834b82020262167c1530c6618c44ba865112ed0aae0498371014e2ba2143c01503d61534069409382aa024c49d824789ce0c2c10f860483cf137c18185630c71024e0a9815511e60b3c0ac88a306e213c42f682ab012624e41368439048e17ac1a584f7050e079c0f181ef1206242c49b853912f50a1e21c826d0c5e0554188814906161b3c3c885cb0af215f41438910869717b41368439048e17ac317815502b2228c26f814909e20c541818e89126e07bc1db86cf05f61e440f4893106961724732859b0a5218a21a5c7a5011e0d2c2fd85bd0ad62f221a5c155062a13c4744893709f224b43d2815911460edc21c826d0c5e1ffc0a988f3011e052428c892f069617f426a857b0afa049c091841f012a033c3438e42869713b40aa84f1090624d4196834a848f18bc0aa81591146054c479808f09be0524278831506062f341238625011a12d420684f71d1224dc0f7854b12a510360a9815511e612d4317815911460524206893703de0edc36786d50f2217dc2e5440d82a6055447984b50c5e0564451814909e20c542ae85290c321eb43d887b31cf21b3c2e581e30bee242c38b853b075a24ca123c62f02aa0564451808f02a60524278859b048e13dc2e487850f221e9c36781e703c607bc481890b126e25ec29c85290c2a0232123c59b011e2f34317815502b2228c0a484f1062a3a245e0893703de13ec28d86cf11f6240c3c885c7048e15e4488856f0ddd024e155862f0bda054c0aa88f3059e05644518371011e13b4188814909e20c5404985eb011a2f342068e890ba617545e089370b3615e42a581ef0c2a1eac3d98eb50d9e17f413284831222165449a440d811e05540ac88a302a623cc1418a91002e0054496850d11f50a0e002800715ba047c586424580620054548409389da137c1888303012604ce31285650ba1024e155862f02a6055447982cf02b2228c1b8808f029213c418a81570b3616c42d78917019602e412f8b0d0c3a157449b81ef051a1b443748244811f137c18185d70126189409985b10b5e023c149815302ae032c273830b0bae18140ac814902aa13c418a895d117a28ac49188e3144a280c317848b056a02fc21784af04be0b5458085ef161217347448a2703de0edc36a408f8bae137c18186250b36189c273830b0c0a054c0a4815708a2116c22a828305ea19ec317808f01c614244a8895b085e034637d872f0819023e317815302ae032c0ac814902aa23bc44f8913124202e412f82d5085e103458087350e5a17d434b86d10dea023c068428382a605542a941338126139c18585d70c0a054c0aa81330506154e07680e90bba23d2141c5d709be0c0c312859b0c4e05640aa86950506154c28480e3113e0edc1d689250a6e24722a9c2f5087209b4273830b0bae181433d862f08aa11440ac814902aa13c418a81510e2e13dc3c78e890b8e17c436a855301c6227c0f789248aa705640a988a903de257a141c4e70616175c302867b05ea137c18186270a5218942cd855305051a560a9815512c2038c493467b82a6055433d455382b2055428480e305b2227c48383b70a722492284c15902a622a41db83ad12be14dc4ac42f582a605540ab88cf01c62352141c2f305e20bd422a845102a605240aa84f1062a10e40a8871709ee1e3c3b98e890b8e17bc2a9895f01c62492099c5d709be0c0c04986270a5218942cd84e7061618140ac8153029213c418a815702663a2434c828312ba22f451588e31452289c31782b504da10e40f783b70a1206f434b86cf024a0484145c0950202033a141c15902a60524141828b06e203844bb897911621a544ba469982b205240aa8157124624ec49c88a311a624dc141828b0d2b18bc136843903de0edc36785098f221dd42e385ef0aa504ce2eb84df0606024c312859b0c4e139c185860509ee0a4c09943a381c2122c4bc437182a605540ab88d901c2234a0a8c63104da10e41d185c8826714a40ac8153029205540ab895d117a) (q (ReplayFast.packedGroup 6 0x24fa090c48b0a69043e1a285ba820f06e44fa4059858a0162081c4450c6d03c6176860081df0bb427740eb88920942073c3cb0465039624d823481a7127c15940cf86720ca205cc3e90b4902660f28236812f1d2438a8588812b381c705865681270e641b240438086054c0aa80f91625023e2e685108103182c2f7889080eb0e241aa4043808601d407680e901de05540a987eb1c3101d60a980750086055447780e7101a386203ac30b09ce020403a84b90c0901d604a815902aa010c071889f012624941db81ef02a60204046862d00ea12a417a808f029219ec2f58481179a2f4c2a58bc1012e1a5413684390daa1c5c2fc878f0b95025e0ac8155113e0a0c5488017002a246c28688f8812b05640aa804301c6227c0498925076e07bc0a98081011a18b403a84a905ea023c276831102920c2c27385290c321ebc3d886cd046e13dc04b86050cf6120438b84390d2a02542ea40978616139c25c40958af21eac75a87b10292055424085fd0e2e0abc219890d0b2a247a049c15302aa0204046862d00ea056402180e3113e12a417a808f09e20c540ab855d1d1214a427b82470c3219ec2f587ad0f621ecc2408bcd1cf2024c34a86510a0e091447c409382b2055444f814904da10e42e587170bf20eb4367891d03c614ec483408180ea05640aa804301c6227c254808f09da0c440a9814909e20c5404089250aba039429b8247120e247404280930cf6078c03383ad15a22b74317861d0aca2b642e88ad70d2a16fc2e08a62810301d40aa804301c60bd404784ed09be0c440a9830302ae020404a80970d2a0a240698913019602e4586861d0265025e294815902aa038c44f890700ce0edc0f786330fea03ac25482f5029210e404987170dea1b5c3b9870703aa08dc27984fb0172281a04ac04301c601d426f83030129020603a804301c6137c1818081012b18a42cd80950d2a024c02182f5087209b40ac815501c6227c1db81ef0c6601d425481490616139c18a81510daa1c5c27d878f11f2171c2bc86070cf60a9c1578a0b1219025626f83030c5205640aa80e3113e0edc0f7863309520bd4188815302920c2c273831502ae0a2406989130196248405c825f160210bc582854b139a17343038b0912ca19ea040c15902aa038c44f83b70c6612a417a81490a5214f448e80690126020434a828901a6244c49080b9085e0682040c4390101024e0aa830b09ce120423f8929123e1634303408182b2055444f83b70c6605241c6407582b2055402180e3113e1fd407582f5011e054c17982dd024a048416c82d5011a241c48980e50512249434a83b7084a005432788f90d7205ec0b9812b16ae1874155404382a60554040895d0126289c02182dd05b2023407289c280870554040892302a6257427883150126289c2ae8247150e0ad4245852902ae238c0218a29087209b403a8159117a023c0a48095011a12d430c87b10f661c5c36783ad03c6287429d89c2812b13c418a855d02b222f40a9895d0292039429b89c3143a078c25983ad0da9024e0ab808111c6010c514843904da01d40aa892302b222f40a9895d02920c2c273831503de0edc0498a870c0e025c04a82ad0562040c08389ed133e273c00a8a0b1305025e0a9895d02aa0b740f3808c812b025c1db81ef0daa0bec082810903d224c404a811f019d025e0f78096812707bc21c826d056a024c04bc129024e048c17d81e912620a2a049c2b509160edc0f7843904da1b5426a8125024206f404a8101029d010e03a808102ae238c0aa892302b222f40a9895d011e13b418881490616139c0b3804304d2097c1328983140627b43288289144e02341db84b50126181c2e88251150e166c50a848b086e1a2a049c15711c60554491815312ba05242bc85950b262884543848508660fe203ac08102a6257404781550616139c3178a79043e2a1a021c08103d6059c049815711c605544918159117a054c4ae808f09da0c440a4830b09ce0c5417d8e8300ea07a449880f11d6a1af450a810f1306005419f8a21012e181c2ea8a8709ee141c245820d031e289c0ad83b70a3602644cf80430395043e04081eb02ce024c0ac88bd011e194408783b7144d07ae0a9895d02aa0b7416a808d0512280a0b3c1550102248c0a9895d0616139c15682b513da116c543410f82ae238c0aa892302b222f40a9895d09da052417d8e8312623ad40788a1504a2025c5108485086602a436a8123019d03c649881e9086e103204bc5790b222a1c24585fc8127056445e81eb03de260c3288a268103023c0ac8153029205541b8809301c20aa44588081099a134c2688433085e10dc21c897112e625a44bb809701a60234078810f0d9e07ac0f7894108aa25d2087c4ed02a609a41328941129e165412840f189da0c440a987b30f4a185c2cd85d10af2164408740d389da137c18883030b5e04ca04bc15302aa0b2c168895505120232040c153012603840ac88b105520dc40478311029205541858081128200540f58269059e023404b89750c660edc14382cb12aa0a244bb84fb01a6273c04c80a70cf2253c73c86bd0b96059c2bc870a81a709a40f5801502a6055418583150086011c080869d01a6072c349815b01e2059a143c26903d6005417d828703d20d2a04bc15902a622c40a484f1062a157429b80e512de) (ReplayFast.packedGroup 6 0x137c278839d06060c4412a81c303b60c541c082b304190e060ca8180841b137c278839d06060c4412a8b5b158e2e9c57c8b9f041a09040e989ba845f1afc0d6827f0d96010c387879a841f16f4117420d9712083c5cf41db8702002c5c4804103660f34106823708de15c40ed446f95ea2ce40a981550ad62d4c12085770d7d08365c48041039206cc0a981550ae6083414c43cd9712010457c83cd053215cc58981b316b608f43a343cd971201040e481b302a6055410643818392163c70c429989be0c2c273830305310d4626f830b09ce0c0c14d84770085076e26f830b09ce0c0c0ed42cf86160c540e34299853e11f4021423789be054c0aa830b09ce0c0c14d82370085083e1c48ac6841b03d413f8e2683b70a6426641c9863e2e220d4c15902a60d42089c1a903660d9c08981c90ae2010c27684df02a60c2c27883030ba507260d9857506460e042378471008a0c740e48e2505aa0b3c59241c9961e2dac712802a8227072418e8113168e02545664113863a044c02280030c8a1c0c705875506220c2c18a83031572195c5714113863a13b426f815309e2010c089827f03b6000c32287031c161d542cc41db807e00ec55e41c986460e0418e815902a607241cc808506ca07340228e0083930c8c1c084ed09be054c27883150606076c2a78043022609fc5cf81c903a22d020e4c31d03561b2c1e6864e835300340e1820f0b5a0c8c1c083150606077427881c91d12137c0a981550616139c0be816b0baa0a1429f81a9041a189452480f48bab010c10885d48393002427684f1069a06540b584ed06220c2c0e483048b5b070c004832309da0c4427885ad069a15b418285670ba116b61078315060607742788e8909be0c0c2b8856d0aea18942ea82850a7d14ce2998b968b332ae401d81ae841f13c419184ed038600241a681b306220c5418185991d120654182816b0302003c2d6820f04a916661b385e3173e13c419184ed00120d3418e85991736278c5cb435192920d4445a806d11550d460ac815306a1178e26f830b0606150c2a08285008617a414d856f0c49175627684df02a60c2c27883030086044c14c45d382260a7a06dc27b01b5111e22380d68b9b12541fe41918322088c0b545cb8e521d622e4c1fd0149171e2b382308b830f1402a849d070516fe0fb89e88b2b0b0408d44d18642193a1b6c36d09a1123624684bb021908ce11985948b673a1c23d45b186123a4203dc4c700f605022d7c19502d5165e22485ce877f01741df80790325165621d826a8b27123421d84b7021916361bc83308b1701fc07e4557863a05e2248c3bb0921154e19087208a9b17fc19a453d84fe047407e453b839e00ec22d45398d0602c229ac3c712f5147e0cd816a8a3b08fc3cc45118d761ada0d4c3650bce14fa0bcc23d0e9638647168dfb035205e2286ce0b1c561d0a284c1d105a70b4c10a82090db61b746fd8e0b156e05d2169c16b02da060c0d982d302e9141e5c185b889e70f0c277c1ff0ab9133e1cc84ce841b0d6c106847a805700fc01544d583fa028a269c4c10c45133e1f3836106ca0d9c22784ce89a300dc4e044cf8e7216e2061c0cd0185133623c8042897309ec38f44b583a606c2212c23d051e10920d3c6af0dc605940d3820889670a3c32d41d58606139c185829d03a912be10d84ae89631b8c257c28f04110a2e1458160893f0f9c2174481807e2a6a194c24109010946128832889331abc17941e38432078a248c4e309b60f0423d835e819f0c740678748891307444c044858c9626721fdc21b07f5120e726823d14f623040bb41519c0e107c70586e302a11206686823d1a81116e11e8e1c88ab086c6b9431785d614f418b4439847a1dda15bc2b7046110de0db81ac886b0334059443388ea0d8a217c407029d10960e88e56881b0c7417a43ff87d20f4a1a5c34b083d0b5601f82d487f306e40d741e1806e06d4709418d83c206321f6c0371c310f2e34086d8874707ec744438d87ce0f94623437b842e311a1b8c0350c9d0dae37082088507086c14141a7834e000a1aac1cf1d350d2e357832883d30fac10e81e8867f11d41b24329842e058a01cc0391c3101ce3398072850f06dc14342fb9a960a346cc42f580763862179c2170f0d0bc62278a0c85b317bc4c342d5851a06ba168c18313790b3e14781ae83d70f940f5428b85161492165c2410de10b1e1f48676858b187424c855685673a242a142b187ca0f9c67f42af87d2053a156c4d709c21072100c1fb0402017a155c7290b1109361268180855317bc2f142a782ca149c145c7270d510a2618e86fc850f00fc1468e2683bf0dd40ef426184c2017a141c28d041109ae1b2860f04d509b626b84d907fd09a625e814084cb07cc051425f82c6094653986aa848f0bac31342458922180a11bc0f508f908d63b78588819f38840674233891a12541b141cb839605ec66641cb87ca072a10fccc707d63242106c4bb0a7d07ae10c81e9863a38f420f85b70e521abc2c4851f02c9079e18e864c83cb115c2d241e3851e162a0efc37b0219075623d804283970fac64941bd807e29020b3c36102ce0d920d0c5a5031f16dc227836706c505ee1f283e7192d059e2278367058d054601f8744829f0c8439e414980761842099c03703bd04ae244896c825310d41b04123806e))))) (q (q (q (ReplayFast.packedGroup 6 0x72619c8d90825b06d451e410b825a042a0e1c21d187d06fe2318362835306a4639828d18bd06a6149828f18ad057e0da816482b30564603821d17d1056610c821717d9055e1a0833082ab0cc41be802082a710ec20d4003800608ca0a5c00304d504be001848c8257000c2c941298006077a08bc0030c69043600181be81c3000c2e140df80060c4a064c0030a9901d6001845e80c7000c229405b800604a2010c0030041014e001815e809b000c0a5404b800604ba022c0031209010e001810c807b000c029403580ae07e2001c043089e000c02280428007038401a805b02b2054c0aa86451c16000c08b8aa704a603d2001c03d171207640648405080603840018711009a29c401a80df02b205540ab81d500ea0d641b38063074e2a9c025812b00922252064c0e100062e44064857516b5038601a80df06420e6c0e440c98e4a2ba406482c50192072432786e1006a082413f825e819300d406f839b07a600f40ec803501be0e6c2038ba715d20fa42b18ba2809b016c0ac8155053a00f40ec80bb006a037c1858315154e01341cd83210c8a382c0e3803504b2054c5cd81b9035e251c13f8475054501360ec803d017601d45c481c905e2013201ec03501be00f41cd805b02aa056408b83270aa500f60ac8155019207245c48ac7007a000c388835706ce01d40318aa706d22e6a064c03504be09fc128804503920a7c5c4404384a200d6021829900b605540ac8117006a038427680c909be108c0ec815302aa055c0d487d50fd602ec3fe40359626016c0aa8159022e2a9c01a8e18808703845d381c30ae2016c0aa8159022e08340ec8b91080e2e4402d815502b2045c55382a10aa61b2c227804304a709fc1a841c384a6070a106c03f0419070e2b88b9116262e245538b9b007e11640e142a189a22e42070c56f01c1075670f8b8881c315b40ea405b80b603845b740af819a396434180ae841b00dc54b41bd839e1b1432b405b80b62dba025c15902aa055c10688cd0096224a02dc05b054210cc0de8b1285430c740ac815500ea018c2c28e18809b0134167420d82aa055c468815902ae23740238896809b05640a98155009a23c402388ac809b05640a98155009a012c44d405b80b60834150429f82b2054c0018e0d0e2207341ac83870109083614f820d07990b3e0ac815302aa2514476804911490a7e02d82cf03b2054c185830306222b0c1e6832116ee096414f8b1107bb047c40643cd80b60b3c01b86451c1606bc0dc8b7a862300dc0ac81530622003459e8e0d039a0744042839916fd0e6e5c882591625016e167831d00b600dc32786cb06a306bc0dc8b9a80b7016c5534311863a2dba167c27f02a6055407a82cf16220a4c5c242cf84fe010c0228a408547010c26f815302aa139c07a847a85430a8c552425f82a6055407a425988e20942117c337066507660648af88363086412f401d803a05da0b1c18502c506a65898ae902022a9a064c0c90086054c0aa830b060608bc07b8573053d038627884e700b60e12064c00b045e15d40078b4102ae054c0648401000e032c11c800f06a20384563804502ae054c20080cb04721e6426886b881c30c5418181d9008a05640aa8acd1512073c3cc86b51c1606a40d880e1022e016c5bb41a982a6055432e80f481c30c440ac815302aa0c2c18a8303159a262c4c481cf0112227407088a6819308bc2b783150606003c0ec835109da137c0ac815302aa13c40ab8259059e045c02e800700b60d6c0648b3d15862a0c1a682a1039e06a400b88b6859f0b3c0ab84ed09be054c12c83150606003c0ec835102b205541cd8ac1153e0f341ad800701922a0404488a11166013446143cd801e05640a9800701922a041e680890cbe231a1cdc15709da137c0a98259062a0c0c00781d901920e6c56343cd82b2055448488b7008e26321cdc15902aa073c48488b7131a011c5534351845e137c0a9815509ce0d4423c86b108ed0d462ba822e85e30d9c386422f845e2d6a089c8fd119a02ac480405b80b6044c151429d822e094e03a805a845f003c117820302a60554185830302ae094c065857107ba010c07b829c84a708bc1018311060615b412942c5842a085c03a816d16550ace0ec854684a3054c0aa80f6849b085c1284237830a385a0eac56b03a908be11784ed09be054c0ab82370ac6096211bc22f0406158c1888303001e094a117cae9045e08dc5c88ba302a605541f480f501ee09fc178422f96262e44117823784362e8a117c20306160c4411884e709da0ff411783e9174508be0a98155121e253407180e11419075626f81d4841b0c7418f8b7483b7073c72f41c386d238ca03ac1db001a01d410684df09e20e740e1822f0ade08da117c4f10589070e2c781c3039a072474a41c38386076c0ca822f041901d60ed820d03860c54181835103ba01d40ca822f849a0aca03ac3150606137c278839b06a207740ed8009036613b41a783cd035208bc1988367171201d45cf43cd958e0d4600681da856715b42b58350841b076c00681db001e2be40ed800f041a13b426f842309e20e740048a85158e2e9c5748b91019a101c150420d8aea0832117c53316dd08360ed800f046e06cc10681cd0ae213b426f842306060c4412a858f02b2054c5ad8ac7174e2e2457c8b910482101c348822e841b) (q (ReplayFast.packedGroup 6 0xa42c38183063e374c2cb801f127a372c04e85671ba2125c27285bd066e00bc43b87e505c202ac67a409d863e37340a982751ba9007e2cb831f003e31dc65e8dcd02a637542c38c0f013a022405487d104eb17bc056c5671ba102a63e38153063e034c3db8cf5015a02a43de87b504ea27122cbc31f003e31dc65e8dcd02a63754014858707e60fc46e886030bde0a9c607809d09fb02243e842a7863e37340a98dd50b0e0fcc6e885ef07e2180c1538155863e37446e983490b2e0552153c31f1b9a054c6ea858707e637442f78cf5092e0cc40cd83671ad206ec10e82a686b3047c2d4401f8052007a126c31f181e37346ea8dd10bde0c746d683f1088e180c27e8cf4805315b42c3401f8b0e0c7c00f85d3005207046b4824d082e104c1a1c56706860d64021415582aa372a1a1c37d0686121c24b424d863e374c2c381831a3e0c7c2ba8cf51b36090412640298382007c2e9819b0b0e00a419983f3092d174e18f8c0e803f007c009858702a60c7c18e8dd51b5a37346e98dcb0baa10f41a784e306fa23ac2728dd10c06174a2eac5870ace125e18f8dcb1ba6373418e8dad02a6375427284971ba1174e2f781558b7a223200fc5870306054c18f831d1baa36b46e68dd306b2007c0aa8333082e33d406d83f31a3e03343018dd10bde1f9a00fc31d063e36b40878401066e0d040218417003e347a2e7c6031ba233d42f784fd819a1f9a00fc31f0aea366c120801f19e90d661f88768803f030c1ac801e892f17bc2de888d0c06125c24d832e89f713ec443886909fa20a227dc4fb104a13e441344fb89fe13ec43345cb8f9e15ec3e845c3903615ec40e4501823e20443dc806b101509e613c8792837f20dc41c84fb1041054e2b8831f0642372418e8daf02a60ddc0df415386420c746d78501096e03242b581528a030c8418e8daf0ad6170c25f850100c5170e190831f06ca37222ddce1119ed16d6190831d066636ba2d6c31f1a9a33d463b81150b5304043f5459f81da038c41789eb0fd916666898cab023e35122c9c85710c215ec42f453383a214ca2c7c31d064236ba2c3c31f064237221e6c3770799161605285c901ce0c3c462404990a61f0402487f48b030224604457990f602ac05488450b2a201a182c60b0202201a0d8c31d0a2a0c140c181b11acd025e1f5809685cf16d417345779cbe1d240d2859e89e305a418d84f0897712ec20242b38c4a0aca2a9c5ef051e287c4b186c10d7e01b40dc8c28894b0d94214c46508510b1616284a485f70bec2a7c293051e350a162c2c50c4a150c180897e86ab0a3c1aa4533848614cc3cf454d848626cc299c67f0b5114161f585b689e700ec01f8c9e89e307c40e381fb0a8513b6115803c89cf139c4fb89f90af627ea273c4ed09ce292a276c57f0b02294a273c57d1499137e30686d4834f0c740d34325836a2a3202bc05706490d46255842b06a113561478cae89a3152c27b836706e610c42ad8763106e193a266c00d197d13261cb8042896b06244ea42c786420b1a249c03f006e3162231c37909d511861ca804286170de4219428385060a3418586dc88871454279850e88531184021412f888604ba1cec3b9097e0e721bdc28f065317bc11a412d806e04b2068c42901a10ad62bc837a82270ad423140a7814e044a0e4c1c918050ad605b832882170ad4085438b89560e2a246c03b115d11fe02081ac84a7110c129402d879200b426a40a190662024034806d0f760284416447d807a04340cb816886db0c741b6431386420c4a02ac055070911e61468e0c88ef12fc260853e86f70ff41f483eb1b25034623f80d083870e6419f40d981b20dec0e18c6088df06dc63341218d4e32f2085c1210916042a235cd111b1a101c6c244639a0e08fc686445588aa085c10c8cfe88ab1154672445f891e12dc0214459864229aa11ac235041109de42087cb078a028206cc20306f6086c10c8c3c806300c413b80d88247199c091440589b61012229c27b01a910de23685c4883b00ec21b441b8836337468d83e71a5d106e20d8cdb07d6345a20dc3e907ca335a1e9c5a307a50e2e1d4838a880b0e542524403863a359a1fecced19de0f9467443d385ae186a1bdcc6906f631c21e8c4db09d210721e7c21b01690f361b980428797165c2dd85ce862329942c68e5507760c421d3c3f100850e6e51f858686d30174249805e86b31984344430b9c160c2a1abc4bd05d10d4637a832b8e5a102a193c623097613041ef4315897e0082189c64907a10c4608b832d08d60d8a103c207079610d2185c03b096908be0b68169042a060c21a801f07c208ba184c47106f20dcc1bb83ef00860aec263868e857703f407b82bb07c50c0e2de8a0885e306d40d6409d83fa0272175c23f11ed0b862de89850b961412167c72f0f59097e07b825f01f50b2e11f820e84b3026c02e41f385da09620a3c007028d031e063876683bb0bf418481dc814307cc05042c585d61892151c3f106690a860ff850b06550a7e1a28332853b1eb414cc72f081109ae1478dba814f029c46d80a91325029e05680a711bd03461e784a301a1097e170814684b313240a14253892a0f04021425184a235bc0dc8c6284a306dc0da8c7a8467357c68582431a7d083622b8e3283f30fbc02141df86c2012c1b141d986f2016a0eac2cb1339) (ReplayFast.packedGroup 6 0x36bc0468db50c16023e2b68db8811b008418e83211b5e054c6dd808f011a0d9c00080c90a920392064c0a10c1203241c8853e8193008418e80c908be024c65883211b5e054c6dd80a10c1214fc2a08477070e07340218575093a09346c880f7051e04740a440c98042000c18e843d087e03e42a480c881f30084046831d064236bc0a98dbb011e0d9c00080e58a4a1d943298111035d032627d85171b61028601080a101920c741908daf02a636ec260823b011e02340018367000203943128411083204a468a8c7501f236040a5868f1a9200ac365866b1c2233c207cc31d030200340e68cb10012160409940e5863a0c846d780010c3e36e42ba8d91051e1afc120823f1a2a003c6c040c9863a0c846d781531b76130411d80031b6a091c26984190aea060468a8d91084a3602050c153011a20f40728891011e008418e83211b7636bc2f7809d8ace36da047c31d004236ca046c021063a36cc0d98003036e01360b48d668043000c1bc8021036605a4128402186e6007c06f843d079a130c010808d082e10542ba837902a601346fb8c831b4e34b46ad828d04822842026c373003e037c21e83cd098600840468575000201343b28653035e00ac1478d44811b0de415d404d86e6007c21e83cd0042105c20a80df0aea130c260815306ce0094046808f0a4e01342f786df1b4a355c146882e811f00046928deb1aa6368414982410d7d013629385ef009a355a046c5670041013614981d5011900861b9801f087a0f3426180df005a0d241bc800302a60d9c1908dd91822378463c8021009a149c29285ef0a92377404784210576353c01586cb0cd61d7c0058cbe809b0c8400087650ca606bc015827f01fa353a016c01f01be10f41b3800302a60004190802d06f20f34261804d1bc231e4010809d0ec61d94335865300a206bc01580ff04fe03e46a7409d864237646eb84c1086210146ed404d805a007c1bb804d087a0f3426184c106f20d3c196800302a615d420a84170ace0f2c30184050d1e00142ad809d038a09440df80a1198102760128001063605a400481f1044200bc01485930b320a346ad8d530226154a017cd291aae1404663402d803e10f41a7831f064237242b6831f064237240a9809d0ace169c0aa4021836605a4031401f866610ec24a8043005a007c1bc831f0642372447f8415092d007e0168333092a10ec02184c309820c54095800302a60e0c00f88ff0612105420b86030796008418d816903e20e8c110808509f6330469185011aa1007e1998495070600b421d804306ce000c01783211bae007c27d83a302d100be1908dd918f206e46eb84c100060004081816b080a07142688dda805b0ccc24a843b0086130c18a812b02a60c7c190802d06f237246ea8dcd11fe105c06d86031ba2347c00285ef197a21d440e8069023e1f446a685c101ed00b619984950876010c260812b02a60c841c1802d1bc2376463c81b9005e071441a883d0bb2177c41d882f00eb0af4302402f80060c6c0b481c703f6144a016c4c309821254001815311fe0c2420a860300420c6c0b4816b038e09e40fd8516804307141288835101220ec41e859f0bb2356a00fc3211bb235ac1908c791bae06ec27d854907460a2c41884ff1071000e00f802f00ea12fc001802d06ee0134010402d805e00b403a84bf00060a6c06482a300990a6e21d83a681930cbc017400380ea00bc1dd83b9065e007c01683d7000501d600f802f00ea10ec064836484f737c46f385ef1bdd07fe6f68df10a96379203ac02f003e01d41b9845f06c901d61b0801e80c7018c64481b51af1018e0dc846e805b00b4017801f055a0f44031807506c906f60fb82b882eb19ac2dd402d80160c8465f802d02ea06c60078d8482eb0c8463c8dd9030606e40de40c598f237640c18d6b037606f2016c02f003e0c840078d8506f20c8465f81830b1a00b402f81b3037900be18e80c51a2a003c18e83211b5e031468a8413082e054c6dd8db3003e060c6c081b102ea00bc35a8d491c1629a4083812918e906c618e81cf001632c2017c02f02e9052e18e814b0ade36420a5c31d06aa109465883991b690316062831d064215b46d740c5863a36e40a9831d1b7602dc00f80c50846135c25b814a818b02dc062842103fe054c18e84e109d210f421f8e8904f6159c2ba8db71b2209040d8427b816e0c746c08243063a36cc2b385750c0636dc12b85ef1099093618e83630aea126c17d802510c621840eac5d910b503160a980c509a602dc0c1831d080210846d98db50c1615344458d810a9636c40ca8403063a36cc00081b70c8e044614785751b21031605b831d0802108406286090aea364414781d4818b0c7400f80b70842060c0a984010a7e12fc1cc8391084632c427080c51b0205f42a040c59366090c35c868d018a047408f8d4914d211c407b857501fa0e142a0811105be0a6a017c6b51c16120200fc1c10b0e007c208843b087a0a7c2ea40298b86204a00fc5870052135c00f856d084500a618f801f0b0e00bc68f8c0f0052054c2b3831f1b9a173c6ea40db863e093468f401f8016007a017c005003d00a62c3844104f6070401780dd0052036c20b8342805f09ec22080dd0b0e036c20c831f038231dc153802f0ace24f424b401f803e070213ac5cb0f8d02a62f784fc803f))) (q (ReplayFast.packedGroup 6 0xf34250802f004e07140b581f7038e0c1c037885510b21fd4430885100ea0534317848b08560ea42e886fb0b360a6203ac7f510c2210c42f857d1aae31fc0808cfe80df01bc14682931b4d01be6a2828f1ab500be41a87ed105e20ec07485dd1ab5009e4d580288047007402785710d1e0dcc21483ef0aea0094232837706f2045402385670ada091403780230666132c087834704520b141938111004e26ac014883b105e20dc2ed81fe80530afc0e3402782d605b40fb85c9038e0bf4183819f001a05f40078145026600bc0418275005201a42734023804a0714011882f014e009c681406f88960cca023c379003a013c2b8837306ee1a3c252811504a206cc1d5816902da0fbc265810f0aea0ccc11483470b92171c12882c3045601bc03a8047100a1fec40188010a3615ec6f440758fa209d43e6851b1bd101be01281a90b2631fa027c3790642376463c81b900ea0de41908c791bb200741b38001011a367403786cb0d8619ac3ae8527009e0202037c001064206bc16a828f1a9e11d46f0404f86f20c8463c8075011a36742278b93171e37641b3800100de353c23a846d1bc20f342f9828f142617d421381af0d961b0c364866b0eba38ac33e804f0a4a08242f28563076e07bc12e82d709be377a037c001064201bc16a408d8ad201d422783211bb200841b38ddd011a11d42368de1048a0f342f788810a4e1d84265867d111a17842ce856f1bbd02361908367003a0de46ec808d1a9e0a4c2b98de0811b0c8463c8001035e1b2c361866b0eba149c2b480819bba17bc6f0833f0b76353a03fc00f1a4101d600e836480df05d4365401d80de0de400e8397098e13141ca84d90942135c1ad802106420aec08a80c900fe31e465f8cf71a9e04043f588070ffa1ffc08f812501da1fd403a85d7017e0af430380810b3602842d1822d0b221fcc3f887fb05f209cc055893d01ba1f52040c321018901d608087eb0ffe03b43fa8807064237843058075011901fe010835b003a135c1ca806f06f2131c15d80c9022a0e5c26284d9077215d42b385710ada0f7c30183e10102020c03f8007013e02445fc8d5b1aa631640548d568123024463d8c6d18fe320c10d82910651020667d8d031a02020467f409181060404046880701221ff2064c1150642376c63e8cfd1aaa159c2b881010c0609ec40240c5881e0b3c30b40bf82021ff4403808d0ad61594048c0a10b46096c3f9408d82020c7c19087eb100e1ffc402812507a9020e6658cc3185e328466381010bde201203fc07f190234046ac83591a5501fe03f8083011a356c6a980811aad023608f8c4b060a34b2041ccd9023e338203fc81f0fd6182c0958d0280df00741ad8021063a0c846d783df0ace09b200ec31d003a36cc1908daf06b60ee401085710ada0f7c6dd8db90ace12546db8603008617bc2228881111a16842ce884d05ce224200ec3cd00420ee41ad837906ee0d9c00e80830192109c265806f00fe051c17e800702360232037c3211bb201fc037408380420ee41ad8379079a032419080831bae00746ec842706ce0c7c05f84cb00de01940498ddb077a152c441887d1116206444384a705ba167420483d50e6a1c6c44480910f6204c430b80e30bae034c400406f8642304463c8387074232fc04f8529011201bc3e587c90fa61f3c25482dd0b3a0a7473340bf80420d6c1bc8377079a03241908c79000e00140a08d20810700841ad8379079a03241a28083127a111400283210012361465f851503360312041c02107720d6c1bc8377079a0324190834519ee13dc00e8c791bb2109c1c38367182202fc08e80d100de32fc0498083026a376c69080cd01aa039c22684530a2d039e3f187e90a5a1f6a06ac4ef12fa23840b4830f04a203543ec406f8002022403781230cdd03461908c1119ee31e418e8d4f022a04043fe88070fee12b4068840b0e6207b4073833a81a302dc06681430faa0bfc06a40bf879a00841ad837906ee032407782bb0642304467b80cd016e31e46a7811502021ff43f587d5017e035413887f2803b0de4190802106b60ddc1e680c918f2034400e8d2119ee0aec6a7811502021ff43f580bb017e047c3ea87f3197e09c400280d4828332fc67b82bb1a9e04541ac401d864231e41dc80b701de375c0a0814906420cdc1a3844b1822032c005800f047232fc6c28089031200720a4c321016e03bc6eb8c7919ee0aec6a7811502021fdc40084f90996200a077c32118f2109c18e84f7068a33dc15d8d4f022a04043fe87ff0fee128c205873103da0cf419d801301cf0ecc1da880101ce1eda068c32100420ee41ad83cd019201fc1d0853701a2375c1a2850f088a16d2068c07f01de02dc1dc83a10a6e0c84010835b06f20ddc1e680c9197e05241768c791bb2052c312859b064237845c98b8f1bb216ac2b18ddd0c0617bc4428881111a22242a884f901a221ac129887882970d9c00083210c3a377c0dc85730bd2367407d80ff00a219a46fd851d0361052626e800b03e5050629b855a8267310467f8beb1922022413a412b990604046ad41118222223c6808cff0b7a33e2089c043092a0f7a088c5790fd1040e3e687c309f21f3a07cc88f10fe168c42540e582da0eac15b40c987de0f7a050c7fd100e1674401408d84be0502010c0a10042054c18e83211b76) (q (ReplayFast.packedGroup 6 0x1612016c00310da13dc19080eb0a162234444842d075e0264205872f0ed9008e18f83211b92054c00b83f30536105c06d401f839a0c7c6e78019069e0eec1e3854280330c7c1908dc900060fbc19a4017866a000e18f8321002e372400b831f003a005c18f801902a637546e680030ace374400f85ef002e0d9c18f81e3051e35a410481690db206cc31f401f802e0c7c10a821902d635a200cc31f002e373418f80170032159c6e885751b3633d410d83df07c215c40264019802e0c7c00c801d8aea366a00cc019002e0c7c2b68dd3048201a468f4019803a15b400c401d803a037c1eb83328033005c18f8dd3003211cc00e85671ba2007c078802d00320c7c00b801d0ace3744234802300a6043c2248dcb0b7a031c07c401f863e005c00e80190ace37442348023050a32f400f808300a6043c22483470896372c03685bd0069020e18f8017003a159c6e8802d99ea1dc410d86d90e2a0ccc00b831f003211cc0168dd4803f0c7c00b801d0032159c6e884731baa11a468f8cf50ee2086c36c8715003e0ccc016c3e1005a162200fc01d002e0c7c19b8053068a0d1c6e58c0f041e007a034c31f047e007e0078d828033005c18f8cf5015a005c18f8019003a007c19685751b3635342b88dd50522086c10486dd1cc201a422783de80d3005c18f82a91b99007e00c831f002e35342b38dd119ea007c2ba8d9b07be0f8403480758ae23752034c21b002e0c7c1488235005b17bc6e6401f803a00642b3801f002e00b425e8467002e0c7c6ea8023050a37446a68cbd17162e1c1908cf51b9a09142f7886b110221d440e83a900d2047c1a887d1020a1704402402d891e01d44b3401f863e005c00e837d18ee0f141dc84db09c635340118cbd19ea045408087f90f6e01a403585ad05d21fba00cc017063e008c65e801d02a6020c6e68dd5005a007c27183c50ace180c6e880190bde303c3e8887500d2001c13e881c805b005c18f81531baa37346a68023197a00741e0843d005a0d2460785671ba217bc045837f093631dc04f84fc81170c7c0a98dd51b9a37442f780430c06130c20b881d023e347a041c023002e0e7201ac03510fd01b601187e10fae023c03687b501161f6a03ac49503f100d605d881a8047005c18f83211b92005c2ba801d001600d4011404d86f6375201ac31f1b360fcc6e88cf507c2347c18f8035047a00346c1403584360c7c1038020804700741998017063e007401a83450ae237541a4800b0aea366c00b831f1b9a303c68f85671ba233d406b821b0bde033401187dc806b005c18f80ad002e0c7c6e583370aea366c18f8005001a303c6c1856d0596374a011c6f30fcd00860028c0e80330c7c0a98dd5000637346e886030bde1f444358019105500760e08017802e15d403a4017802e007403a85710d1e008c18e8021006a0bec012831d101a20fc42a806d196100d60108017003a01d42b8868f00460c7401282fb09ba0c74431883f10aa14c42a38db48043005c00e802100ea15c4347802300ca00d4042800b010500d600e80750ae21a3c011831d078a002c002800d1a9236ec6048d911a2a00d46c08291047a082c36d8dfb02ee060c0c2804c81070c7c18e81f3004a0bec41f886310aa216416d853109560e3c37687b11cce0f4c2cd859d108e217c172827304a9005e00b8023003a01d42b8868f0aea0c746dd8d491b220a44041800d1b0208f40058d14810300346c0404785261f0200bc023003a008403a8571063a36ec3478d49011a0734658808b002e0f0437c834d0aea0f7c2258d9106ae0a4402380910f6a020472b87bf02fe3602048c021003a02340458023063a32c403a868f002e1be41ef8357008e35242b88dbb0aea364414883c1069a112c047808301030c7411c80bd0196345200bc08d0116008c18e8c09003a008403a85711b761a3c6a48b7116da0c8404084d908ca15d4037802510aa216c42c88510f820eb42288019002e0d4441187df016e12e2040c08d0116008c18e8cb11812008400e80750d1e0ba40238081025231d4050808908561f0a040c081003a01d434782e9011a022c011831d196230242268091011e005c4328069101d023e3eb80690fc1022e1e282648103007403a868f05d2008c18e8cb1011a023c1328021003a01d4011831d19621a3c174808f0102109c0468c090ae236ec6a480470122022c05385751b220a44012880c814f0c74190812700d2047c205886510e61cc40f6833b09ee13e40fa887081230c74011801d084e36cc0108cb1008e138403a85711b761a3c6a48b7116da0c7c19087c30f8a1ee41d484ab023e102c1a887310be61c643e8838b01221812050c021003a008c18e8cb1008e023460480750ae236ec3478d4916e22db40e6831f064231d404487c30f8a1ee41d484ab023e102c1a8873108a2042438c82770f6e0e2c08c80918a520772047c08d00460c746048021003a01d43478d4906420e941e183c506ea011c63a80890f861f143dc810308560cec255811f06561c12046c01d00ea0c7401185711b761a3c6a485751b220a4404180071a2a09040474083839a000436040818852044a03ac0230b1d013e1f78428808f1f244378069102900be67d8d030bde33fa011c021003a013c347837706f2045402385710642008c2ba856707be009430183ef065a) (ReplayFast.packedGroup 6 0x31e0c280010005028600a807908660de405081c302fa002c0638db51b22345411e806a818f002c0be81c3000a031c2ab8bf10292349a063cda11806368c0db80ea8143005403c843306f215cc05080c71b66364468a81b7047a1d3c67840c78ae605442ab8c9b02863492050c01500f2001c2b9843306f2031c6588c09014236ca063c565018e06140a8811302a607ac66140c7811a2f8a03cc14500f234ea047c189018d01e600a808f00f2012a047c1451a9203bc0328145011e05246aa839902ce15946ab40ef828a023465040eb830a22ec72d89d4802b00540a280ef1a76318c0e1817d006e35c46b2800b03a203ac68740ef802a060419f8475070e03bc6158073807601ca077c015194e060401b833f070e11d4039c1cf01de14f40394181802a13cc0ce401582fe00540be811918da31ec02986af05e631020bfc493000505f623a833f052e162a00ac1190ae60054001803b010600046138185000e2f6a00acc2d002a0252039c03b039e01cc05f41798372049a0bbc04d1a3101e61bc8a6500f20d8a051c1930b62028a0bac00b1a3903e60e880f882c3073c20e407980f20da20aac36709d5054e6f481b702a5012e1bc8a6506c6012c19841519b4206dc0a84153812a331a0a8c095195505360028c12825706dc0c3812b02c1052e608814983a2043a0a3ccbf000a30420a2c03f0005050e0db80948283026436541338082074407540ab843a02aa098c40713c104b622b845882571abc029406d847201b2094c1b7024f2a4c029412581320daa091ce210175047e05d8e39153100060008576812f000404b411b80020e6a08cc00107d904560008a8c822700040ed411180020d2a087c0010f1504260008324820f000423c40af800202ba082c0010909040e0008302820300042aa40f9800204b2077c0011c1903b6000837081d7000422d40e9800210e2073c0010a75038e0008150812b000404a40df80020a1a06ec001096500e6000803881b700044b540d78002078206ac0010c55034e000855e81a3000452140cb8002099a064c00105ed031e0008502818b000432040c3800218f205fc0010c8902f60008e58817700043a440b78002381a05ac00109e902b6000874a8157000432a40a9800238c2053c0011c8902860db81cf083a394c45d409f841a1e5c0f2409d800208da04cc0010c9d02460008e36811f32840028bf8811b000417a408b8002157c2f783670f061622041c00102f1020620382430186293c4d9407b800208fc3bb864f042a1ae4168816a80eb000403688c114f501b6000845c80d70004516406980022982030c0010905014e000841e809b00044df4049800238f2022c1d3000229fa01ac64302ed008e11f8cb8803b000472f40198a5603f200bc0011c5d00560db81b518dd000e70c8001863e0c7400c8dad0046006418f8dcd002e0fcc6e883e1003a00042c485ef00e9000600c831f1b9a007400b8cf507c2005400180010efa1de43428e0b016a06b408380ff0366018463b401d863e0064011801707e6374467a821b0039008e2c3801980320c8418e80231b5d00b61fa8e548033000c5348019005a005a00cc019063a36ec00a8d4909021b2433e82931b6600d422782a90139010e04d8368805b010c2388019005a0fc41f98603009e000c19883c707920da408a8575000601bc012885310c2012442e851918f5010e001835f0aea013401683f107de011c001804300320fcc301833107760114534802510c2216c431802f04f617646fa8d5b1b4e0a0c665404d800600642ba8a6900dd010e1ae839108c100d60018362805b0c7400c8dbb002a000c00083d90ada15d41ed8a691b72153c0128d91005a0d7442c86c1062e168c431402d802a0094037883e803f0f241984015863e007c6e680150ae2010a00ac31f008600b400188eb003e374419a83f1066200d400a85291baa180c2f788890a5e14b443a88910776276200fc02d00060cd41f0804311d6005400c804d00a6074c6658c91198e007c033c5751955014e026801503a6330a026c043003200b4001833507c223ac00a81d1001a363c6c58d8919ce15d400f8d7e808f0e4c26440438642011c00a81d3099900d6001802d002a14a401a8042808f0c846c281d10029010e016800306620054021831f008e07446c1404780060054294802d066a0f1c02182810a6a157424381690402011c0278362808f0c846c28dd918f230446b581bb030a2082021c02d0006010c198800d03bd010e001802d066a0c7c67a80150a520034004800f197a0e7c60782c91a3e111c06687e100d61ed201ac2a1066100b60168015063a074c658402d802a0c740e88080802b0c7c18e80151b5a0c7400a8db500060d841b1831d064236bc00c8a690aea0bec6a48dbb09d632c401281cf1b0200b40238067101a003c134402d863a3524658800f00f60f7468a4015802a008e001805a803f086c1bd40198006068a00ac31f0642372400a801707e2000c198831f064237242b8831f1b9a0c846e4800311d637446ea86030bde15b40aa4015802a000c198401580060cd418f83211b9215c418f8dcd003e0d046078019064237241f880430942008c2b38dd11baa180c06d85ef016e2204016800f1056360c0c281711ad221340b5831b0c7609bc3f38231002a092c12787d108fa)))) (q (q (ReplayFast.packedGroup 6 0x482093c1210e6e374468f8cf5055e101c2b78dd2824315d409040c5817a031409386830cc6068a0d4c21d17c9069622b82c6833705b40de816a82fb05f41608164830f084414a816d134e05aa0b2c3b107c60cd2044c089000504d6641805718f5029601e80a503ae0212092cc5f00ae316a08dcc31023630da018c00700610406077821f196103be6588cc1019e2f8a02bc5ef00ad00be67f802f00af0aac024403183362a3c28f8349090e24f402b803081cb04943a08126816f02dc5f840cb889e059205bc00b17c500d60d48035016e15ac10540b7806a000c01b856b030e002c0308c52811300dc63a402782b611c40fc80270b2a039407d4035806a06a203dc0ef039d00d601a8089000600ec01b807b016e0a3c61c800b00c2032a05bc2d303a2322c0548c4480f700dc01d81c300f630e4030813480f7016c1b3803700760a3c16981a500f608640548c3480f70a3c16981cd0732024c22780b700c20404393807b0c12071429241c3806e01046428c4303aa321a0b9cdc1095e370a083cdbf1b7a12bc67940358352159401a407b989e002c61940358386060401a807a819731540fb8c50806b00dc6418c2f051e002c1698c4b03a200d463e8183073213c203dc1810196026403d81730ac6041a0e1c003008200dc63b4089811236cc63a826b02f104d60058c54820f34e40058cd4811306a4114811903be155c62581c318fa07440838c59067e10cc04483b9027204d41d041c383be000c01d8493038630ba114c11918da320c14782290a1231f2114cc410d4e31dc06e8c2f051e024c275844f06ce141463f85630ace320463c85071c7d08863538c1e843b002c5f94219984a03746244131989a2f7425a8c50806b08f401a40bf817a02fc147850c80e701cc0984217985e0db4661414d829a330203ccd3117ee34dc03c8d34842704340b4420f99a2002c69840238302008c03a420d806e03a2105c053030206b4664420786fa0962100c73b01a5052e0a58dda83ff15bc64041fb830232aa0fcc16d02d605f40de80fa83ef0a3c28441f59a5a01846d3406d80da084a045c16b02d208540d9808a83db00fc015404b88c6012a02ac3c500a9069e0068105820a15d40468cbf020a15bc0d3808d199207b424f8c9083e70d941b084bb06e60b120d3c08d034e32c20e9c119185d069e0d3856f0209069e65f8cc9034e074c0f6c00f1935074e66581d3025a32f20e9c42f00060f8401b8e55185d069e2b981048327085c0d3416581fe09fc07d415982b20592051c0a304c2064a082c1ed1aca003c68781d31aee0a3c653803b020a02f46ba8e2b0412158c22a41ed83da023465541ed83a6023400bcccb051e005c64841e186f229a2094c28f0251074e0f681d303c107b60e98da10aca36940db80530d5e3a5c67541df8d4e31da0e9c08d194e330c0d88c908247048c1b741bb8d4e366a068c1b701a100e601c8d70813f010404f41b18932014a0d4c11918d9030606680c10179054601b81b08267046463c4045823e365201cc0390aea0112047c04103bd021e20381a8808b01142b98038808b011465381511ad5011602280391aee35ac0dd8d610016343c3ab81a8808b0034075403983de00e4022801500123582038c3e7019d00e6022813317fa329c03880391a7501c601d80c90132031438886cb0ce212340f681b303a607cc6b48389011e01c45368367010e318a0f9c43306f20942099cd65008a00346b080151ad204cc0f541ef8d4e35a20f6ca8b1acd01160f68d651aee011465341ed801a35dc6b28d61084a07ae0058d0e82af0df40ab4071806601c20f2c1d11c810786001803b194902262198475057501c604480710189077e01b8c6483bb00dc1fc4179806e05e20edc4b100a5075614780a8839f0fa41fd4141872e10da015c141005503b607681b90d9600aa0e2c5490a89070667281bf8092283c0c7c3e7031e16e20ddc56f1ae9042e1f38288810f021c02f4051821601420d8c1b5035d035e10c80d6802f085c00b41ad8dc614420d4c60b0a6500760c4801c834706cc117419f947633a20cec03b01310416147803b020901161478044830f08fc03a40e981321ae436584888197032c46080e8830302543c0811282fb05ac2df816c82e71b84365828f0e85028619180a080ab127402a415b86ee0a8a04ec15b0139041e01f81068293002c0a44167800a30020b0c187000105760028c02829300145f840a187fa0ad41f38daa813b028404e80150d4e045600580831a3d02860508041013a00142b98c03022a06dc6d040a1813a00542b980c70141042601b810882431a9c6e440e7830a0002050c0051809027604e8015024102760508015039e00ec07380990d721b2c28e81611b9a11fc72e8149013a15ac69580071835027601d809c82a7073c01d80990d9610746e64151807606720a4c15d040a05ca050c6a7014103be38a80ba8143005405085731959028600a8573028636a2047c3891d4101ce35989b2802b15c403980151ad501e619c808e80e700540398079001615c40418d2080f301cc00a80790ae205f46ce40798ae2051400a8d4e80e715c400a8cbf002a051403c833f070e11d403940798076073c05f8e0b083a357200ac0a1002a01e4219837901de05f40058d671aca155c68740ef814203ae02980c9194d) (q (ReplayFast.packedGroup 6 0x47c0218cf51a0601cc66c40438102349201ecdf7013e374a01ccc0f0292306c0968c1c806b001401a8463029500d606382208047001408c8034803b00ac00e85690ae6001c01c8463004500762b48007007200ac00e8015012613ac2278367007a046461e80b918d100f66bd8d7d1af2018c069403597c2061408f8c7a8047001c01180071ad635cc6728d69034a35da017c167030a0112015c567000e15d40158d631b2e014c3578167030a067a015c575005600140088043005d00ae2ba8005005500be02986af005e06d445d8158805f001c5ef80d902c500ae00880030082031c6024025800e07ba011c0411ad10076003808f000500660038d6680233594003c0b30022001c0178181197e06fc6484011800e00bc059801100c2002c69081bf19b1004601780b3000e004467581bf1b39001e02d8097004600d42b280b3012e00440b78035005e00ac003801d00b601f400c8db91b6a09ac0f24019873213ac0eb80190a8e04ec171808500aa03d200ec07d06220de472a858d005a055c1fb8117008e050409f85c5004a0da4097800b04ae01dc1774007800e00f404b80ad00c2014c0c0804e800f00d42b28065012e007401e80610302001c14780a719910196032801d012e02cc01e818100ea08fc6678c9900e22f9a032c097003a00f4011c02f00560764011401d807a007404b806500c202b4029804f9bf61b8c35b820e803b00d42b2800500d60074005804e803b02cc017802b006a00f40328e550b1a00b41fb834f008e081c04d84910b8a03cc2278085039a00ac0178e5507c201842d2801d035101ae002803d005e13ac1b3806500d6020c09180b680d700bc01581d9001600f40308d14809f00f404b804f00c202b403c8dfb047e0bac0358bf4809f00f40528189014100f601e80111b3d00f600881fb000a004402781c9016601ec044803c8167159c01a40a580c205da050cc0d17de109460540898216022204bc563006902260088d9c80fb0664086821302da065c276407b8022364201ac03500f601840c08c910016336203dc035007b00446754035805e01f401a8181007a15c404180e300f6072c2db81a106ce10cc651407b8646002c20d81a11a4100f60c080491c5600f4663821b04120a3c665403d8106002c00881f503aa34a201ac011005e00d40ec818100a632c401e807d035a028201ec02f00fa004401a803d03b2022402480971c5605cc03d81d104d60b4a050c02f002200d40ec8061001615ac68e4097830201840d1407b9b8a01ec6e3408980c206040248e2b020e05cc0448cbb00f632da044c093089e1694005841a8087010c72a403d802201f401a802f03b215b40c0806100ea08fc01e407d805e004402d8089014201f400880530b6e03541b381a10866351a044c57100fb004402d802f1b4236946d385ef0a0a025c1b38181042a32ac0b584eb030601346d1405b80223644027c02f03b200aa021c3ef03c2056c1bc80470b8a010c027402f8d4e00bc02980c9197900be35381150022366a003c007193900ae00880348037086c1f5837a802315cc2b4812100360044015805b00fa33f4158802f1182013203ec0110242006c015805b00db0764678405b837e07646dd8db51b6636dc02683e90306239402b402b8242006c00881d9005633c40c082b1192205542db402b83b200aa01ec175197100ae0248181141e063c0248a0f1962024c227802a802315a40088003007600dc0028c2e805716e41ff8db68023004408c8c82802300440b58183033601b2008c0110056085400d803d041a03841c68088807b046463e402b805606040e9402b80220854090801b0aea05bc005803d0166016c03e80a501d200ac62281b91a0901f6061803f006e01f2061c16f0132030c07486cb0cc21a0463e80ed052608cc6af8bfb0ef6342a076c1af03ba06cc699822f1845016e09c805b0b9a1be4265844281c304d463f40b3800602b401b8dfb026232040438c7c814b00fc01b8c3a805700ac0748ce280fb31741f48124807b166c001803703fd004601e81210ade004410882250aea01f405280b280fb024c27583990a46123c1c284db078611ec07a80f10a7d00f6090856f00220844112857502de01f401e80a5826600a40b481830226324201ec165007a03ec07081f280fb08940b2856f04460e640f9807d014902ce0c08100807b06046128c9501da3232008c11b0422006c090856f0446089410a816f016604cc01e801102fd006604984eb0732075c24785470c4211ea008c019027604dc00841338ab2065c29040b38302000c01b80b3099e31d208dc211024215bc1118225042a006c2ba816f02ca046c001803b007e00dc03e80a5185101f600c80fb030e03c4070801100fa151a052c09309d60e642d9837309e212f40cb80a48237000c0c0803701660e640f940b3986a0fa408d401b8ad204cc2ba81211bc215d467b85750036001409e401b8aea06f41b381c31bba02d438080490d060c341f58ddb009a060c0b5821500ae02cc00d8c20838713ac09e41bd8a0a377209ec181197d04ce09981210aea07646d741338aea04ca09cc17d066a0a7c1e6846d01ee04f409c8010830f002c2b7818700b603ec07a835b08da04dc27881970565068e68b800b1965049e3538dac824315a409081270016060465e41218e6e) (ReplayFast.packedGroup 6 0x76401440218026003c006801500220d4c002808d17c6326c0668049016a04643418665185e08bc016858d009a007c1a74013800600540108013001a00fa009c013037e0052010c013000e06fc6c04015800e00540068ce6802b04646208c9100762904036401380a6006c0038d85001a032465f40118036001c0088d851bba00540098d9d0436036c0ed8de10ad6377c120807e8027006c0088ddd1bb202ec38980490e5200542b785731bbe37842f780131bae16f44c2858307d600cc6d740138036001c6c2819100a6194c0ca8013049204641098c78802b006c67b801180060054008800d006e00ec0ec8c2e802300540068023011a00841f28011042d00862068cc680230d4c00280490d06014c00882b1002e16942db844f06ce0d7c1df80ff004203246634021879e00540068020802f32ac2068d90802b001c6738145000e34f400880591b1600546c7847508660d9c02b80a91b0209fc0ec803c802b001c6c5801103aa0162008c353000a001c0088017004e00940c8856f032a003c6f98c1b1a5634041f48015047209241098c81006e017416380c101fe113c08e80f6804f005c00880270ade37cc680856f1bc60d4c0028c1b07d200ac6dc800d0082003c01d8d2b00ba031406582c680570fa40674027800e005c012c56f1b19005e00380171b16339c00d8049141e001c2cd807911920076005846a802f00340468040802b00340098041033a1b2a009c027001a00ec0204011828a001c69e8d570ade356467083e9001e342420383130076003465040099caa055c00e4001800a00240008011000e00546bb8069047a07aa000c0c7002a30740008c14801300540048c1d00e22f8a004c00701d6061408f808d1985001600b8009002600140158071029900160038025000a03aa004c0090089005e0028075000a004400380eb002e00bc0298193004100be0178071196100860468c90802f0014004801700c200440188aab01d6002427b8013167e2d0c0108c6b013200d200bc03101d6121c00480171556010a00bc0eb06ce094400b8d89004231ac06f81b100a6034409480d70cda014200bc039012a005a021cd8302a632f201fc03b196100f60be80fa806b1b2c356867502be05441788263054a0b340c6401b807e006c01e8039006a010c0008cca808700f401a8143007f006c01e8039006a02342ba8caf19a61354048805a807b00f400d8042806b00f400d807a800306dc008828f025201a402980010ca605c40d5401b807a002c00d8034807b003c006801b011a019a01ac57500b100a6032816902d60c6c01481f10602232a013c3810632073432c401b806a003408c801b185e046400d803b007e15c405f8c828037018c01e8471006a002401f80770ae2006c01d80bf004e015460e4027809e00fa00dc203007e018c01a8009001a009c2b88cb11986332c648801b00b7159c663403d8ae2080c037803f00ee159c2b6805b0079009e013837902b60cc405183c907760da42e2405580aa340a031c035000600660068018807f069c01a403d80c6338201ac03d00fa00d401f8002806b31ac039828f006901f6025803d807a01da03dc0eb00f3001c021407780ee159c694407780ee3444006808d193501de3538d1f000e00546878d2d03c6349203ac009008501ce2b88d8e80bf017c0b6816903fa1582038c0dd002101062ba804080d7069c6b040639ab2018c6ab4065861e0c1c0e383aa807f362401f8d3d0ae207846738d8f1b02159c6c5801b0aea35fa031c24101b501860088d8280bb033429c80bc80b700fc0724059802235fa00fc37d003e017202bc3e50b6d015613f80fb01fa03fc08e80af040a0302027c03b01c9013607f80590f0602c2025c6a71b0500ce1f08333066e08542bf8032808f03246544045800a010e0468ca8808301042b98cca808332fc0828009008632c40208569198e0f942d780ee808300240218cb117c6330c0828215044e331c0bd8c9105b21df43428040808704142b48cc719860124394808b0306065466080430ade05b466481b30402040a021c21500ae0fa46484041801e10d464d403d81060042013c56703c2009a01cc007013a03aa00ac007002900d60bc8d8880672a740b5402f800e359c04e8dba8057001c6b6809d1bc900960b08002804331ac0198ca88023004401280530d5e36840a181b7195622ec0ae4011804a0044010802b0ad2068404683e5198e001452080e7183100ae0088025011a290400081850aea051a010c011004a29040f38001003206140104025800e00440158d6b000e0704012402b800e15d46b24019808200ec65e4011811a00640088caa8033004400c808d196a001c07581b700a61abc00380eb191e3a5c2b48cb680330064008808d005e3314661800701d600ac08f80f9030a30bc5558be2805f012c0e9402b800e03ac0958cc08033004400c8023811a32c200cc0110aea023465e8cbf000e03ac04e809f1995004600c8011005e06ec0028c03030a04240268c6d08c6368a00ec141022d004600880198056007400c80231b6a0744002810f1811008e2b78db9024e36bc049844f0016116468a401980320076015856f003a0274011800b000a00d401c8463007a061408f8deb1bce37b40438d24807b052460d8c1d010e305a01cc0050016027401c8185007a))) (q (ReplayFast.packedGroup 3 0x36046c2806b00a6011c67381e907ce362c0a785630039001600181a7000201ac6c481b703da34f400181a70002339c0358d89036e00145ff8d8300a6047c05580470316362c0a080211b0d00060028003034e00046b48c0f00c206140888cf4800f31ac353800118ed000e00180090032001c0258009802200240058569023231b400681d9002d002e00480590ad20042004c015002205141a98005000e004c0078bff1a7a000c01b803b18d632a4005814106f239540048d11022e017c02480cd003e1a0c0264009828a001c0078d3d0026004408c800918d5008672a8157022d003e00982030022003c01081950ac6) (q (ReplayFast.packedGroup 1 0xc0d380011b0600146c780091b020c2c0a28d3c8013000400181a71b06339c00d8003034e06fc6c240058006069c0008d890036000c0d38001000a) (ReplayFast.packedGroup 0 0x181a70002046400340018d4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23109 : (runProg 6 (evenMask 217) (s23109,get4 s23109 0) p23109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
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
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h53 h57 h67 h74 h85 h99 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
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
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s23109 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4175,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1247 96),Z5649,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,Z6829,Z2189,Z2189⟩,Z3184⟩,⟨⟨(R u67 Z345 67),Z4687,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u21 Z1475 21),Z5978,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2351 48),(R (R Z7007 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3412⟩,⟨⟨Z676,Z5095,Z676,Z676⟩,⟨(R u96 Z1645 96),(R Z6274 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7263 u35 35) u74 74) u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3639⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5362,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1971 u118 118),Z6560,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2965,(R (R Z7588 u35 35) u99 99),Z2965,Z2965⟩,Z3854⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4255,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1333,Z5733,Z1333,Z1333⟩,⟨(R Z2239 u99 99),(R Z6864 u118 118),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3257⟩,⟨⟨Z403,Z4762,Z403,Z403⟩,⟨(R Z1517 u85 85),Z6052,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2401,(R (R Z7073 u35 35) u99 99),Z2401,Z2401⟩,Z3460⟩,⟨⟨Z736,Z5142,Z736,Z736⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6332 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7363 u35 35) u99 99),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3703⟩,⟨⟨Z1041,Z5462,Z1041,Z1041⟩,⟨(R Z2028 u99 99),(R (R Z6588 u35 35) u99 99),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z3009,(R (R (R Z7700 u35 35) u99 99) u118 118),Z3009,Z3009⟩,Z3877⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4403,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1376,Z5811,Z1376,Z1376⟩,⟨(R u112 Z2275 112),(R (R (R Z6908 u35 35) u74 74) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3319⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4860,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z6118,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R (R Z7139 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3515⟩,⟨⟨Z772,Z5203,Z772,Z772⟩,⟨Z1856,(R (R Z6414 u35 35) u99 99),Z1856,Z1856⟩,⟨(R (R Z2835 u115 115) u117 117),Z7421,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3761⟩,⟨⟨Z1138,Z5531,Z1138,Z1138⟩,⟨(R u112 Z2067 112),Z6670,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3056,(R Z7760 u118 118),Z3056,Z3056⟩,Z4007⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4547,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1420 32),Z5864,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2326,Z6948,Z2326,Z2326⟩,Z3351⟩,⟨⟨Z621,Z5001,Z621,Z621⟩,⟨(R u96 Z1601 96),(R Z6176 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7193 u35 35) u74 74) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3560⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5265,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6512,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2892 u118 118),(R (R Z7492 u35 35) u99 99),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3814⟩,⟨⟨(R u32 Z1206 32),Z5582,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2136,(R (R Z6722 u35 35) u99 99),Z2136,Z2136⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7781 u35 35) u99 99),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4195,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5679,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2210 u35 35),(R (R Z6839 u35 35) u99 99),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3211⟩,⟨⟨Z354,Z4715,Z354,Z354⟩,⟨(R u21 Z1480 21),Z6002,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2363 48),(R Z7017 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3422⟩,⟨⟨Z680,Z5109,Z680,Z680⟩,⟨(R u96 Z1649 96),Z6282,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2672,(R (R Z7298 u35 35) u99 99),Z2672,Z2672⟩,Z3656⟩,⟨⟨Z999,Z5414,Z999,Z999⟩,⟨Z1993,(R (R Z6570 u35 35) u99 99),Z1993,Z1993⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7600 u35 35) u99 99) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4303,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1348,Z5744,Z1348,Z1348⟩,⟨(R u48 Z2243 48),Z6886,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3262⟩,⟨⟨Z472,Z4773,Z472,Z472⟩,⟨(R u32 Z1522 32),Z6070,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R (R Z7098 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3491⟩,⟨⟨Z740,Z5146,Z740,Z740⟩,⟨(R (R Z1736 u2 2) u50 50),Z6360,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2787,(R (R Z7367 u35 35) u99 99),Z2787,Z2787⟩,Z3710⟩,⟨⟨(R u21 Z1056 21),Z5487,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2035 48),(R (R Z6596 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7707 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3881⟩⟩,⟨⟨⟨Z262,Z4491,Z262,Z262⟩,⟨Z1397,Z5816,Z1397,Z1397⟩,⟨(R u112 Z2285 112),(R Z6916 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3323⟩,⟨⟨(R u67 Z558 67),Z4900,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1561 96),(R (R Z6136 u35 35) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2437 112),(R (R Z7143 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3522⟩,⟨⟨Z777,Z5225,Z777,Z777⟩,⟨Z1860,Z6424,Z1860,Z1860⟩,⟨Z2840,(R (R Z7444 u35 35) u99 99),Z2840,Z2840⟩,Z3765⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5541,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2074 112),(R Z6682 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3077,(R (R Z7769 u35 35) u99 99),Z3077,Z3077⟩,Z4027⟩⟩,⟨⟨⟨Z309,Z4579,Z309,Z309⟩,⟨(R u32 Z1430 32),Z5870,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2334,Z6956,Z2334,Z2334⟩,Z3373⟩,⟨⟨Z628,Z5053,Z628,Z628⟩,⟨(R u96 Z1606 96),(R (R (R Z6198 u35 35) u74 74) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),(R Z7238 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3572⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5272,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1934,Z6528,Z1934,Z1934⟩,⟨(R u121 (R u113 Z2928 113) 121),(R (R Z7531 u35 35) u99 99),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,Z3823⟩,⟨⟨(R u32 Z1216 32),Z5586,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2146,(R Z6753 u74 74),Z2146,Z2146⟩,⟨(R u121 Z3144 121),(R (R (R Z7788 u35 35) u99 99) u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z4223,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R u121 Z1287 121),Z5706,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2218,(R (R Z6849 u35 35) u99 99),Z2218,Z2218⟩,Z3226⟩,⟨⟨Z374,Z4731,Z374,Z374⟩,⟨Z1485,Z6026,Z1485,Z1485⟩,⟨(R u112 Z2377 112),(R (R (R Z7044 u35 35) u74 74) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩,⟨⟨Z705,Z5122,Z705,Z705⟩,⟨(R u96 Z1653 96),Z6310,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7323 u35 35) u99 99),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3670⟩,⟨⟨Z1017,Z5429,Z1017,Z1017⟩,⟨Z2006,(R (R Z6574 u35 35) u99 99),Z2006,Z2006⟩,⟨Z2984,(R (R Z7688 u35 35) u99 99),Z2984,Z2984⟩,Z3864⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4331,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1356 u74 74),Z5749,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u48 Z2254 48),Z6895,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4779,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),(R Z6084 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),(R (R Z7128 u35 35) u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3498⟩,⟨⟨Z748,Z5164,Z748,Z748⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6384 u118 118),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2807,Z7386,Z2807,Z2807⟩,Z3721⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5504,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u48 Z2045 48),(R Z6636 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,(R (R Z7735 u35 35) u99 99),Z3032,Z3032⟩,Z3885⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4515,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1407,Z5834,Z1407,Z1407⟩,⟨Z2305,Z6928,Z2305,Z2305⟩,Z3327⟩,⟨⟨Z590,Z4912,Z590,Z590⟩,⟨(R u32 Z1576 32),(R Z6150 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2461 48),Z7161,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3528⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5247,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1870,Z6440,Z1870,Z1870⟩,⟨Z2852,(R (R Z7455 u35 35) u99 99),Z2852,Z2852⟩,Z3773⟩,⟨⟨(R u21 Z1161 21),Z5564,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6696,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3101,(R (R Z7773 u35 35) u99 99),Z3101,Z3101⟩,Z4043⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4635,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1445 96),(R (R Z5919 u35 35) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2339,Z6989,Z2339,Z2339⟩,Z3384⟩,⟨⟨Z647,Z5064,Z647,Z647⟩,⟨(R u32 Z1628 32),(R Z6224 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),(R (R (R Z7248 u35 35) u74 74) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3615⟩,⟨⟨Z941,Z5293,Z941,Z941⟩,⟨Z1950,(R (R Z6535 u35 35) u99 99),Z1950,Z1950⟩,⟨(R u121 (R u113 Z2936 113) 121),(R (R Z7535 u35 35) u99 99),(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩,Z3830⟩,⟨⟨(R u96 Z1229 96),Z5607,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2167,(R (R Z6770 u35 35) u99 99),Z2167,Z2167⟩,⟨Z3165,(R (R Z7793 u35 35) u99 99),Z3165,Z3165⟩,Z4139⟩⟩⟩,⟨⟨⟨⟨Z160,Z4239,Z160,Z160⟩,⟨Z1316,Z5720,Z1316,Z1316⟩,⟨Z2231,(R (R Z6853 u35 35) u99 99),Z2231,Z2231⟩,Z3235⟩,⟨⟨Z379,Z4745,Z379,Z379⟩,⟨(R Z1513 u85 85),Z6044,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2387 112),(R Z7051 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3452⟩,⟨⟨Z721,Z5137,Z721,Z721⟩,⟨(R u96 Z1657 96),Z6322,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2748,Z7358,Z2748,Z2748⟩,Z3684⟩,⟨⟨Z1030,Z5441,Z1030,Z1030⟩,⟨Z2019,(R (R Z6580 u35 35) u99 99),Z2019,Z2019⟩,⟨(R Z2998 u114 114),Z7696,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3870⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4359,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1360,Z5785,Z1360,Z1360⟩,⟨(R u48 Z2261 48),Z6900,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z518,Z4843,Z518,Z518⟩,⟨(R u96 Z1547 96),(R Z6102 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),Z7135,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3505⟩,⟨⟨Z763,Z5184,Z763,Z763⟩,⟨Z1834,Z6406,Z1834,Z1834⟩,⟨Z2822,Z7397,Z2822,Z2822⟩,Z3756⟩,⟨⟨(R u21 Z1105 21),Z5519,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2058 112),(R Z6656 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,(R (R Z7739 u35 35) u99 99),Z3044,Z3044⟩,Z3983⟩⟩,⟨⟨⟨Z293,Z4531,Z293,Z293⟩,⟨Z1411,Z5848,Z1411,Z1411⟩,⟨Z2313,(R (R Z6937 u35 35) u99 99),Z2313,Z2313⟩,Z3335⟩,⟨⟨(R Z614 u74 74),Z4932,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1580 32),Z6162,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7179 u35 35) u74 74) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3553⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5260,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1897 u53 53),Z6496,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2873,(R (R Z7459 u35 35) u99 99),Z2873,Z2873⟩,Z3797⟩,⟨⟨(R Z1195 u85 85),Z5574,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2112 121),Z6710,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3108,(R (R (R Z7777 u35 35) u99 99) u118 118),Z3108,Z3108⟩,Z4063⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4667,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1452 96),Z5951,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2343,(R (R Z7002 u35 35) u99 99),Z2343,Z2343⟩,Z3394⟩,⟨⟨(R Z668 u69 69),Z5077,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1636 32),(R (R Z6258 u35 35) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2645,(R (R (R Z7259 u35 35) u74 74) u99 99),Z2645,Z2645⟩,Z3619⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5305,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1957,Z6548,Z1957,Z1957⟩,⟨Z2946,(R Z7547 u118 118),Z2946,Z2946⟩,Z3845⟩,⟨⟨(R u96 Z1241 96),Z5629,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2183,(R (R Z6784 u35 35) u99 99),Z2183,Z2183⟩,Z3176,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4179,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1254,Z5658,Z1254,Z1254⟩,⟨Z2193,(R (R Z6830 u35 35) u99 99),Z2193,Z2193⟩,(R Z3205 u118 118)⟩,⟨⟨Z346,Z4695,Z346,Z346⟩,⟨Z1476,Z5990,Z1476,Z1476⟩,⟨(R u48 Z2360 48),(R (R Z7008 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3417⟩,⟨⟨Z677,Z5097,Z677,Z677⟩,⟨(R u96 Z1646 96),(R Z6276 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7264 u35 35) u74 74) u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3641⟩,⟨⟨Z989,Z5368,Z989,Z989⟩,⟨(R Z1974 u118 118),Z6564,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7597 u35 35) u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3855⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4271,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1335,Z5737,Z1335,Z1335⟩,⟨(R Z2240 u99 99),(R Z6874 u118 118),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3258⟩,⟨⟨Z404,Z4763,Z404,Z404⟩,⟨(R Z1518 u85 85),Z6060,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2402 48),Z7075,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3465⟩,⟨⟨Z737,Z5143,Z737,Z737⟩,⟨Z1712,Z6340,Z1712,Z1712⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7364 u35 35) u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3704⟩,⟨⟨(R u21 Z1044 21),Z5463,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2029 u99 99),(R (R Z6590 u35 35) u99 99),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z3018,(R (R Z7701 u35 35) u99 99),Z3018,Z3018⟩,Z3878⟩⟩,⟨⟨⟨Z247,Z4427,Z247,Z247⟩,⟨Z1380,Z5813,Z1380,Z1380⟩,⟨(R u112 Z2279 112),(R Z6909 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3320⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4870,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z6130,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7140 u35 35) u99 99) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3517⟩,⟨⟨Z773,Z5211,Z773,Z773⟩,⟨Z1857,(R (R Z6415 u35 35) u99 99),Z1857,Z1857⟩,⟨(R (R Z2836 u115 115) u117 117),Z7434,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3762⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5537,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u112 Z2070 112),Z6672,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3060,(R Z7762 u118 118),Z3060,Z3060⟩,Z4011⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4551,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1424 32),Z5865,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2329,(R (R Z6950 u35 35) u99 99),Z2329,Z2329⟩,Z3352⟩,⟨⟨Z622,Z5007,Z622,Z622⟩,⟨(R u96 Z1602 96),(R Z6182 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2478 112),(R Z7198 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3561⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5266,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6516 u118 118),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7512,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z3816⟩,⟨⟨(R u32 Z1209 32),Z5583,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2142,(R (R Z6739 u35 35) u99 99),Z2142,Z2142⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7785 u35 35) u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4199,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5692,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2211 u35 35),Z6844,(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3222⟩,⟨⟨Z360,Z4719,Z360,Z360⟩,⟨Z1482,Z6008,Z1482,Z1482⟩,⟨(R u48 Z2364 48),Z7031,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3427⟩,⟨⟨Z694,Z5110,Z694,Z694⟩,⟨(R u96 Z1650 96),Z6288,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2673,Z7303,Z2673,Z2673⟩,Z3660⟩,⟨⟨Z1005,Z5417,Z1005,Z1005⟩,⟨(R Z1998 u35 35),(R (R Z6571 u35 35) u99 99),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u121 Z2976 121),(R (R Z7602 u35 35) u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3861⟩⟩,⟨⟨⟨Z185,Z4307,Z185,Z185⟩,⟨Z1351,Z5745,Z1351,Z1351⟩,⟨(R u48 Z2247 48),Z6887,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3264⟩,⟨⟨Z475,Z4774,Z475,Z475⟩,⟨(R u32 Z1523 32),Z6074,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2406 48),(R (R Z7119 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3493⟩,⟨⟨Z741,Z5147,Z741,Z741⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z6366 u35 35) u99 99),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2795,(R (R Z7368 u35 35) u99 99),Z2795,Z2795⟩,Z3715⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5501,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u48 Z2038 48),(R (R Z6600 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z3026 121),Z7715,(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z3882⟩⟩,⟨⟨⟨Z263,Z4503,Z263,Z263⟩,⟨Z1398,Z5820,Z1398,Z1398⟩,⟨(R u112 Z2286 112),(R (R Z6923 u35 35) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3324⟩,⟨⟨(R Z561 u73 73),Z4903,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1573 32),Z6138,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),(R (R Z7144 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3524⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5230,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1865 u99 99),Z6428,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2841,Z7452,Z2841,Z2841⟩,Z3767⟩,⟨⟨(R Z1147 u118 118),Z5543,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2076 112),(R Z6684 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3078,(R (R Z7770 u35 35) u99 99),Z3078,Z3078⟩,Z4031⟩⟩,⟨⟨⟨Z310,Z4583,Z310,Z310⟩,⟨(R u32 Z1431 32),Z5871,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2335,(R (R Z6962 u35 35) u99 99),Z2335,Z2335⟩,Z3378⟩,⟨⟨Z633,Z5056,Z633,Z633⟩,⟨(R u96 Z1607 96),(R (R (R Z6200 u35 35) u74 74) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7239 u35 35) u74 74) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3578⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5280,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1937,Z6530,Z1937,Z1937⟩,⟨(R u121 (R u113 Z2930 113) 121),(R (R Z7532 u35 35) u99 99),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z3827⟩,⟨⟨(R u32 Z1218 32),Z5597,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2156,(R (R (R Z6755 u35 35) u74 74) u99 99),Z2156,Z2156⟩,⟨(R Z3155 u117 117),(R (R (R Z7789 u35 35) u99 99) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨Z141,Z4227,Z141,Z141⟩,⟨(R (R Z1301 u73 73) u81 81),Z5707,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2219,(R (R Z6850 u35 35) u99 99),Z2219,Z2219⟩,Z3228⟩,⟨⟨Z375,Z4733,Z375,Z375⟩,⟨(R u21 Z1486 21),Z6032,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2378 112),(R Z7046 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3436⟩,⟨⟨Z706,Z5127,Z706,Z706⟩,⟨(R u96 Z1654 96),(R (R Z6314 u35 35) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7344 u35 35) u99 99),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3672⟩,⟨⟨Z1018,Z5436,Z1018,Z1018⟩,⟨Z2007,(R (R Z6575 u35 35) u99 99),Z2007,Z2007⟩,⟨Z2985,Z7690,Z2985,Z2985⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4339,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1357 u74 74),Z5750,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u48 Z2255 48),(R Z6896 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4807,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),Z6092,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),Z7130,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨Z749,Z5167,Z749,Z749⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6388,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7388 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3722⟩,⟨⟨Z1095,Z5505,Z1095,Z1095⟩,⟨(R u48 Z2047 48),Z6640,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3035,(R (R (R Z7736 u35 35) u99 99) u118 118),Z3035,Z3035⟩,Z3886⟩⟩,⟨⟨⟨Z287,Z4519,Z287,Z287⟩,⟨Z1408,Z5835,Z1408,Z1408⟩,⟨Z2307,Z6930,Z2307,Z2307⟩,Z3328⟩,⟨⟨Z591,Z4916,Z591,Z591⟩,⟨(R u32 Z1577 32),(R Z6152 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2466 48),(R Z7166 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3531⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5252,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,⟨Z2864,(R (R (R Z7456 u35 35) u99 99) u118 118),Z2864,Z2864⟩,Z3774⟩,⟨⟨(R u21 Z1164 21),Z5569,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6698,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3103,(R (R Z7774 u35 35) u99 99),Z3103,Z3103⟩,Z4047⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4639,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1446 96),(R Z5934 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2340,Z6991,Z2340,Z2340⟩,Z3385⟩,⟨⟨Z648,Z5068,Z648,Z648⟩,⟨(R u32 Z1629 32),(R Z6228 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),(R Z7250 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3616⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5298,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1951,(R (R Z6536 u35 35) u99 99),Z1951,Z1951⟩,⟨(R u121 (R u113 Z2937 113) 121),(R (R Z7536 u35 35) u99 99),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩,Z3831⟩,⟨⟨(R u96 Z1235 96),Z5623,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2170,Z6772,Z2170,Z2170⟩,⟨Z3166,(R (R Z7794 u35 35) u99 99),Z3166,Z3166⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨Z161,Z4243,Z161,Z161⟩,⟨Z1317,Z5724,Z1317,Z1317⟩,⟨(R Z2236 u99 99),(R (R Z6854 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3236⟩,⟨⟨Z383,Z4751,Z383,Z383⟩,⟨(R Z1514 u85 85),Z6046,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2388 112),(R (R Z7059 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3454⟩,⟨⟨(R Z723 u74 74),Z5138,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1658 96),Z6324,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2749,Z7359,Z2749,Z2749⟩,Z3686⟩,⟨⟨Z1031,Z5452,Z1031,Z1031⟩,⟨(R Z2024 u99 99),(R (R (R Z6582 u35 35) u99 99) u118 118),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2999,(R (R Z7697 u35 35) u99 99),Z2999,Z2999⟩,Z3874⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4363,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1373,Z5788,Z1373,Z1373⟩,⟨(R u112 Z2269 112),(R Z6902 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z519,Z4848,Z519,Z519⟩,⟨(R u96 Z1548 96),(R Z6104 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),Z7136,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3506⟩,⟨⟨Z764,Z5185,Z764,Z764⟩,⟨(R Z1839 u35 35),Z6408,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2823,(R (R Z7402 u35 35) u99 99),Z2823,Z2823⟩,Z3758⟩,⟨⟨Z1114,Z5524,Z1114,Z1114⟩,⟨(R u112 Z2061 112),Z6660,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3050 u115 115),(R (R Z7740 u35 35) u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3991⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4535,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1412,Z5849,Z1412,Z1412⟩,⟨Z2314,(R Z6941 u118 118),Z2314,Z2314⟩,Z3337⟩,⟨⟨Z616,Z4953,Z616,Z616⟩,⟨(R u32 Z1581 32),Z6164,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2474 112),(R Z7181 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3555⟩,⟨⟨Z883,Z5262,Z883,Z883⟩,⟨Z1899,(R (R Z6498 u35 35) u99 99),Z1899,Z1899⟩,⟨(R Z2887 u118 118),(R (R Z7460 u35 35) u99 99),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3800⟩,⟨⟨(R Z1196 u85 85),Z5576,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2115 121),Z6713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3109,(R (R Z7778 u35 35) u99 99),Z3109,Z3109⟩,Z4067⟩⟩,⟨⟨⟨Z335,Z4671,Z335,Z335⟩,⟨(R u96 Z1456 96),Z5956,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2344,(R (R (R Z7004 u35 35) u99 99) u118 118),Z2344,Z2344⟩,Z3395⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5083,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),(R (R Z6260 u35 35) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2646,(R (R (R (R Z7260 u35 35) u74 74) u99 99) u118 118),Z2646,Z2646⟩,Z3620⟩,⟨⟨Z967,Z5306,Z967,Z967⟩,⟨Z1959,(R Z6550 u118 118),Z1959,Z1959⟩,⟨Z2958,Z7549,Z2958,Z2958⟩,Z3847⟩,⟨⟨(R u96 Z1242 96),Z5630,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2184 u74 74),Z6789,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3180,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4183,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1255,Z5661,Z1255,Z1255⟩,⟨Z2202,Z6831,Z2202,Z2202⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z350 u69 69),Z4703,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u21 Z1477 21),(R (R Z5994 u35 35) u99 99),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2361 48),Z7013,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3418⟩,⟨⟨Z678,Z5100,Z678,Z678⟩,⟨(R u96 Z1647 96),Z6278,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7283 u74 74) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3652⟩,⟨⟨Z992,Z5381,Z992,Z992⟩,⟨(R Z1976 u118 118),Z6566,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7598 u35 35) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4275,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1338,Z5738,Z1338,Z1338⟩,⟨(R Z2241 u99 99),(R Z6884 u74 74),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3260⟩,⟨⟨Z405,Z4769,Z405,Z405⟩,⟨(R u32 Z1520 32),Z6062,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2403 48),Z7084,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3467⟩,⟨⟨Z738,Z5144,Z738,Z738⟩,⟨Z1723,Z6346,Z1723,Z1723⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7365 u35 35) u99 99) u118 118),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3706⟩,⟨⟨(R u21 Z1045 21),Z5478,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2030,(R (R Z6592 u35 35) u99 99),Z2030,Z2030⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7702 u35 35) u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3879⟩⟩,⟨⟨⟨Z249,Z4467,Z249,Z249⟩,⟨Z1383,Z5814,Z1383,Z1383⟩,⟨(R u112 Z2280 112),(R Z6913 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3321⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4875,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z6132,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),(R (R Z7141 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3519⟩,⟨⟨Z774,Z5213,Z774,Z774⟩,⟨Z1858,(R (R Z6416 u35 35) u99 99),Z1858,Z1858⟩,⟨(R Z2838 u115 115),(R (R Z7435 u35 35) u99 99),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3763⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5538,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u112 Z2071 112),(R Z6676 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3061,Z7763,Z3061,Z3061⟩,Z4019⟩⟩,⟨⟨⟨Z300,Z4559,Z300,Z300⟩,⟨(R u32 Z1425 32),Z5866,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2332,Z6951,Z2332,Z2332⟩,Z3357⟩,⟨⟨Z626,Z5028,Z626,Z626⟩,⟨(R u96 Z1604 96),(R Z6184 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7206 u35 35) u74 74) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3564⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5267,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6520,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R Z7513 u35 35) u99 99),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z3817⟩,⟨⟨(R u32 Z1210 32),Z5584,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2144,Z6741,Z2144,Z2144⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7786 u35 35) u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4211,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1281,Z5704,Z1281,Z1281⟩,⟨Z2212,Z6847,Z2212,Z2212⟩,Z3223⟩,⟨⟨Z366,Z4723,Z366,Z366⟩,⟨(R u21 Z1483 21),(R Z6012 u118 118),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2375 112),(R Z7038 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3428⟩,⟨⟨Z695,Z5116,Z695,Z695⟩,⟨(R u96 Z1651 96),Z6290,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2674,Z7305,Z2674,Z2674⟩,Z3665⟩,⟨⟨Z1014,Z5425,Z1014,Z1014⟩,⟨(R Z2002 u35 35),(R (R Z6572 u35 35) u99 99),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u121 Z2978 121),(R (R Z7603 u35 35) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3862⟩⟩,⟨⟨⟨Z186,Z4315,Z186,Z186⟩,⟨(R Z1354 u74 74),Z5746,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2248 48),Z6890,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z478,Z4775,Z478,Z478⟩,⟨(R u32 Z1531 32),Z6076,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),Z7120,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3495⟩,⟨⟨Z743,Z5152,Z743,Z743⟩,⟨Z1749,(R (R Z6368 u35 35) u99 99),Z1749,Z1749⟩,⟨Z2796,(R (R Z7369 u35 35) u99 99),Z2796,Z2796⟩,Z3716⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5502,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u48 Z2039 48),Z6602,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z3029 121),(R (R Z7733 u35 35) u99 99),(R u121 Z3029 121),(R u121 Z3029 121)⟩,Z3883⟩⟩,⟨⟨⟨Z267,Z4507,Z267,Z267⟩,⟨Z1401,Z5821,Z1401,Z1401⟩,⟨(R u112 Z2287 112),Z6926,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3325⟩,⟨⟨Z567,Z4906,Z567,Z567⟩,⟨(R u32 Z1574 32),Z6142,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2457 48),Z7155,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3525⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5240,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1866 u99 99),(R Z6432 u118 118),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2843,(R (R Z7453 u35 35) u99 99),Z2843,Z2843⟩,Z3769⟩,⟨⟨Z1148,Z5557,Z1148,Z1148⟩,⟨Z2083,(R Z6686 u118 118),Z2083,Z2083⟩,⟨Z3080,(R (R (R Z7771 u35 35) u99 99) u118 118),Z3080,Z3080⟩,Z4035⟩⟩,⟨⟨⟨Z320,Z4615,Z320,Z320⟩,⟨(R u32 Z1432 32),Z5872,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2336,(R (R Z6983 u35 35) u99 99),Z2336,Z2336⟩,Z3380⟩,⟨⟨Z634,Z5058,Z634,Z634⟩,⟨(R u96 Z1608 96),(R Z6212 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),(R Z7241 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3613⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5284,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1943,(R (R Z6533 u35 35) u99 99),Z1943,Z1943⟩,⟨(R u121 (R u113 Z2933 113) 121),(R (R Z7533 u35 35) u99 99),(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩,Z3828⟩,⟨⟨(R u32 Z1219 32),Z5603,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2162,(R Z6761 u74 74),Z2162,Z2162⟩,⟨Z3158,(R (R (R Z7790 u35 35) u99 99) u118 118),Z3158,Z3158⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨Z158,Z4231,Z158,Z158⟩,⟨Z1307,Z5712,Z1307,Z1307⟩,⟨Z2227,(R (R (R Z6851 u35 35) u99 99) u118 118),Z2227,Z2227⟩,Z3233⟩,⟨⟨Z377,Z4736,Z377,Z377⟩,⟨Z1498,(R Z6036 u74 74),Z1498,Z1498⟩,⟨(R u112 Z2385 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437⟩,⟨⟨(R Z719 u74 74),Z5132,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1655 96),(R (R Z6316 u35 35) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7353 u35 35) u99 99),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3675⟩,⟨⟨Z1019,Z5439,Z1019,Z1019⟩,⟨Z2017,(R (R Z6576 u35 35) u99 99),Z2017,Z2017⟩,⟨Z2988,(R Z7692 u118 118),Z2988,Z2988⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4351,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1358 u74 74),Z5751,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u48 Z2259 48),Z6898,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4816,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),Z6096,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),(R Z7132 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨Z761,Z5173,Z761,Z761⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6392,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7390 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3724⟩,⟨⟨(R u21 Z1101 21),Z5508,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2048 48),Z6644,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z3038 121),(R (R Z7737 u35 35) u99 99),(R u121 Z3038 121),(R u121 Z3038 121)⟩,Z3975⟩⟩,⟨⟨⟨Z288,Z4523,Z288,Z288⟩,⟨Z1409,Z5837,Z1409,Z1409⟩,⟨Z2311,Z6931,Z2311,Z2311⟩,Z3331⟩,⟨⟨(R Z612 u74 74),Z4926,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1578 32),Z6156,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2471 48),Z7172,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3533⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5253,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1894 u53 53),Z6444,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2865,(R (R Z7457 u35 35) u99 99),Z2865,Z2865⟩,Z3793⟩,⟨⟨Z1173,Z5570,Z1173,Z1173⟩,⟨(R (R Z2109 u9 9) u57 57),Z6704,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3104,(R (R Z7775 u35 35) u99 99),Z3104,Z3104⟩,Z4051⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4643,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1450 96),Z5938,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2341,(R (R Z6992 u35 35) u99 99),Z2341,Z2341⟩,Z3388⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5071,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1631 32),Z6242,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R Z7257 u35 35) u74 74) u99 99),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3617⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5303,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1954,Z6538,Z1954,Z1954⟩,⟨(R u121 (R u113 Z2939 113) 121),(R (R Z7537 u35 35) u99 99),(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩,Z3832⟩,⟨⟨(R u96 Z1236 96),Z5624,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2176,Z6775,Z2176,Z2176⟩,⟨Z3167,(R (R Z7795 u35 35) u99 99),Z3167,Z3167⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4247,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1327,Z5727,Z1327,Z1327⟩,⟨(R Z2237 u99 99),(R (R Z6855 u35 35) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3248⟩,⟨⟨Z400,Z4754,Z400,Z400⟩,⟨Z1515,Z6048,Z1515,Z1515⟩,⟨(R u112 Z2389 112),Z7067,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3455⟩,⟨⟨Z724,Z5140,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6326,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z7360,Z2750,Z2750⟩,Z3697⟩,⟨⟨Z1036,Z5453,Z1036,Z1036⟩,⟨(R Z2025 u99 99),(R (R (R Z6584 u35 35) u99 99) u118 118),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3005,(R (R Z7698 u35 35) u99 99),Z3005,Z3005⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4367,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1374,Z5801,Z1374,Z1374⟩,⟨(R u112 Z2273 112),(R Z6903 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3317⟩,⟨⟨Z522,Z4854,Z522,Z522⟩,⟨(R u96 Z1549 96),Z6110,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),(R (R Z7137 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3510⟩,⟨⟨Z765,Z5186,Z765,Z765⟩,⟨(R Z1842 u35 35),Z6410,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2833,(R (R Z7414 u35 35) u99 99),Z2833,Z2833⟩,Z3759⟩,⟨⟨Z1121,Z5526,Z1121,Z1121⟩,⟨(R u112 Z2064 112),Z6664,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,Z7751,Z3054,Z3054⟩,Z3999⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4539,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z5859,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2315,Z6943,Z2315,Z2315⟩,Z3339⟩,⟨⟨(R Z617 u74 74),Z4957,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),Z6166,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2475 112),(R Z7185 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3557⟩,⟨⟨Z894,Z5263,Z894,Z894⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6500 u35 35) u99 99),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2890 u118 118),(R Z7469 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3810⟩,⟨⟨(R Z1198 u85 85),Z5579,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2121 121),Z6715,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3115,(R (R Z7779 u35 35) u99 99),Z3115,Z3115⟩,Z4071⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4679,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1457 96),Z5960,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2345,(R (R Z7005 u35 35) u99 99),Z2345,Z2345⟩,Z3397⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5089,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z6270,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,(R (R (R Z7261 u35 35) u74 74) u99 99),Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u67 Z968 67),Z5309,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1963,(R Z6552 u118 118),Z1963,Z1963⟩,⟨Z2959,Z7551,Z2959,Z2959⟩,Z3848⟩,⟨⟨(R u96 Z1244 96),Z5647,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2185 u74 74),(R (R Z6797 u35 35) u99 99),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3181,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4187,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5671,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2205,Z6836,Z2205,Z2205⟩,(R Z3210 u118 118)⟩,⟨⟨Z353,Z4711,Z353,Z353⟩,⟨Z1479,(R (R Z5996 u35 35) u99 99),Z1479,Z1479⟩,⟨(R u48 Z2362 48),Z7015,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3420⟩,⟨⟨Z679,Z5104,Z679,Z679⟩,⟨(R u96 Z1648 96),Z6280,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2671,Z7294,Z2671,Z2671⟩,Z3654⟩,⟨⟨Z993,Z5389,Z993,Z993⟩,⟨Z1977,(R (R Z6569 u35 35) u99 99),Z1977,Z1977⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7599 u35 35) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4299,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1342,Z5743,Z1342,Z1342⟩,⟨Z2242,Z6885,Z2242,Z2242⟩,Z3261⟩,⟨⟨Z471,Z4770,Z471,Z471⟩,⟨(R u32 Z1521 32),(R (R Z6066 u35 35) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),(R (R Z7086 u35 35) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3488⟩,⟨⟨Z739,Z5145,Z739,Z739⟩,⟨(R (R Z1735 u2 2) u50 50),Z6348,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7366 u35 35) u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3708⟩,⟨⟨(R u21 Z1050 21),Z5480,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u48 Z2032 48),(R (R Z6594 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7704 u35 35) u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3880⟩⟩,⟨⟨⟨Z261,Z4471,Z261,Z261⟩,⟨Z1385,Z5815,Z1385,Z1385⟩,⟨(R u112 Z2281 112),(R Z6914 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3322⟩,⟨⟨(R u67 Z555 67),Z4877,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1560 96),(R (R Z6134 u35 35) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2436 112),(R (R Z7142 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3521⟩,⟨⟨Z775,Z5217,Z775,Z775⟩,⟨Z1859,Z6422,Z1859,Z1859⟩,⟨(R (R Z2839 u115 115) u117 117),Z7437,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3764⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5540,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2073 112),(R Z6680 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,Z7765,Z3075,Z3075⟩,Z4023⟩⟩,⟨⟨⟨Z308,Z4575,Z308,Z308⟩,⟨(R u32 Z1426 32),Z5869,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2333,Z6952,Z2333,Z2333⟩,Z3372⟩,⟨⟨Z627,Z5030,Z627,Z627⟩,⟨(R u96 Z1605 96),(R Z6192 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7218 u35 35) u74 74) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3566⟩,⟨⟨Z920,Z5269,Z920,Z920⟩,⟨Z1924,Z6524,Z1924,Z1924⟩,⟨(R u121 (R u113 Z2927 113) 121),(R (R Z7522 u35 35) u99 99),(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,Z3821⟩,⟨⟨(R u32 Z1215 32),Z5585,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2145,Z6746,Z2145,Z2145⟩,⟨(R u121 Z3143 121),(R (R (R Z7787 u35 35) u99 99) u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4215,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u121 Z1284 121),Z5705,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨(R Z2215 u35 35),(R (R Z6848 u35 35) u99 99),(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3225⟩,⟨⟨Z372,Z4727,Z372,Z372⟩,⟨(R u21 Z1484 21),Z6020,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2376 112),(R Z7043 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩,⟨⟨Z697,Z5120,Z697,Z697⟩,⟨(R u96 Z1652 96),Z6306,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7311 u35 35) u99 99),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3668⟩,⟨⟨Z1015,Z5427,Z1015,Z1015⟩,⟨(R Z2003 u35 35),(R (R Z6573 u35 35) u99 99),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u121 Z2982 121),(R (R Z7604 u35 35) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3863⟩⟩,⟨⟨⟨Z187,Z4327,Z187,Z187⟩,⟨Z1355,Z5748,Z1355,Z1355⟩,⟨(R u48 Z2249 48),(R (R Z6892 u35 35) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4778,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z6078,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R Z7123 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3496⟩,⟨⟨Z746,Z5160,Z746,Z746⟩,⟨(R (R Z1760 u66 66) u97 97),Z6380,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2797,Z7380,Z2797,Z2797⟩,Z3719⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5503,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u48 Z2044 48),Z6632,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,(R (R Z7734 u35 35) u99 99),Z3031,Z3031⟩,Z3884⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4511,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1402,Z5833,Z1402,Z1402⟩,⟨Z2295,(R Z6927 u118 118),Z2295,Z2295⟩,Z3326⟩,⟨⟨Z588,Z4910,Z588,Z588⟩,⟨(R u32 Z1575 32),Z6148,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2458 48),Z7156,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3527⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5242,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1869 u99 99),Z6436,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2844,(R (R Z7454 u35 35) u99 99),Z2844,Z2844⟩,Z3771⟩,⟨⟨(R u21 Z1160 21),Z5558,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2084,Z6692,Z2084,Z2084⟩,⟨Z3099,(R (R Z7772 u35 35) u99 99),Z3099,Z3099⟩,Z4039⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4627,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1440 96),Z5883,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2338,(R Z6987 u118 118),Z2338,Z2338⟩,Z3382⟩,⟨⟨Z638,Z5062,Z638,Z638⟩,⟨Z1624,(R (R Z6216 u74 74) u118 118),Z1624,Z1624⟩,⟨(R u112 Z2484 112),(R Z7245 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3614⟩,⟨⟨Z936,Z5287,Z936,Z936⟩,⟨Z1946,(R (R Z6534 u35 35) u99 99),Z1946,Z1946⟩,⟨(R u121 (R u113 Z2934 113) 121),(R (R (R Z7534 u35 35) u99 99) u118 118),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩,Z3829⟩,⟨⟨(R u32 Z1221 32),Z5605,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2164,Z6769,Z2164,Z2164⟩,⟨Z3163,(R (R Z7791 u35 35) u99 99),Z3163,Z3163⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨Z159,Z4235,Z159,Z159⟩,⟨Z1315,Z5715,Z1315,Z1315⟩,⟨Z2228,(R (R Z6852 u35 35) u99 99),Z2228,Z2228⟩,Z3234⟩,⟨⟨Z378,Z4742,Z378,Z378⟩,⟨Z1511,Z6042,Z1511,Z1511⟩,⟨(R u112 Z2386 112),(R Z7050 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3439⟩,⟨⟨(R Z720 u74 74),Z5133,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1656 96),Z6318,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2680 u114 114),Z7355,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3677⟩,⟨⟨Z1028,Z5440,Z1028,Z1028⟩,⟨Z2018,(R (R Z6578 u35 35) u99 99),Z2018,Z2018⟩,⟨Z2991,Z7694,Z2991,Z2991⟩,Z3869⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4355,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1359 u74 74),Z5760,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2260 48),Z6899,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z512,Z4820,Z512,Z512⟩,⟨(R u96 Z1546 96),Z6100,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),Z7134,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3503⟩,⟨⟨Z762,Z5183,Z762,Z762⟩,⟨Z1818,Z6396,Z1818,Z1818⟩,⟨Z2821,Z7393,Z2821,Z2821⟩,Z3739⟩,⟨⟨(R u21 Z1102 21),Z5514,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2050 48),Z6648,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z3041 121),(R (R Z7738 u35 35) u99 99),(R u121 Z3041 121),(R u121 Z3041 121)⟩,Z3979⟩⟩,⟨⟨⟨Z289,Z4527,Z289,Z289⟩,⟨Z1410,Z5847,Z1410,Z1410⟩,⟨Z2312,Z6935,Z2312,Z2312⟩,Z3333⟩,⟨⟨(R Z613 u74 74),Z4931,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1579 32),Z6158,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2472 112),(R Z7178 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3542⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5257,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1896 u53 53),Z6446,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2866,(R (R Z7458 u35 35) u99 99),Z2866,Z2866⟩,Z3794⟩,⟨⟨Z1194,Z5571,Z1194,Z1194⟩,⟨Z2110,Z6708,Z2110,Z2110⟩,⟨Z3105,(R (R Z7776 u35 35) u99 99),Z3105,Z3105⟩,Z4055⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4663,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1451 96),Z5946,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2342,(R (R Z7001 u35 35) u99 99),Z2342,Z2342⟩,Z3393⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5072,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1633 32),Z6244,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2628,(R (R (R Z7258 u35 35) u74 74) u99 99),Z2628,Z2628⟩,Z3618⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5304,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1955,Z6542,Z1955,Z1955⟩,⟨(R u121 Z2942 121),(R (R Z7538 u35 35) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3842⟩,⟨⟨(R u96 Z1238 96),Z5625,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2179,Z6777,Z2179,Z2179⟩,⟨Z3175,(R (R Z7796 u35 35) u99 99),Z3175,Z3175⟩,Z4151⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4251,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1329,Z5730,Z1329,Z1329⟩,⟨Z2238,Z6856,Z2238,Z2238⟩,Z3255⟩,⟨⟨Z401,Z4757,Z401,Z401⟩,⟨(R Z1516 u85 85),Z6050,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2390 112),Z7068,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩,⟨⟨Z735,Z5141,Z735,Z735⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6328,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2754,(R (R Z7362 u35 35) u99 99),Z2754,Z2754⟩,Z3699⟩,⟨⟨Z1040,Z5459,Z1040,Z1040⟩,⟨(R Z2026 u99 99),(R (R Z6586 u35 35) u99 99),(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z3006,(R (R Z7699 u35 35) u99 99),Z3006,Z3006⟩,Z3876⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4379,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1375,Z5810,Z1375,Z1375⟩,⟨(R u112 Z2274 112),(R Z6906 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3318⟩,⟨⟨Z531,Z4858,Z531,Z531⟩,⟨(R u96 Z1556 96),Z6116,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),(R (R Z7138 u35 35) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3512⟩,⟨⟨Z770,Z5189,Z770,Z770⟩,⟨Z1844,(R (R Z6413 u35 35) u99 99),Z1844,Z1844⟩,⟨(R (R Z2834 u115 115) u117 117),Z7419,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3760⟩,⟨⟨Z1133,Z5529,Z1133,Z1133⟩,⟨(R u112 Z2065 112),Z6668,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3055,Z7753,Z3055,Z3055⟩,Z4003⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4543,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z5862,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2316,Z6945,Z2316,Z2316⟩,Z3341⟩,⟨⟨Z618,Z4959,Z618,Z618⟩,⟨(R u96 Z1600 96),(R Z6172 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2476 112),(R Z7191 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3559⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5264,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6508,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2891,Z7484,Z2891,Z2891⟩,Z3813⟩,⟨⟨Z1199,Z5581,Z1199,Z1199⟩,⟨(R (R Z2131 u73 73) u97 97),Z6720,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3121,(R (R Z7780 u35 35) u99 99),Z3121,Z3121⟩,Z4079⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4683,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1466,(R Z5964 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R (R Z7006 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3399⟩,⟨⟨Z671,Z5091,Z671,Z671⟩,⟨(R u96 Z1644 96),Z6272,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,(R (R (R Z7262 u35 35) u74 74) u99 99),Z2648,Z2648⟩,Z3635⟩,⟨⟨(R u67 Z979 67),Z5312,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1968,Z6554,Z1968,Z1968⟩,⟨Z2962,(R (R Z7579 u35 35) u99 99),Z2962,Z2962⟩,Z3852⟩,⟨⟨(R u96 Z1245 96),Z5648,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2188 u74 74),(R (R Z6809 u35 35) u99 99),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3182,Z4171⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23109 ok23109)
