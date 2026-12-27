import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s29894 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (node (lf 2214846493) (lf 9150359772062875484200) (lf 2214846493) (lf 2214846493)) (node (lf 17114325167) (lf 120955406614536) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 990876587799576602) (lf 15369789603) (lf 15369789603))) (node (node (lf 900803497552822404) (lf 954870333855924252) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11342766215) (lf 9371972920119112007752) (lf 11342766215) (lf 11342766215)) (node (lf 745549) (lf 8117459182130410602508) (lf 745549) (lf 745549)) (node (lf 8121131109) (lf 90167336337444) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230220957683957892) (lf 1144021520219095098) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532083) (lf 16577101844) (lf 1532083) (lf 1532083)) (node (lf 102762089264516544363790356) (lf 7305757407988951777294) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139105067049149) (lf 999920072146010204) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537319477261) (lf 9150539907251877609496) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559963) (lf 630578720528236552) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605853) (lf 882786896731209748) (lf 68725718605853) (lf 68725718605853)) (lf 3375401))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 88521357631641) (lf 8412616112101741101100) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953526433) (lf 8117206980551277395980) (lf 12953526433) (lf 12953526433)) (node (lf 134155788124324) (lf 8117414157129253093408) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1171471) (lf 1116999920575774750) (lf 1171471) (lf 1171471)) (node (lf 12416524453) (lf 9298276029010826690656) (lf 12416524453) (lf 12416524453)) (node (lf 1053962173398220994) (lf 999876090338721804) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16443547861) (lf 8191246189211708604484) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 1135017070347386952) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 846775147242684452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 891790798927478798) (lf 52232775721031) (lf 52232775721031)) (lf 70927023841377)) (node (node (lf 121506572230805) (lf 6420241642551826022428) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977645) (lf 666607517547266056) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344076) (lf 81371108933652) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3440955))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 9371972904725949218860) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 7231817308207136849932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788191944845590604) (lf 8191345248612301635616) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 10134659219) (lf 10134659219)) (node (lf 1351112876580175884) (lf 806229005090111500) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 7449731143) (lf 666610817424326670) (lf 7449731143) (lf 7449731143)) (node (lf 13872496543863466033208) (lf 999906876798517316) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 828750302635278484) (lf 1135030264486920288) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564823) (lf 107764152729668) (lf 1564823) (lf 1564823)) (node (lf 53332287348761) (lf 999877191192526862) (lf 53332287348761) (lf 53332287348761)) (lf 3326217)) (node (node (lf 8117414157133615939732) (lf 7822320292945868685340) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021037) (lf 720650714417987592) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025195679) (lf 7231844337501482516506) (lf 123710025195679) (lf 123710025195679)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 954846689523949592) (lf 11208351879) (lf 11208351879)) (node (lf 99517413531813) (lf 9150548936441364922432) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 7231862344203410636812) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007267) (lf 846766897281597476) (lf 2007267) (lf 2007267))) (node (node (lf 86321931657363) (lf 878307492533633076) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226767) (lf 98415686975500) (lf 12819226767) (lf 12819226767)) (node (lf 123159128408264) (lf 8117288046444081840142) (lf 123159128408264) (lf 123159128408264)) (node (lf 17114816731) (lf 13288603718) (lf 17114816731) (lf 17114816731))) (node (node (lf 981886983818403986) (lf 8264843990133075312664) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 14765416540) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 6051252713483388846100) (lf 1794139) (lf 1794139)) (lf 3375385)) (node (node (lf 122606352326799) (lf 9298167905236374257692) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592303) (lf 8117450172732132589576) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018337) (lf 8191237158922709663770) (lf 53332690018337) (lf 53332690018337)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 4362346527) (lf 9298113868637915480104) (lf 4362346527) (lf 4362346527)) (node (lf 11806208975238779568160) (lf 999873891315466248) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 999883787054333978) (lf 1876069) (lf 1876069))) (node (node (lf 900812294652502148) (lf 1116999920441557020) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11745419399) (lf 9150548947436481200212) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 891789700623810572) (lf 876635) (lf 876635)) (node (lf 8389566549) (lf 107764756545596) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838675991) (lf 1008913531800387648) (lf 5838675991) (lf 5838675991)) (node (lf 33538661720085) (lf 135800021516314) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 846754802653691918) (lf 117112149942421) (lf 117112149942421)) (node (lf 1139548161054572732) (lf 120953661915228) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51129237020685) (lf 9371909843336049639448) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325083) (lf 630578723212591112) (lf 12819325083) (lf 12819325083)) (node (lf 68725718556701) (lf 882786898073387028) (lf 68725718556701) (lf 68725718556701)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954585) (lf 8265096202707324796972) (lf 123705863954585) (lf 123705863954585)) (node (lf 581699) (lf 5903624713299868942348) (lf 581699) (lf 581699)) (node (lf 1108012517094375590) (lf 8117450185926272122912) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 96217938911367) (lf 878300894658461736) (lf 96217938911367) (lf 96217938911367)) (node (lf 828755251310133384) (lf 639585917299965960) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5167947789) (lf 9396289548) (lf 5167947789) (lf 5167947789)) (node (lf 991351) (lf 999906875724726340) (lf 991351) (lf 991351))) (node (node (lf 48930482233353) (lf 1008922877850550356) (lf 48930482233353) (lf 48930482233353)) (node (lf 466983) (lf 16577232932) (lf 466983) (lf 466983)) (node (lf 122609976631495) (lf 9530179598) (lf 122609976631495) (lf 122609976631495)) (lf 70927023611969)) (node (node (lf 88521223348365) (lf 8412490002516081475612) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311917) (lf 6051225685288554807304) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298154428528259072156) (lf 990873289130475540) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3195197))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 1859747) (lf 9371846808334429126708) (lf 1859747) (lf 1859747)) (node (lf 8412670172896167502018) (lf 8191048000041778364428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 110016824868412175078228012) (lf 122056528871456) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7748434236364146507923) (lf 878300895061114926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 1112479277309526028) (lf 12684992677) (lf 12684992677)) (node (lf 7449731087) (lf 6936669404126758780942) (lf 7449731087) (lf 7449731087)) (node (lf 136905708437688) (lf 13154385988) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269787) (lf 1135032463510175844) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 16577495108) (lf 2023575) (lf 2023575)) (node (lf 53332287332425) (lf 78072708431886) (lf 53332287332425) (lf 53332287332425)) (lf 3260685)) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 8117306057544056471560) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 738675007189975066) (lf 140202699579551) (lf 140202699579551)) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 1026927927625547800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229436549) (lf 9298185939426093072448) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 738667313292935180) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 108862657576996) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 1008913530995081268) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953444525) (lf 1112492471583473678) (lf 12953444525) (lf 12953444525)) (node (lf 14295916691) (lf 720654013087088654) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 120953661784152) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236557) (lf 8412426949922274918424) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 16577708126) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 87970862596116) (lf 14967087323) (lf 14967087323)) (lf 3490073)) (node (node (lf 122606218076303) (lf 9372062967922403770396) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 882780301137838088) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 882790197950447642) (lf 70925010313249) (lf 70925010313249)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 4362346525) (lf 9150395803058917769260) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705568800) (lf 9127706632) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13134604253569890156580) (lf 84669778198554) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1155085) (lf 878297595452440606) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 9298185950421209350228) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 76973062422540) (lf 1794253) (lf 1794253)) (node (lf 7852433461) (lf 12617187388) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893319) (lf 1135014321366990912) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447573) (lf 1112479278651703328) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 8191237152325639897102) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 14899216478) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736280084) (lf 8264852999531353325596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 6936615357632695353352) (lf 35738222026805) (lf 35738222026805)) (node (lf 105181121531399715726917660) (lf 8117459186528457113620) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3522869))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454621) (lf 8265105209906579554348) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630403) (lf 666609716570521612) (lf 1630403) (lf 1630403)) (node (lf 7315742819) (lf 882793496485330976) (lf 7315742819) (lf 7315742819))) (node (node (lf 113261375897743) (lf 963877533915988008) (lf 113261375897743) (lf 113261375897743)) (node (lf 128655344124076) (lf 1112492471180820488) (lf 128655344124076) (lf 128655344124076)) (node (lf 1679557) (lf 5903624714399380570126) (lf 1679557) (lf 1679557)) (node (lf 2040055) (lf 107760730177604) (lf 2040055) (lf 2040055))) (node (node (lf 84122774184073) (lf 1135023667417153620) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 135802303217724) (lf 1564857) (lf 1564857)) (node (lf 1108007568553853078) (lf 8191345238716696985614) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926620958785)) (node (node (lf 121506840682637) (lf 7379535384781250838556) (lf 121506840682637) (lf 121506840682637)) (node (lf 95507501207548606221221916) (lf 84671522357256) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701911) (lf 999880488385232916) (lf 69825498701911) (lf 69825498701911)) (lf 3408193))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 55528357437477) (lf 8412670162993851039802) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 693631317019148300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503584176538450182222) (lf 10738319392) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46732801155093) (lf 954870335063883822) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611185293) (lf 1112492471449255948) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 693632415188598798) (lf 14966972615) (lf 14966972615)) (node (lf 8523849851) (lf 108859033845830) (lf 8523849851) (lf 8523849851))) (node (node (lf 85232590957988797898440714) (lf 1135043458626453624) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639465) (lf 16577511494) (lf 3825639465) (lf 3825639465)) (node (lf 48933972287513) (lf 6936669407425293664276) (lf 48933972287513) (lf 48933972287513)) (lf 3211535)) (node (node (lf 52228882915343) (lf 8412670146501176623132) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 7231970428395444469768) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161129118) (lf 7231970438291049119770) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293511))) (node (node (node (lf 4899282953) (lf 878288799225069596) (lf 4899282953) (lf 4899282953)) (node (lf 8412526037914533249156) (lf 9150539933640156676168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 103363488743436) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056403) (lf 90168544133156) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190661) (lf 1144021519816441908) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581231) (lf 12013649934) (lf 1581231) (lf 1581231)) (node (lf 1744981) (lf 7305649321597894688782) (lf 1744981) (lf 1744981)) (node (lf 70926889492541) (lf 884824) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537051025429) (lf 7822320290746845429784) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416524441) (lf 2023534) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 90169885884436) (lf 14967070931) (lf 14967070931)) (lf 3277083)) (node (node (lf 7010483411371519295630) (lf 9371720695450234617886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 891787500258377736) (lf 12953575611) (lf 12953575611)) (node (lf 15101321437) (lf 891797395997245466) (lf 15101321437) (lf 15101321437)) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 6509830169) (lf 8412553061706957799468) (lf 6509830169) (lf 6509830169)) (node (lf 12953575585) (lf 74775381524488) (lf 12953575585) (lf 12953575585)) (node (lf 134155788370084) (lf 7231862355198526914592) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 112160656171140) (lf 954870333990141982) (lf 112160656171140) (lf 112160656171140)) (node (lf 1333096278779002888) (lf 9371954913417183887446) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1925327) (lf 990868891083964428) (lf 1925327) (lf 1925327)) (node (lf 16712114357) (lf 122058407919676) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546503) (lf 1008916280780783688) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460757) (lf 1112510064977739808) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 882783600880680974) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204511772862) (lf 1048686) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 88521223397517) (lf 7379454319987958022172) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504349) (lf 639585921259388936) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218709) (lf 891794098670321684) (lf 139103322218709) (lf 139103322218709)) (lf 3473719))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453079196) (lf 9371954890327439704108) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042054213) (lf 666609718046916620) (lf 55531042054213) (lf 55531042054213)) (node (lf 68726792478821) (lf 891800695740088352) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 2214715401) (lf 1135014319756378152) (lf 2214715401) (lf 2214715401)) (node (lf 33538124849165) (lf 16577003528) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758931085) (lf 7305577264003856629774) (lf 13758931085) (lf 13758931085)) (node (lf 2039929) (lf 990899677543759940) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 1117010368419266646) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 16577429564) (lf 1564851) (lf 1564851)) (node (lf 66526426882133) (lf 990869991937769486) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 121508719730837) (lf 7896071240443822080028) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 7305631303900850290696) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664186958) (lf 9933013012) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 878297595049787416) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063587) (lf 9150485886046581620800) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768159698950) (lf 8117288045344570212364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 7231970443788607258660) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371656237074) (lf 1116999921649516590) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1433767) (lf 1112511163147206668) (lf 1433767) (lf 1433767)) (node (lf 1843407) (lf 6936696425724523053070) (lf 1843407) (lf 1843407)) (node (lf 16980599019) (lf 990900778263347270) (lf 16980599019) (lf 16980599019))) (node (node (lf 120409073901723) (lf 7084252369413516525592) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543129) (lf 2023512) (lf 4362543129) (lf 4362543129)) (node (lf 66526963769369) (lf 8117261028144852451348) (lf 66526963769369) (lf 66526963769369)) (lf 3195157)) (node (node (lf 122606352326811) (lf 9150548916650155622428) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401632412) (lf 103363220307976) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051161) (lf 846761399723458586) (lf 53332690051161) (lf 53332690051161)) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 878304192388087836) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154452519) (lf 9371909869724328706120) (lf 3154452519) (lf 3154452519)) (node (lf 13490512009) (lf 107761535320076) (lf 13490512009) (lf 13490512009)) (node (lf 1728691) (lf 122056797306916) (lf 1728691) (lf 1728691))) (node (node (lf 6641530511650192507012) (lf 1008913531397734458) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105564794618024) (lf 882803943187972116) (lf 105564794618024) (lf 105564794618024)) (node (lf 51133264076821) (lf 90169483231246) (lf 51133264076821) (lf 51133264076821)) (node (lf 114852675792889672658419772) (lf 8590819416) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569883) (lf 9371846792941266337816) (lf 51131384569883) (lf 51131384569883)) (node (lf 1531963) (lf 5903588682303826657288) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 8117414150532183326740) (lf 16846119067) (lf 16846119067)) (lf 3211553)) (node (node (lf 8191210140627843072142) (lf 8265105202209998159902) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 9127526408) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095008) (lf 84669778034714) (lf 123709958095008) (lf 123709958095008)) (lf 3293533))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (node (lf 35736342749213) (lf 9371720700947792756776) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 990866692194926600) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 990876589007536154) (lf 15772475619) (lf 15772475619))) (node (node (lf 900812293645844612) (lf 963877533110681628) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15503532199) (lf 9372062992111659581512) (lf 15503532199) (lf 15503532199)) (node (lf 876621) (lf 8191246158425383026700) (lf 876621) (lf 876621)) (node (lf 8121131093) (lf 7305793462074738245692) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230220957885309060) (lf 900827140743299136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466531) (lf 1112492472388780058) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 846754801177296910) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664395965) (lf 14764834908) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129505521677) (lf 9298113859841822457880) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107355) (lf 76974940848136) (lf 12685107355) (lf 12685107355)) (node (lf 68725987057749) (lf 8117450179329202356244) (lf 68725987057749) (lf 68725987057749)) (lf 3457321))) (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677910173) (lf 9150485875051465343020) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194305118368) (lf 78074720927756) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 103364830920736) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 1135014319085289502) (lf 3154370575) (lf 3154370575)) (node (lf 11342749833) (lf 9372063005305799114848) (lf 11342749833) (lf 11342749833)) (node (lf 1679437) (lf 999876091680899084) (lf 1679437) (lf 1679437)) (node (lf 16443547829) (lf 108864805060676) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143619751945) (lf 1144024269602144328) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002839869819446395028) (lf 882803944261713956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 891790800135438350) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 70927023841345)) (node (node (lf 103914386186381) (lf 7379472334386467536924) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 81372987424776) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265136760400524181660) (lf 81371243151380) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 9150422825756193669166) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943859833552900) (lf 7305604284502109274124) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429788191944845590572) (lf 120957017227296) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403094675) (lf 1026927928967725100) (lf 10403094675) (lf 10403094675)) (node (lf 1417381) (lf 1112473779751305228) (lf 1417381) (lf 1417381)) (node (lf 5302181903) (lf 666610817558544398) (lf 5302181903) (lf 5302181903)) (node (lf 13872528070710259286072) (lf 999906878006476868) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 828746454143238280) (lf 1144037463741677664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2023615) (lf 135802840088644) (lf 2023615) (lf 2023615)) (node (lf 66526426882121) (lf 9530343438) (lf 66526426882121) (lf 66526426882121)) (lf 3178765)) (node (node (lf 8117414157133615939724) (lf 7896107269240841109532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 6936714436824497684488) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862871) (lf 8117288053041151606810) (lf 140202833862871) (lf 140202833862871)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 13355835527) (lf 13355835527)) (node (lf 125905692598437) (lf 9150593972437638709312) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 738667310608580620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007251) (lf 8117450188125295378468) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190675) (lf 900827139937992756) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745419407) (lf 135799082319884) (lf 11745419407) (lf 11745419407)) (node (lf 5839167571) (lf 8191075022739054264334) (lf 5839167571) (lf 5839167571)) (node (lf 17114816699) (lf 999920069864292440) (lf 17114816699) (lf 17114816699))) (node (node (lf 981886983952621714) (lf 8412417942723020161048) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 16577691740) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 6936696429023057936404) (lf 6376104027) (lf 6376104027)) (lf 3408153)) (node (node (lf 122608365609119) (lf 9371954881531346681884) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592287) (lf 8191237149027105013768) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329633) (lf 107762474844186) (lf 70925010329633) (lf 70925010329633)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 6509830175) (lf 9298167911833444024360) (lf 6509830175) (lf 6509830175)) (node (lf 11806492703664705601592) (lf 999873891449683976) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 59930162520101) (lf 10335649818) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 106507) (lf 1135014318951071772) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 8412724220483030745172) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855844362) (lf 990868890010189836) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 8389566517) (lf 882808888440160316) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838725143) (lf 1026927930309902400) (lf 5838725143) (lf 5838725143)) (node (lf 93091568025198314593337380) (lf 1112510064575086618) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 7305793436785970806798) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104999932092) (lf 120954869874780) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 51131384569877) (lf 9150593950447406153752) (lf 51131384569877) (lf 51131384569877)) (node (lf 16845856923) (lf 5460875831733246869512) (lf 16845856923) (lf 16845856923)) (node (lf 105181121531399715726983244) (lf 882786898207604756) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 8412670155297269645356) (lf 123708011454623) (lf 123708011454623)) (node (lf 680003) (lf 6936642381429482881036) (lf 680003) (lf 680003)) (node (lf 1108012517094375590) (lf 8191237162221244547104) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95668115988614) (lf 878307491728326696) (lf 95668115988614) (lf 95668115988614)) (node (lf 12550791341) (lf 639585921863368712) (lf 12550791341) (lf 12550791341)) (node (lf 7315628109) (lf 76974404763660) (lf 7315628109) (lf 7315628109)) (node (lf 1040503) (lf 13154058308) (lf 1040503) (lf 1040503))) (node (node (lf 84628054252200188107210772) (lf 1026937276360065108) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516119) (lf 98417297424420) (lf 516119) (lf 516119)) (node (lf 1108007568553951430) (lf 78072574050318) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889590881)) (node (node (lf 103914654638229) (lf 9150359765465805717532) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 693629115311538184) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976408625308) (lf 990873289264693268) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3277117))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 9298122882434240004148) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 84671790792716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429788191944442740780) (lf 999887085454999584) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1220629) (lf 878304193596047406) (lf 1220629) (lf 1220629)) (node (lf 11611185293) (lf 846753699786547212) (lf 11611185293) (lf 11611185293)) (node (lf 1695943) (lf 7231817309306648477710) (lf 1695943) (lf 1695943)) (node (lf 136905708437688) (lf 107759522381892) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 32437673631771) (lf 1144039662764933220) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 135802840268868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526963769429) (lf 78073916391438) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 18144022454287) (lf 9298059818845317169180) (lf 18144022454287) (lf 18144022454287)) (node (lf 103915996946589) (lf 8191093033839028895752) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 8191093043734633545754) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211591))) (node (node (node (lf 1122313) (lf 1116999920173121560) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 7896161336625625464904) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964805) (lf 7231970430594467725324) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 891802893421166628) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657349) (lf 1026927929504596020) (lf 86321931657349) (lf 86321931657349)) (node (lf 1433773) (lf 1112496869630050318) (lf 1433773) (lf 1433773)) (node (lf 14698602707) (lf 720654014295048206) (lf 14698602707) (lf 14698602707)) (node (lf 70926889607277) (lf 120954869743704) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 33537319477275) (lf 7822194189957278826520) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526441) (lf 1466476) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 720657311621971988) (lf 14832853203) (lf 14832853203)) (lf 3162395)) (node (node (lf 122608365592731) (lf 9372080982320913285148) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 882780302345797640) (lf 8523341883) (lf 8523341883)) (node (lf 70925010280481) (lf 8191246166121964421146) (lf 70925010280481) (lf 70925010280481)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 6509830173) (lf 9371756731943835041836) (lf 6509830173) (lf 6509830173)) (node (lf 11806492703664571351072) (lf 9127854088) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 125909316706469) (lf 84670986158106) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3020136461) (lf 878300893987373086) (lf 3020136461) (lf 3020136461)) (node (lf 1333096278779019300) (lf 8486511197877514797142) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1925325) (lf 76974404599820) (lf 1925325) (lf 1925325)) (node (lf 16980582645) (lf 103361475706940) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 1144021520621748288) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 1112492472791433248) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364932) (lf 107761669537806) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 70927023726687) (lf 122054381518942) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 85837127663781805736280076) (lf 8412426952121298173980) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 7231763262812585050120) (lf 35738222026797) (lf 35738222026797)) (node (lf 105181121517887267174711324) (lf 108861583835156) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454617) (lf 9371909854331165917228) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 8117234002149041668108) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 891800693055733792) (lf 8255283307) (lf 8255283307))) (node (node (lf 927837191354310790) (lf 1008913530189774888) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128655344107682) (lf 1112510063367127048) (lf 128655344107682) (lf 128655344107682)) (node (lf 1810637) (lf 6051198666989325418510) (lf 1810637) (lf 1810637)) (node (lf 2089207) (lf 8191345268403510935620) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929289) (lf 1144030866671910996) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515687) (lf 990895284127760444) (lf 1515687) (lf 1515687)) (node (lf 9076798001593970114710) (lf 120955809267726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14167680482238421467232)) (node (node (lf 121508719763613) (lf 7822257242551085383708) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899919622172) (lf 693629116653715464) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690001951) (lf 999880488519450644) (lf 53332690001951) (lf 53332690001951)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3309953) (lf 4764803079) (lf 4764803079)) (node (lf 55528894308389) (lf 9298185936127558189114) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 6936696424625011425292) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 10738466848) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 963877534318641198) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992653) (lf 1112496869495832588) (lf 12684992653) (lf 12684992653)) (node (lf 13893165199) (lf 693632415322816526) (lf 13893165199) (lf 13893165199)) (node (lf 8389615675) (lf 108860241805382) (lf 8389615675) (lf 8389615675))) (node (node (lf 85232590957989897410068490) (lf 1144050657881211000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3825639449) (lf 135802974634054) (lf 3825639449) (lf 3825639449)) (node (lf 66526426865689) (lf 7231817312605183361044) (lf 66526426865689) (lf 66526426865689)) (lf 3440913)) (node (node (lf 88521357615255) (lf 9150539909450900865052) (lf 88521357615255) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 7305757404690416893960) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918370892693662) (lf 846761398247063578) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424585))) (node (node (node (lf 79791760605869319544422404) (lf 878294296783290396) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 9371900862525073948744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477229061188648968) (lf 7305793435686459179020) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2056371) (lf 120957285662756) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235077) (lf 878307492936286266) (lf 117108257235077) (lf 117108257235077)) (node (lf 1417385) (lf 16577052686) (lf 1417385) (lf 1417385)) (node (lf 51133264076883) (lf 738668410120208398) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926889361469) (lf 901208) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129237069845) (lf 7896107267041817853976) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 1466496) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 738671710131486740) (lf 16846151899) (lf 16846151899)) (lf 3326235)) (node (node (lf 8191075032088930599054) (lf 8412616104405159706654) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 891787500392595464) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 891797397205205018) (lf 123710025212065) (lf 123710025212065)) (lf 3195229)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 8412580083304722071596) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559225) (lf 5682236762817187397644) (lf 12953559225) (lf 12953559225)) (node (lf 125909249589412) (lf 8117306070738196004896) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 112161729912964) (lf 963877533244899358) (lf 112161729912964) (lf 112161729912964)) (node (lf 11342766245) (lf 9372062999808240975958) (lf 11342766245) (lf 11342766245)) (node (lf 1794243) (lf 990868891218182156) (lf 1794243) (lf 1794243)) (node (lf 16980549861) (lf 12617351228) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 1026930679290298440) (lf 14429708439) (lf 14429708439)) (node (lf 134702322458773) (lf 12013797408) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 891790797451083790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555360443547838)) (node (node (lf 103914654638235) (lf 7822176177757792567324) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 5903624711100845686792) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928797) (lf 990873288056700948) (lf 123709890928797) (lf 123709890928797)) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 1008911880453079192) (lf 8486529189186280128556) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115943860034904130) (lf 666609719254876172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 59930565189677) (lf 10738139168) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 2214699017) (lf 1144021519011135528) (lf 2214699017) (lf 2214699017)) (node (lf 59927477723173) (lf 74774173081608) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832738445) (lf 666610816082149390) (lf 14832738445) (lf 14832738445)) (node (lf 13872528070710259515480) (lf 990899678751719492) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 101715631349897) (lf 1135024766928781398) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466535) (lf 103366106398780) (lf 1466535) (lf 1466535)) (node (lf 48934106603545) (lf 122055320911886) (lf 48934106603545) (lf 48934106603545)) (lf 3547567)) (node (node (lf 121508719730829) (lf 8412580074508629049372) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665325) (lf 720650713075810312) (lf 103916399665325) (lf 103916399665325)) (node (lf 105784551419033653416149022) (lf 9933160468) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 878300893584719896) (lf 11208302727) (lf 11208302727)) (node (lf 125905424130211) (lf 9371846814931498893376) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 8191075021639542636556) (lf 127008023060679) (lf 127008023060679)) (node (lf 111830139851395718072385586) (lf 7305757420083579682852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840614172431630340) (lf 1135014320159031342) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564847) (lf 12013633548) (lf 1564847) (lf 1564847)) (node (lf 1679561) (lf 7231844330904412749838) (lf 1679561) (lf 1679561)) (node (lf 16980599003) (lf 999907976310145094) (lf 16980599003) (lf 16980599003))) (node (node (lf 837756402579759250) (lf 7379400274593406222360) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120705081) (lf 16576790616) (lf 8120705081) (lf 8120705081)) (node (lf 66526426767385) (lf 84672327663636) (lf 66526426767385) (lf 66526426767385)) (lf 3227925)) (node (node (lf 88521357582479) (lf 9371909845535072895004) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298010295745849426076) (lf 846751504118808584) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329693) (lf 7305793443383040573466) (lf 70925010329693) (lf 70925010329693)) (lf 3260747))) (node (node (node (lf 110511187370117) (lf 878307490923020316) (lf 110511187370117) (lf 110511187370117)) (node (lf 6912548903) (lf 9150593976835685220424) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 882782500026875916) (lf 13490495625) (lf 13490495625)) (node (lf 9224480056518695862450) (lf 11006738468) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822122132367603810436) (lf 1026927929907249210) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 434227) (lf 1112496870032703508) (lf 434227) (lf 434227)) (node (lf 48933972254741) (lf 738668411596603406) (lf 48933972254741) (lf 48933972254741)) (node (lf 114852675792889672658288700) (lf 8590835800) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143888187405) (lf 7896161310237346398232) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751533025091634) (lf 6051162634893771505672) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675162) (lf 103364025614356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195173)) (node (node (lf 8191210140077751713934) (lf 9371909846634584522782) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 74774173384712) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 84670985994266) (lf 6913040483) (lf 6913040483)) (lf 3342685))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 35736342749209) (lf 9371846801737359360040) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 990866693402886152) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 122056126218266) (lf 15504007331) (lf 15504007331))) (node (node (lf 7379454317793297612932) (lf 1008913529384468508) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745419427) (lf 9372081006510169096264) (lf 11745419427) (lf 11745419427)) (node (lf 647235) (lf 108861046964236) (lf 647235) (lf 647235)) (node (lf 8121131061) (lf 882808886963765308) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 882803943590625306) (lf 1466515) (lf 1466515)) (node (lf 121510330785989) (lf 8117414147233648443406) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105000128732) (lf 14764851292) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 51131384602653) (lf 8265105198911463276568) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845873339) (lf 630578721870413832) (lf 16845873339) (lf 16845873339)) (node (lf 53332555767837) (lf 8191237155624174780436) (lf 53332555767837) (lf 53332555767837)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 123705863954589) (lf 9298059827641410191404) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 639588121490604044) (lf 1597507) (lf 1597507)) (node (lf 135255434215622) (lf 7305793446681575456800) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 5301854223) (lf 1144021518340046878) (lf 5301854223) (lf 5301854223)) (node (lf 101716168319113) (lf 9372081019704308629600) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241755205) (lf 9396125708) (lf 6241755205) (lf 6241755205)) (node (lf 16443416757) (lf 891820485741428804) (lf 16443416757) (lf 16443416757))) (node (node (lf 48930482233365) (lf 963886881576763476) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002857884217955877012) (lf 1112496871106445348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 990869989521817614) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 70927023808609)) (node (node (lf 121506572230797) (lf 7822194192156302082076) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 666607518889443336) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344028) (lf 81372451110932) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3522875))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 9371846805035894243374) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 693631314334793740) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429720636300764741676) (lf 990879886200242208) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10403111059) (lf 1116999921515298860) (lf 10403111059) (lf 10403111059)) (node (lf 1548461) (lf 1112477078286237708) (lf 1548461) (lf 1548461)) (node (lf 7449862223) (lf 666610818766503950) (lf 7449862223) (lf 7449862223)) (node (lf 16712122612) (lf 13154222148) (lf 16712122612) (lf 16712122612))) (node (node (lf 828750302635278472) (lf 1035953271707844708) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368215) (lf 1112511166905303108) (lf 1368215) (lf 1368215)) (node (lf 48934106505241) (lf 9530359822) (lf 48934106505241) (lf 48934106505241)) (lf 3195149)) (node (node (lf 8117414155484147122316) (lf 8265042150715703230492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557138605) (lf 7231862342004387381256) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025162911) (lf 87971265249306) (lf 123710025162911) (lf 123710025162911)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 963877532842246168) (lf 13355901063) (lf 13355901063)) (node (lf 125906229469349) (lf 9298167925027583557696) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 8117306059743079727116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007219) (lf 107763145932836) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235091) (lf 954870335466537012) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226767) (lf 806234502782550030) (lf 12819226767) (lf 12819226767)) (node (lf 14430150867) (lf 87970459942926) (lf 14430150867) (lf 14430150867)) (node (lf 16846119099) (lf 14764703832) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 9150287705672744402968) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 135804450865244) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 7231844334202947633172) (lf 6241869851) (lf 6241869851)) (lf 3424537)) (node (node (lf 87421577519247) (lf 9298185919634883772444) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 107761266884616) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313305) (lf 882790196608270362) (lf 70925010313305) (lf 70925010313305)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 8412499018511429255212) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288241696) (lf 999873892657643528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 55531981545509) (lf 10335666202) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 122891) (lf 1144021518205829148) (lf 122891) (lf 122891)) (node (lf 15503515783) (lf 9150593983432754987092) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 999876089399148556) (lf 1695949) (lf 1695949)) (node (lf 7852564565) (lf 882808889648119868) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893331) (lf 1035935129564659776) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 16577151002) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 882783598196326414) (lf 121510330671253) (lf 121510330671253)) (node (lf 1139548161054572732) (lf 14899052638) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51131384569869) (lf 7822131141761518780444) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 5682236760618164142088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105180088500219139439820828) (lf 882786899415564308) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3473717))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893785) (lf 9150539918246993887276) (lf 106113677893785) (lf 106113677893785)) (node (lf 811075) (lf 7231790286609372577804) (lf 811075) (lf 811075)) (node (lf 1925227) (lf 107762877497376) (lf 1925227) (lf 1925227))) (node (node (lf 113260302033030) (lf 900827139132686376) (lf 113260302033030) (lf 113260302033030)) (node (lf 102266259734690) (lf 720650710592782344) (lf 102266259734690) (lf 102266259734690)) (node (lf 6241755149) (lf 76974404780044) (lf 6241755149) (lf 6241755149)) (node (lf 974951) (lf 107759388000324) (lf 974951) (lf 974951))) (node (node (lf 84628054252200188107210760) (lf 1035944475614822484) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93696104730989123072213014) (lf 882808885621522483) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951382) (lf 78072708268046) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926889590849)) (node (node (lf 121506840682645) (lf 9297933718055750565916) (lf 121506840682645) (lf 121506840682645)) (node (lf 33538661785629) (lf 8117261021547782684680) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 990873290472652820) (lf 1826911) (lf 1826911)) (lf 3326269))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528088969251) (lf 9298185932829023305780) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412634141899923931268) (lf 693631315676971020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324327) (lf 999887085589217312) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 29139004497941) (lf 878307492130979886) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992653) (lf 846775145632071692) (lf 12684992653) (lf 12684992653)) (node (lf 1827023) (lf 8117261024846317568014) (lf 1827023) (lf 1827023)) (node (lf 16712122552) (lf 107760730341444) (lf 16712122552) (lf 16712122552))) (node (node (lf 85232590831888008332066826) (lf 1117019164512288870) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 135802840416324) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 78073916407822) (lf 53332287332377) (lf 53332287332377)) (lf 3326221)) (node (node (lf 52229017165851) (lf 9371846795140289593372) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971885) (lf 90169080578056) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 90170288537626) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227975))) (node (node (node (lf 2751668233) (lf 1135014318682636312) (lf 2751668233) (lf 2751668233)) (node (lf 8412526040113757855906) (lf 8265096218100487585864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 7305757406889440149516) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 11006574628) (lf 2023603) (lf 2023603))) (node (node (lf 99516339658901) (lf 1116999922052169780) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953444521) (lf 1112510063769780238) (lf 12953444521) (lf 12953444521)) (node (lf 14430134419) (lf 6936714440123032567822) (lf 14430134419) (lf 14430134419)) (node (lf 68727732019293) (lf 14898937944) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129505521691) (lf 8412490000317058220056) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 2023532) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 6936714443421567451156) (lf 16846135515) (lf 16846135515)) (lf 3195163)) (node (node (lf 122606218043535) (lf 7895981169550786134046) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 8191246156226359771144) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517664) (lf 108861986488346) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211609)))) (node (node (node (node (lf 1597573) (lf 3260781) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 7379535393577343860780) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575613) (lf 74774173548552) (lf 12953575613) (lf 12953575613)) (node (lf 134705543946405) (lf 84670986174490) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 81000834017453136196747268) (lf 878307491057238046) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1333088032240467976) (lf 9150593984532266614870) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695939) (lf 8191345237617185357836) (lf 1695939) (lf 1695939)) (node (lf 16712114405) (lf 120958896275516) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 882793492458659872) (lf 103915996881045) (lf 103915996881045)) (node (lf 990909030104334484) (lf 882783599538503694) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 115457138711704186634747966) (lf 901228) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85837127663781805736230924) (lf 9371657643955939688476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 78074452492296) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715324264476) (lf 891794097328144404) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 864779649745649816) (lf 8412724198492798189612) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1859779) (lf 81373255860236) (lf 1859779) (lf 1859779)) (node (lf 1925347) (lf 108862389141536) (lf 1925347) (lf 1925347))) (node (node (lf 1006739465) (lf 1026927928699289640) (lf 1006739465) (lf 1006739465)) (node (lf 128655344124066) (lf 1112511162878771208) (lf 128655344124066) (lf 128655344124066)) (node (lf 1679501) (lf 6936642382528994508814) (lf 1679501) (lf 1679501)) (node (lf 2023655) (lf 120959433146436) (lf 2023655) (lf 2023655))) (node (node (lf 88520954912905) (lf 1008923977362178134) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515671) (lf 1112510066856788028) (lf 1515671) (lf 1515671)) (node (lf 53332287348821) (lf 990869990595592206) (lf 53332287348821) (lf 53332287348821)) (lf 3162371)) (node (node (lf 103914386137229) (lf 8412553052910864777244) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714830349899516968988) (lf 693629116787933192) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825498701855) (lf 999880489727410196) (lf 69825498701855) (lf 69825498701855)) (lf 3473729))) (node (node (node (lf 4764852231) (lf 878287699444989976) (lf 4764852231) (lf 4764852231)) (node (lf 55528894341157) (lf 7896107289032050409536) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 7231844329804901122060) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584176538449985582) (lf 87969521041440) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 83417800140907063963435012) (lf 1008913530592428078) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915460010125) (lf 135799081992204) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972559) (lf 693632416530776078) (lf 14966972559) (lf 14966972559)) (node (lf 8523833403) (lf 120959567364166) (lf 8523833403) (lf 8523833403))) (node (node (lf 102815008792731) (lf 1144052856904466556) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 120958292295768) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769417) (lf 7305604288900155785236) (lf 66526963769417) (lf 66526963769417)) (lf 3490065)) (node (node (lf 88521357615247) (lf 9298113862040845713436) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697964) (lf 846751502642413576) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371950412022486253726) (lf 8117414153830718210074) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 878297595318222876) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526040113757855876) (lf 8265105225299742343240) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 882782498684698636) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 990882085223497764) (lf 1859795) (lf 1859795))) (node (node (lf 117110136316053) (lf 900827140340645946) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581229) (lf 98415821029390) (lf 1581229) (lf 1581229)) (node (lf 51133264076869) (lf 8117306060842591354894) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329366109) (lf 1048664) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025421) (lf 8265042148516679974936) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 2023552) (lf 16711622809) (lf 16711622809)) (node (lf 14967070875) (lf 7231970434992514236436) (lf 14967070875) (lf 14967070875)) (lf 3391773)) (node (node (lf 8191210140627843104918) (lf 9371846796239801221150) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 891787501600555016) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 10335485978) (lf 15101321377) (lf 15101321377)) (lf 3244381)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (node (lf 6510092321) (lf 7822320301741961707564) (lf 6510092321) (lf 6510092321)) (node (lf 106115557171361) (lf 7231763265011608305676) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099004218327990436) (lf 90170691190816) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112161730035853) (lf 1008913529518686238) (lf 112161730035853) (lf 112161730035853)) (node (lf 92919941079177) (lf 9372081014206750490710) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925315) (lf 990868892426141708) (lf 1925315) (lf 1925315)) (node (lf 16980549845) (lf 12617367612) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 1035937878545055816) (lf 14429642887) (lf 14429642887)) (node (lf 6936804533563976614036) (lf 16577200160) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 108861181181966) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204243140798)) (node (node (lf 121506840682651) (lf 8264898035527627112476) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860077) (lf 6051198663690790535176) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 999880487445659668) (lf 139103322218653) (lf 139103322218653)) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 1008911880453062808) (lf 9150611975841031946284) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 97926090784102505085681668) (lf 5903651734897633214476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68726792478765) (lf 87968312918048) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 149535728959496) (lf 878300894926897196) (lf 149535728959496) (lf 149535728959496)) (node (lf 59926403915789) (lf 74774777544712) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 8117234003248553295886) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515448) (lf 122058944790596) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6789122479188201341064) (lf 1026943873429831776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466519) (lf 135802303397948) (lf 1466519) (lf 1466519)) (node (lf 53332287348809) (lf 999877189850349582) (lf 53332287348809) (lf 53332287348809)) (lf 3383707)) (node (node (lf 6936696433977169445004) (lf 9150449837458353291292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399665309) (lf 8191075019440519381000) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424664121374) (lf 81371243315220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 878307490654584856) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499043) (lf 8412670166292385923136) (lf 99517413499043) (lf 99517413499043)) (node (lf 118210990497927) (lf 87970325725196) (lf 118210990497927) (lf 118210990497927)) (node (lf 2023669) (lf 8117414159328276348964) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840616371454885892) (lf 1144021519413788718) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433743) (lf 16577036300) (lf 1433743) (lf 1433743)) (node (lf 1843405) (lf 7305631307199385174030) (lf 1843405) (lf 1843405)) (node (lf 16980598971) (lf 13288439878) (lf 16980598971) (lf 16980598971))) (node (node (lf 981871590655615122) (lf 7822122132363240767512) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 12013535320) (lf 3825541145) (lf 3825541145)) (node (lf 103971162662587912732344344) (lf 693635713857699860) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277077)) (node (node (lf 122606352326807) (lf 8412724189696705167388) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 7305793433487435923464) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690051105) (lf 882790195266093082) (lf 53332690051105) (lf 53332690051105)) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 900827138327379996) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912598055) (lf 9298167929425630068808) (lf 6912598055) (lf 6912598055)) (node (lf 110514207752328) (lf 882782501369053196) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007157) (lf 11006754852) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309074) (lf 1116999922454822970) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 483379) (lf 98416223518740) (lf 483379) (lf 483379)) (node (lf 51132995510293) (lf 738668412804562958) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852565098911132447113276) (lf 122060555403356) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537319477269) (lf 8265096191712208519192) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 7231754255613330292744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 846758101188575252) (lf 1810525) (lf 1810525)) (lf 3227941)) (node (node (lf 1318945) (lf 9150611968144450551838) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 74775381344264) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 8191345245313766752282) (lf 15504023779) (lf 15504023779)) (lf 3162463))))) (node (node (node (node (node (lf 548871) (lf 3342687) (lf 548871) (lf 548871)) (node (lf 53328528793625) (lf 8265096200508301541416) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862567457) (lf 122054918258696) (lf 70922862567457) (lf 70922862567457)) (node (lf 8634112179769926238370) (lf 999883786920116250) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 900812294652502150) (lf 1026927927893983260) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15503515811) (lf 8265105231896812109908) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 891789699281633292) (lf 745551) (lf 745551)) (node (lf 8389566565) (lf 8117450201319434911804) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080579607) (lf 963877535526600768) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 1112496870435356698) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 103363622961166) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105000128700) (lf 14764998748) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 33537050976269) (lf 9150548914451132366872) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 630578722004631560) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 107762072190996) (lf 68725987057693) (lf 68725987057693)) (lf 3375413))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910169) (lf 9371846803936382615596) (lf 106113677910169) (lf 106113677910169)) (node (lf 565315) (lf 5682263784414951669772) (lf 565315) (lf 565315)) (node (lf 135255434215590) (lf 882793493800976416) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 81605370723245044522893318) (lf 878296496611885096) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416524425) (lf 9298276031209849946212) (lf 12416524425) (lf 12416524425)) (node (lf 7315497029) (lf 9396142092) (lf 7315497029) (lf 7315497029)) (node (lf 9298276040562678857908) (lf 891820486949388356) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 48929945329673) (lf 1008922871206674499) (lf 48929945329673) (lf 48929945329673)) (node (lf 516153) (lf 12013830180) (lf 516153) (lf 516153)) (node (lf 103367511432038939215052822) (lf 999877188910776334) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 70927023808577)) (node (node (lf 121508719730843) (lf 8264916049926136627228) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221912093) (lf 666607519023661064) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811278492) (lf 120956211920916) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3178813))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 8265105211006091182126) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 8117261023746805940236) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429788191944845393964) (lf 990879886334459936) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14161240211) (lf 1135014320024813612) (lf 14161240211) (lf 14161240211)) (node (lf 1417357) (lf 806234502648332300) (lf 1417357) (lf 1417357)) (node (lf 6375989263) (lf 6051225688587089690638) (lf 6375989263) (lf 6375989263)) (node (lf 136905708437688) (lf 13154238532) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 828750302635262088) (lf 1117018065000661092) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023591) (lf 13154803780) (lf 2023591) (lf 2023591)) (node (lf 66526426882073) (lf 9530507278) (lf 66526426882073) (lf 66526426882073)) (lf 3244301)) (node (node (lf 8117414157133615890572) (lf 8412616103305648078876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557138589) (lf 738665111585325064) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862815) (lf 6936714446720102334490) (lf 140202833862815) (lf 140202833862815)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 1008913529116033048) (lf 13356032135) (lf 13356032135)) (node (lf 125906229502117) (lf 9371954901322555981888) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 90169349013516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056439) (lf 882795694300626980) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626131) (lf 963877534721294388) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745468585) (lf 1112479277443743758) (lf 11745468585) (lf 11745468585)) (node (lf 14698586323) (lf 720654012952870926) (lf 14698586323) (lf 14698586323)) (node (lf 9372081034554964132026) (lf 120953527566424) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18143888236565) (lf 6641539518842936737816) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 14899634270) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 8117288049742616723476) (lf 6376087579) (lf 6376087579)) (lf 3473689)) (node (node (lf 105014032031887) (lf 9298275991627431346204) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 882780301003620360) (lf 4228341807) (lf 4228341807)) (node (lf 53332555800609) (lf 882790196742488090) (lf 53332555800609) (lf 53332555800609)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 8264952087519248678956) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806492703664705601568) (lf 9127690248) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 59930162274341) (lf 10335813658) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 221195) (lf 878294296917508126) (lf 221195) (lf 221195)) (node (lf 8486285992611741450374) (lf 9298167936022699835476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 9395961868) (lf 1679555) (lf 1679555)) (node (lf 7852564533) (lf 108864268189756) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 1116999922857476160) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 806234503990509600) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206549) (lf 8117450176030667472910) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104597278908) (lf 14899069022) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 85835946946058649289785356) (lf 7895918118056491204636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 6051171642093026263048) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715726983196) (lf 891794095985967124) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938201) (lf 9298113870836938735660) (lf 123705863938201) (lf 123705863938201)) (node (lf 1614019) (lf 7305577262904345001996) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 882793495277371424) (lf 7449976939) (lf 7449976939))) (node (node (lf 113261375774854) (lf 954870334661230632) (lf 113261375774854) (lf 113261375774854)) (node (lf 128654538801314) (lf 720650715156185096) (lf 128654538801314) (lf 128654538801314)) (node (lf 7315496973) (lf 5682263785514463297550) (lf 7315496973) (lf 7315496973)) (node (lf 974935) (lf 107759522218052) (lf 974935) (lf 974935))) (node (node (lf 88520954929301) (lf 1117009268907638868) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515699) (lf 1112497972228702268) (lf 1515699) (lf 1515699)) (node (lf 1108003719927611542) (lf 78073916227598) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70926889394241)) (node (node (lf 103914654638221) (lf 9297942725255005323292) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570745373) (lf 8191047997842755108872) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701915) (lf 122055723565076) (lf 69825498701915) (lf 69825498701915)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 9371846811632964010042) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 693631315811188748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291503) (lf 10738303008) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 900827139535339566) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 846753703746043916) (lf 12684992677) (lf 12684992677)) (node (lf 1695887) (lf 84671925010446) (lf 1695887) (lf 1695887)) (node (lf 2056315) (lf 13288276038) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957989897477251082) (lf 1135033563021803622) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 13289021510) (lf 4362543157) (lf 4362543157)) (node (lf 66526426865737) (lf 5903651739295679725588) (lf 66526426865737) (lf 66526426865737)) (lf 3162383)) (node (node (lf 52229017165839) (lf 8265096193911231774748) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971869) (lf 738665113061720072) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 738675008666370074) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260743))) (node (node (node (lf 4899151881) (lf 1144021517937393688) (lf 4899151881) (lf 4899151881)) (node (lf 8412490009117514285188) (lf 8412670170690432434248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 8117414146134136815628) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056419) (lf 90167336173604) (lf 2056419) (lf 2056419))) (node (node (lf 117108525703317) (lf 1135014320561684532) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433769) (lf 1112511163281424398) (lf 1433769) (lf 1433769)) (node (lf 8043744303020015894674) (lf 7231862345302922264590) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926889492573) (lf 122053173428312) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15944730714125) (lf 8265006119719660945432) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 1466478) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 7231862348601457147924) (lf 14832853147) (lf 14832853147)) (lf 3244315)) (node (node (lf 122608365592719) (lf 8264916051025648255006) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 108860778528776) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976316444704) (lf 891797395863027738) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 4362346521) (lf 7822257251347178405932) (lf 4362346521) (lf 4362346521)) (node (lf 106115691421857) (lf 74775381508104) (lf 106115691421857) (lf 106115691421857)) (node (lf 134155788370116) (lf 6936714450018637217824) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 94568470126724) (lf 900827138461597726) (lf 94568470126724) (lf 94568470126724)) (node (lf 1333096278779019272) (lf 9298167937122211463254) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1794255) (lf 120955675049996) (lf 1794255) (lf 1794255)) (node (lf 16712114389) (lf 990895279497248828) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642899) (lf 963880284506996808) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 882793495881351200) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364884) (lf 882783599672721422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204511772894) (lf 1048684) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 88521223397525) (lf 6346436651858344083484) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311931) (lf 639585921125171208) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 891794097462362132) (lf 139103053766869) (lf 139103053766869)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821505688) (lf 9298167914032467279916) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1613893) (lf 666609717912698892) (lf 1613893) (lf 1613893)) (node (lf 2056427) (lf 891800694532128800) (lf 2056427) (lf 2056427))) (node (node (lf 2214715405) (lf 1116999921246863400) (lf 2214715405) (lf 2214715405)) (node (lf 1417261) (lf 12013600776) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 7231790287708884205582) (lf 14832738501) (lf 14832738501)) (node (lf 2023639) (lf 990899677409542212) (lf 2023639) (lf 2023639))) (node (node (lf 101715631349909) (lf 1026938375871692886) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023609) (lf 12617932860) (lf 2023609) (lf 2023609)) (node (lf 48934106603593) (lf 990869990729809934) (lf 48934106603593) (lf 48934106603593)) (lf 3252619)) (node (node (lf 121506572181645) (lf 7822284264148849655836) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187765) (lf 7231844327605877866504) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 9932996628) (lf 69825364418591) (lf 69825364418591)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 878288798956634136) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 8265042170506912530496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 720652912099065868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958547) (lf 87969521057824) (lf 958547) (lf 958547))) (node (node (lf 83418980732527781374738436) (lf 1026927929101942830) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 1112510063635562508) (lf 1433647) (lf 1433647)) (node (lf 1695945) (lf 6051252710184853962766) (lf 1695945) (lf 1695945)) (node (lf 17114833147) (lf 990900777055387718) (lf 17114833147) (lf 17114833147))) (node (node (lf 102815008776339) (lf 6198808653873847435288) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543145) (lf 1466456) (lf 4362543145) (lf 4362543145)) (node (lf 53332287234073) (lf 693635712381304852) (lf 53332287234073) (lf 53332287234073)) (lf 3178773)) (node (node (lf 105014166282395) (lf 8265105201110486532124) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697948) (lf 8117414143935113560072) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 103364428267546) (lf 1843297) (lf 1843297)) (lf 3195211))) (node (node (node (lf 110511187370119) (lf 878300893853155356) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 9150548940839411433544) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 8117450174931155845132) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 990882085357715492) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 954870335869190202) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581225) (lf 98415821045774) (lf 1581225) (lf 1581225)) (node (lf 64327672078421) (lf 8191093037137563779086) (lf 64327672078421) (lf 64327672078421)) (node (lf 68726792364093) (lf 7382859864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069837) (lf 9150485864056349065240) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 5460866824533992112136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14698569883) (lf 846758099712180244) (lf 14698569883) (lf 14698569883)) (lf 3490077)) (node (node (lf 8191210140627843104910) (lf 8412670147600688250910) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 999873890375893000) (lf 17114341567) (lf 17114341567)) (node (lf 15101304993) (lf 84669643816986) (lf 15101304993) (lf 15101304993)) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919820312) (lf 8265042159511796252716) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953559201) (lf 639588118806249484) (lf 12953559201) (lf 12953559201)) (node (lf 1099004218327990436) (lf 7231970441589584003104) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 918828892453707908) (lf 1026927928028200990) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11342766217) (lf 9298185957018279116896) (lf 11342766217) (lf 11342766217)) (node (lf 1925339) (lf 122055186694156) (lf 1925339) (lf 1925339)) (node (lf 16980549813) (lf 12617515068) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 1117002671837872200) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 135800424349728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 891790798793261070) (lf 1761367) (lf 1761367)) (lf 70927023841401)) (node (node (lf 103914386186389) (lf 9297915703657241051164) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860061) (lf 7231790284410349322248) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 9932832788) (lf 139103053717661) (lf 139103053717661)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 9298185928430976794668) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 6936669403027247153164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792429613) (lf 87969520877600) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1812111379) (lf 878307491996762156) (lf 1812111379) (lf 1812111379)) (node (lf 59927477723149) (lf 135798813736968) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 81373390077966) (lf 6375989319) (lf 6375989319)) (node (lf 113643749955258445950812216) (lf 999906876664299588) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 720660063086346376) (lf 1117015865977405536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564839) (lf 1112497972765573188) (lf 1564839) (lf 1564839)) (node (lf 66526963769431) (lf 999877189984567310) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 8117288054694580748428) (lf 9371810766343270563868) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021045) (lf 87970057289736) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424395685918) (lf 6936696432321592819738) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 900827138058944536) (lf 10134610055) (lf 10134610055)) (node (lf 125906229436579) (lf 8265105220901695832128) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093634) (lf 6936714439023520940044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2056437) (lf 103365099356196) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840616371656237060) (lf 878304193998700596) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11745419407) (lf 135799082172428) (lf 11745419407) (lf 11745419407)) (node (lf 1843401) (lf 720654011610693646) (lf 1843401) (lf 1843401)) (node (lf 17114816747) (lf 13288456262) (lf 17114816747) (lf 17114816747))) (node (node (lf 981886983952629915) (lf 7895909108658213191704) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639529) (lf 16576938072) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297449857048) (lf 693635715065659412) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326229)) (node (node (lf 105014166282383) (lf 9150593952646429409308) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592315) (lf 882780299661443080) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329689) (lf 8117450182627737239578) (lf 70925010329689) (lf 70925010329689)) (lf 3342667))) (node (node (node (lf 756688309476966532) (lf 954848888547205148) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745435815) (lf 9371954905720602493000) (lf 11745435815) (lf 11745435815)) (node (lf 647245) (lf 891789697939456012) (lf 647245) (lf 647245)) (node (lf 8389599349) (lf 11006902308) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230218758660702340) (lf 1135014320964337722) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482931) (lf 990890334245060628) (lf 1482931) (lf 1482931)) (node (lf 102762974726248130400632900) (lf 7231970431693979353102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 114852675792886373586534460) (lf 999920070938050652) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129505521685) (lf 8412670144302153367576) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819341499) (lf 7305541231908302716936) (lf 12819341499) (lf 12819341499)) (node (lf 51133398294557) (lf 7305793440084505690132) (lf 51133398294557) (lf 51133398294557)) (lf 3309861)) (node (node (lf 18144022470681) (lf 8264916056523206393896) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 8191345235418162102280) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 120956614574106) (lf 15772459235) (lf 15772459235)) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p29894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc6df474590821d12599cb33166a0d2a82ac42f00961132746ce870dde3a32794cf2902f2062c6574f29997a05c4666448786023ca2242c90912261c94487447f806a121c242847f09fa164c21e87f78fee20843e150538ad2168a6fed03502b931266fe8c9502f231226fec175031a37f2828c1d52001413e370871aa09b00e47fd42e585ca0d2a825c5750389412602b803b00fd40c62d385a30dba1a74818438d86020fec1c65047a08e06040b58185188d411e823818d02f230f2823cc5902ea370a7afc6b11ebd41162f48590a0870c041c650418de21bdc69c503f84820aca297c6b70a5d40f6272867a905320a432d503b803209ba81cc01904d540de0b19035802e02b2819c547137140c6283902fa05219ea816c5e70b1940ae0878fe68eb321043ac47d3906e1f4a802c5cb0d6e046c297475b905e1d6a3b5c76b107e1ef23f4c8370fd117562ea85cd015a13948025029886a18d425050278c6e409631a867a9faf15a47eb4fcd8d6e3f32811c27106260d2a7fec1d91ff92a3e2f28a8ea04312cc2fb84e0a03f007c250501d84920ad280dc03d02760a940444f7b896e3dea80cc0430596027a80bc4350cf54056120826aa02712d404c500d8332403404c47a990821ea2808c5db0b21403e02b8f2ca01b12440ae500b826a0202804c137069619e42975007885e11ec7f44f7185963dc23d5c8210f551d363d7874c8fe721043f9500580be14ba801c69d0e0d4006061870e9fff015c0564ffd8aea05727fdc4bb036202622eac6b70d6617527fcc491091a3fde35b86b30b953fd619d86770c4d3fce0d9823c8ee320843b84ff180ba11dc2314fef859e0be27f6c8170ff13fae182830300453cc679886469fd3012425b850d08953f9e041808106e205027f2c1db03be0d2a7f1c4af005a02547988644902f201440b45d38972027a2e7c5d3092e173a7f0c499093e17327efc1170a593e7e35983fd1f3d1c6e359871a9fbb0bfc076836706413f6e0d981ab0a2d3f6619a833103f53f5e2f985a68fbf1f7c245436f8d620dba366c6b10d99204642088108d930dd4364437d85fa052c1be4fd585fa0df2365c6b10d953f4e2b381d102991efe42087be9fa305347e7cf370e853f36272852e909b1d343d787c68f731ee43dd884c8f1720dc3c5484f81a20c323cfc84f0f3d18a60bb8d5285070a0c3144fcb8f6210227e4cd65185a05a46a945258216138c29246c78d621b1a7e3c6b10d913f1634d87049f5b1aa41aa8fac9f871ac41b986c89f831a6c3834fb98d521a0c29186c10fcf3ee43f347918316311a39dc73b0f210c3617d830c9f7f1acc36b87168fc7211c3f14fbd84f201c47d94fbb85fe0f241b1869f06413ee642788309f670d7c3548fb28f0720943c14fb78f6620d641b88349f5f0e847d7432585fe0c927dac6d70e0d3ece14b86c11f631e0c41288389f5f0d7c35482fb0d0a093c7d6c6c1061607de3c4883283e707cc1a081f69f571a6c30b866f0e0935466a881771af13ea639d87b89f4f37fc64b81691c851d9641b87649f4b01b409648278d621a641b486c68e7b1cf4413865a9f4703441298b9c9f431ec43c4c8470f113e7e371871a8f271cf43c9832c9a9f060c6a74f9d8ce60d2a1aec35d052e04b43c188250ecd1da60bb81691acd1ce639c87689f371b743824f9986021acc371867a863f0bfc18f432385fe0c8a1f3c3e71f2f1b4c1bdc2fd06f53e5642787e69f271b5c38c4f91835a08f27c7c241055d3e367c480d69f170dc40898142851f08fc1474f898f861d76410875c9f0f139428c470f8ade057218ec2ff06391c2e387865f0e153e1635b811309ca14b27c1c6b10d2a1b2a7c0c66f0c313d7634e870c8c0b1ac47ae42878d6a0a1c30286268c43197c33885168c37186c3308620828f13d427d8cbc827f051c19a813e9eff0dc40a2834505513df6198833f05513dee0d6850d0b453de6061815c9eef06c47bac04501313dce35086169ee3010c7974f6f828a050c0d4c1a91edb010404c4f6b90261f0641787c08a4f1abc2934f69897601040db809886df0dbc36647ed8f7e21043f64f27808a3c9a231c43108c53d6e3588f5a9ecf011425c809a9eb70dcc366451d9eb60d0438e45158a2a198c28e4f658cbe19c42894f6385a2026a7adc6b30a5a19c438b46cb86e61b2a4c0cf5b1302261c29a898a9ec303d428c4f5f86ea1b327aec3750d953d6e4bd89850a7225f24bdc53f0a9625ea7acc6950d891cde3e08737102619127abc5911eab1d247a9c8210fed3d4621384a70c1e00dc21f4f4f816a324a7a6c13501f13d2e01b8427087e095c3e2877f900a1dfa7a4c38103ae056a7a3c0131e891b2634986c89e8b0b1c7974f4385ba02ba7a0c1d501593cfe42388288f9320fc3e44f3d8032004c0414ed388da3b4a79dc2a301053cce01080131e6503ae20186d701d51d3e41f874e9e7304cc1a54f37907e1daa79ac76d10821d42799c4b108993cc640b88050e953cbe25a809a8efb1d1c417877c9e5b133c0574f2b89261264270480990162022291c4e30a4503ae35985c70e35038607080eb00453ca61fe86e307193c9e25c844c9e4b0db411681409e470a2c3154f218506189a78fc34f05f609541d0830a9e3b044c2964a4387be0f845214f1b80ca119a205c34f0722102a35dc6a90d75) (ReplayFast.packedGroup 6 0x412609c9048a28f046c298514580ae3d0a3f6c43d0fda15728a1c69b0c3145062628798900305a42b381cd0b761ffc400876d0f9a05340028456a0eb02b483a80aea27f0d9c190513d858609aa89dc4fb22463e2421e42e58ebe1fea171c2e305c944e60f681ef069541d61ff9074a26f13b42975135839202b286cc5dd21b144ce2b084a0a26306840618160a25f15a42d047a58db21c1a32dc7a50cb544b619881f4a25707342b3814ca253012c24885790aee4244228505b83ce416a893c13920c9449600c82708f031e4c3c08296a23713e488d512389f6446a890c0670695447e278911d817e035a88dc12501ad44663178644a0a3090482846078492181a88bc367028944562ed858aa2271d743a451118eb61dba417c1d1105d443e16c82ae84b30964011510d81f21a9407d510b83c23ffe26a8ffea213159c861510785da08d2882c0f901f61a9418f51038d460c92880c0bf02de209287fc7cd0fe943f62908456a1f71f543ff50f98c4e43de33a852c871715e41c581608207007413740fd8206004407e50f58aee19ea879c1d52149430e0b790c2a1d3129487450f189a602ba877c4fb0879433e01f90cea1db015c11081df03b643ae14f807ea1d313f421e50e786ca1a9419050e58bfa189a871cfe5015a02c402f82e4a1c302b402f834aa1bf139429650dd8ee2122a86dc56502a143662b1858c9e7304ec79c50b78ac642da86bc43d21ab1f243de50d387f2410a868c5bb10061f3a85ed0bd219542ae01a90aaa19f11dc866c05d0101432e05f817302994326372838ca18f0d2c862c1150232008a861c0bf029943060d884bb013942fe31c85928c7b13f401a84ab0c7a18ec2c987f7211942f63b5908ca177005c04050b98f7a15943cc50b78bb2163285ad043203942ce22590b18d42186279acf35014d42be236843ca153010c85450ada0ca01fa855c6451ed64232854c2cb012d3dd625c8f74a14f0b1c7b350a5832e3de2851c6710a5d428616e80b0a13f158c3ef509d89ea10f284dc23f00454266284867aa12f06240168094a12b01242284853832e214a849c013055d424630986150cf5423627e8442a10b04cc14f506b808e4212828c2c304dd194e4118652a0133cdc2b29009029940c679b856502a2402600587989fc7159405f81509fa700f4151807e9fa310648354fb9896e012428684509f5b159c4174f6185b20d2a6fec12f026e0d2a4bdc499055d214e06180fa8ad715ac2b686130cf50a7e14f82a70695211e26980630159211618090308bab13542ea48418226402241fc08b1fc520de2fe8618905f00b47e8482d8d0a3eb2415c5391f7120a6161908c8a4b1abc2924825811e3f4a3b4c16f0ed120863528f608a3b1acc28e480b8ab225ea21ec4270879110621384408887109c221443b884e10ea21fc427087d148e35785228d7f1aa435f46c38d521b0a35ec6a90d791b0635486c08e2b1aac38a4459885211620a9c08f02a505460478150829f023c0a7414d811e0532185c2fb0615029e04680a688af10a422b440b87be102a04ac08b01291f660cb90508f7713546fe47a58f761e923d7c8370fb11cd641b87348f5b1ebc3d647738f5e1dca3afc7af0ebd1f5642087d48ef721043bd47eb90161faa3bbc80b0eed1d564058754901b20944064785904a1e1240dc8471051201642388448eeb211c3ba47fd900a214a3f7c8210fdd1f3641787cc8f3320fc3cc400d907e00323eec83f10351f6e41f87fc8cb720b432d47d99056196a245c7db09151f5e3ec848a8fab1f5c245479b8fba122a3ccc7d509150cb63cd832c8f2f1e6419647358f2e0cb2006c7350019420e01f844c8d931ac436442838d6a0a0a7efc4ed1fbd3e4e3598f929eb31ac47ac44678862119a22fc43108bd3c6e2188f1a8e2f1acc38b47198d661c62277c43309dd1b1635886c4889710bc225471d8d661c72064c30501910c8617f83209e471ad4791462b8d6a18aa312c6b50c493c7e3478f1e9e431ad479046278d6a189a232c43108c9118621884608c0f10d43034449885e1122228c42f08a1113e217844e889b10bc2264f1d8d6e3c72295c6b70a5514ce35b85328a5b1adc29645318d6e14c27fac42f210519b63368ff49fd310bc7f4508f899e3ffa793c42f1e4d423616e81d5016212647c7508b89e2168a844c06309a63d0a32ac6550b7a207e40f88039042200a7e8c08b02de02fc7e88094a10f0b0c7c75085869604dc18980f8a107012c25b850b0c2a114282cc56d20b1420616d8389203941fe1208022a0fb04ec153807ea0f7148424584570fae21043e55079891a125c2d1507783aa1c3c11c8017018a106421080ab20eb0b7c1a54823900a208a839c2c305ba09041568f8f093218dc1c680b0a0e31c4c32a506f85b64192836c4bb1eed418e09a9062a0d710848325069839208da832c05920c9419e11b823d00fe078c0ee842120cb016c1a5506381f6005c03f5061897606c47bbc2c701393cfe01c80988e831ebc3a04089896e3dda043c087001e02223cac6f70b2109d6196865b1e7e1e52136c275002609b282fc36501f14176273857aa0b707941a550598ad619ea3cec32d0f761e723b6c8410ed9407631a901ca0af10bc258844a9bfb15d40f48dfc9b7f36fc6298c3f02da31ba6dfcdbf02d2060c6ea4dbf9c42)) (q (ReplayFast.packedGroup 6 0x47a48578e7323da06640d78dcd1cbe02fc8f58e65008a112c27891d301ae049c73651d38aca1f648e951eb83da47ac6b851ed9e8a2f340f68d711eea47b2857c4b5036217dc8108089092e132c73285a31cd213c485751e983da35c47a28bcd23d239cc04491ed9cca47ae8e48e6ca3d311a425a81ed1ae23d145e680270fb2475404c8199035e39b46e68e5f09f2049c05f856501ae474e3ad87f50b261bdc73d51c3a38611ec73250f189f242da7a2c0391e8943b63fb8592a09312f426384c31cf239a42fa8fff88f213824ecc1c903963ffc67c41ed83da01060208f44835312d40d448018ee61fea3a2ce73095639ea0f6cb29164e319c3a28e1d017602dc5e68cf90076015c84784cf015e0ffc82491c11cfa07940f6846908f2373473c8e6d1cd213142f088008e8b319c4ec87d916522c9c0d68197035639cc6e6856521da33e405a8bcd007604d43a28e790fe639b48e985e51cfd1fce2fa808701020a9c17b906503c608ea3a2c0b5179a39cc2b28e5f0fb243c4040805d1cd239b426381d10aca12b42ec85210b761ffc3a287f30eda1644412814f00020e7404a50f19cda17648e950ed98ce133c4ec8197035a39cc5948b2721da2f3401290a1099e373463387d9039207840ef81db1cf20b7405790f1003239a421484bf1cfa479c3178e7aa3cf1594256808b20121f7c3a18773012a053c15b8379055947963a18094a1db00ec876908e93b327648f0ce1d233b02ec05b8bcd238a33e2400c521100127663ec8b29164e27648f081d503b2075c0e9919d19f239e473980b50ac62f3414f813523c6021c11e85d723a639b28f0cb29164e47824eccb29164e27648f0d15d19f202d45e6813523c608d28aec4cf214127666e68b29164e4674739856513b233e426781db22ba478483a91dd826e47728f0c1df16522c9c0308fe51bfa4776210823ca2bb078473c81db099e467473987d90bae08a4736915d179a3d0c0318e690a62148423784df138545763ec803b00ae474c04049d99b9a46747398565095a1f645948b27014202d45e691e3007604d411e85d70bea39e473684c722ba07ec19886cd23a6020402e8e690a6214844af89c30ab627628e9c4ad08d211ec732803109ea474621e87f70b19457601d81c90fb2046408a808101f611e42788e690b1a14848ae519d96522c9c2fb919d19f202d45e691e3026a08f28cec7d903c2077c73c85f721d739b473e8e7f0e3a177c38989e28fb32ca45938165233a478470e90eb179a474c63380b519f2133c3ec8dcd02ea05dc72f8e73083e17dc11e8239025e04dc83a80611fc91f660b28b29164e1f640ea8e73015a02c40c6806105c2397c6fe841f046943ae8ce816523ba478470e919d026a00ec0b28b29164e478c11a823d0bee39cc0bb818d1b9a397c06181d703a6474483290eaa3c704d401d8419083e10848829065018243aa8f0d19d02ca2ca459391e1179a474c6338169016e060c6e68cf91ce615bc7bc84cf03ce079482451d3a33a05948e951e1a33a059405d91dda3a6319a8ced19d18ce35c40b291dd1ce6062c72f91df896a47628eed19d18ce059483651d9859a02728cecd7102ca06240b78187012605ec7398dcd1cbe467470e51d783aa423a8cec56f16522c9c20f91d703aa07640eb81d319f239e405a8bcd096617dc14f85a7233a39fc73685df23b2476e16282f8a3b339f438982eb1471475e20f85f70471475602080451ae243a473251d3896a3db28e8c139239f0c4407c51cd892612441c181612397007415950bfa17e110a8e4c02b08e243ba8e3cbcd21d211c473651c5899e45128e1c469087a13ec73651c18102020c087829ea37f030c8dec38302c146ee413826a9fd71a0435d46db8516189a142c0231fd60a141a546d98db21b6c2504445888a185a8dcc00f003209ca8dbc1df016146d625d81b10b4546ce36b8704a3631a14360504387e2410a878c1fb0e2b018c87846d18da21c528d7ce4f1ca61bbc72151ad88023e4a8d5c65f0cc6170c29683410e35148e29c8522a35312c484151a78cba19ac28c4fdd879e3f728d2c54b0d7d468e068812aa34305541c6519f87c61cb41ad86bf1f6e10328cec6d70e3540462b19010a0e720a4839519b8dba0aca8ccc2c30482127c2b7856d1f1e434c15951978b4616ac2b086e90f32203c3234f6380863d8a7f0c4991fc2172c8cac4030e31464e0ce856f0b4542662889098a32315bc0b0518f82ee15942c6518d89163d4c2c5518b832e07647bc518989aa07840565187a16e158c8a651858aca1f528c1c4d11f0946062688462a2ff15d40fc516d8d4645b2329c6530f3545f636e9042a2f700ac25284f508e240b43fb843ca2ef0b1c8bb517983da02b28bbc2dd013602bc2498019055d45d62b98637094145ce40b879aa2e300dc3078442a2df1f343eb516d84ce0c7a8b5c039034a02628b4c4a509fa43a43fb90d8a2cf1bbc2f48594a2cb0d5435e51638072452a8b0c1a51eed448e05f8035224644ec3ab84811e6e05328afc4a7087945762dd915b8fb61fc28acc4d503d242828abc5a70b461a7436c867aa25702fc89551558dc6454e1fe8718a1d300d487451518fde1f3a8a7c75f0fbd45367a9848aa05740ac04045498a9214d422b514b858e026a816c4f52059412602b9075053e41228a4c74d0129) (ReplayFast.packedGroup 6 0x1bdc4b0cf530b29177625e84690e8a029470e81ed1ae2009c09180b919f2133c8bb821f1ce6029470e81ed1ae21f64007804523aa02b473287c309fa45a43ae8e7901ae07a405f8dcc897b26343a2821f1ce6029470e87d912c212f426784cd099633e473c8e690172158c2ee8429179a00e479782d31cf612ac0468e5f0f321bdc3f8859092c31d1425a821f1ce607b46b884e11cf639fc25586ef12c21fe43fa88170f82191c15b8f2f1ece00e48e38e6492c3175c10f8e7303da35c43ec90cb0b291d1605287451c39087e0528e1d043e1d168ce8c66843f12cc8b080a51c3a07b46b887d91b9a087c73c912b0ace07343b687ff0e891ea626784e08e8b39fc73e85e3098a116638985bc843f3734259821f014a3874266856909c211645e680b919f21d140e48847016217442ea91ad0b411d166e687451cd91de60dd91d88e8b12cc10f84cd014a38742708459179a39fc0f68d71024611a43ec91230bd604fc73289611ece06ec17a8e5f080e25ba22cc469014a38740f68d710fb2276423d87451cd90ece25d9162843f175c0528e1d03da35c43ec84b30be239b473c8e7f024a116463389b7056e0b4c73d8e5f0de2101c1d98779043e07240e68dcd034a2c9c38743b3814a38740f68d710fb21db43d4912b076637341bc856f034a0584593c011013126de25980a51c3a07b46b887d9013a3cbc7b381a5007239946e68bcd039a11c48914745a246399222cd1e1014b26dc73985f7136e39cc22c874518ce02945e68e7b095e39fc4c680b519f2133c0f68d71005a1f645948b271e6202543b887470dd21bc43ad8e5f0366107c11e90770b56048488f8dcc9e630adc15f8e5f05ba06cc20f80af047a0be40308371055126de3a28c67014a2f3473e898d016a33e426781ed1ae200b43ec908905ba39a405780b10852130400c81c903aa479c6e64771895e3cc404a44598e8a319c0528bcd1cf612bc73f80b519f2133c0f68d710fb212c42598e651ce6471c37787c31ea6404473c81e1214102963b885f5099a1d14633845919f2029401f8e65095200540f68d71005a39f426489b7096640842b48469238611e43de8e690f92015422b851f0b9617348ba9194936f116467c874518ce39f42648e7f1cf62634052803f1cca07b46b887711cda13ec2fa84a923d2022c3ec8e730a2a179437789cf231a47042b28dcc8ee339b473c80a500221dc46e681ed1ae21d14633802d007e3994254845919f2412c4db90671ce6158c26391e901161f64878898d2299419e0ce870ea097131c23491c308f239b43de8e690f9241262908fe380aa115a4dbcb271cf21dc46e681d71652074c14f87d9010e08a411090ea8ee3116467c84c70e8a319c052803f1cca12a48f481ed1ae2022c88085670ee2122c4c6ce7b0c5e39f222cc74518ce029401f8e65095207b46b8802d0fb2442c84784cf23ae39e40e48dcd0ace430c3b78f370f821fc48e190211fc639ca052c1ed1ae21d14633802d08b2399425480a523861ef479b898d19f2442c84791d71cf207248848dcc931b1f6422c8e6503da35c40528e6d09f61d14633802d0952470c3e1875d08d211e473487bd0f923d4c824898d01ae04843e3874d012a0adc3a78b29164e015426184570a3e148473c84cd136e08dc11d85cd083e15a482549b78392078c0ee80a7053e0b5c833822305f1263600280bf1b9a475c67c84c308ae147c2908e79099a1fce2ba81d90b9902963a28c6708b2399425481ed1ae21f6483485d70bee17d473985151cf239b473f90f109fa158c3f987f1045e08a41198f5f0fb627044db908f131a274c67c80a50e4e150c2dc50699e561d1463384591cca12a40f68d71005a1f6473684fb0fe641a43ae87490f86025421e82b708d639a4265805d08c6020c1778287055d1fce22c8e6503da35c427d874518ce12a40168b29164e0204027805d00ae39a467c846b098610f43de87f30f9243f473c506988b239940f68d711cda13ec3a28c67005a1f645948b27024204ec06b80bf1b9a41a48e0823908320bdc8328082a38339fc73d8e651ae239b427d819d033639cc28a870b0dde2a3a834c1d720ca4702824c1ed1ae21f642fb85f51ce643c473c4459a3d21d1463387d916522c9c23d84b12106112c27890691cd247ac04080870032013c02b8cf920921fcc73c8e6d23de17dc73984591cf947be79582f323db0bbc15751eb9cd213c435091e90e8a319c3ec81331f9a39b48f584bd099e133467c8e791cfa015429084591ce617dc73f86190bbe1c4c337871715311166290808b095a42dc2ec85630fe21f243ed879908b219342dc51eb9cda07b43ec902109c2145c2fa822f045213a42738e79211e05742908cf91b9a07444c7506988f612c483451e9884e10a47328e6923a711ec258803f20d3132c02e908308c6112c41bc6a1106d3f8e8788e6c8e8b1d148308e7287373f8c06e839b0b251d163a287c31ea607b46b887d91cf612ac8348199035e373472f85650dee164c865c4f91cd941a673d84ab096a1d143e18f530eba1ef479b81ed1ae23d145e680270fb23dd404c8e65002213f48348dcd23be397c37b85930ac2158c0ae81d91cf141a605f856501ae163486581210bae41a2857c56521951d168578745215e022473284a71cf542be0f68d711e8a2f3401387d9096a))) (q (q (ReplayFast.packedGroup 6 0x481a8f4c2bf23d142f601a90bca27700d489d50ab895642aa818c08f2061402604790088bab211c2ea524f9f7e493a206c72d0819115e25f8456905f159c417415182de05428cfc67f233d448e0b391228c7b122431e48418d6e2102931c4a724d54126252926283ef0d540fb44c389864122849c02b2125469634191a4a11b00d4846482d85f620b292ac3f524a9490e1aa9242a2cb132c8b251c38592470a3bcc4bb0ef14a3625a809ca2e3129c8b851b186aa46c284bc4ad212d4a2e2538737087d49061e49240a1d7011487550c38972430a303c6350c0d25d61b389749fbb1a7c7ee528982263f327efc6b71fbd4a1e21884a0a50b15bc0ce85a69e93158c2dd41d381863d2420f8197237e0e0c162849f24a60acc1e982b103a60064009831105094a0e2ed8458a5031a8c30b51f58076402c09a8197210a3f448fa527f807604d4429523b807a48ea93ec4cb08f24082790c5fd1e4149ee2b491f18be6168a800c04723e1174e02285d283430684800527988ee420a8d4c47b235149de2b781a70b513d260cd8f48a10b49dc0409085010549de02d80591e720a7c043527383b249ca93ac2c506fe0b6c15652738aea066c0ae5271857a0252422c4b3099a17c4422500b8076402a937c47900ba3cea936c1351fa53cee01e8f3aa4d713ec8b8502d8aca1294816526989961182933c2f3010d458601c805d09964582932c19924b5498e27a90b6a2bb07548ae526181c6008a80bc433202d44d60279134a257059c895511d82ce447292fc6970d8949762148563097e1e62224c6090891462e2ba918aa19300fc23b844a82b30564864525b896a3dda92cc4e50a55495e1148080a283158c8a05213899a484a92ac22720cd07de92181f71015494e061815aa13710c4033909aa1fb12fc87e525182260502927c71d1f3e0fdc1ec524d8da61bea823c68f06191be634386f89b7f411c6df524b8d4a03d489f52498d020d7c35e46f98c7e1b4c1ce86f89b9b0d846e652478cfe1afa922c10902553ede3428fb6852709e414947b98d160c32206c35b0cfe0e5c369840d0f721be2921c685061549061b1923f8d3e0c7a91ec559223f1a1488f523b854609ba7eac6d31fa948e6200871c9f4310247d0830aa46f209c1394fb79f6e447a91ac80510651df63be8256a46705d40c38d56a4630d943518265064548be1b48320a45b0da434c831e8f571eac3a4522b895e0252914c173188940ae3e087d688bb10c4219904a84ff047422e8fcc843f0ffc0408083043e40ac09c827f0695489e34b8604a44b3d7c7ad8086a4473d6c7af807ea44300f418782a504d5487e2b791bca43b1c0c33d52178ad2133490b52158ade069c90a42e386960b8c1bf82aca437121c2e751bf833e46fa90cc5a70b46128438187010a0e405a90bc5f10ba148561c1815ea39b068c8e6809c8087010c16a809ea42717d4270521186ce0c72907c05d010548361c482ac9d5b13e4756520b893a008a904c2b9012925ee163897aa40f030c85285770e1e4816886851301f5480e3948a58a077003c81d520180320a1c23151ff807a41428fec4cb08f2017423151fb855a00740b051f98242175c11d51f780723cba7f9c41f1fe547d60eb8234a2d712ec8b551f3818a074c0ae51f1862a09aa8f7c2c91f1d195605680af03920b5c32a51eb899611f28f4c6f70c5e1dc28f3c2dd01621264158479d85fa0fa43ce51e186ce03d40a1517787060ac27f1c579070e3f8a849c47121394156258905492f70b74849809b001e004c4bd80aea1270b742468493212645da8ebc26f04da090c18b867a88af11bc029852121a2115a8eac039059a3cba8e3c4a9006210f28e1c24107060aca845c165211547062f884e0a347090415651a1887a46763fb858aa303205c3205169896211d42255165896a3ffa8b0c479010211840898fe6a24b1244270465783c2211a281c7c10875140628186570a0144861a991a2a23f0d5435f5109896a3cfa032c065224143ae25c844aa19720f436050c3808a11427d8c2931f621b0283bc24104e509d62fd8274a0d3018c2698460a0cf0db4211504b822614ba80fc341066205127f1d01f02c1395605d8e549f9f13342704f31896e114273cc01d04e139b6892807e9cd317dc2d14e6589863f8a086c10d019137362a986830d7d35c62cc869d0e0933e62e384030e39319e67c8d130c1e350a594c4bb0376027a53bc52f230214b2079c6a906c2041c39a40e581e6039401149d9847e126c01e805b004526de848898d809611420a8c0bf005a05447e78094931706cc1ec4987821620aa4c2c10f03f525d607a89748c9711c42378ea28c87115476741118222043401144838c86120c3254981a0ca008a4bbc117004525d6352832292e7319c3078ca48aaf155c4b9898112ea14fc4bb49818a8e150453d49738aae29d44b9855914ed155e4c08557130a15544c345578ab6155c54a49818a7a150c2a2898a92df015426180a690171a148b247d980260aca3a2c06508c5177602380f88b5726042d585dd0a8214ec54645dd9512153454a45ab8aa6202c2a38a868b4b169424885aa897b127c0ac82b4843f0464087808083db1b748d040a58e8a087c73980a51c3a07b46b887d9097a11a473d84ab0bba2f3401c847b1e5e39b473282d30bce13e48748e5f0f86) (ReplayFast.packedGroup 6 0x4cd490a81d91de6130c787536d8c5e1bbc3204b3b967605429b2cbd9031a300259dc031095226ec9b292b1087e1f1c3a6809502ca02d459d936d16ea2dcc8f18c12a6db00c425487c70e9a02540b2842726cd2cee01884a9087e1f1c3a6809502ca1f1440b92d126d6120c3788b3d17b62cec8f1536b89061bc43778bdb1d2e17dc7c85365806212a44dd92b1087e02d40d5841f084e4d949b3536988f247d29b3cf19182618bc26481350b0208f42fb8f06a6cb00c4254843f0f863d4c0d5841f25a24d8e6088135047a175c2fb85f51de63c1478786ef09ea158c2c552b18c1e029267ec5f7096606b42d349bb857a02920e9d1bf0936074a0a8c4370c3600c42548c67087e1f143e388170e9a4d8c95889bb012a059420f8645090612241628151144232ce26f8a3493774d8c958841f006212a421b8c67087e1f1440b861b057a26ec67e8cb302ca06cc67a86ef0c7b18f43205363806212a421b8c67087e1f1440b93630c8a120c3178d4d0de23422958c031095210dc633843f0f8a205c30d841f035626ec01884a9087e1f1440b82c5083e286c32284830c5e1ba49588827147a1cb46a649bb857a33f404989c71376137c4ee8cfb0e5e3316317864082a31ba41628a1b07b21cbc1bc8383198a054466a5363857a0afc67645dd862a17729b0c01d00260402831c03b20c54bf617f830107a5465e01884a90116109c31786470ee2204c0b287c125fa465a2eec5dd20014aa601884a925514d7e16182b2a6bb18bc9ac535b904e09c2831c1ad20c54b9e30792e71ea14d6637881870ee14d5e161903aa6ab34bc27a8d38a6a7061c04a535185ae0be294dc56f23e64292935c2cf24d542960d680470ade4294061929aa69f1bc40ba8770a69b19a430b534ba4424d0283bc23d021e08e223fc62f057e341c15b84a90116109c304863f20ee32fc874818908fe1ef43cc91410aca34ec66781dd262d4d2616792b2a68f182483b5345826a021a7a4c5211e91160604587c50f7a1f1c40b87990e9a19242c08094a687076498b4f91826a3e429a0cf39215947a60c691e8a67f183c32450bf8062062427e90ab217e425a99ec06308c130165fe84f5180942fe24487491ea61d1c3e084a7217d41163779044a67715bc0d385a6a67311ac77953379b464234774421f80ae403c10f908ea66b11e476f512f896617c489751e582de4c748f253338706370a95ec19d25794cc612082c903660abc24985a6a65f06b42d2532d83124cae3778770a54712fc9515329886a090c011461f8d36187a993c1b30b494c966db932382de382a990c637055d0d8e1b1834aa17b159485e531f89ea43b4849531d898a4a8a98cd0930aca4c62877c03521dd4c6e093817301ad41ae0d6906aa6334bd43de5317a3860e0c0cd849f02bd20069888801215d4c5687487f726214c367a8860f05764c32989c0ad002e03e41b18234a623159427e81730b194c3e35b86b30b9d4c3637b92e6a6171bdc0bc8590a6131484492530787ba0aac1eb5305892e12349258fdd0b414bde92583210d3e16927a5c02b02460c240be92f71e954c0e253843f26033dac32452ff80a643f297ec4f122bd4bee3179140a5f31f048af52f7801203522eec01d0bb94bd631784c10f311f5631784c10fa9424e2529092a5e713ec88e52f182fe2572977c2cd090d1fb629087eca5db43a427e817f12c21f0a975c62f0c8d4b6624c80ae827304e496c47ed824a1fb289dc0bf02ce44ea974c3cb04e14b9e3e2881709054b963078e1c818b031401152e385fe0c0c13852e184c20d941e5831c8fdb00d427d87eca5bf0bfc18186650cee185c13840c18182177296ec2a5053a0d2a0cfc19f02c14b6e087834aa5b30c4c2ee52d784824b5a08fc1310182047a0abc0af092a126426a8023056a02ac08a8156a5af0b2480052d58372168a969d05b03414b46317928aa58300f415292c0a59f0b2483b4e2189a6388281bc4d503d240da966cfdf00454b2e0ac82b4a58f159496347ad8f5a2062964c00901b94b1e0b6858c8e1f043c062870ea587090496152c5861e09aa961c38305920ab2960c31304d54afe40b86488b7707342b385baa39b0b348e650d982fe13f486c52bd8ade057a951c08f25454aee1c183d8a263455c250415787f6055c0fa4dc38ade44c26a7c05700c611f23b4c7691a9e05ec0c48dc29a9f1da46a78d588207004408152b985fe0c0c1395295838e4a540e152b79eaa02528bcc05f22f14ad62b281770b214ace18a92b18356438e20f83dc96ab011c871826d237209cc14d82a116aa0c0c87050e385fe0c4c8718345255f018483a52ad85c202c2955c063108e076c83a4e218d6a1adc03184669acf359c0c681891ac5359e71081871acd4aa60c384fb012a213421e4b5585c2077c055476ba1d21dac8574aff9e3a19e479c4afd95fe13f427a8afc95ff2bfc27d8b54a54f43a44269096a54b390c0c48d68a547159c3cc52a184da46e417780aea52f0a8494b43db85fe0c041ed529f860a0c040b047ab812a1eac1d85035833a075481a870ea53b030c0cf8047062a0402869c2b321a60aba83bc047062a41da94dc1d7213641aa94cc4d503c202c294bc30f04d94a560618162a5271a8c18f50e19fca4382948c6b702360d2a838c4c520e14a3e0878140a4d70c541365207832e)) (q (ReplayFast.packedGroup 6 0x2bf42fa8ff90e163a543788aa70a9e3b927fcc03109520dfc30780c11e0a18bc32288190e9a02540b28469244a107c7fc4afd81820dfc72f8e730c1e11a45b08c01244a10dc30d8afd0e163a543788a3f05ea2a7c553873114d12bf601884a906fe030472f8e730c1e3c14317864510321d3404a816508d22d846009225086e186c20f8afd1ff30b149278a4114361c9c51e4afd818211a49098ff9083e39cc307837f006212a43228819259e1d3404a8165047a08e483b813503c62bf479c829f19fb0b1467e4e5f88d2408426592f902ca06cc72f862f26723b7a72fc031095202543a588170ee21914378860f1cbd4be624b85f709522cec83c86e909e24b3c24192eb1cfb183c73e52cf90261f048b880a4a33b46748b852b39a5a349c692847f898a11fa8ffc6ef25d5465e3e1875d01bd45262648798a1bb0064009808086ff0afc15e82b7018211a41bf8e5f048218ec5ec803d054644cc043826b026a34de351913e8c7702d4683437f96c20dfc4dd82b7083e030423484a9011610dc21382411ec249d431d8c1118262e545d18bf90c5e132423584fb17de132c8108c010dde179423f918d180e15949a18bb096c3030455cc471016a34a2245c48b1ea6164a31cc08b0ace4374880446580ba119223fc6ef0c5e12a404584270bb6158c8a0918d101e10e466243db8ce21c121bfc2bd056e10dc0528151a56606ac20f831507a61b7418092d7259e3d841bf82a10d36185c38286690bee41dc1a540c188fe0f6c0608151006218e455c8dbb1d3e4aa477a4ab9957234dc3048031016a2d84899c2a323fd34de01884a9087e4b443e3933522912d865ec935d18212ae60188db91af6132437891e92072369a31ccd47197e35149ae8d0688ff0544167841f07b6030421b824124ea11fc7b0863b0c7206cc55c4639886e0544167824107b611fc93a841f1ec218ec0608639157302d45d192a7180118e621b8151059e090401883db08fe49d420f8f610c764be455c86e9252e182405a93030c5e304223fc151059e0f6c06080310952109c65f8d45254e18bc9688d330c1206cc94b8639012a1dc469b874287b703040a8847f07b62d82871d23b04d61a8c89f8617010e135c8144b61857e0adc01884a9011610dc21382411d3a18bc26480b517b200f4151923b04d61824351913f087e185c04387bd086a17fc26b84db22661e624b0c2d712dd18ee01e82a3247609ac17f8317269a18ea1edc41f08fe0adc0a8824124ea3d841ed8b7516e618ec31ec0b5182518ee01e82a326950f6e0a882b7083e030423f8f61006212a431d843f0f8a205c120927507b606cc0cd863d006212a421f87c5102e0adc3178cc5264e1bbc01e82a324422d845b1934087b7054415b841f018211fc7b08031095218ec21f87c5102e090493a80b512c20f6c662863d9b7218f478243db8dd21bbc1ed90e318022d8c187803d05464d024b0c5f725f23fcc3748cc516e22dbc79c8c108c77090415b86090c7618fc94b923b12c206cc0cd9197264f12a4045842709924c7405a8ba3176242e685c90e892c30adc20f8f61048249d455c809309524c7405a8ba3156e43a427e90770f86175c4b0531d816a300255cc41f0bee41dc05a8ab795722adc1a5447f857e11fc683463d89521bbc0c4863ca5f3107c2fb823909660f6499d83fb25f134de374824124ea107c87183d907b60c3c1c192f91ec22bb469b8ccd06964c7483b85f51a614be62fb84b320ee08e47eb81faa14b048406f447f883e0adc0608151006212a42138d47197e3514317847f087e1f143de87c3102e1d7432086e90dde34cc0d9898b21c60e0c183830f199e18e405f931d01ba34ec27885f3264d11fe0a88d45048249d45798af1083e0adc30492971ec20d2c23f8d330bee06cc83b4f61853633f616c82f88c73090493a8af315e205940c4816f1a66333c961856f23e63d82060c15119fa18e40604f0f8aa61b0231ccf0f006212a42138639087e1f1c05a874d012a05948528b7516e6304c9b19366a14b00c4254843f0f8a205c9688b7116de4dac9b18c108c733c3c3048639016a304c151935724d918e630480310952022c21390a50dd218e437886ef1d3a3a5426481ad0bee2cec997856109e24be43eb50a584820b0c91d90a5232f02d460850a5806218bc2648771016a4d9481cc5f70966465a787c031059e06ac18a90e30dd24b3c3049303016a18bc81c8c10818333f46a380c11a0e05446a286f115e62bc401884a90c5e4bac8f4934f101e204c3b88d33199e1f243e081650ade462c8f9915f1a7642942788d291a3a49fc97f8b94818305441c780c099fb054415f8f0f268e33f474f5363826a3f467e88fd299fb0afc01884a90116109c1208e9d0c5e13249b18609087e1f143de88170f3219042b086e90dde33f474a5363856e48ec05a8bd8a073011c09a82a320723f4a9a3c031095205447879347087e1f0c7a987c5102e107c15b81ab062a438c3748641095218bc78c80b526c54d1e15b93469e1f0afc0608150967717dc25985a681832bc45798d0704824b5c0d5831524ea0a8414d8dfd01820d2a0a8c151167626ec95884370c3600c4254843f0f8e1d3404a8f0f25a24cd66dc81871d393c3e01880b525a200c4254843f0f8e1d3404a87bd0f9230446dc82c5254e05bc5108f051c1a) (ReplayFast.packedGroup 6 0x1f1c3e4874d012a10dc30d92e5058a288423c8ce51c3a288446184df09ae136c94592e7146a18b431785870942391c71e8e370ad2130c726465785fe0c0c135410d886e0a8c96b810c8aff0b6c20a82f8862f11e490742e3856e054421b82e313760436151803d2266090493a922104d60bfc18b86170cd219d421a85ff215a419401191c302190b8e0a889bb05464b5a0a8c65705c610dc2bf84cf05ba0b0c1208f8f01623cb41568635001e018402f83fb13320544580d28104d526661508ab6903b069c90f457f8afe0b8c05b8b948caf15fc17180310952195c40e8f510f8e1d3404a818102d2060c0bd8bd9176230049998ba2903b0b8c5e641db858a076a32bc2bd179915fe17180a9177d0d8e3748cc485c702a405d80b519ca195c16e83631c8639440548f2d001e0064030805f05c61c5471a84c10afe394a1b1c0a905ba3cb4007801900c2017c17184cf01622c7458d80310952109c7288e530c5e4b4430483631ad24d747118ee12272416c40e4363801e0064030805f05c62c7458d836305420bcc96992a11b8a0c549a78e2286c7003c00c806100be0b8c58e836324d6079c711934f1b890b8e58e8b1b056e0afc71182e305424b1240ece4923ca371232bc0a9014a0af472880a925ca00c496843b59f8e1b1c34b85a886c7011c971801900be408a173c2ff06c5090e023831524d6400400e82431ee604020edd1bf093e45da0a8c2c305ba421c81d92d881831bc420383b48153030473e900f018239f438a815101522ae20a8c0a91e3202a40608e7d099e3cb4058806102a2076c15081de83b72fdc0604151815200c40a8862f03b5077e5b98b751fc9076e72f928a82b32664036895a82a30af405480c11cfa39fc15b8150815303042679145018202a40ac80c1015211a455382df099e195c4238063267a118c0ed90f882b31c5455340a98182133c8a28159015203042678b6f16e239f479680b100c23f941508bf681532c040ac80c1099e00c431780a91e5a1c5494c80b1002e018402f81d503be0b9c167881d0de247a49a78ded1bfe130481c481d806218bc2548427167235ec59b906b1f610b9e0608159160202a494c84cf0162077c38e8f2d00c2003c38a803125a2182421b903b25720a848708b690e2611f451340a980624b4430480c1099e12a42138f6b05ce0bac16b808b161a02b40ea80a9103a1bc45aa8e96961b0bbc81d40a985ae18bc04581d503b602a440e8b551da635ea40ec62f16a22da458690710ace1f5440e4ed3a52e107c5aa90751d2e0bfc18086e907a90b9e17082df099e46240f085f5001e4c3c76982a105ce4ae48704f6b85ae00c496886090182133c254842705d63daa7d8ce991d2a13142bf4f6b908e075471086570c5e2d5474b86e91ed61bc46bd4f6b9c42107c94b92ab05fe0c041ea4d7b9d32375c8f28d7a9d2f18bc9758771101e1f748388daf02de3812580c2b702b2030416e8151899e02c40ea81c91e5a017c0308019001e10dc8398151210e11fc156849f0c6a0a8418082e30cba2c0458686170ed609cc5b183bf0bee4cc273ec2dd018105664dd80c1099e00c42548f6b1cfa10fc94587c50f8e18b440b874d0906025437486f10dde059416e8f2d0162006415782b5058a056459d8e969ed700c4783d2b125a13c1637892ea9dc30b3c94b481386be3ec22bfc6ef006212a404584270c5e4bac3b8880f10261e643e0857f22bd3b4e267918903c217d494c9179001e0064030903b05c24b8c138834b05d20d9c11d4ed185ba421a5fbd07316c3107c7f74afd85ba4a6223fd073083e0b7417c437f9da211a477a8dbb08d6402c02e8ee08183030423f8ed11e320dfc234803115fa47a45fb8e9f059e49bc1518f3b010e40ec09a860916c242fc6d24ed1982611c477a4bf79cbe15f401884a90116109c3178645101e2064967874d26aa0254264857f0f312bf623f837f018211a42548f070966408424b8f190c5e2bf472f85f717ee191272fc60f1cfd2ae655c8bfd08d62fd255cc4711da521362549097109a4232323c7891f9511fe060837f0c8e2bf472f8ab908d200c423f82a324de021c09a8f051de63b446cf4f05806211ac76f8d931da318bc996447f8dde00c4608847f0c5e4cb43b881771746462c5d84e5f9cbe30049378e739dca11ac76a4e5f88e23b9257ec37f018211a425485f70966408424b84cb154e00f41518f3b2036021c09a8afd0c122d845fb86450c5e4ce47684bf7806212a440988190f821d34221908b01292d8601884a908d63b7c6c9862f09f619147b5844295fb0064138903b059e4c1497b4aa7954e2fe42358bee954f11c42368ece8c8f2d841bf80c108d2397c55386ef17ee2bf42fa847f1ce61bbc01884a90116109c3b88647101e4b3c27a857f25661e6426484c71ddd11fe608847f180d2fde21b861b083e0bd438592b1147d2bf672f846915fa2fdc73986ef006212a404584270ee2191c0b2880f10264b3c11e87c1087213d42bf81352566452499b4bf788d22fdc739c62f26723b7c02e900b256242fc6dc4bf78dde00c4254932d0ee2191c0b28177259e08f411c84f5026a07646ab4afd8dde00c42548c110c5e11fc9758771259e05940bb84f504722fdc0ec8baa954f03041bf8e5f16c210dc30d8469095230049128e730c1e3c143178645259e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ace3049094a1a3211c3d485c520d1432e25692b4a0ff471422c443f898e14848688e648273041c2ad879d219504c628a80c3027210fc9598f65007a419483f80f502620d2c96e823f04e2008c3509016a0ff1454061843f25663d94886901720fd10fe32e843ea56719e43328512960705dc58152ab8bb6177c64552a9808e0c5413952a798de30ac0b98c3ea54b02bc1ff80ac8dab1b549528c5c8dab1b5464b817b1b4d1b560bf818318690dee36a837aa53700f4137836525ba41940624ead9d5a3622276c4ed022e032294bc6970d8d4a1e181830105860ab2935c06309a6118a5aac03b16a949a6180830503aa065c0ad4b5585fe0c1409a8b549e9b00ec7a6521d8aea0c04182921ca49f1c642e8520d833a483290fc1991e7d48760ec816280f301e403a8022859b0b347b35075806641d2907c2d30381414e1519052a06f15d481b520d8ade4a7a904c0fb06ce04021c3c06309a610c41c3517fa2fe31821c3d33d24024b320cfc0c3070e067a8bbc18522ed47fe238810c9e0b12bc15f8f048fbb437c2d446038c06189a328c6510fba1fc28fdc17f18ed031e16280c683b70b740ed51f982d2377a8cbd197087947c61b392f68f831f043a351eb809612dc22651e585ba0b141c182ac8edb073489585670ed903060be830905761bc406051e38982148497f87130f9e200c2dc51db8186067a8a4d1491925466e214856322de4bfa426c4ab23fd1eb615e884c818303043d68482a2ff0aec6355179831645de37b85949e973d443e1875d0c1e129c15d8f4a818f15bc0d380c6a2934bfc651514588a6192c5f2447f858611fa2ddc5bb225544e60c490971eaa43c2893c4c10e26177c29085bea1f305d47d6c02f2411201e0e48fac8b7716ec3b9c773100d230e08d829e917b22f412988c2a1c719c43834a0f806605f487149ff941e27fc1298a34a1c70c2406a451d94fe147453a50bf8f5a0302852c2bf057a3962845c41f201d41d61848256a0d700bc0168d6e8efb061c184877d0129418e26a9178958732142358c8e95832b0c560834aa0a700f432b476d8eda1ffc2de47c18f82110a3f6c5e10fd940e6638816b18b937560b78dd4a01f0b748ed4d59a01e41e4338865f0a3135466a88175031a3562416c2531059409608781f4a0473bc42358edc8e031c0490e501b858a0aba7cec6671f39403e24b848d20f2400c2d3500186da05027fcc16303893fbe0d5831507a53f960d6929a9fa73dcc33a85189fa345fc0b04fcb879603fa6d4c4fb09ea36a2547c6f3151d3b9e27e84fb1dcd3ec60ec85f504713dae151903b04da3f4c18390a49e330a8414d834a9da7075c1c092bc9d2f0b6c9064e7b89be16aa4c5c19b25751dae87487c31ea61d7427e876b017e4c440e491f901ad25c602e847924d1116622c810d095210dc6a18db7016a303c4b88f03254e062487482b7016e1ef472787c913163a6c15c8e7b054649bc01e824122663b741358e650d46147c89f83210c2e021c1b4867509be145c2d58ef0931736dc78190e90f863d4c21b8ef10a2a412478685f51316179478b498b89fa273c98a819b1c1525c60868db7131625c474d92a91de125c608680b5181e36dc05b8e4f24fa3b7478a85f7096612a401881b3083e25c483b8239264a3bc499d81d91e1a3efc2988b751e2d262e08680b5181e36dc05b8e4f24fa3b742fb84b3095200c421b82b7012625c474d82b91cf60a8c01e82412332438a4b8c1b3083e3fcc11c81211de243bc27d87bd0f861f243ae84c301ae3c3405f81d91c151c0e09384fb12e1031e1c191fa803b15bc0d98383131605843808703003a031c81282b292c307244b04e7f80ba11e48054e7da336434a70ed1eb250e11f26bdc569035a47c25e6c18d256e2f32659c1ab083e08f25e6c6f320212dd62908b6d8bbe1c4c54c4b51893e16a222ccb51021a11645ba8ef1021a2db405b8e4e96db04345b58b6d095200c409a8bcd087a1ef43e387c90e9a02540b28bf7047a17d42fb8f0d1e06130c0bb8edd26d2382a5fbc1351fa2478a5e6c13509e213d478181ad0bee418c17b823c96eb04346a14b5196a20ae41c7810d086e350c73d8981016a303a5a8cb51021a02dc6a14b718be2414a5a8c10d16a23a6a5aac19701f12d4608684591c9e06ac09a841f047a17d42fb810d095200c45b68ef11e1a3c0c27a843d03a61f0c7058f5302ee412259cc0b5177d2c3609890ac908b18ec5ec4459821a303c05a8d42887f19ac28941518992159c0e88458821b04348e28150821b211405b8b51108a043421f8b39197e4aa4694443f82a22d544228b51021a12a40188b39030202543a387c1256210fa422cb5102a204340548e23108a2c340a88b55821a10dc4c0c2c31301211658e8e23095200c4972843f0f8e1d3404a8165031a05d40c38e431b8a35a42b781a11b86030c01d83fb108a07e419a813122092d460a891c516a12606151803d0cae44cc120826b25821a8c30b8669086a19bc2ff90d3055e030c16d898096a302a408682bf1c462ce605b8d06961b35a49548e3a937700ec0419127010d266641386c70d2a09c2171c16102ba0fec0fc410d82a2471417182cf021a0542171c999016e0b144cc84370c360b8c254803118ce10fc51087c70e9a02541098cb29333054417180a9095200c4972843f0f7a) (ReplayFast.packedGroup 6 0x16c44ca42dfa49608cc11389d9034204d407180f1045a0fc4120864d1d320b7c5588bd717aa0b9c2ec909b01564b345e98b910a4227e449a80a324c20a2452342df8466089c4ec924b03420fc41b382df166602ac05a8d0485bf08cc11389d90c9a3a6416f85d90c751936266918b2086121c37285d08c77089c1f8863a85bf089c1f882df0c772cc417380ab016a340a16fc22713b203c407182df0c9a02ac31d464d895a022c113823307e20b9c42086b50d662cbc987846f1d32148425f8a991526466c3268b3c85bf0fc4423909b05ce02d457440ab80c20b7c05541a183424cbc36e9042a53712ac2578c7693b30b0c4ec445b88b614ba4ecc3f106ce0c8432f865d20861a8c12082ff13b2007c94d814293b3089c116836706420fc432e82e70cbe410c0ae89d902854c6e37b818b09fa27524d3c9a7135a160c4d252cd81e2038c84d85330ce213ac7bc9042a4c303c4930437b8f3e0dea85dc46b209243fc87e505f804e13e498d48c3810e230c82f90baa19f4b34867532588ea45a42cd84e0a2cf12ac8b3531f8c5e1cda865c5e50dde432a98ac6ef202117563778e9e83c317c42b481e12532485c2ea91ad225d4c4e22c8c70a62309844f752458a8e4912982c4471fa54c0e36f87168f83183c3e050918096090484382c32642124c31a89b7a12226dc33d86a504e51dae0b9876aa5ff211c056805f0a6104567cf840303e607e4827811502c14bf637290d2a5f3183c75a44c3898643547a852f7886210bc23e4f818cbe3e0297ac5c5228d4b9633a866f0af53b8e9728e4e8bd717a42f585e31dc54ba65f380b91a29425e25f9096a5c7043c96fc5c703e94b7612980a4a38f129498f5025896e15a47dc850d085e1334962912f0d361b64383501f88ea12c42704e5fa03e409251cc0bf02e2035a519c0bf006a05bc7c691c693e311ac26145cf896a484a26ac4d503c2418c94c85f513e214bc2e747c1857a1f02518c469238127c6338857114e217422e7c5cd0b9e15cc53849ef86ca48fa209cf171cbe3b22207c2ff06ca0d2a193c413064e103a4f6c9ed146227bc2db8a3893db28cc4f685b113e128ce2d985b51465433e02e8477007e433c0418f851e4211926bdc4b71af5021601f847700ba02126bcc18302f635e2400c4a510011f6639387d88f8312a43e052b9896e4ae28a2c46b22894b66255936ca27312b489c457f858a15fa7b0c2c31ec14a8e21492a2a1bf129498a440d87be103285ec4a521790fae2f990de86f70fac1bd51c189664702835c03120d544de120935e823f016408f508d894a4232544c11b1511045e08b9136a43306e490c4655898a19528ebd2e323ad455e24f9156a5771b7c250525799f248e4058521d8332404a8cec46f25fd448e0e59122a2171a8428b48538ade012428681a11ef608a442950df8ad246d285dc0871186441413080f8a12f11bc8cd508f88524bd281fc4b12575198633a86610a2d40d67ac925f2129408e265847520413d5e286804922d139f61208e7c9923117c3a290de98c708dc11c836d02852bfe26790349513171486f4a6b8dde1bdc74f476b806a1daa461c01121751376164903e80af423c02b92568277137409d47ad83123d5c84b44a3904e03e221fc5650bb2074421f413b85de04ea145d2e904dd04ee145803d09b6020c79e84b125be230c09d82eb247609ac35186170cd241ba145c4a32216230c09a84db051612cc25884b514d62a2428a87ad1dc92a265368515243a2a22535c4b10516128c461813b026604d42598a6b15fe361c27c8eb495ff12c47554a6b89623aac25884b309b61454248848d14d614bc338867914e217441ff82d9252129c62008718894712c425988c3026a145409984db051614c42518a711b0e3ad427c8a6a94e3128c4618133051614c425884b3026a145426d84b514e24874535cf5f14d52a2630d8973158629ba538c28b238a29b622c80a9204529ae5368a7114d615545444a718a7a14fc5384a878022005c0414a6587fe2612251c8c3026a128a3d6c61b15fe1eb45618a64894712c425984b509462a1c7728eab0f5b2bfc0528d9f0f5a3bc2532ca6514dd2a1e6468c751926322c6188c9118c6158c95586ef09fa4672536ca8714da150c54648c389b6230a94fd21d18ee13e4616521d89f613d46194affa5623bc2532c4fd1b3d0a2e175828a8fb31c7c3928a6486d73bac75884fd1b490a2e23c805d09260a2c1fc82ef0fb2020a145c36b08f20a2c11088c285170dac23c828b11870bbc043428ba3fa0a2c35a8479091a01742308e7f096612d42488133045e3c9479c8aff0ba20bfc180921d235a0f540e2436b918612441b583ff07f2057a1b5c491253e47cc8fe828b0d6a11e41a58f39010e0dac26e823c9187123496c91fd05161ad423c805d08c2107c97e920124ea3ce404388c304694b668fe84790516124c24692010c4e19bc86947c180621f0404a50d9894a436287bc4a508d6176498a46dba0d2018c2678463108e3cb408d90f70db54b5605680b1001e0a246fe931321c115e61458602833f15e40cf52d3857e061c41f52cf807e420c22586a125694b36268805d08c63c8404152c58be24b5295ec67b0a1213ba95dc47b242535ee2868d7a80cf003c03390e508994ae623d91c0a56b18d430c51c1899a47028ecc1af23b1)) (q (ReplayFast.packedGroup 6 0x273c39589d28b671a0434689d287eb1cac39089e886370c6c2c2858715210c6e5458589153d099e5038589141507c62a5872b1dd506866248e9882070fd40fa40658636136c03240c985be0b9a055c22703e1019618d84df05e20bd41b38103063e198c064924b2526425413386e501560c6c23481a124aa019409a906705620fdc24c849f0ba23c742d98f0d1d7a043464f406586ce040c18f865d0192492c949909501c603c418d81a105fe11f40a2841905ce019416f445b93ce26b44d7825110250ec639289ea85d3277c4f0871f13c50b7e16c824524160ad2147cec920fe32a212ece49180e02ec64f410383420bc44ca40c986ce050c08183670642198c06486a30d32197418d82671f764844055924b05fe01ac03e807b00ee050420c863b1e720ba412e8277051e116c16f802284cf040c11680ed038206f4908815b89763d8a081c1a106ce040c07180ed24a6089c3c881f082070d9c0a0836706421a8c32e921103420bfc20c8227045a3c6417a8102815706841b382ff02ca0bd405583b104ce4844190925502b61b5432e86a308323c640814267815605940d080e324a6370c0b082270922099a1d8c2f502ca265a055c2f502ca265c4398233134604d4113841902ca0c6c0d0924b06ce21043518445108a0b9c05583b11397312c6388179192d210617b82f110e608cc4d180f1044e106417a8165063611a492584db09ae42540588841262611646258add02f20b9c64b823f248216921d8c56d0761268e0b291f10c9926860c081751b81056e1b389a28207494c0ad81032421265e854809701e2484211fc23f04dd21160b2865d063e0c848549253108a265c5818b34932f06340ba8b0a908b0d1c1a18ad7158205e4568464d8c9a21146a881891ba9211632692a68dcf038c0a046e5a1523db4908426786ce05040b281a106ce0bfc0718f6d0dca099c37382e6902709e4409431b86ce0c6c0d082f505e2468c18f456d82ea06346ff43b1908a31c218dc2f705e20bd40d0831b1e7a0ab218dc6a313b203c417a80ed012e068418d8c7117b2495405a91e71a0d0c6e32e867d0d3e1a6435189cb13b203c417a80ed012e492c227831b01c60bdc17881a106ce0bfc1d886e505ce15b4373d25302c2089c37381f08adb19f434f86990d46272c4ec831b034203b492580f1089e0bd417882f7012e0ec46df82331e560ac21d8c56d076226844cb49d985ee0bd41b3921120763cec0a149d7831235d24e5c6a305ee0bd41b389cb24223c948f8903b04663cec09e49cba4961a7c17882f5034203b415889ab89262d421d8c3b10872272a4d0cec5214a45fa4cbc9a5135626844cb854f1f79272e4d289b3073a27524dac97318f126c614f89ba934747c41198140932b0b0c8d14991850e1192439c8732072312a439c8731bae06046e2487382ea05a471148419bc63a240ba8c78905320a47468e9a90531bcc3788eb68f5727044e5858313891e9e57980b715b91e468e281448dcf125c957456d939626c41ce89a283e30fd40f844458b4a3f04337856d088a168a277c4ef0dce19ea384c42f0c2d07c61f881f08dcb0fd420c92531b7d1ad61b381408c9b193435a8c2702f230ca35ac1710f2119360c38d508c770d9c17f83210286197479c8607847e48ea2dbc1871b050fc67e8815a876327944da839d135106861f8836703420c7c32e865f208648441d8918b20cd16d62c4858712510ec6173824505b203b41d882271ef2127c2bbc2f5055d0ec6076836705fe051483291c524c207e424d8f7882af09140308156875f2f9405a8d1285bf220c43988811116222434485391f6506861f881a120cd099e1338ac515ae0614568426784ce2cd40c08b1884cf060c0c68b1283430fc41208233044e08b44ec80f101c60b7c1d885b51f3e0ebc2d981a105ce42a456c41a19d32492c1198227034208b413390430dba42a46468c950aee1794651457793c21bdc65043b187e24c3c3d3909b05cd0ebe16f924b0466089c4ec81a10636038c078822d06ce0fc42da8f9f07620b9c7ce90431ef2403424f8ad715b22b542ec908715a20aac4f683af15c61c2456f871315490ec611389d9045a09041339043058620a2146c46f087d099e1a3831b05fe3de424d86e50aee1ad4930867b04ce0a3430342dfa49608cc11389d9034204d407180f1045a0d9c120809105be18ec326909b0f4e0ec40c6817518923de424d86b50b6e49823d3d18b0f4e428c82143b193b20d9c9258233044e04d40d0863b0c9a0ec45ff80b5015634c23d3d18b24350ec62568367249608cc113822d13b204d416f863b0c9a0d1c1bc8405060e0bfc42083b10f561e9c0008031004a3cdc5f190db175e44a47bc484186ce08cc113822d13b204d431d864d04820adc35a8f79208620a616c93208d6b126c24f926105123e3a326c3f105ce3e749878ab5208602d44148aee8c770b7c9258233044e27640d08135045a0fc412085ad0b6a3e7c2d9818d02ea18ec1738ab316163de424b809313da0aac05880b515d918ee2d98175031a18ec2db809313d916de18d82ff04ce16da31dd261092a126c056863a8b6f0d1c030828d0b6e1b9431dcf79175a02d466645b7a0863de430390f48b6b2764116822707e21adc96682e68b6718ec2d989d70b6e278a2d9c5b50b66276a31dc991131e) (ReplayFast.packedGroup 6 0x87c16386650cee186456d80f105d61c545a78b73065e0cec19e8339238a2adc796800f0ce61c645b784b108a211347e684df16ae02ec58d929916ea2d9a10fc0f1238a087c7b3829c843f19dc33283030602087c30c861700960b9a10fc32f0cca1b1c07884cf238a0cec17f92a1055208cc10f8b72846728f450092dd1421087e07891c506760cbc26782ff25420aa419c86730e32087c5208a1325ba280a10fc0f1238a0cec19784cf05fe4a841548b6f0c5e1c4c38f8725043e0c0417f80a515b62d9c01489ff0ee240dc2fa85f1050903c65b786770ce6199419c832f056219b438c86c701e2414c30c91a916d62dcc0ab8a3b148228f43278727141a0bc450d40f196d6199433980f1058a1c1a078c0f1058a2cda078c2b10cca19dc161861923520bd418082ff16e60294378823301e10b9e32b82df85de0ab2158c33b065e0ce4158833d15e22adc05a8ada8563429c14ecb4704ce2dbc01b833b06720cbc19e8b6b156e18bc307928b08e22d5a133cf710149096617f83051e9908fe23a8f268467183c5a3421f86760ce4197833d156d055e9588b4681e329a4526839114a5038e2e4840302361c6c338853280cb0fb408387928027019420f836700ca276c00986a300ca0f141db82f101934ad415840ab958631e204bc35f0a9e1b0203bc0c918aa47ec6164075988231dc0b98c2c8027004c8f08065078a004c4ba860701ea1a9403a807700c20b9a03bc065002603d41b384170281018633585168027004c0328157062a01dc078844f078a0f1c04b89b500ca0f241e38061063608cc0ab80f1078a025c03b844f01c6004c1db8367028a47140559253043e315462b8c3d09ea27444fb814b14a1087e11f821f188230740b681cb1325087e10f84f5188908fe4e8820113ed087e0b689d1132613d40e58c1e80c301dc0ab80f100ca038c0098075078a0f1c1db836705fe08fc04b8ad7083e31640308c47104e0514645821f015630840e589f313ee153c4fe4061a4a6476c055905b092e126c030423f80ee055c078844f00ca0c540098075078a0f1c04b8c9918ee183c632415780ca107c35a40c98192360c0bd8e288193060c0c48d648027004c11983670282004c119809100ee019417f829d238a105412c89b080f711b4086401380ca0f1c1e283c9002608fc4138077076e01ec5108a3f1456286451e8a3513521cac344854f042621042f78809109501ee03283c7078a0f24009823f104e01dc1db838f00f6287c50a8a1d144a288c369868d0e56152c37d8849106a1aea03dc065078e0f141e48013047e209c03b8075076e0d9c03d8439083e032475a413d8f223faa03dc23f145228bc50b8a2d0aaa1cac3438feb106a269442488408027209c03b8065078a0f1c1db83c900f60c6c04987ab0026113c09e843901261eac18d8ec50c7e27844f385550b660bdc178845b04cd04f64e789d51366274c2aa863b0df248d47f5401380ca01dc1e283b700263cac159407b80ee01d4032836700f6004c0788157083e04f48e2803d07e1055e1e283b7057a2d94156841505b20b9a03dc07500ca01ec15e8b65083e105472282e7016e0b640ab8d3480f701d403283c5083e01ec8e282df07e3386c05b8cf485bf0a8c4ec40c9935e113a03ec839106620343f186110cb213fa03dc065083e0d9c09e8315078a0f1c04b80751792386c05d8c6480ef01941b380c900fa01941e283c7079201dc26f823e80ef01f403d807705be01d403283c5078e0edc1b3841f082a47140a080e3062a0fc48e2846908b246a41f98e631d6e4be44d442df80ca0f141e3809700ea0edc1b38ad7083e10540a082e701c60b7a03ec07d00ca0d9c064c41f028901f603283c5078e01ec26f807d00ea0d9c20f8141062a025c06443f388b226b2064c0a51e060af464b407d80ca0f141e383b707920d9c1f98141028a03c4071831500fa01dc04b8267082a471418d8251019213ae5888ac9016e2b9a18dc31b10890fce20f806485130fcc1228289055908fe4d384eb047e28da275c5890b0e28a2133c4eb04ce161c2c1899a89d728245058585133d0fce122920b0565099e133899c847f16145174075847e08cc1b386e7047e01941e383c900ea17c42598f1d09d61f7203ac065078a13bc1f9823f00ea08cc8e282598f4e2c7203ac23f0466277403283c7079201d41fb85f10966413c2d4407580ca08fc119836704b201d21f9c0391651096618c8140848f38b40bd8d8680eb01941e483c7047e08cc4ee84ef13560f141db836705fe096403a832301e2091c1f982b0848f10d417f82e720ca091c01140758cde10d433a803d00ea475a277c23f053b08cc88b4259a0b213ba11fc065078e0f242d291e100ca0f1c1e485a512ea0f1401e8259053a08fa12cc065078e0f242d280f505fe096420b8f392352469a12cc065078e0f244ee85a480eb00f403a8258850b3e9c1428c4b030637124eec36701ea05024edc315028118e62638638850b0a147d349d9807a40ec04149af81e205021a3c347255d26b68fc8e28850b05b40bb8c5c80c3018414249a389ea13f46ab4997932e05dc0b98c3a932f32740b78dac850b0cfc1a38284910f30c49148c8a850b0a14057484593ca27442c189dc86fb0fa41be4841873e49323c8c83b101217ba372c88700451b5643e80228c77))) (q (q (ReplayFast.packedGroup 6 0xe841c983a91492293c54286dd0b3a1a7c386418f820e0f8c1ad84090f661e2c3b28f1f14920d94095818f233e2a141e78656831f154c53986a50b362672095c0cb01ee04ac2a98a728127063c52d8f5b15060d6c1798a2703fa27341d3809313660e9c12587b50f0a0b020c7cf5b150626ac540868105e6289c52d81fd139e29240c786a50d3e29cc542872d075218fc19387b30f6220d44028dcd0dfe25e42c489a8831f273c52483651eb62a0c1798a2714b607f418f8323071e032c0d589cd0126063c52783bf150a1cb419387b30f621d943ba8235032a1624539418f85e6289c4e78a4906ca0c7c19181ab139a024c065838f1eb62a0c4d58a810d02296c1ad81fd07be10243d987b1106a1d943ba8235031e29cc0a589f504523c3c4bc49cf93562a0452d8f5b15060d6c1798a2703fa0e8478f87890f6226ce20483e105de29124d5ca5b1eb62a0c1ad82f3144e07f44d589b30f661e2c4e789d114921a1418680cb13a608bc112897913ea213c53986a10b3619844ce919f22862a124e9ca5b1eb62a0c1798a27135626cc3d989d114921a141ad878b061a032c4e789cd01a629cc35086190bee19824e8cf5b1506296c17989d0846b296c1ad81fd12ea25e411a9245151229e24e8ca27135626cc3d9878b139e1a8c30c85ff0c0247b24e7c24b04ca490c52449b383fa0c9c3968a850d3617dc1ad832708121cb41ef8a851f36293a4d5c3a913562a124d7c393074e293c4e689ad82aa0fec15849ab871e0e84524826513dd26a611789cc934f1a3c18549a5879a4c424cfc3e10821230e01d88c2933b151c4cdc51709ca29e24c9c293149e25de1558a44910f15a42d341919faa06443bb87a290b71794628432d8d5e0cb43f5852690974aec38c4193832207840c946b5910e078435a484981a6033c42d41679f92078462a816718812116083879c802704bc009484182fe0614615481ba2ea40ba3c0c3e104f20d5c3c048019d6e4be473147df811e129c213931880e7014c09380728fbb098c7c747ab807e415a3d3c49722491e4605d8dc48e8311c422c46f989be1132363c1e31f2515ae7dc8f7b1fea15aa338cf5924be3cc20f0c1890d8e19c4991817b02de37140f0818702ca03c45d585f7238a02a45848dd31bba107c7f991a9207e11ec01f82390df2415c8428a651f02142c28283fb203a19ea338c16f03c219c45d846fb88d643ba338c16f0ce2471466743638ac20d8c59d467182de05ec6e2927d014219c45368de28ce30594065816f02f6371433887410bee11ec8108497167649f401f90570a0a14ac7df8e050df6383a338c4b30bee15a47eb92b9099a2dc434e85191f0e19c42e685cb03c61c623a0c16f1c191bee2ef8713153214846f641e182de07846fa46f99fea012c8f590570c26141482c86f883c302d40f046f98e022cea373d05922611b6e0a18371201d078636d817b02de37140f08ded2046378c0548e0a83c305bc66786db02f605bc6e285f7030e05940f08dd71c0a107c8ce82391c1a383c3e781c91006449a36dc1890d8f05bc6ff46bb95462a943968a668d6b366c0bb8d568cef0cd419881f88ceb034c186466d9f9603ea332c69d0a2519662b186ef2229195e34f8320873702fc2b284fd21d21ef43e18f370eba3d4c1cd45d383460b4c2e9464f8db2400a2f7c0ed242117562b184c52319157e092855e8b933a442e490a71cb117262f78e5d008235b43278e170cae12942e48bc322c23a6c72d846b0baa4bb22e4c64f0b92385a327c5ef1cba195c0208d6d09f212d43278bc3238a3cfc90f8ced1d3605946e384ab0aca02fc2c686590fe2396479b903f104a3a6232cd0df100211a40e885cf1d31193e74d85ef1cba01046b684f90956193c72c80451eea48740b28dc70aca181c3ad87f50b1a195e2f28e9e8c9f17bc72e80411ada12d484987c30eba181c6e3863b83323dda303c0bf20bd17be2f790611c2d17be25d85c922c62f0a0d2c1a524b517264bd80b919d916ce00785a585d602ba299ca6b15210fb6258847507d91126278844889df00fc86743858c6e0e1426e445b88b627a439489de88b71c9c39889e2889f4a940fa4417a33a43fc85b4415822205021f9cf67241e3dd21f8c4fb024e00a487791970f861f1c127875d0e82035c002807287db434436d43c78d06138c40d43c587fe431a1dbc3ff25b50cf634583a506150ce62b985ca863700ec04043058a8a04b6084812c86071a6491743018d320da419142e78d02156c360411d823a25da16fc4e514ed0ac61e1917c843f177c10f429d8b32144a142c62f09921f7a119d0d513e1087e23791e282af0b7494340f181e20a140ab8adb057a2daa0abc0f1056e0c0c180815705622caa0abc0f1056e08cc10f8157050a0c0c18082ad05de0b7414e8ae5158e02dc587423381e20adc181830104660ac616f829d8cee199418182ff04d609b4025861684670a1407882b706060c0417f823307aa0bc415642859ee202945b580f1056e19cc332830306020bfc15d8b37055a0bc41ea87790e0908ce11982bd057e2c82119cac705762b320abc41f02ad03c60788b6a843f19cc332870682af19cc332830105fe0f541e981b30e0903c610f82c3065e0cec19e833901e2471410f82c7156e2b6c01282eb0e2a2d3c5b7823302ae2d1c23692d08467) (ReplayFast.packedGroup 6 0x10cc21883c90bea14ac2fb8057085e005437f880520261c346448ca306d64c22402c6ff086610c41e485f50a56015c217801500362014117892500fe218c7ad8547125d1bfe2198431079217d429585f700ae10bc7538c7d1d763b0c0d485211b1a13e449243c980ae10bc1e487650dfe31f4758881b101724a42ac892e8dff10bc40586ff103706a482685149017123c24a84e10eca0f24234805709360054494892f0ab2324c8da8099035248740d78eeb02ca36946fd8e9f0737129401a839a8ecb005400d92228ab310cc21885590a7e218c82589248dff015c65445b18d36185a1e4c057085e13c41e485b1192613d440286ff0ec916c6278849b085e46d42d8480589f613d43b2904d035a30ea3b2cc9d0b6306a41b543c989e2015c24d842f18fa3ac48da81a90b623aea02bc057077710bc764437f885e3ac42188ea7086614ac76185210bb224d21b5c36b09f613d46d6405780ae005400d837f045e137c040437fa38a123c24a84e108d21162147c2b721a5015e24d8015003e015c74f828f167617dc37f8775026a03e41e48f90851f0a3c02b8e9f0122007c38689970f3e49cc3ba842f0eca36346d68da506fe0eec27a87b589be24523b2c433086214ac0c48f011db23bac3b29308877710bc6c68dad1b4a36d4254803109ea16d42ec83ba8f3f07846af47858a72154c432470d885e0054219801f026a4812361c42f0eea1e14440836b09ea16c627c8d8c851f10bc00a843300361254218828f2042020c040900b1eb6412c3ba88891106220429c836a851f11a4048842f051d015e00a801b092a10c42b886c31e5a02b48c491471106015c44292391e2216c4446405789be015a361c571071e1b0c38687858eea220437f87651b591dd624d842f0866145428c869d16751d9621784f10dfe3aec27d8eea8dff126c2478e688d8715c41c7842f0afa1b0c0658515110213e41b546c3885e1bfc38686c31b191c3600d801520fa007c09a926d22091bfe21786ff1a3202d45f546ff8152352c05a8c168d8710bc28a8da509ea22022b8c42f031a15c475d80a91e1515c600f849b02ea15c41c786c302c2123c59d85f70dba400c2d146c3885e10c46f48df31bf61afe23584588ae305d4217801b092a3d046f480a91c250e7e43d88f3073e24422aed1510ab9124601f84910ae2420c885844a8d7b029415e82bb18e11a0e24992ce8cff061c7d6466d8ad210bc28585051035195e33190e28673485c19c81dd1f9918a62f98f908b0f02e45c14503817638b2208c4a50ac6176c8d0440d83c218a46c14269894a46820f8c4a525d905f613481f1030206140be8c328777158c8d043a9974611b46c943a7816a2fba1b2cba3016a32fa195c4591a250c8607f866d24590c7636b86930e0d0b260778f24854b0904164922084d3359c0f88c290316316212fc6dd0e1908d634a861684371a847e9421591b61cb446c420d854a00f40438f3d06ce09aa0f8c1f11af2210463741f19ace314a062c059018907b669491c517f1065628187d6831f1a0c787413da1f616f2095c53b02124482076c6612161024e5418a5b06b607b4524809310721e0c095818f144e04f41c78195150a0eac1cb89cd149e03b497085ef140a092c1498976832b0d9c1c7835b1fba269491f89cd140a092c1ca8992827b063c51381ed149204ac1b38a8314b629fc39881951fba0f344e6924b22da08545398a810a96161409e4195831e289c54181ed1492024c419880514b629fc3988a850cfe3a7c1dd83cb149e27342c3924c831f04ac54181ed1492024c41e8fa910621e7c52d8a7f0e62063c0f88a851d3e06544e683bd149e0f7c7cb41f1831e3f744e68195842a0c9a0c7c3a9074e2a147ee89cc825704ac5028a7f14b625e410d8a830ab207b45248093107a3ea441d87390e620d6c208832b1f4904ae53f8a5b12f2086c54181ed1492024c41e8fa910761ce43988365032a0984513832706b60e3c1d483a7031e2a144e689f50d3e041c0958320832b07b4524836514fe296c4bc821b15061564049883d1f521cc4193838f063a0c7c91f86a5150a29cc2c181f1265e38fa049ca5b14fe1cc404989790ab20832049ca5b06b629fc39891a514e6248c1b3897501ea024c50292491502097c1348111032a08361ad86c28127296c1ad8731234a29cc07a923115021a0435f853f012629e20f6ca8314fe296c39881ed0419024e1b8811301260502106c80b150507b652d8a7f107a3ea454181ed0e62087419341ed8e620d6c1c783a107460e941c88a27139a2a1452782ab03da29144fa820d046a20f47d4899e8583167c7ae4235a47a469488f897914e614fc077859f0d3a266a0cac53f028629e4041805d2511024e52d81fd05e6289c7ad8a8306b6024c53f8731046a29240ca89cd047a0e9c19387b3106a4694539897504ca2a0434086bc846b1cc41ad868507420c9c3d9878b106a3c7c18691a5247a1afc54080cb14e625e429f86a114f23e2c94484ef1f0d06567ad8a8314b6024c53f873105e6289c0fe81951fba03b4542923107522a0474f863f077a103452741959eb62a0c52d809314fe1cc41ad82f3144e07f44bc823b0ab2063c1938e9f0f660f3c41a92471509063e1d489af1509024e7ad8a8305e6289c52d81fd13562a04049822f044a25e44fa818f071e)) (q (ReplayFast.packedGroup 6 0x10cc00f8307069e21d442a80f9129a222c3858693071e146c38291b311021b744468691109e21e41bd8786929b0c1c4388889110622f443d800d086a10bc21986e90e4620a444683d71d8a3e6437786971b060344440487590e23d7c4444871910622f443d800d093610bc01080150036125400f835b0e5a1cc4393888b110a223438591b3235a03ac36b8ec51f8a0e3c34e869f016621d40ae88710dca040443b894d134b08240518ce4929b0f84247842f002a07f404c929b0146102460e8ccb1a1e32dc3d985650f163c7c3d64883917a21ec006849b086a10bc219801b092a007c4ce888311121cc43938885111a1acc8d680eb0dae03c4059887502ba21c43809017090e1a7c43c887707222532441c8bd10f62674006843508661ac444188850e5222344cfc0f10e020c72441c8bd10f6267436488550b32220400f801501f6126c247842f086610c41da8827066a21dc29780d1110614ec6c0499d801a126c247842f002a10cc00f888b0b521cb44449227104e1a5c4cdc0f90a31264e6208ccb016a2ec24bccaf90e0125de2fa8f9e929b028c67f493580da2f4219cc021002a1a6c19c48e7891e005404c48db8b8e3e7a46cc42f048e31e245ec49d00420bd417882ae8c4b10d42188624873722e44a492dd11dd01d62068074848f10bc7168b471692091c0b481831bc63ad40cf839b0a1e405a432c865117a250c38f8940917b1c94395895490cb25444a98721127d210634e851a865322540718906853310d42188f22852b052c6e8425185320ca414a424f917a093c12888ea907320e44aa8729128120e63978723128520d6397873112a11cfe39f89510e62250240dc53912690a7634e829c900b254c39189508f8f100c7c947b5801a1cfc396872319f2254a3bac00d1222243c38f872b122633e4484476b8e56242239fc72d0e5e24fa386c86b0e5a217237fc8b90e4622ea361c5c30a55187635985a58dae405a19ec34f067915c60688d6e8a83247c490871f1245135610a88cc88af109445c443d8d2a187220bc417129d1096455872d116d105e4a6872d12190f26481891f0e5a24821ddc49b003e08847fc439d91d21ca4478436b895a4adc2c8405782ee3742006c39d00ae32ac1b5839d001a39521b5c39d06d6305a1cec36b08620e741dd8ab902190e4e05d8e3086d7015c006843106d63bd41ce842f082e0f2421791c520fe0e4a20bc00d085e38c4235839d001a10bc83f8e30879311ac764439d80ae32a21cdc48f086a10cc3809276872702dc68c436b991238e405b80bb1a4647145fa43398d3e09c2146c01b092a1692126c59b01de1452118c23107260e5c4634231917e0e7448840738d4a146202bc48f002a452a029c82701fd003619c800d00ae10cc21885f70bea14ac029807304622fd46028bfd26123032118c43100ae17dc2fa805300e610cc295800d085e005400f8231044a08a407d86c306d62494431806d115e3d6c49785471dd6324c0c48da48463006c24a8431015a08c464480b51a4508c600d8495015a08c41268c9c8463006c24a80ad086610c429582311e9e34ba118c4f5124a148465180b51a8101ce21885d7085e006c24a8ea717d631f47588ebb1d86158c22b81c9015a08c2029c5f50bee003402b842f002a006c24a84310352404c90e8225015a014c7538beb1d623aec7618de9051a3462029c42f08622ae41b587b4801b01cc006805319250dfe0d79012851f05c41cd424d816a34e2039c00d09e2015c21784331d62093428a8f650a260a3c0b281ab032e01ca147c015003e0dfc886424d801a2d745af849d0936123c24a85f7049a06cc90c8774849b10c402b800d085e3ac455c84f1006212a421e87c70e9a3a7c1268571012a0afc77c424d9d3e10c402b800d085e3ac455c84f1006212a421e87c70e9a10cc24a8165035a3eb404a85191ce20adc35086a525421162006c00d00ae10bc24a843108fa4082006c053001a13c421780150866007c28a8f650a260a3c886824d06ff10c402b8ab90036125419c8229015a116219cc43100ae123c217849508fa1382126c49b085e007c2188ea71d7609340bb8de902ba462c114837e851f015c217843102ca06ac0cb80731d763a9c126c4ad00ae10bc5f58431082e3b0c26a8231816a3462039c49d004210c42548031157210f43e3874d051e0252029c42f002a06a47fd8514801b015c24d842f002a10cc24a801f086231f46448b89157200343ba80531eca144c64e910d2126412c3de87c9229217d42e591950b99014e3ba842f18fa015c5c4802b08622ae46448ae315c213c424e849b091e12542fb8b3b0a1e48643838cab0dae457c3de87c906724522006c42f18fa015c5c4802b086232240298ab909e21094010801508660594118819d035a314461d8519011e02fc09380d70d421a943ab875d001a1f0c39f844100e60a44126827118d108c60b2842f18fa015c5c4802b086232240298ab909e210cc28a8513193a03bc0cb8697094a424c85d8c510f7a328c2b287c909aa47446128e650a8214fc4354057885e10cc2188057079217dc2fa852b0ed61bfc40d85150a263224651870d01ee1a7429081ab0462239c49d8e9f074a241a3b5c3c90bee015c247842f002a006c6498eb11dd602640d4921d094a08bc1188da51bf60204234876a8dff) (ReplayFast.packedGroup 6 0x115c43b8215101e204c3e48ea31a26153c29c8e648517098403e8021002a09cc179827084c3098403e82c311050986217800d046a0c1c1908065021e3b1403e826504c2222c39689470c7e231211ac87100f906ee9ad8097886a10bc11a407d86420c1c03e8097245a06e4180409780fa01941908307117a003424e8021012e1cb4393810f0c2220d44aa410f801a16741e781ba812f01f40328321060e003408780970b3a06ee34f8fb506bd043e24e80210796215204bc00d085e22f476289510de2019403e83070bde1c3404b8425085e005400d807f1269025e2178ec512a20a2c31f843c80fb01941908307117a0034217807d012e0ff439f8ec5021e254447688050c7e1bc446288770376396412982f308ad06ee21781b303760bcc21282531c32318405b8cee821f025c03e860907fa0c1c190800d00ca1cfc2cd86a7117a10d4219872d0e4e23bc4aa8f9911fe0e4426e810f07a913762178e5904a6095445c82f3118d0ff60328097060e0c842ce83fc887b0bcc46243fd801a0d7c1e3d1ad093a00847c983fd05690d7e1af89430e4e24fa1afc7310e52254a1a8c8b30e6222da04bc06506420c1c00680970b3a1a4c1a8835f063a1b2c1cdc8b30e5222ea1afc6b1064210d42198701065e3f1a1a8c0970d260c1c190859d00fa1824032800d085e0d443398b230e0e0f4412743518d261ac421a842f08661c0480b831d0dba0e741298e59072223e4146c7291201025e03e8609012e3d6c1cd40978642126c2478097051a0ca692f85a0851b00342178ec50de201f414880650e460c8418380150036137c14688e31246094c43b80831cb233bc5e281b3017238b2146c42f0522005400d808300e22f9204bc07d0d0e0194006872f064215f4183842f1d8a1bac7ad88a911661bfc17d859b09be253445788ad116214dc35784e309fe1f843f2873d0e76182c19e407d80ca0c84183800d086a10bc00a801f0862025c03e828b087a252447588b50e5e1c8c49e894b0506166c26f894d128a3d7c495891b126e21a407f8874851710bc30d89490e5a251a04bc435085e167404b861f127a1cc44a34097886a10cc358843d127a1ca44cf894a80fb01941908307001a01f44a4872f0e4624f44a5859b129a137c48d893712560a442178015003611a429b807101062f7a03ec42f0c35019621780970c36025c190857d060e22f40068435085e10cc48580f100ca24442ce859f12122414346828d11563f0c48787250a96244c3598701051623848d8883300fa1f8c28083091d090a3645e890b00ca24442178ec501e2025c1908307086a10cc14683d109ba1c041278b24851b025c45e806512220c1c190859d12120a2c96e88e0851722f4006869f245a1c1c48786d70e4a244a032c42f1d8a025c1908307117a003421886870de21bac31f88bf051a243c354871f0e56244c484859b120a0bcc45582eb06be233413c828b1cb22cb4305825311c217bc42e8f0f106220cc03283c706510a3645e842f1d8a0034378809706420c1c1468f5b11550a36145842f1cb248b412988e0851710bc762863f117e06cc0dd894f1c32318405b828d19dd025e1838021012e00541a8828b071e22f4485842f1d8a1374470868f0b623d6c48744dd879e0f2c488863f117d0d4645e800d085e13741a889108b63242c12584350042005421888e104e2490c141878d121a20342fd44dd812e0c842be8307117a16742cf8909120a22f4485824b0042005426e890f1f864d6a26ec68d117a0034392854b12261b5c383869f11c201f48d84097886a10bc04b85b1117a0034488842f06a33b143788e88812f092c1908307117a126c2478435085e0e3c26e83d10796098c48888e111561a2c1a8830b0f1220cc30b8f730d2a24142d084df121e025c48144dd860e22f424e8879111a0ef426e488d9222003424e8021002a09ac7c1890f0e3e244c1bd87dc90f312741e184dc86430c1c190849d117a223443c8910929f18fc12988bf07962382190c88d0641253621984310d852236006842f1d8a1bbc2178eb486431274190830710f31c2c1e8802107860aca190c32110f20c1a445c00d12a21c9c4aa849d004220d2441c435085e008400a8b0104dd21e600689510e4e255424e8021021e20d6157837b893a008453886e30565043e179800d12a21c9c4aa883512820dec436822f10ee0bac10a89a51146100c08785c703f121de00d849519f202b21bdc00d117a21dc09088b9085e005400d807f042e0dea43bc121117220d44a0842f002a006c24a88768c2320d44a0842f002a006c24a83cb0bde21b417988b9042e184443bc22500fe228c056806d1726028c17584d48c2322e4436842f002a006c03f837b80da2eda190c30706f618444388321079648b2190c8711eb60c8243ac0d108aa35fa190c8ef087a252445c82531ebe10bc21983210ae31a5c289432190da10bc00a801f12620c842b8443d886a10bc21e4871886a10bc11a8021002a209c7ad82708c23008400a8611246e008400a8f83237518461838435085e21c421e861090e31274010922d10ab0ef4159461186f62524463849d004223bc3478f1f04aa1e3440682af0532253c2fdc5fb0c210dee183849d00421c2c34987050dba0f44159430790e22224183882710ed0c1e4388889110622f443d842f002a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c07c88bd091e10bc43688ef041e03341d18d751aca0f5c7cf92731fae0f5204fc827008701940b288bd001a126c217801f013e05840b38263030223f41ef839500861cfc4a88ec505161bbc0b7831f019608440c8814b042b33e4450416f8e7e23f41ca801f02ca126c0b0842f08620f5c14a8e831d0a4bd42e389390a423a62021c26300ca027c0c088fd072a059c00f816509360584006842f042a05bc07588a102962c1430e80430d3e09820c0c26302ce091c0c083cd05fe1a7c30e424784c6003439682468527137c1e4424784c6019404f88ff072a003445e873f051603c40b386b3003e059424d8161085e00546f18c791d12052c12381e107b20f5c45182291b0e100c43b831105e642b41d74263803e01940b2849b013e058445e800d085e098c488839f1d8a1bac37784ff0eea2252131c8bd121e059c078861d0d3e0e620c0c2930731059e00f806502ca126c04f8161117a00342178263121e244c38f89110516059c0c083ad00e9060645e826302ce2384487800d12261c7c488835f00ca059400a801f0b3204040c04167801a22f4131828b121e244c38f89110526059a145c30700c9098e0068065013e10bc1fe82630e4e24041ca80f105163a2421a842f08662d24380428b85160eb41e6428b803e01940b2849b013e05842178307052601d2131c00d07fa22f41af8065013e23f41ca80f102de010c1808261885e10cc3328260808701940b28435085e0054219801f0086166438088ed020224bc0698afa82df01940b2842f002a007c38580430b3223b4080892f01a635d204fc06502ca22f4006842f002a007c04f835f04c60ff436e83cb1ae204041e6892f11da034c1d1828b02de35d2131c00d117a027c1af806502ca10bc00a801f121e244c38f89110dba0f2c6b888e102022414342818101a61c2c7e2838f078216c44858263117d0d7e1af8484813f22f4006843508663e647cf8501013e1cfc487876b1221027e03281650936123c2178015003e0f2c34e81010b461c2c1e0809f00ea49cc03b450180ca059426e8487093a00843718f9f091e29c415784df24264bbc46c44ff91e6059424d848f085e10cc0a5837d1ba2377c3d183d70b521ddc0c981ff1042217214ac42f09fe1cb447e8295114113fe21788ff052a228a18cc4350866121c18c8f9889bb126c00f816111b605721fec8050e5a1c9c4aa431f82ca126c247842f086601d4039c0730b510c1e0b288e682cf22f400682ff0d3e187448987251212007c032816509360f2c0b0842f00ea17dc0b342938796019445e800d05260c04385429385fe1a7c30e801f02ca126c0b0849d00420054183891311e61c94484859901f60a4c4848165091e3db4217831f07fa268462a816b18810ff6217801b092a04d41148895015a052c4c9431f885e3744635814b02d222541148e1e860f0bfc34f861d003e059424d8161091e10bc00a872706be24042cc839501f60d9c1808dd1052a0c7c18388a4873301940b288bd001a005400f84310732040407c869d25120eb42cc83fd06be10f635986d701e2405a1fec42f120e242429f872516822d0c2d28912875b01940b28015003e040434e842f0866144a1ccc065117a10bc21983cd11c20d5434281810e160e3c1cc88330f1219d4420890487330d5421791b10a2a24140c7853910ba11744834181801a22f403280f102ca123c217801507fa244c39289090b322414069816f1aea0eb41cc88bf11e60aac36e843d09ba35940c080991859137600f849b02ba10bc2198431045247cc29787851b0110f62178d75003612546a9838d02d622540598d65196e17cc0e88d8487fb1b5c35981650936123c21a842f0866007c38090170d3a24142d180d301d635d40ae8399090e23ca1e6c00d085e10cc39383cd0d3a14621e6c3cd07f9109603281650936007c1ea816124e63e7a1fec06502ca123c2178015046a1c2c03281650936007c8de43d5885e0594247801504690f360328165001a126c247842f0b460f341ea8d75080e0e8c1ca8d6511e2237c2f98f9e87ab059424d842f003e0c84075815d090e0f5414a88df01a623da14ac39505290f5644980d311310f3621a843302de0c8435980f10e010c8649980d311e105be21a842f08662bec4bc4043801a019445e890f042a16644978165093610d42178433003e0bfc1e5816111fa0e54190804310d6033c57d87011ae9010e34f82ff02ca123c21a842f08660d9c89f83230e02010c5838afb02de2b4a190c165002a007c19080fa87971a7c36e83bf0e0d0c861b3869f042a059424d848f085e007c0b088fd072a0c0418f8dd102962284183c2291c3e40640b48c6a860312740108293879a0aca130c165002a007c0808260851724bc385806502ca10bc0108015003e1c147e2869f128e23b408080d304c20f0413988c504c709546b74261885e059424d848f002a007c0b08235813201d210ac1650936123c2178015003e0d7c49f86b30dae03c480b869d0d3e168c080892f11da161403ec0d31b050196130823500fa092c03288bd001a127421a842f0516185c32f869b04c623b44a88805069e0cf4538878d042a1e0c14987dd08ad098e217800d046a22f414584350c2e1a6c76280650e7e197c33e8f730c1201f412584310e5a1c9c445893112aa0adc1318a710906) (ReplayFast.packedGroup 6 0x3dca069c077001a137c39f4077812e01da040c42f002a10cc00f92270d2e4a5c0828369133501de03288271eb623bc4a48021002a22e413892dc80cb0034397806500ee0204069883914e2197c365819081a7020403280770086034c04b84df053208144a6840114e233e438e865f0d9e1b8c2d686050d96080c0b783e3042a22bc4968863124a23dc1ab827b021215141074215887222d44a28869126e23ec1ab827b021214ec107c45505fa0cb2101c8ad122a246c42f891711ea24741ab827b0d12042435784e305fa0f7c13a408180ca01dc02180810406034c67c84df012e0816491894b087224ca101c00d0e5e080a040c06500ee0034397808104073d6c0c8c191012e24f20c8c6091166008400a882704e24b7447440d3885e10cc34b8105133a144a040c06500ee010c2178021002a10cc00d801f09be02044ce887d012e1b9421c857111010206032807709be02040694105885e10cc2cd857081a7006c00a81050322020c7af80d28323006c24a80b300863e0c1b9929702de26940c0c8d7087223420b7c89f08722262082c01b092a02cc46789a5112d034e00d84950166034c46e885911222534102806f11a615145dd40d3934a229442b888f129a085c037889b155e2ab408487808103019403b8405045e034c0408f5b05f1034e26f81fd086a10cc46e88cf10b222444a6806f06b20f8c46983050e721edc20483a5072e232446586991f310206032807709be006c11781fd092a02cc04088a5112e215c4a6806f1eb6226c44781090a8a09e41ae408189be005400d822f0102003405180d310de248c083806f15562aa417987810dfd034e24e802100fb455415a4077801a1cb444483fd00ee455447e40778f6a0034202872d00ee1c34006807d01a60bac46240d3801a0ff415b837a80fb1cfc11788a1080a006c24a84d50166269203bc2fd080a0034396873f07fa01f43da88a107c60d6408380770e6a027e13b800d086a10c4315841704fa09ec26a82ef08ad01f6006843508621ab43578417127218ac2e1833f0e3901de006872d0f6a22841cb83e30f423e5a039c87703e50196006872d002a007c0b283ab00ca032c03b873f07fa137403980f910d6443407d8319041e23f41ef8215085e10cc0a581910afa144a039c165001a01dc39f83fd09ba032c1d5872d00e62284101807d07c603d4476834f0c8e1ee203ec20301960eac0b28015003e040449783190b1223f41ef814b032101de0b28015003e01dc9138827020101de0b28015003e128a039c40304524b8a032c165001a1cb424d848f00ee034c03285a9125e16246d34065801a1cb4032807d00e623b203ec165001a1cfc1fe84dd080a0eac3968435085e10cc21882fb069e1ee43c381050e1a4a2449c85190d5e197c3508a71128e13541f0807d08ae0a0c1b88417013e09f43c9410587560d3c3dc87890f6200341fe8405085e10cc10785190cbe29c426a83e10811034e0698077104e05940b78065008610c40c08105186a44241d440d380ee05940b7806501a6369a0c0c76525ed04161d5800d0e5e2464471891512463d7c1a787b9129a217c3c78917041e1ce409540d382ca16d42c48177126613746ad407780ee209c006872d080a010c39f807301a624bc067870d020a1a8c4a3816188720a4a082c36707fa0594202843508663e6489f8323059e0f62069c42f08660336352851a80e7059424d848f085e10cc039407787560594006872d080a010c24d848f086a10bc219843100ee15f42d385a902de0ff447684dd05f60d3c34580cd0e1a4a2449c85190d5e197c3508a71128e13541f0807d08ae0a0c1b8841704fa027c3c9878710860cf430786fd0da6454c47e409f820a042c0a08229114101f61f086af069e0bec1298279067a1e1c3c487930f6204140858409114207f420192de80ef003403e80651ebe01da03ec72d085e23b40698515125d01de42488e5019a218a032c42f0a29010e006842f00ca05940218077013e01f40b0816f1d8a06044aa86ef1b0614541904181808600340b08181012e019404f872307ca23bc4a4834f074608d4436820f019a191c82342358086003403b81610302025c4a4809f11de01f4032842f004200541ba922712623d6c4cc80d30dfe094c6b7418180ca0594021816100fa05bc04f88bd001a10bc48888e11d8a1bbc6c180cd01a62174913890482cf20e448989110e4224220b0c16700861a4c03e86b100ca059424d848f086a10bc00a8433003e0ed404c832f202e1c0436e8161030207846358171188106066ba8d5302ea30b20b3c0430d2601f40328165093a123c2178015092a1c2c3828fe3046901f604f804300ca059400a801f00f901de04f804300ca059400a801f00ee01f6080922701f101de45e816700ee2384488804300ca05940068435085e10cc0b7882907ae3e6434b89050b1201f20b3c04300ca059424d848f0d261b5c30e8705065e0ed203bc04300ca059424d848f085e005400f809f02ce489c2d4810100ee01940b28015013e007c0218167244e0404247849b0b5210bc477893101a6360c2c2894109ba0f520b3c16700ca0594021809f002a007c07c816f085e01de03b8ec482df126c247842f086616a434b851880ef01941d5809f02ca22f42178e8d084a0f74169807682cf01940b2809f002a)) (q (ReplayFast.packedGroup 6 0xa2e45e8909113a0f8c1048053086a10bc145838f052608e411d83d1079e03bc46088e912520d3c348824b88121ecc3c58f1f061624f4125861e852722f424a801b015a1274010821905d60aca145c01f0936058c1458dbf252a2212145c8f9117a242444e83e300a608e411d83bb01de3f74065892911d21a441a783910c8e0c32141c3d10e1509f635c827a81a7034c405845d0a96206a13dc8bd00a610f41af42798d621acc1af427780a609d62178433053903be077869d085e10cc2cf851a80e70a44010801504d610d4217861f00e509961258435085e23b4129861f128d098e021809709be22d421c88ac848f24fc40988d48433242446a89a51139034e40580d30aa6153449f40d390ce091c435407d80fa085c10c890880fb217410e886680cb0bcc24e802123d9014e029849d00420194069807d12a90986235810c80cb01941788910831f00cc0c74259893e3f82127c46b0fd9093612c8bf682970afc0a542478a96156211ac4ab0cb108c62559314821715a408540e3805a038a067c125019d08562598b70841f11ec3d5420187ee3e4a029c6e900a507fe25585808327129485c4191806a465a0c7c2b90ef9058625291d0803b483400e414b805a4d6209cc02d265904ae2499156822b12b43d6410b89664b12083c17f22350416255917681f748347f240f388e21c0a071c2bf26b903462559044819f00d497940cd88521f52059cb5523e9027e084804280a722f4029408180da01c442f4073849e22d44548255114d014e0328053010224247af80730936123c92f85a101f50206029806501022414059804280a701942198431019a014c295890680a701943ba805300ca243c00680d3122601cc470868b06aa1cac48480cd1f3e23cc26f83c90a8610bc44a809f049a2414312841708aa14943f386c080a700340328073121e1cac48484df0792033c482806501a6244c0668f9f11e60034487872b1212014c2fc859b10ee045404f40cf90ba243c2a188e1002a007c21884f101a203fc6c784550c4a2432066c065001a243c395890900e6238434580d31226170c2e38907112a033c47980cd10ba0a4c032890f0a8e0d5406788f301c61fac41d91b081c70194487854702161aa40698913020a04e2067c06501a6455448940cd80ca034c489800d121e1cac48485c3120e171c44a810b0b5a01cc4708355085e027c126882b1209027e1bc8065112a243c071887a80e7034c03289130d66003421a843305fe209c487872b1212027c43d80cd202e3e6436788f3073e033c48380730b5a171c44a814b06fa042c0ff87a110ba1fa40c78523120901ce03280d31226014c413890f001a1cac484809f09ba03cc039889481e710cc21a80d300ca244c0668f99104e243c006872b1212027c43d81c901c708040a540cf886610d40698065122603347cc8827121e00343958909013e21ec21885c301c63c7444a814b03fe2172066c065104e243c006872b1212010c35286a3120a0584485409f801a0a4c032809f120a010c21a84690872242c351861904ca042204fc42f086603dc2cd80cc80a7027c4138065013e03cc02989091ebe033c07dc8e1002a007c42e925f120a03fc2c1854d01a2366a067c09f00a6126c247832880a7034c03280f31226027c4a68907019e17dc1178081002a007c0298081120a08bc42e853b0d1207f4006882711c20d4c09580d10ec6366c3c486f3109d033e0798065013e020448280d312262534483849b091e21ec2d485891ebe21ec4828015003e217407d80cf0a76366a079c36f013f22f4032877500ca0644006872b1212064c42e820f11e6225404f83e9020e0bf41b086a901e61e5c3d08783042a22ac17982ef04620f9c26a421586c201b414b420f81a601944bb8912832700340c8872b00ca2424069891303fa08a411791550297007c24d816300ca225447986d3085e21ec1cf837d02961e843d1878b0eee064c2be8589120a083c42e818f11c214541aa80cb0f71083e1f482fd013e03ca101c14b0146306c0f08cae832301940c841678b8a07d2069c0d300ca00340b3871f032322f4487418f885e10cc410416780ca244417b80d3001a1c44432804309be1504084c015003610c40418aa681a70dbc3888065008600340b38081120a02ce04b807789be242c21c890280cb010c006840500ca1c44391816707fa137c0408097124224c421c894880cb01944aa800d00ee1cfc202895106b602cc4a4829312a2010c2198431087224c40698831107a3e5467c88a322aa23fc0c786a90a86042c3ce8105801a10d421882770c56105c13e845509aa149c2d6923881a71a0421882e70d8221b42a19289127502ce0328077001a1cfc202895501a60f243128417020a1354219801b092a10c467c88a30166042422a818f8d8624ea084c43101463472082c00d080a01dc03289550c4a105c39f895106b6034c082845702120f242008a710e3a33e437185ad0b86228c47f893b07c60bf42a1845502160cb2084c27b04f2105c14c84d4820b003421a84310506105c082827d05de1352082c951001a0f2421a84310506105c084818f020a24c20c7c54f086211740c8410992a200341e4843508620a0c20b86a910da156c0828931031e20f408481918c8624ea084c4310b86038c7cf88a3108a23fa082c435085e) (ReplayFast.packedGroup 6 0xd2a077d08d0fee03ba141d06505050a6627e803502c10a5e0c6817719910a5627b84f30f5d025e184867f031e025c3a34131807a04d493f8197240e075c098429380762c32148c11d0a610a36061819722090a2e1c181c68507030c011427d89ea058200dc01b1d5909ee88890ae84f34a7c6458c7509fa30c20cfc0c301e2012c1678315033e4ca430991b884ef05dc5d84275883e090416e927508fe3d8480d82a109324382138c2a316c1090e1678242833f067c84c929c84d715949854011802239e2132c16d0aca0342131c4f90abd097e5e791c519f5094e5fd91c51a5909461018fd684971a8c86142479a664714600421d83323ff208fc181023a047a10cc2a325ae26020b1c11702c5085e00490748427174494885ca8423023c8c240c58702058a006c00d0189082e00686e6840b00344254203801a193a0ddc00d2189060600683c4823b003408e416f801a105203cc00d00f10446006811081cb0034072412d801a1b62095c00d22e9043e00684a081c300340704023801a008a084c0b100be100c0fa40ef89fa1632076d2fd0565027e0d1809e81d71fd43ad800081bf068c6e240d98aca0652069c18d0f29027e2b28dc4813700340618049004502660cb9252812f1d6c9644081a166420a03fc6a1207901f64b891fd2352083c7908f85010901de54a8727153101ce039807714c614f453040778aaa150c52f407394b2295c29f8a548003037c00080d880db00b40f0809480cf10a42b1907a80cb15a42484053a35203b41074043801a12cc26685f1094240a47fb812a8043132c258847508c2019c22f401f89660854266866c80373b9c6d48da0802b129c975400d886a10cc218805300ca010c078807700da003435884df0d261b247e180971f8e19ec30e8109066a0d3436786dd040a098c03e852f0d56020410b8015122e246c29d809a802b019400680531f86137c04f400d80da01dc021800d00fe034c00a82050e4e03bc497401580da01fc247801500a60194039859d013203c421a80210866006c00f86b301d646b443b861d09ba1c0434f84870202043c44b88cf0daa080c47a410f80ca21dc02991ad01d601b402180d300e601dc096816f0bee2692039c06d00fe010c029810f125e01cc077410f80da01fc03b8043001a1c9c08780d3040904b603681810085043e03f80530dae3f14078861d00ca46ac43b91ad01d63efc036807706b616b40878915122e261c44b410f80da01dc021806502de043c2fa89a511a1043e02184390a9e34a405188d6821301b40218109122903be48f8439128d034e02980738d3601ca04dc4390d1a23d448b82fd09c604b43b087670e7a1e0c306825080fb217c21c886880ef019445e805300fa1a7448280430d3601da03ec07d00ff137c032407d917a01cc485804300ca014c481843904ea2412039c4350e1101b613b8065801a019445e805301e201b41af861d0d3a01cc34f88e1121e034c484857d236220ec40487c71f7e22542d6820b0bd901b60298693013601b445e806504fa243c13c890900e6014c24d848f086a008400a84330b4621ec9138213047a03c438088271f86025c47082711156242c1298e1680db22f4032827d121e01cc029848f002a006c00f838f0e0e1b747e18f5f115601f403f885d00da026c04c887b232208f45bc81751b89026e45e806500a63f0c4558f5f10ba01b400a801b00fe025c48580730042007c2cf8827120a238413880ff1f45019603988bd00a6126c247800d01e201942d1869d0c3a0d7c413810e80cb01cc45e800d00a6026c1c7806501de043c1af83c700a5043e21a88bd001a09e4029809b080e03c41c784330d260c7433d839d0dba0e44146821881df48b40874065917a003402980f10042005403283390c3a06ec1af409b917a01cc029809b0b3e03bc03e821d04123f74474889d135a23e41238065116503be04d800d117a09e40398053086a10cc07887011c463a6c02180a900e6126c029859f236a31c204dc0f100a601cc24d848f0b461a7445e800d0c3a497c1af407380a60054247807301360a0c04c407380a601cc07782110cfa1a7434d86930d3e003414888bd00a60d7c8d682f90e160e3c1e0824b043a0d5c3988a4311da09947d0424b921e242c47080d31059084607880530c3a22f400686c506bd03be07888bd00a603bc30e806511560e6c00640ef917a014c01080150d361a7c077890b1156238417988bf04e6095405240ef80a61a4c0328351001901ce45e8053093a00844848073049601f41088885135a3f7407788f911d2091c45982f30565091e45e890900a6091c36488bd121224fc13d80d31f6e102a123c9290d221a6c349893d127e094c0698246849722f4484805304be23a410c867d0d3a1a6c349893d127e034c12588b304a6091a125c2f305de230446a83e10495091e49f8faf048e0bac4604219917a24241a780f100a610d4219861d12860f9410c867b0dba23e41c884090f661e2c006835f1f86025c459893d04a6269a12fc0f100a61a7c30e88bd001a209c1af421984f20032039c8bd1212014c00d8495015a227410483e305161b74149821905560bbc039869f077e097a039c8b3118203c421a8021002a10cc474826b00e6092c275867d0cf50a4e02988bd04720f0c385424b869e10d421783a10495))) (q (q (ReplayFast.packedGroup 6 0xd409384fb084e43bc3e287bd0f86205c3cc875d0ac208dc20f81b31fe641dc59d85a302861ba410d8ee112e6331211bcc711472312c94282032325028e15d86f118d101de0518077046e09360208c58846f01dc05181e38352325a03bc0a31ed231740518f6900ee32120c7c1ad031d01de05181ad0bee12cc7b4842900ee10dc56181e308fa484c81087a720f2169c92c8ca51846323c1e88c9f0c5e129c046852106be3efc53c85af14e9078e0d685f71ed23e4456e824c80ef028c2fb8f6900ee31e46478b831af63dec64f8561043e32a203bc0a3035a12cc7b480770c5207741008fd68147028c0f18c97086e14547398f031b4e3b9425a8f7109f6186c9588a6f22c611f20f1c0a3086e078c19482371c690f2e15d928a865310dc3bc8f71046e388c0528e4f1c7600dc15d846b1e0d08de826832883c732140518ac3096632946118c5d186a323c253808d00aa17dc87787bd0f92423c73290fd0ac2147c64f84cd0b9617340f182048147028c64b90a71d6907ee7b881d788f6075a051c1fb046e028c1e590a71c590f2e044832988fa40840d880890bee1de46ac40a3990a2e0c6528c23191e327c8ce87d10f9e208c4018ca90c5e449c0519070846f07ec1d9807798f2321462e820f24b211ec01f806b017a1d4c3e980f10bee08dc2398add193e421429092251952106403985df00ee2a547df872d152d08de107925908f6323c64f85211952177c53a41fb83f608dc64b90a71c5211f42e742379e8a31dc81f8c5883f707ec8e0847d01e2429c8e0847d003e31720eec5f1096613342b492170b9607747e6852f0796195c897401f8ad217c42668ff7096604ac00f8329021e09640d9912f0cae14bc1a081dd040a485a0fdd2b9076631e20c7c24d1f2103560d68135238a3e4411b841903f5002618480310002035421c8009031d04c66268131186d05462b3815087e30aec27e818b0751090e1218980842f049410b420789fa081a1f3c4f922f10f960c580a51bc600cc1f1c3090aca02fc19e42438372090a1f0c2a3007a44cc1618d3720290a5614a885081d713e4184812501d50b7e00e806c822711dc01f83e307c2494408983330c4e0b7a1f0c46507c24392190c32121910f8e900918313210f86199816e87bf0f7c09481271ad50f7e6d181231c790f6e7fb8328832f049c519409983aa026487981970712125c96a416982d22ec21b3c1b3083e3fcc83b836702850546046862f21f605421ebd321132a410c17c43d58de20aec97343d188b22e0a1e7c2e1236d0f3627d812703210f2e0d9927a84eb09d4839436f857e0dba0a6c0bf03a205343b9815081bb02fc019830902e220943b7875b01ba154406a424b864a142c12540298052009c6b743c98d3a3e1a1e3d0512502405200ec41f00390f16290855c87870af415f8e60803b0b1400e43c1883e0e521cdc19b083e0b141c1898b07a61a7c382863707350efe268812a877719bc85a438b818601241c5909924110ed6272825887634d8495443af859e17721d6d2c705ca4472075c17f01d604121d5cf970dea1bb432d4207817e00d42b2816d01de423485e82071f190ea637b84a50c1e45c41d287c509124afa1d2c4a521da45c21aac46b21390b7e23b805d1fe2119416f835486bb1824257835c812f12bc04b43a38a1a4cba1d0c02d012d07fe0ff9170873f061c3e040058ace0744002439d89ca16821cdd1cb07150e667af88271eb63d64736439790821a741ed42eb88c24804175426b884e13d424542118dee10a42b282110f321f2c3f8826a872b07640cd8238872315942b18dea87030e042db8e86870306344eb405780ae3a1c0ba8dde80af063402b437da2564444067437b8eb6181a06dc00901b50c86190927886df00b49a943699c422cfa1b0c4fb0f810d7e25f916f233908ce11986fa86bb13c404b435b894a13d44f8846b21ad0d6623584c280c319740304357a28e4bfa1aac48d219109ee13d860683af12e401f90eb0cc202020afc1d70702057a1a9c57908cd0d462b184ab0bb21bdc2c5434f8c0e0b94878434d8612292a1a3c677251d025e0c380968417143c283820a867f188403f4217842e283a135c26b0a92164a19ec0dd06730b942c942b9895a0ae20e6c1cd067230e20e6c1e1193605cc627413d8ace073409e433ba6061c5c370810e857300bc15c8bcc82bf066c0af43399b5605dc6ae4301835604d42ee40e78602039c0f08d9084c7179c131432f833241b2069c4ab01a5010e2b480428327023c0c9426d9eb209b2135c4ab04d501fe35b807e81db127c076431f86760c7a196c04b136d0ca625b866c864711c41f84193884e064a190c44709dd0a160468284863f0d141a340c9a346032218ed28721210c667718e2c861b4ac4755430b8d424c12181c22f010d06ee0dd81fa81cf0c040bb81e11aa9004600880e706050c1e4e487271399024e53d8a570e4e024a041c03d01060834832430582ea061c6aa4301990230bc0b98c4285ff024c17f87d924050bfe53f8a7d0e3e29ea17ecc8508b23a8a136c8271eb609b217dc0b517c90bde4cb879f18a10bae276802285d3256481989bc85cf0ba41fa83b113cd0ad635d87d915421c8c5314153939615b46eb81771d2900160a98005014d0aae3ed851f0b710a7622780ac81df129407742938526) (ReplayFast.packedGroup 6 0x3df42bf415f904e497c07e40978a0a409a004c1870952116433f91130011007600e857d00860d9400e80a50afa010c59c815f012e408c265902108d2116417d4097816a107c2fb81b320ee3fcc0a18337181e2fbc25782bd05be1d0c3a7809682bf02d46078bd901c6304a04bc2c5012d0486257836e812f17dc0d9841f1fe608e483b814303920dc49a8896e803b029404b812102be15f4021802f003a0c647168d691c9e12a427d84430c5e0af439b401d8bee12cc00e919282bf12dc01f81a70ade03c40af847b23524ae40408601001a3f9c00b82e282bf12dc2b7815f062d048604b80a5024215f402181711c5a35a47278e2309f60e7a0b8c19d0ade17dc2598b3b23261a7432b85188243025c052857d008600bc0908d691c9e388c8d4835d041d04860ce8256812f02942be8043012e04842be804302e238b46b48e4f09f607843e04171a4fa06cc20f8a6d1d8a361c6f185f7096612bc15e8239105e3af40ee86c71fad048607881211b8a35a472792b9095e0af44178e48824306cc20f84b7007e17dc23d91a9062e08e4040868307fe180480d4097814a15f40218121012e38b46b48e4f10e60d8204bd1a9041e1824278802f1ad2393c04b8e22824349f40908a6d1d12361c76280e31d91048693e85f7005e11ec8d4820f2572095c91284f124b2167c2ab8121045a3e0438b80731d3e383c78881711b7500768d3801c862f00fc23d80810cd2421212bc5f708f646a43d38b3b1f8219bc8a1424f857e48aa0f1c04302d60212094c1290b9202e45e28b9d006a2f145ce8bcb03c62ea2094c129024a2e72121d2631f12033a0b5cf7102d5085e253913a83f30494184896682d707e469483b3214e319c3bc81a500822e546898d07199e32fc094847102d602fa0fcc3b303f202e45fc41f9a14e1de40fe8041027e029430d8041058e07e4105c0b9181d07e605c8be517462f649588125057625b2042c085192d042e26584631922003c8b44085808602140858c2282c7132c23a9055009600848b4861309ca14b41a286270e89042e085858682a3209c7c190148217323c0a8810b1e7603c4151803d22660b0c1e3820d0cd217fc83282db210d042e08581510546135c26f8243007a0e6493784b303fa058a0dcc4a7049d058e151803d22660b0c12080fb0436405414891990b560c3c0b74151854600f40fe847b200e05060438f3d02de0a941f0410b854600f42598569099a4ae407dc2c301f5021602180850b0e308a063d15502c5028e642846f170502166118085018e028c64740c780ba3212060c5f1110d017601d805c8147028c652900701e231e40dc84b3014a030456e8569099a17c408590290415028e80380a281830d6464f40a381464704652845318f211ac0528151006e0aec78340a3994a137c26b846908a618bc63c8973014602940a880370795028e25384b30ad204ac08782590a3e39943e587bf1ea2028c62f4085991e13242598043010a030464284cb12e211e4270851f2382175c7ef881d186a327c2dd8c4a8183030463c846b194a02947a887bd186a1d3c89180c71895030622982c5096607f423d803f041e46a495c8683010249647c0824924ea0acc38d8383193e07cc0e7852113f61c4c6544085808605040428973194a029461a8c71018232a2042c1fd190a021463c41418086050465284a7014a095c63840a3896615a426685f10256043c12c851f1cca1f2c4088645014619020a0cc79096607f423d803f041e46a495c8683010218240528141193e073c4b78751186a31c465286bd0eb21dec10b4141849219a4229925901e20b5c157901d1f3e05042b7800d07123f9c14f81f9002e4194043815d06da0dd42cf859b00e632a20a0c3bb06820cc40a092668527090416192c105fe0b6c16c829285ff090416183d684af0aec307846b263e3d42063d21512c2031a101c5f1042a080c44340bf806a13ec05f8f8d088101ce17f82b500e614f439787291539036e15d830901b6095a143c287170231d42368c7e850f0a1c237847118e50a1e5bf846b16f9094663d846b190d09362b3821e846f129c8e442018bee2cec3e382010471078e27d8171817e05c451c9111104905467488e9918da0d6463541138a4229e207dd029078d02168fe84b3200e432493c8f210bfa044c0424079970601de2388c78808708dc02181e30499010e11b804300ed017602e91fd08f225c418b828723820c6c7ef807880ef3da462e4043846e01dc12880f1035a3d5c7b48c23191e2b7463c8ca5195203ec21384a7189605440218c9e82a313242ef8150865f06b4021c2150a0e010a128c077099640842348237035a3d5c7b48c2318f2029465289b5011a1324213862f094e3d443e287bd102e0d8c3cc423fa07e01f211bc07701e208dc128823f065d0bae25a84cb0072017423c921f05d50cbe1948f711e063ad46d38ee51802029431784a7256200d4238928b056e0c8c0b2928c865300e48fb82f3062d08fe11f8021008a45a4330833e84a301dc64b8237846e09448b083291ee21de47168e4f1c762efc7118e53014a11c41ea43298966132c02293251ee90946265927d0bee06c486084b30ef20cbc17a823d047241dc7b78fd904a20faa11bcc5d1846132404684cb204211a42fb902324fa12cc6528c35191e31e45c1862f094e)) (q (ReplayFast.packedGroup 6 0xc0e73d82fd8222050a177c2c3202a34dc73d42df842212c49098475003e4c72144d0d3038a096408b811d0046318c034838d05110ae612082c30962012c82a9051131a09cc87382a503770bbc1209275083e265496183bd0376137c11c42a5a1ce0e1435285f506ce0bbc28b83b5210d0846025903f08f646a4107810b03ff18541518087150e0f8420f857f210a19ac0308fdb0bee20740f0c9850471061e0d682c3233216a43d28e7c830309c4152841f0546090467e818105460b6416d93411e72421421084df0475028e051801c81db312c255857d01da31c20a9c04b08ea00848b490550a52185428b40a3810a028c085808d02a6061c0b1831a830f12c490984751909054e04280a302160234229831b010a114c17e80a2821711ec151934481db054c10840a3821601ac05180ed083e042c2fa8395194a12ac61a8ca9189613e42f286ef00e903b6085806b01da028e0b180a2827313e409380d681db042c258857d0bea133490984750e1603b465240c783b215d406340ed8c5e0144078857d0992023416182410256053432681c501da434c8148ff704b20cb40c384e50dee04e44ea84f9185d061e2be864d15962b3c61580d5187d05360ec85751d2e493a09cc6f7095615f432681c50422216c4f0410b8afa04e40858b8302c6107c16780f108f646a410782a31e760a9413886151eb20184310925920ca29c41fc8ca90e0a0f64181807282732e0c23d82a307c2021a085d03f170503660e8827a81af12ac37b818b0b261fc43fa87990eb6002c06b40bd884e1324046862f030d007609c8009003a042c05280d9014a390c0f081ff029a02d45e08bbd057a44e405e8b9a83ff12b40468e491c9e0c645df41e1895a02348e991a90c1239247278e350c5e0af492e82de82730074004810b0272029406cc4c91c8638b472784f501b104e60858009003a04e459c414d816a2ee209cc20f09e211ec25884cd0642138434185d71c8638d425684c9011a10a472791af0c5e46342b0810e8217002462e40d9884e00bc31782bd0c1e07fa05ec049021502ae11a85b90a721cca03ac5650c0e0b942c54009803a02ac05e800901b207840528139095a3b1475e82bd00ea158c046908f101e213476440d98012078405280d9027302a43a08a6d1cfe303a06cc02f095a462c0468ec51bc60af42b28177012a1d0c84780759d4639fc17d40098012078483580a500ea02a47868db71e2e158c2ec82b90312053474d839b1c1501d606c8ec523d218bc15e86ef02721dc46ba839b00e9078678180a91d6903660f08ecc8013036426685f520d6145405283310bca0d14762801b08b236dc536846924264804004835b8e82303a004c45908d23cac912813b151a406c2ad80091d350d1631780a90dde0af48f48771027235d41e0807486633c5c0f0c0a91d91036606c8f030c5e02a497c82bd1b0620fc0b281e10702107c7d840d99cea02a473140bd815603c400e80d90179063e5f88bf5031e2fb2171cfed25b10b7e407864481b30b7c171833101b201241d3810b8962042a06cc429066212b402484b1011a0d1422584f1067e179406c846f03bb303c603862f03b9036625680d8868b12b423480d9816a015602a84c9011a303c06c8c06867f304c78b83191e210cc68c580a50c7a02d40178c0f04ee18bc15e932a85bf0b8c98e410b899611d48b4844d106e324206cc62f00cd02f605e8053014a18f405a8c0f174618bc15e8138817b014c98e40ab81e2007405e8085021602ac65280d900f218bc25584c9011a327c63c89b5084e13d416f40d9899202348c58c79170632944da8c4b084e129427a84710c5e0362193cc79190a2e0c65287df189502ae04280a51cfe02ac73f8135099202348c585f51966321402a8c79194a312c6388153094a18bc108410b809212c4171832708ea45a4909844d216217f40854327811a0bf418d418f831e4b6218dcb83194a327c64284ab063318bc84b42fd89621324046918b195232946428c4b0bca12ac31786ef085215943cd918d102e13c495992d885c712c402481351cfe40fc23d820f0d060c5c040922524b20d0c146c55701664b94142c4d9021d028e5c180a3186a327c642919d09f2049c2ec83c4815731e405582fd193e00dc1ad40bd803a021405280bd050a4a7c14642df8ac60652146c4c9011a329461a8c79136a2e0c255862f07e2109c238819518e2064c2b1841f1896327c0cd8fb0850b12c42648ca5186a2e0c31784f9050a11d4909810b1952327c31187130ca208d2142cc3509f218bc25584c9011a32142149097193e17d42668ca90bca1bbc8c685610aca312c0ec80c78fe6031c2e840bd814a01ac029929f0a2a329461a8c790c3626d4255803307e2110c63887c5017a107c40b875514ba4b643db83268467129411941dd8dde17520c7cfed0469061e815917082e31654240858e81ab18bc25584f90992181c2b287570eb61d7c142903120121fd4216842b07d20eac2c9401d803a03542be8043016a15f402181711c5a2efc35f805d1c6905c68038bbe81ab00742be8043016a05c406a818708d2451481084cb154e2f720c3c0d502e211645f240d58bee06b48ee803b026a39fc0c78cb3051a0d2435981dd01a905c62fb81ad0a1a3fa47dc900710a635ec1d1869b088a107c6598239130a) (ReplayFast.packedGroup 6 0x1e050808503c63d148538be0800b02840fe80050122010c01485d90ac6004c004800709ea12d46078471005605840b28f768053004c00480a103fa00140488043035212d4003809b181236c484987c30eba181c31d8e06802700147b88007086e00140d480a103fa0244021857d0a2a13d425a91d9086e186c2be81628013001c05081fd000a024402181a9096a026c01c910923ee487c1bf816500123a6c78682eb059641243f887c913e217642b18e6b1b2a37bc06e8298801344240b284a509ea109c264808d0c5e461c74c814d031e15947b88dca800b001c00280a1002600a41ad4005800e01e425284f50052004c0fe80a10012109c04d84c9011a2e14650847100a200ac84985630bb21ef4134874f1e6e450431682c304820abc15982d706f232ac05380050de6072462693171d3501e600381fd0142004c014804301420d6a014c01303fa02840048007086e026c9378a6d008609446508c870afa08cc21f8130802702840fe80070152010c009862f086e026c264808d00f203842b18c9e8027001c253862f03fa0284004842701361324046926f0152010c64f85630fae1f344f88c84800f026c0fe80a1000e004c04884b50352010c014819517ce3afc6c480d90c763792014c1950026001c01480d5835e477a014cf71014207f404880430352026c04680d51d7a158c74480290c5e132404681391b0d0356255862f17c62f445cf8bc50dee03520cad0a7002707f40508013000e0bec0ca413b8dba1c1434e869b0761001e7a281fd0142004c762813b032a12ac31781fd01420024151857d0026026c264808d037609c416782d70602361c28a84f903123af400390f11bc61fc40cd887f228106ee09d81950c5e07f4050800924de004c04d808d1d7a3a244c085d90ac612ac15f80d322721fc492e8d7e832b07f4050801318f104ee05081fd00263b140fe80a100120a8c0218013099212bc3178195037609c416782d70602361c0038de3027615bc75a413b84e204ec151803d2386126407d41bb814207f40098e89014207f40048013013607440fe80a10026002402184af032a0afc0dd882f1302361a0e8c0f1054649bc01e91330586090480a83c705223a5c4138981043619a41779084837707f405080131bc506560fe80a10026026c75e418f894a1324046862f0dee09aa0c3c60f22e20aec98040d58bb2158c27c818b00660c242ea800b0679001e0e886392202001c79a40a389f2181c17281708137028c2e78469013606040d484b501aa02840fe80910086061c8ec84a5084e3a6c0c790930f7a382c25a84cd099202342b287990c5a0b1c7a3812b21a5063e5d2828f1765061e05184b523b2028c06a8437014207f404880430afa06a428a84f5086e15f47b8861b02c71c2c0b140d58146026c25a818123b23dc40d480a103fa024402190a701aa3b120c0c1a90bea07642ba819923e6318a06ac4ab1d12361c37b84f907c901d627c8074814707f405080a30026026c06a4163a56214ca04dc1fd01423d1404d415f899a080a0abc42906bd02f625380bc82a712ac1f34099a4d202620a8c4710799053615d83a8800b131c002412f897e3d22096cf5f02bd047625283548233055c13a4111848a443a014c02b005103a6199831e80cf12fc03340d7884e065206ac2fb01520d6a051c013003a026c05185f509a20b0c12080d500f213240468c79194a021431780d701c3129421387990f7a424c1e840d78aca312a06ac1d90aea3a5c2e880d50926455489b40d5877e1c62061c0d701a9028e04284cd0bea031c193409b803a49bc0788013003a0a8c26685f5007a0b0c1209133078e19a433785ff018e060486940698ad20f6a009c0a3003a03c40094055825a1c12009c0c30962012c02a810b01d203dc0b180130bae026c30484f1016a12b4046811080ab090416180c30962012c07081630522045c02a898d0896054416f82fd1cf5015608b804b0482058c14882c3095a15f4258808d09e218840308661065a13a401181190c12054422380690bae0154088846f074d04460c7842903ba0cfa02ac0b5095a01540c740699e56155c887811100d10466025824105864154828826f037609ca08bc04b08f646a40ff820e81c3090416180c30afa12c402585f5099a40fc0a9812b029a0a24136841f24ea1c64070898d1f8a18f4080c5e505690386909824105860c2c82882a504e5030e15c821100960b0c12080e90c2a054407b81630522045c98e409b89be112a009c24100960a4416180e902a204642d58137025e026c20f8419002608b4080901501860a6c1768f9d2086265204dc12f04823d84034809b01c208e44c28a6507f6265208cc4471e56155c887812f00d2039208bc4b10bee14340d688530ad6061c2d58343083e078207bc0e90c2a090416184b1009617d426692131af6462c09584750e0a4d248698259022e0474011806905020b6417f40e984820b0c258804b20aa41444c6827308ea0a6c28480e901ea03dc011806906920464883831c85fb0a8412d82fc84df09bc873827285bf0c0c17742b984820b0c108804b0572054416f816305220c6482b831b02220bf48f082a120290c6e2ab85f726390c66120804b02c60a441618151088e0c6c18c830384820b0c80a830f06050c6e161815104820a4417783198542)))) (q (q (q (ReplayFast.packedGroup 6 0x68c884403d8d4603fa00fc427094a427a002c04522c1000600290a700010076258921308ea007a002c04b016a00740028c10803b028400e8001007a03c423d823f207e083c92c91a90962036402981350d06489418b8f810aae0d0c059905d050903660788210813f045c029403d800200148038db9000a3c5400e85f7000208fc81f820f24b211ec8d48005014248942ab8133007a329c257809f04ae3e041e1819d0b3e0b2438b80731e2620bc70a409f803a40fc07890070142045a01ec47b047e40fc10792590bee48942ab80f101b2125c8d486090962107c0d9823916761ba401e831712ea3b4c1fd83d3056e120c40c874d194e01b6257806c807b03c4803903f022d000600e800501da027c76581a91b163d1406e8eb9007a12ac0d48d8b17d2049c7b880d51cce3a2c37b818b061200043ad87f501be164c76085650302379a04fc0dd01da0074002809f1e1206a47b880d5094a36f47408e9b03160c240a88f451829027e00e80ed000a03d404f81a901ba145407a801d01da00147b880d501f6041438580da820b007406a8f71000a36ac6b9930d1af9036e015801d01aa3dc400284fb046e049c3e287c30efe1d74082860f01b63a72082c5c91cee0a3c98d81991b9d03ee6018ba7179e0fc45ed40f59e8a03b206ec0dd01db03b407a80051e2903d602580a9003903b60028ec6808b00e48848045045e4592075c4f90672181a072c56502f2471a070c4f907c5037e27c835081bb418400e40d38dee0afc12787710e9212247a980d281b311ec81040d78aca453486540c39eaa034a060c14d1d3102fe0d591ce817b06ac1d7401d803a001472840a78dde460204dd109036e4582042c56f021d01464ad89650a86257a022c479219900f627c84fb1d7100de7af925f01fd00a6259821507920302013c5f10ad2401490b401d804e001401e84bb003a15a41d98f7100821de40d284cd2382043c234815f0c5a059401490a7008900a60028037014a026c25392b1057600a46be4037800a026c25392b100524a2c01b8d72803b00f40138005014200741d98f7100821de409f81a503e6011412580b9000a302c5e78bdb174e073c0fc401d807a009c00280a1086e01447b880410ef2069400e813f03e604a404280b91829027e2388c10810b183c7b88437000a186c05c896903962ed2028c4bb000a056c79f8f690ef245ac0b28329010a014404dcdbd22463842028c005010a129c958802900a102162358ede80a300146cb8db306b235ca014c12509f602fc0c88dd90612373a013c0b700520144013403d816e012a013c027000a00f2013c027000a02e427a8437182a3dc40208bcf027e14545d3801d07e2090c0bf8bdb176a068c4ae40298052014605b8f450095013e02081fa8097001465340298052028402590a725d1012e01480b701722e12014c029000a011605c8be8805302dc0028029007b02e46014029800a179c0138f710082011479782d301722f3c5d380eb17b5009e00280b9170d00761ef8125174d001e2559118800b001c05b800480271bc43b84005800e02d40508005000e024400e80131c5a1afc71a926f177d004e00380b5000a2efc003809101420074027809b000e0244050801d009600141518028800f001c05c80051c9e001c05c862f000a001c0358013008204fc7b8803d09920284021857d09561454042809f024e13e4053805105a64a344b5816503460c8c6e28b15162e009a028c4f9024e15f428a800500d604fc70f860f00a1029e7b88e171c320b4c238819301be4a3204fc0411ee200146b28d631ac213d416980bd013e4a32042c0410afa1454035813f1ee20e3c37b8085024e13e43858982810b1bdc2558d651ac213d40c34083a2060c9435290c2807b429c0094027824e009c27c862f099202342b281730185004e00380b9000a3172003c0131ee22e0c0098f71194a004c0038f710142021427a862f24de3dc456182a3007a028404284a501e210dc264808d0586090489983c70c1219a431a80d7226e0abc2b0856307f2327c04184cd09b603ea01ac17f024a00d42f384a509ea11ac08e81f103221f0c37786f70fde07dc13140798c1e4b62009c0070026010403c8f45000a04fc21b857d0a2a13d430d809b1746303c09292b112fd026e0028bbe80f3004c05081e31e8a3002028c61b12fd004e00380130142007404285e709ea029465280bd22e215842b287c318963d4c08291bf18e1004e0038ca50142021400e84f5094a029461a8125001232a2003c0071ee2004c0288b7d01e22b4c15180470586090496b82931d2e4b041414051800e3dc40098b83009f011c151820f08f6021c79e80f522790036266812a800f004c003800d008231e2006c00d00822e0a006c47b009246a410780f1009e42c43348601001a42044d8404f841e12c4190847b2352010435092b5009203c47c090b10cd2180402782c500a249d480d8111054e047c14f404f8afa0014264808d0386434c46180e5009e3294642862f01d901462bf89ba8027004c7b88b83000a3dc463c82a3007a00a623d81408027001c0098be5214e00145bc8b77024a13e45bd8b85095600245c440139e8a028400e8013185a0494630857d253e31ec255800918f9004e2be8052801305fc31786ef22ce1fe43fa88170eb6213432082550001) (ReplayFast.packedGroup 6 0x1140198f71032100ce0228263007200cc1f891cd0421011693280338072001c02790a7016e011437b8f71006609b413780e504d500ce01c8007009e429c05b80450dee06a401981cb0496039412240338072013c85380b7008a05e437b84ab07e200cc0708202816f429c01c804f0aca098c0208f71054606440b984fd074a1bbc13440458072001c0d480d5043609c414f80451d21013e6e2804f1ee20354142829507e2429c149404f9b8a06a4152404581be08da01cc0411ee200e4169877901aa47347b3815f030e0a9c10582c70486094201cd0a71ee201040488043007202840af818704a20a0415384711e9500e604880b6800f3dc40228091009e010c022804f23aa11ec793860921d613c4884816523ee0adc25a80910956001c40a8f53007205c41084045a3ee0adc194806b0c5e05ac050804103ae01148ea90ab095609d414f824508d61bdc0a3930108750116255910923ee080c125815304360b5402281af04de0a4c0a0826282a713e4255910902ca47dc15b84b50dee192440a8f5302a6164c2f3856504c6487c14941d7a3ee0b44176416b812215f405b404f80d605ac2be804e82e3010c13286f702e242dc2eb8fcf03e500e601c81a91ff6075a0b5c16b01410bf612b80b7049d0bee26f9056852f064486c815a8003000414b42538002094a12fc00104bd07b600081ec85df000419542ed8002319a175c0011e510b960009040828f00040a342e380022bd216fc00115d50b6e0008cd485b300045cb42cb80022e62164c0011a690b1e0008ccc8587000468f42b980023452159c00119cd0abe0008cc0854f000465e42a5800232ba151c00119610a7e0008cb48537000469042998002342214ac00119910a4e0008cca85230004669428980022e32142c001198d0a0e0008cce850300046824275800232e2139c0011a3509c60008b9084df0004677426d80022e3a135c00119e509a60008cea84cb000466f42638002336a12bc001184509560008cd084a30004692424f800234ca125c001196d09260008cbe848f00046614245800232ea11fc0011a7d08e60008d4c846b00046744233800234b2116c0011a0108760008d068437000467f421180023362105c00119c1080e0008d0c83ff000468c41f98002345a0fbc0011a4d07ce0008ce283e3000469d41e3800234420f0c0011a7907760008d4083b3000468e41d1800233720e7c0011a91072e0008b8a8383000469441bb800235120dbc0011729066e0008d46832f00046894195800233920c9c00119f506460008cd6831f00046784187800233d20c0c0011a55058e0008d4a82c300046a1415f8002343a0adc00119ed053e0008d2e8293000457b41418bce049401984f9075904c638984c50bc61db207cc017001e03e2094c08b0956025425f8521095617642b187430e921f6c92e8f53025e16e43188633216e08c42c883ef052a1b4207ac0010c5e423c3cc84271a1502e600091c51a6502860008246811b137c53c40799e6e053a025c08d021d000603c800100960502000c0011de501e603c80011dc9012e03c804b014202de0b58042816b0b8c8b3408d84b204a42e540798282010404680b500f2000405c8bfa816b01e40ad81410afa000488480b5016e3a440278e6f1b4604c41f88ef6816f00040d18df8816b050488491f7011a07f42be8149241d01e604681fd028215f403c8149008202dc05a9108816f15f40a08079029202340fe804107e6072c0b684c902b6000407a84ab0c5e402405c87bd17be2f1c05b8ba081eb082c04640b5a3aa070203cc07901ea056c05281410002473474882bb0dee00040468141008202d40ad857d214e1c2c0af8d810c1e0b1c30d8a3e82bf0aec37b84ab07e20c2475890bf25d501e60ad808d03fa05042be80011b9237dc02083f31aae377405b87c5102e01e46fd41298ae61b7c08740b5830a05fc6bb408d81ea0004779814104ce04a404681410002429c755408d8c5e13240a081a9095612d4000808d02be3a4437b83f1016a061c2b185651346021c6ce415f81aa05020adcf71028105463f8880f25b2112411a41418002012c6474139895615948a6826481f718bc83840b5884e45cc05a40b78c1e423205ac2bb267d02ce27e80d51ee202cc74d8dd90b9229ac2b28173074902ce27e828f031638440a68dce810f0664593821c809702d402580b3016e042c07d80868267456c08240fb896203c41a18316810f46a4107851102164ad409a847b010e437401d80f1210a0b6c17982ae816f02dc0008eaa81670004059404b809600046cf40b7816e000407d8e3a8263000475741058ac64a0a05ac0b50209012e05b804b0253000471d411f89fa42343fb8170823b12cc2d0409f94621162025c0b501f60414000804b08f63aaa025c00101ea027c755862f23521824107903f096203c406580010142045c025831724ea4b4c748409f80023bdc00084af1d5e027c2fb8f2b00022d6c078803f210a083c27891a90c1240fc06580a1022e0b6c737804b20360e84749409fa07e03c406580a1013d044622d89be820b00045fc40fb815203d60008ef08187063406140ed88e2065a06fcf890c0d03762b3815681b712b404584272056424a061c0c3049d033e0bf80cf05ca40b206cc4ad231d02ce05b8e3a80973ccc12490b0808b)) (q (ReplayFast.packedGroup 6 0xb7c2be84c50176098c05180b304de0af4915817703a60a4a059c1ab083e0b3c18a8fef02764d22051c2030bb212b4045857d0a2a092c0c484f9024e461c43f8927045e2182043c4c50ac618bc05d80db008b02a4132404185de07042388196801b00347ba800d096a3db40dd800d000e0ae415784fd003600ac2be81810a2a049c2388041056604fc9784041800e15f4000815f010e03540c2400d8376001c00d80451d3601040d48199055e095485382b9001a0a3a020c1bb000e028c02082ae814706ec8538007057213f4159801b0246032c2be8181027e14542f380f309be25f2022c007036a06bc0d182af04aa060400382b30afa033c02282b88143010412b40999ed2095a046c0bb0035021e2b181d680d302345ba401f8ac6131431784af0116109c018801f25f6122c3a687bd012a18fc221401b8036303a033c4cf1e86006416e80b1003a406c965401b836e422404380a100d2019c051801b01662af455d8bf304be0af4017812917f5006e00d8b87036e060c13b8189177e2afc04c8ba68147019c05980a30306063413b8189177e02a45f28abf17b6067c5d340b380ce006c5c340a380d2158c2558067036e022c768862d157e2fcc08c925d177e1fc40688c1880d3019c0348c0a80cf01a4603801b1706028c5f7808b010e02842b184ab0c5e06dc26780cd0ffe02cc2348bf90bb204bc89a80668167021c25880a102e2304a051cbe5003600cc5c14087836e0b746088069180e2fe460981b701461c545f7871300d212cc267833b010e3cb402f800f04c214842988be516da19c426f8a9b1fd229e42ad813f1311028e0db87151e5a017c60884b300d206dc267833b0bee14c46038c1317f22dd45f740798e2613142678063108e1c540e482d702fe207c07d4069836e021c844806900662f92034c08700022efc26682dd016207a40b48bb103923d0c00784af003612c409580df004e02842b280690bae137c2e09057089a40a427890b1258e26543f8837900f101a600d8001177e1334258812b01be009c050808705ba02c40f481691e86003c84480f10f5201a460986ef0bd227843828fc50d3a062a034c0df05ba02c40f48f430032003c00b80e9030e00040df81c3058a406c156849f04b20ee41de821304fe403c07f82a11efd009e25884cd05ba02c40f48f43001e42240788187000217c40349025004e08548978451037a198c15882c50191021e00d8b82809f130409c4033954e0432014c4cf1a9e3d0a00ec4cf021d006e4bd8166801b11c40c0400195fa0004006903f036d00360008afd001a00740b38256801b13342fa802909c211a4006857d15fa0644063803304ae06a48ea85150e16013c003819b0302006c5478e9a809f06a412380b303f100ce01484cd0bea13842348afd05dd00a657e84b1096a095c0b080a9032d007616c80a917c90006019800d15fa07f40008257096a06a4043801d009e095200ec57d003a001c0c2816303023a6c15786f3014500762be81cf04660a6412384ab05ca0bac00e4001806617d4266800d15fa009401484b109c211d4063800101ca073c11982990472179406940e582c200948f4821c80532bf40148025001a00cc10d82b923d207e2019cafd01aa095c07280290065039657e8161099a17d425884e108ea2bf406a8257001a12b420f839500d60394141817703361bbc0dd80eb02da007407b827481d71594256808b211e07043f890ca81cb0a0c01284ad0aca05dc0cd804b21960702025c08b0fe21fec072874d24e100ce57e8196805302a40b0401d8aca03aa006c1f3029200cc078800d029217d425984cd0ad2012c57e832f003a00a40d980a9036207fa006c5f5096613342b4804b001a2bf41718181065e00741578029057206740d984fb04aa07bc07682d924fa082a0d8c24b01c6086a019cafd0065052626684b30ad2043c31685f500962bf411c81cf02920cbc00e820704ae06c4014420b8a5e009c1a08718840f2bf4123814b053206cc01441f395fa093a0f7c6570739062e26d845108f9028e2f280a2830b3a6c164818503160acc0d482ae83bb12b41a741d78bb209f20e5c0bb04ad06462658ffe82cf0b6400382ca8237018c4239069254a046c0b340fda11211f207cc429097e461a057c41d099e06ac6fe8311047a03f407c8f65015e35c4983418f899e40820c3c1ef255905fe2de85bf0ac2147c1a98e1c82f3124c76840df8e3207bc06f4173899e495a0b8c5630956423c0a8400984ea08b41618009053505b613981810152407c101415382da17642678153029d05b626784cd02a607720afc00703c1054e26685db099e17940fb41118e2604420a0cc9f191e093464240e58326423c0c740e183f20bb488c40df880202c205bc21b1d320a5474890f7045900ce0fe8042800f01040038033214e092a019c00704ce00cc0fe8039095615f405b8045239a0a4c0a08202816f002400390a704350026019803904ce001c0bf82bb0612429c0ff90bf1099001e0208267006600e4003860f0012072c1f8820704e24734144400984ce00cc01c84ab016e473406f812309fa0fc40048e9e81bf010412440b784ce183c0208033007202dc0b68565040e45ec12240b78082099c019803909560a9409184fd00120b6a022c0410ba60fca019d0a7008a00cc02082a28067) (ReplayFast.packedGroup 6 0x329202cc003099e03a425980850c06069457f8005238a006c02d85df00ba329c03b871300b20d5c23e81131909016600191c500b1017600191c5003647fc281405b834a001400191c500363af48ff8c9e80b301e4935405380062bfc0d291c50036323c05d8e3a80a302ec719404b8006471400d8ea123fe320a022c00300be07940564043898a1294099901080834224001403f98f213d4647403b8006133c17081e7016100e605d8e26806b02ec7144031804a0daa017d15d000500b640092b11e05007e00184b5003d008e167841b061e3b847d583dc804325ec001401fa02616cc04e4009801e0bea003c00700060024000800d003e049c6b4401f801a007c0008e42803f0004006801f09f235a200fc003001a00043b48091037e3714831806b027e257428a83ed24be3f344b2895f0a7e03643fa837b1ad1001e0488006801b000c005d1c5011900268e2801a800f000c000903705161eea002d1590007000c0038009000a401c01040098142000a003c003000a02640cb8005000e01ac00180c700ba0762003c04100350016127800301420704006800502c202a40cb8005000639fc09a803b000215f4258847b041e042c92c80810d0640d4334828c800b05840ca8005001a46a4304820f09e2060c0dd80b5033500160b08005000e098c04682190005001e0b0800500061d0410c801a800b001413184ad04de00bc15e8183012a1d2c40b80e0800b13d40ca81830f820292001c003010e001400480b8800b000c0438005038205840cb80030002092400580070336179408f82ed0c1e065401a926f03b1002e0b086ef033500161248161000e00148d48609041e13c40018001029e099405a8232800b000c000847b001246a40ca8053000a096c79e4005824a11ec001806509621334107803f000e497c07880090cc246a4310807f021e18b4350851709d2014c03081610c12482c02c805b000a002c0fd8256801703c40008091107e071c0df82b724420d2c0f580c4800b000c000910904ae20fc15b820d02de0142001c009003e000c0a384370016008c12b802d006212d401c801b000a3dc48ea804305da487c84680b70f863d4c82481e1029a056a021c4371ee24754176908d0f863d4c82482970182078201cc06b001900c6003800c805b008c04d82568047002c00682490006002c00f8009028e062401884a5086e07c42b185d9216e44e407787f5056e18243ad8f6b05d9002e004824e8007002412781f1007205842b1800d041e002400f91a90d42145c274867900fa4964310806109e200fc2558003048e0a6c2908007216e1fec3a6800b04ae022c0169139024203e402582b7053218b412091ef244241bc011400b848e00341079109059a3dc416080830532064c37b834c800f05940c4910904ad000e255801f0bb2158c006820f001246a4350851709d2139c03e800704ae022c0018165031205dc13a82a5019a05743ff81c9025d000e0038257011618bc26284ab0ac600341078009003e46a435085170cf213c403e90b7230e03e43fa8003001609d43ad804b020e045c0e84039803e078c125856303f20034262804504ae022c2568189227243c43f882b9057a010c07a401f8012093c0fb8039003e0912022c0070571010e937826e803f080c119818109fa001c12b8189003d00e60fb800904a200e4006807d04e500e601c84f1085212c4004825104660914006847b0302158c255800704ae022c0c492fb0fe216342eb815309c100e6004820f001a0942004c1bb001205ac12b40098012027c01c807d004100e601c81bb02d6011201cc1d90012027c1079259049207040dd84c1013e15f404482570086057c01c916b0bc214842dd82548113027c0f8852101120654004820f013e0494051859b0155028e0bd81bb0112027c4af8347131e066c10489b9200207c4098870f050502260dd81610192002406191a90c12022412b809f0c5e028c12492d30439028e23d85f70f4e408c10792590366080405140c98012408c0ec40c380120224022c02104ad00260cb80090afa030c0648459008a11ac0ec40c981960324022c0450301032e0648741003649f40ca40c98afa030e02181ba80130024124409b855e001c1234009832e027c2be8009003606ec04d80bb04ae00e40af837d034a095204dc1bb003615f40e5803903010026035819703fa027c061825701361de40b58009039e08fc0dc82528187065c0bd80c2818f1afc0f640c380d605840f686bf09f607643e0926f014902ae0bd84b3037605840f8819b0bc604c438980e3050608740d3933b1f7e278a04fc0872572065c055809f04ad02ae00080ab0566001c11a40ab813e095c043916b02d647042348233039e091c10b8290814707040f88b750335008600d800d0376028c05d824f032a408c01040a3803602ec043800d037606540ec824f02c212bc045862f0bee12cc0f881c103360374290846f0e26177c141851d2326135c19d92591531021e000800d0376006c0ca80bb05f9008602082fc801b0084006801b03e2000412b80bb032900860dd8161001a095c00d80870382022c3178563095a055c2ec84b1098a066c38981d908ea00841558150810f021c262856304061764051874b0e861d243fe87db1ea607fc37787130155028e2b1802504061764061821b0c5e))) (q (q (ReplayFast.packedGroup 6 0x127c033400d800612c40218001002a12bc8e2801b004a022c00e862d1dbe00cc00682bf007a03740ba80131e2100f600a80051c2a052c6ae400d800600540458005238a006c0068dd8806717dc20f81b320ee002a013c003000e17dc00084b1099e0cec021835701e200fc00282dd1e86019c31b80b10032017c24f8f7b001641cc1c682ad004e0adc0198e9f1d322dd47474033800612c4033849f0c5e010c8e2801b002a00940028033060a1dc437486f1023a2d4c01c4033800600548e2801b014a00cc3a58743102e1f24782919d1e2100ce00a84af000a01b487c8d5a804f000c3178015238a006c01280051d220afc91987710de23bd2005c003238a107c36d8ff2800f002c0038e3a801b037474c40078006001c005800d008603c425884cf000a471416e8f4300ce02c4007801900be009c1ab805b1cbe07d40278103068649d43668033007239ec82b40398a16025a019c015012200142fc8e531c92070c6df8110804f000c00684b100ce18dc2678007001600fc06f80270066394a01ad099257a00f484a40338c5e00146e28043002a12bc0458e351c8610a426080d6804f000c00a8091004d001e001800500163714006804301e212c42678015007e12bc048808b238a006c71e8e3700ce18b431b863501ba393472b80df004e2c7c25884af000e391c84c90cb212a1fe430480a6801b000c00a803f238a006c0068033008200d401c8392806b000c00a91c5006a006a01cc003002a12bc8e2801b0116001405d8dc51c4a00e42b287f1211e38ba01cc015000a37148658e268067000c8448003002a471400d91ff00a60142006c003099e00fc00a8005238a12cc006810d08d2138408d8032801b000c00a8005238a006c3c88003002a471400d8039000600fc8e28045001a03f48e0400d800600548e2801b012202ec0064045808a000c8e2801b002a02ec71740458006159c00a84af0116471400d862f01ba002c71280591c61010e1f68002807f000c844803f0086000478640438016393a01fcef11e2a3b7400191c5003600fc2b3821f1e2d00fe0018015000a471400d8df71bde133c01f83571c0e02ec6e280650e3a384402e8e12807f000c00291c5003600540008790805717dc010c1ad23b9007e75e8ec51d9208c475a400b8006002c00ac00312f632940018045002a018c01083ed000200148e2801b194e0504625401580060b74001804500ca03c400084cf01d2471479687150162005c007805f039201a400f802b05e63cbc63c8add002a438478c840f0c3602944da8c9f057631c405f804302ca06cc6548c970dde00fa021c23d07ba137c2fb8397050e09e4537401f8006133c058804500ca03c407484210446438400f8adc8057000c17c82b712f6005600180690e2a0114015823d02ca010c7f98c71195201140008c79094e1bc4653862f002a01ac4074043800601140008c79099e02c40e48ca9192e1bbc64f803f8086329a015c003238a006c022800118f200ac2fb82871952325c3778c9f007e1042034c003099e02c438a8f2d008a0004032871d01e203a48e282290442089c00f8add21c20dd46a78287204232a404992ab193d019600184cf079d00a60148002809f000c267800502123cb2022c021000a01bc031804518f2109c2538ca70c5e13143898c5d1896178c047813c808b000c022804f0966133c034833b004247141ab806480c700846544045800601bc034804f096603c401084cf01d2001403183ed108e1c54952829d00b60b5c9488f1b0c46180c00e8561008a31446568c7d011e18bc2628427094e194a022c003009e12cc26780e900d20014031829d108e03c402d92a525223c6c301801d20d2137c3668e210e2a0edc022806f0676008403885df0bc6315a038c00320d20fb425991c500f20ad477985970b5501be0108069193d01ae002806a80cb327c6538ca900ca323a035cc9f18964a8c64240698006133c0c3804f0ad212cc1028021004e000c02780292381013e00190890042325c0108ca9000a31746538c4b190a18bc0478429009d016e19a912c80b3000c317806309a61c4c2ef8654808b011400140538006471403d801a808b0bc438a403b938e01bc4b1403182b201bc0388956805f17642b18030801b000c8e2801b1c9638ac8ff8c5a800b00bc0228ef5000a01147768003000a00342fc804500761c748e2801b1c763bcc7788ee50bd61c4c3778aa501761c2c8e68c8e808b000c006803b000a1c742678045238a014c020835700b20cdc32e86670d621c1401785f9028a16ac0308b690bbe0ad40ed842280b3000c267804501d203c401d834b000a01041ab8053001a1c748e2897b05ba3d0c0588017001e00640ea91e5097a17e4385805900b601ac0348155055a0bd415a81010bd6177c720406b8006133c7a1801905ba3cac2bb807280d3000c07884cf08fa136c814838a80b705f40e382e680b3006c4138f5924be00dc0c5905702fa071c32589c1138614d44e240538006014c4bd8ca880a7000c8e2801b017600bc729400d80a60694654800315fe003472940538006014c26781a515fe00ec002871d238a006c02c83ed06ae016c12e806580060fb400d805d1c6a02ec642405d8e2611bc290806880b7329c05d8e5080b3000c02981a515fe00ec002871d238a006c02c8e4f0176) (ReplayFast.packedGroup 5 0x348708091238a006c0e2800f00620a8430d90a50076104c186802d105200ba007c0090051002e001800701e2133c0748065007e000400a80a90012003487084af238a006c0128005001600ac05790a500ae02543a48f53003d00360018015095e022c00291c500362d0c5a28b4b160e0da431780dc8017000c0bc8009007e005400380a9001a0c4c005400d80060004267833b00ca03c407491c50036438435b8b43168a2d2c1b4805d1699002e0238421054202f41bb8f59025a004401b40098006133c003806501e2000402183570012002c0748dfd0006012425884cf1e86019c31b8635002e127c01a400b8006001c2588009206a01240058001099e0cec074803f238a006c00a8025000a0cdc32e86670cd62d6402a857b003a18b416e8f430162005c00c800d0552003c009838d055a0adc17a8021220a05943b88a6b16c500860008015012200141108021056a0b9c2ef81a08043000c19b81de8027422c001400f800608ac1128229201e4412006c0030012002c00380b320e50026001800b099e009c006806100123d0a006c003001a009c0058007000212c4267833b0086005401f84af011600148e2801b002618bc0078f110042425c0194021800a005404882f71e223b640108d98801f175c0008015095e003c01e8038801f000c31785d7099e010c1ab84b1002a024400291c500361c4c02e80e71daa0e4411886550ff2003c40b92d90c121be2006c00b000e000401f80150122001435a8b5900820032013c0030016133c003800100860d5c03280f101d2471401390e10d9a0d2403081430b562d62013c4b10016001c0218001007e00540488005066e004c01386b500833bb402280411dc901160218ece808318bc00a84af011649743f882311de9009e3178001002a12bc0138f110072179401ec6ef000600148e2801b1c0a01d46d7403980023bf2013c003099e0cec1ab8015011600148e2801b004e3b545ba803381ba380a013c003002a02440458005238a006c84b80e71b26008600191c5003600540459097000a07746f640138006002c00384b10086000401f8015012200148e2801b039a00340098df11dae3b6c0ee8d96802700542578003099e00148e2801b05ba019c058862d0392004c7048eff04f636ca009c003002a022c00291c50036425c06e8e00801b000c0058007000200fc00a80051bf23bbc77d8da31dd2159c2ed86ef0232045415e8e6e8017000c00384b100ca03c426780e90bee009c0068b5b21c20cd40108f4300ce18dc01c800b001e127c7988fc10b41003600180070bee12c400680131ef500360018027000e12c401f800d0027)) (q (ReplayFast.packedGroup 4 0x1400a80a91bce18bc6ee800f095e022c8e2801b02ae376c02c8de88003000c01f80070012002c00780f1099e03a40328001002a02a400690e1026e12bc04591c50036159c0098d811b1618bc06e8d7f00b23632009c003007e001c004800b001e03c426780e900ca000400a80a9001a43841b884210006005405484af05ba046480780b1214a201a007c00301e2133c074806500020054054800d21c204dc009400b8006002401f8015000e02a4000800b001e004e7608d852112000c3178001000a00540548de11d5212bc04891c5009610a426080131d6611f40c740138006005404591c5003615948a78606801f000c0038009238a003c008c0fd031d003e001800b000e03c426780e900ca00fc00080150152002400690e10842003c11d81c9000600fc00a800701520024002840d2112002401f8015000e02a4257800500221fc43e480130c5e3ad426287db020a40246f440138006471400d8ef3233a3a92008c009007e005400380a90002007a007c0030022001c267800f044a4282007c003001e001c0008173007e0054054800b0012001420680f1099e03a4032800d21c2108404891c50036008c018804d0c360dcc1c3803b06ae104c186864b060e0ba2008c003007e005400380a900160024002840d01e2133c07480650002) (ReplayFast.packedGroup 1 0x600fc00a8005238a001c05480090016003c000800d0ac600446ef400d8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29894 : (runProg 6 (evenMask 217) (s29894,get4 s29894 0) p29894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h85 h88 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29894 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u8 Z779 8),Z5324,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1597 91),(R (R Z6870 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),(R Z7386 u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z189 u72 72),Z4156,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z970 91),Z5778,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1875 37),Z7003,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u57 Z2948 57),(R (R Z7564 u118 118) u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z510,Z4512,Z510,Z510⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6220 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2139,Z7119,Z2139,Z2139⟩,⟨Z3194,(R Z7836 u128 128),Z3194,Z3194⟩⟩,⟨⟨Z685,Z5026,Z685,Z685⟩,⟨Z1476,(R Z6724 u108 108),Z1476,Z1476⟩,⟨Z2339,(R Z7250 u108 108),Z2339,Z2339⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z804,Z5467,Z804,Z804⟩,⟨(R u88 Z1649 88),Z6895,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2593 u116 116) u118 118),Z7438,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨Z300,Z4244,Z300,Z300⟩,⟨(R u88 Z1026 88),Z5850,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7028 u118 118),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2980 121),Z7736,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z565,Z4584,Z565,Z565⟩,⟨Z1356,Z6358,Z1356,Z1356⟩,⟨Z2175,(R Z7143 u119 119),Z2175,Z2175⟩,Z3267⟩,⟨⟨Z704,Z5088,Z704,Z704⟩,⟨Z1511,(R Z6757 u108 108),Z1511,Z1511⟩,⟨Z2376,(R (R Z7275 u108 108) u118 118),Z2376,Z2376⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5498,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1736,Z6922,Z1736,Z1736⟩,⟨(R Z2774 u56 56),Z7474,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4344,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1116 u21 21) u24 24),Z6038,(R (R Z1116 u21 21) u24 24),(R (R Z1116 u21 21) u24 24)⟩,⟨(R u37 Z1970 37),(R Z7050 u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z3076 u52 52),(R Z7761 u119 119),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R Z614 u108 108),Z4668,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1388 91),(R Z6542 u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2230,(R Z7166 u128 128),Z2230,Z2230⟩,Z3359⟩,⟨⟨Z720,Z5148,Z720,Z720⟩,⟨Z1535,(R Z6790 u118 118),Z1535,Z1535⟩,⟨Z2412,Z7297,Z2412,Z2412⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z920,Z5729,Z920,Z920⟩,⟨Z1813,Z6949,Z1813,Z1813⟩,⟨(R u121 Z2932 121),(R Z7520 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z486,Z4428,Z486,Z486⟩,⟨(R u88 Z1182 88),(R Z6098 u128 128),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z7076,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z3143 121),(R (R (R Z7793 u52 52) u116 116) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4914,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1404 27),(R (R Z6658 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z7188,Z2276,Z2276⟩,Z3432⟩,⟨⟨Z759,Z5176,Z759,Z759⟩,⟨(R u27 Z1558 27),Z6842,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2442,Z7357,Z2442,Z2442⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u8 Z785 8),Z5388,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1627 u24 24),(R Z6875 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2541,(R Z7390 u119 119),Z2541,Z2541⟩⟩,⟨⟨(R Z193 u72 72),Z4180,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z979 91),Z5793,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),(R Z7008 u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2952 57),(R (R Z7693 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4528,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1324,(R Z6268 u108 108),Z1324,Z1324⟩,⟨Z2152,(R Z7126 u119 119),Z2152,Z2152⟩,⟨(R Z3207 u128 128),(R (R Z7840 u118 118) u119 119),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z689,Z5035,Z689,Z689⟩,⟨(R u85 Z1487 85),(R Z6730 u128 128),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2348,(R Z7254 u118 118),Z2348,Z2348⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z810,Z5474,Z810,Z810⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6902,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2644 u116 116),Z7447,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z343,Z4264,Z343,Z343⟩,⟨(R Z1039 u116 116),Z5957,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1912 37),(R (R (R Z7033 u52 52) u116 116) u128 128),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7749 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z583,Z4596,Z583,Z583⟩,⟨(R u27 Z1364 27),(R (R Z6388 u52 52) u116 116),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2207,(R (R (R Z7154 u52 52) u108 108) u116 116),Z2207,Z2207⟩,Z3274⟩,⟨⟨Z708,Z5096,Z708,Z708⟩,⟨Z1515,Z6765,Z1515,Z1515⟩,⟨Z2380,(R Z7280 u118 118),Z2380,Z2380⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5616,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1759,Z6927,Z1759,Z1759⟩,⟨Z2778,(R (R Z7479 u52 52) u116 116),Z2778,Z2778⟩⟩,⟨⟨Z455,Z4372,Z455,Z455⟩,⟨(R u85 Z1126 85),Z6048,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1974 37),Z7057,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R (R Z7765 u52 52) u116 116) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨(R u91 Z1392 91),(R (R Z6556 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2234,(R (R Z7170 u118 118) u119 119),Z2234,Z2234⟩,Z3376⟩,⟨⟨Z724,Z5154,Z724,Z724⟩,⟨Z1539,Z6800,Z1539,Z1539⟩,⟨Z2427,(R Z7313 u108 108),Z2427,Z2427⟩,Z3642⟩⟩,⟨⟨⟨Z139,Z4100,Z139,Z139⟩,⟨Z929,Z5741,Z929,Z929⟩,⟨Z1818,(R Z6958 u128 128),Z1818,Z1818⟩,⟨(R u121 Z2936 121),(R (R Z7535 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z495,Z4444,Z495,Z495⟩,⟨(R u88 Z1229 88),Z6128,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u121 Z2100 121),(R Z7080 u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3158,(R (R Z7821 u108 108) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z673,Z4931,Z673,Z673⟩,⟨(R u91 Z1424 91),(R (R Z6676 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),(R (R Z7198 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3437⟩,⟨⟨Z765,Z5191,Z765,Z765⟩,⟨(R u27 Z1565 27),(R Z6846 u119 119),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,(R Z7361 u128 128),Z2451,Z2451⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z791 8),Z5440,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R Z1631 u24 24),(R (R (R Z6879 u52 52) u116 116) u119 119),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2565 u52 52),(R (R Z7395 u118 118) u119 119),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z247,Z4200,Z247,Z247⟩,⟨Z989,Z5805,Z989,Z989⟩,⟨(R u101 Z1891 101),(R (R Z7019 u108 108) u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2956 57),(R (R (R Z7714 u52 52) u108 108) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4548,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1345,Z6296,Z1345,Z1345⟩,⟨Z2163,Z7132,Z2163,Z2163⟩,⟨Z3211,(R (R (R Z7845 u52 52) u116 116) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z694,Z5066,Z694,Z694⟩,⟨Z1501,Z6737,Z1501,Z1501⟩,⟨Z2353,Z7259,Z2353,Z2353⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z819,Z5481,Z819,Z819⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6910 u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2706 37),(R Z7452 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4284,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5988,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z7038,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7753 u108 108) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z593,Z4616,Z593,Z593⟩,⟨(R u91 Z1379 91),(R Z6508 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2221 u108 108),Z7158,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3283⟩,⟨⟨Z712,Z5128,Z712,Z712⟩,⟨Z1521,(R (R Z6775 u52 52) u116 116),Z1521,Z1521⟩,⟨Z2388,(R Z7284 u118 118),Z2388,Z2388⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z896,Z5674,Z896,Z896⟩,⟨Z1763,(R Z6931 u128 128),Z1763,Z1763⟩,⟨(R Z2827 u56 56),(R (R (R Z7484 u52 52) u116 116) u119 119),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z475,Z4388,Z475,Z475⟩,⟨(R u88 Z1133 88),Z6060,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z1995 101),(R Z7065 u118 118),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z3106 57),(R (R Z7780 u108 108) u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z643,Z4724,Z643,Z643⟩,⟨(R u27 Z1396 27),(R (R Z6588 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2238,Z7177,Z2238,Z2238⟩,Z3384⟩,⟨⟨Z739,Z5159,Z739,Z739⟩,⟨Z1546,Z6829,Z1546,Z1546⟩,⟨Z2432,Z7343,Z2432,Z2432⟩,Z3649⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4124,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z933,Z5758,Z933,Z933⟩,⟨Z1833,(R (R Z6988 u52 52) u116 116),Z1833,Z1833⟩,⟨(R u121 Z2940 121),(R (R Z7551 u108 108) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z499,Z4468,Z499,Z499⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z6154 u52 52) u116 116),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2117,Z7086,Z2117,Z2117⟩,⟨Z3173,(R (R (R (R Z7827 u52 52) u108 108) u116 116) u118 118),Z3173,Z3173⟩⟩,⟨⟨Z677,Z5012,Z677,Z677⟩,⟨(R u91 Z1428 91),(R (R (R Z6696 u52 52) u116 116) u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),(R (R Z7211 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3446⟩,⟨⟨Z771,Z5221,Z771,Z771⟩,⟨(R u91 Z1580 91),(R Z6853 u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u104 Z2463 104),(R Z7368 u119 119),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z795 8),Z5448,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u88 Z1640 88),(R (R Z6883 u119 119) u128 128),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R Z2589 u116 116) u118 118),Z7401,(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4220,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1015 u24 24) u52 52),Z5822,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u101 Z1896 101),(R Z7024 u118 118),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2976 121),(R (R Z7723 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4564,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1352,Z6328,Z1352,Z1352⟩,⟨(R Z2167 u108 108),(R Z7136 u128 128),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R (R (R Z7851 u52 52) u116 116) u119 119) u128 128),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z699,Z5078,Z699,Z699⟩,⟨Z1506,(R Z6746 u119 119),Z1506,Z1506⟩,⟨Z2367,(R Z7264 u128 128),Z2367,Z2367⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z827 u72 72),Z5493,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1726,(R Z6915 u119 119),Z1726,Z1726⟩,⟨Z2758,(R Z7460 u128 128),Z2758,Z2758⟩⟩,⟨⟨(R u8 Z358 8),Z4308,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1112,(R (R Z6016 u52 52) u116 116),Z1112,Z1112⟩,⟨(R u101 Z1938 101),Z7044,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z3052,(R Z7757 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z605,Z4640,Z605,Z605⟩,⟨(R u91 Z1383 91),(R (R Z6520 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2226,(R Z7162 u128 128),Z2226,Z2226⟩,Z3337⟩,⟨⟨Z716,Z5140,Z716,Z716⟩,⟨Z1529,Z6784,Z1529,Z1529⟩,⟨Z2403,(R (R (R Z7288 u52 52) u116 116) u119 119),Z2403,Z2403⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4068,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z911,Z5714,Z911,Z911⟩,⟨Z1791,Z6940,Z1791,Z1791⟩,⟨(R u57 Z2926 57),Z7512,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z482,Z4412,Z482,Z482⟩,⟨(R u88 (R u85 Z1175 85) 88),Z6084,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z7071,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z3136 121),(R Z7786 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z660,Z4910,Z660,Z660⟩,⟨(R u27 Z1400 27),(R (R (R Z6640 u52 52) u108 108) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2242,Z7182,Z2242,Z2242⟩,Z3413⟩,⟨⟨Z754,Z5169,Z754,Z754⟩,⟨Z1550,(R (R Z6835 u52 52) u116 116),Z1550,Z1550⟩,⟨Z2436,(R Z7351 u119 119),Z2436,Z2436⟩,Z3665⟩⟩,⟨⟨⟨Z181,Z4144,Z181,Z181⟩,⟨(R u27 Z941 27),Z5767,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 Z1851 104),(R (R Z6997 u52 52) u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2944 121),(R (R Z7557 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z506,Z4488,Z506,Z506⟩,⟨(R u88 (R Z1248 u72 72) 88),Z6194,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2130,(R (R Z7091 u52 52) u116 116),Z2130,Z2130⟩,⟨Z3180,(R (R (R Z7831 u108 108) u118 118) u128 128),Z3180,Z3180⟩⟩,⟨⟨Z681,Z5020,Z681,Z681⟩,⟨Z1447,Z6716,Z1447,Z1447⟩,⟨(R u101 Z2322 101),Z7242,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3470⟩,⟨⟨Z775,Z5285,Z775,Z775⟩,⟨(R u91 Z1590 91),(R (R (R Z6865 u52 52) u108 108) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z7381 u108 108) u119 119),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,Z5326,Z780,Z780⟩,⟨(R u91 Z1598 91),(R Z6872 u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),(R Z7387 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z190 u72 72),Z4160,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z971 91),Z5787,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1876 37),Z7004,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u57 Z2949 57),Z7688,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z511,Z4516,Z511,Z511⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6252,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2143,(R Z7121 u108 108),Z2143,Z2143⟩,⟨Z3203,(R (R (R Z7837 u52 52) u116 116) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z686,Z5027,Z686,Z686⟩,⟨(R u85 Z1481 85),(R (R Z6727 u52 52) u116 116),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2341,Z7251,Z2341,Z2341⟩,Z3512⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z806,Z5470,Z806,Z806⟩,⟨(R Z1655 u128 128),(R (R Z6897 u52 52) u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2594,(R (R Z7440 u52 52) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u8 Z308 8),Z4248,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u88 Z1027 88),Z5851,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1905,(R Z7030 u128 128),Z1905,Z1905⟩,⟨(R u121 Z2981 121),(R (R Z7737 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z576,Z4588,Z576,Z576⟩,⟨Z1357,Z6362,Z1357,Z1357⟩,⟨Z2193,(R Z7144 u128 128),Z2193,Z2193⟩,Z3268⟩,⟨⟨Z705,Z5092,Z705,Z705⟩,⟨Z1512,(R (R Z6760 u52 52) u116 116),Z1512,Z1512⟩,⟨Z2377,(R (R Z7276 u108 108) u119 119),Z2377,Z2377⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z866 65),Z5529,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1737,Z6923,Z1737,Z1737⟩,⟨(R Z2775 u56 56),(R (R Z7475 u52 52) u116 116),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4348,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z6040,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u37 Z1971 37),(R Z7051 u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z3077 u52 52),(R Z7762 u128 128),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z615 u108 108),Z4672,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1389 91),(R Z6544 u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2231,(R (R (R Z7167 u52 52) u116 116) u118 118),Z2231,Z2231⟩,Z3372⟩,⟨⟨Z721,Z5149,Z721,Z721⟩,⟨Z1536,Z6795,Z1536,Z1536⟩,⟨Z2414,Z7301,Z2414,Z2414⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,Z5735,Z922,Z922⟩,⟨Z1814,(R Z6952 u108 108),Z1814,Z1814⟩,⟨(R u121 Z2933 121),Z7525,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z488,Z4432,Z488,Z488⟩,⟨(R u85 Z1186 85),(R Z6100 u128 128),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2067 57),Z7077,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3144 121),(R Z7818 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4915,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1421 91),(R (R Z6660 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z7191,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3433⟩,⟨⟨Z760,Z5177,Z760,Z760⟩,⟨(R u27 Z1559 27),Z6843,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2445,(R (R Z7358 u52 52) u116 116),Z2445,Z2445⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u8 Z786 8),Z5401,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R Z1628 u24 24),(R Z6876 u119 119),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2548,(R (R (R Z7392 u52 52) u116 116) u118 118),Z2548,Z2548⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4184,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z980 91),Z5796,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1888 37),(R Z7016 u108 108),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u57 Z2953 57),(R Z7695 u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4532,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1329,Z6272,Z1329,Z1329⟩,⟨Z2160,Z7128,Z2160,Z2160⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z7841 u118 118) u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z690,Z5039,Z690,Z690⟩,⟨(R u85 Z1493 85),Z6731,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2350,(R Z7255 u119 119),Z2350,Z2350⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z813,Z5475,Z813,Z813⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6906,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2646 u119 119),Z7448,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4272,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z5959,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1913 37),(R (R Z7035 u118 118) u128 128),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7750 u52 52) u108 108) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z588,Z4600,Z588,Z588⟩,⟨(R u27 Z1372 27),(R Z6390 u118 118),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2217 u108 108),(R (R Z7155 u108 108) u118 118),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3276⟩,⟨⟨Z709,Z5099,Z709,Z709⟩,⟨Z1516,(R Z6772 u108 108),Z1516,Z1516⟩,⟨Z2381,(R Z7281 u119 119),Z2381,Z2381⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z5630,Z883,Z883⟩,⟨Z1760,(R (R Z6928 u52 52) u116 116),Z1760,Z1760⟩,⟨(R Z2779 u56 56),(R Z7480 u118 118),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z459,Z4376,Z459,Z459⟩,⟨(R u85 Z1127 85),Z6057,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7058,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7766 u118 118) u119 119),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z621,Z4692,Z621,Z621⟩,⟨(R u91 Z1393 91),(R Z6564 u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2235,(R (R Z7171 u118 118) u128 128),Z2235,Z2235⟩,Z3378⟩,⟨⟨Z726,Z5155,Z726,Z726⟩,⟨Z1543,Z6801,Z1543,Z1543⟩,⟨Z2429,Z7315,Z2429,Z2429⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,⟨Z930,Z5753,Z930,Z930⟩,⟨Z1820,Z6982,Z1820,Z1820⟩,⟨(R u121 Z2937 121),(R Z7536 u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z496,Z4448,Z496,Z496⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6132,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u121 Z2102 121),(R Z7081 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3160,(R (R Z7822 u108 108) u128 128),Z3160,Z3160⟩⟩,⟨⟨Z674,Z4957,Z674,Z674⟩,⟨(R u91 Z1425 91),(R (R (R Z6690 u52 52) u116 116) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),(R Z7200 u119 119),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3441⟩,⟨⟨Z766,Z5192,Z766,Z766⟩,⟨(R u27 Z1566 27),(R Z6847 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2454,Z7365,Z2454,Z2454⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z792 8),Z5442,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1632 u24 24),(R (R (R Z6880 u52 52) u116 116) u128 128),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2577,(R (R Z7396 u118 118) u128 128),Z2577,Z2577⟩⟩,⟨⟨(R u8 Z261 8),Z4204,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R Z1011 u24 24) u52 52),Z5818,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1892 101),(R (R Z7021 u108 108) u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2973 121),(R (R Z7716 u108 108) u119 119),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4552,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1347,Z6308,Z1347,Z1347⟩,⟨(R Z2164 u108 108),(R (R Z7133 u52 52) u116 116),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z3219,(R (R Z7848 u119 119) u128 128),Z3219,Z3219⟩⟩,⟨⟨Z695,Z5067,Z695,Z695⟩,⟨Z1502,Z6738,Z1502,Z1502⟩,⟨Z2354,(R (R Z7261 u52 52) u116 116),Z2354,Z2354⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z822,Z5487,Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6911,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),(R Z7454 u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z352 u69 69),Z4288,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6008,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z7039,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7754,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z596,Z4620,Z596,Z596⟩,⟨(R u91 Z1380 91),Z6510,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2222,(R (R Z7159 u52 52) u116 116),Z2222,Z2222⟩,(R Z3285 u56 56)⟩,⟨⟨Z713,Z5129,Z713,Z713⟩,⟨Z1524,(R Z6776 u118 118),Z1524,Z1524⟩,⟨Z2389,(R Z7285 u119 119),Z2389,Z2389⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3891,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z898,Z5696,Z898,Z898⟩,⟨Z1765,Z6935,Z1765,Z1765⟩,⟨(R Z2829 u56 56),(R (R (R Z7485 u52 52) u116 116) u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z478,Z4392,Z478,Z478⟩,⟨(R u88 Z1135 88),Z6064,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u101 Z1997 101),(R Z7066 u119 119),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z3112 57),(R (R Z7781 u108 108) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z644,Z4728,Z644,Z644⟩,⟨(R u27 Z1397 27),(R Z6600 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2239,Z7178,Z2239,Z2239⟩,Z3394⟩,⟨⟨Z751,Z5162,Z751,Z751⟩,⟨Z1547,Z6830,Z1547,Z1547⟩,⟨Z2433,(R Z7346 u108 108),Z2433,Z2433⟩,Z3654⟩⟩,⟨⟨⟨Z165,Z4128,Z165,Z165⟩,⟨Z934,Z5760,Z934,Z934⟩,⟨(R (R Z1844 u40 40) u52 52),Z6992,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2941 121),(R (R Z7553 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z500,Z4472,Z500,Z500⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z6156 u52 52) u116 116),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2118,(R Z7088 u108 108),Z2118,Z2118⟩,⟨Z3174,(R (R (R (R Z7828 u52 52) u108 108) u116 116) u119 119),Z3174,Z3174⟩⟩,⟨⟨Z678,Z5013,Z678,Z678⟩,⟨(R u91 Z1429 91),(R (R (R Z6698 u52 52) u116 116) u128 128),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),(R Z7213 u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3449⟩,⟨⟨Z772,Z5271,Z772,Z772⟩,⟨(R u91 Z1584 91),(R Z6854 u119 119),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2465,(R Z7369 u128 128),Z2465,Z2465⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z796,Z5458,Z796,Z796⟩,⟨(R u88 Z1643 88),Z6885,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2590 u116 116) u118 118),Z7405,(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4224,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u88 Z1016 88),Z5836,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1898 101),(R Z7025 u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2977 121),(R (R (R Z7727 u52 52) u116 116) u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4568,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1353,(R (R Z6334 u52 52) u116 116),Z1353,Z1353⟩,⟨Z2168,(R Z7138 u108 108),Z2168,Z2168⟩,(R Z3260 u128 128)⟩,⟨⟨Z700,Z5079,Z700,Z700⟩,⟨Z1507,Z6749,Z1507,Z1507⟩,⟨Z2368,(R Z7272 u108 108),Z2368,Z2368⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z828 u72 72),Z5494,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1733,(R Z6916 u128 128),Z1733,Z1733⟩,⟨Z2760,(R (R (R Z7470 u52 52) u108 108) u116 116),Z2760,Z2760⟩⟩,⟨⟨(R u8 Z364 8),Z4312,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1113,(R Z6021 u119 119),Z1113,Z1113⟩,⟨(R u101 Z1940 101),(R Z7046 u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z3073 u52 52),(R Z7758 u128 128),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z608,Z4644,Z608,Z608⟩,⟨(R u91 Z1384 91),(R Z6526 u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2227,(R (R Z7163 u52 52) u116 116),Z2227,Z2227⟩,Z3339⟩,⟨⟨Z717,Z5142,Z717,Z717⟩,⟨Z1531,(R Z6786 u108 108),Z1531,Z1531⟩,⟨Z2404,(R (R (R Z7289 u52 52) u116 116) u128 128),Z2404,Z2404⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z913,Z5716,Z913,Z913⟩,⟨Z1799,Z6941,Z1799,Z1799⟩,⟨(R u57 Z2929 57),Z7513,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z483,Z4416,Z483,Z483⟩,⟨(R u88 (R u85 Z1176 85) 88),(R (R Z6086 u52 52) u116 116),(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z7072,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z3137 121),(R Z7789 u119 119),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4911,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1401 27),(R (R Z6648 u108 108) u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2243,(R (R Z7184 u52 52) u116 116),Z2243,Z2243⟩,Z3415⟩,⟨⟨Z755,Z5171,Z755,Z755⟩,⟨Z1551,(R Z6837 u119 119),Z1551,Z1551⟩,⟨Z2438,Z7353,Z2438,Z2438⟩,Z3666⟩⟩,⟨⟨⟨Z182,Z4148,Z182,Z182⟩,⟨(R u27 Z945 27),Z5771,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 Z1857 104),(R Z6998 u118 118),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2945 121),(R (R (R Z7561 u52 52) u116 116) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z507,Z4492,Z507,Z507⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6196,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2132,(R Z7093 u119 119),Z2132,Z2132⟩,⟨Z3181,(R (R (R Z7832 u108 108) u119 119) u128 128),Z3181,Z3181⟩⟩,⟨⟨Z682,Z5021,Z682,Z682⟩,⟨(R Z1469 u21 21),Z6717,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2325,(R (R Z7244 u52 52) u116 116),Z2325,Z2325⟩,Z3489⟩,⟨⟨Z776,Z5291,Z776,Z776⟩,⟨(R u91 Z1591 91),(R (R Z6867 u108 108) u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),(R (R Z7382 u108 108) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z783,Z5381,Z783,Z783⟩,⟨Z1606,(R Z6873 u128 128),Z1606,Z1606⟩,⟨(R u121 Z2529 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z191,Z4164,Z191,Z191⟩,⟨(R u91 Z973 91),Z5788,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1878 37),(R (R Z7005 u52 52) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2950 57),(R Z7690 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6254,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2148,Z7122,Z2148,Z2148⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R (R Z7838 u52 52) u116 116) u119 119),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z687,Z5029,Z687,Z687⟩,⟨(R u85 Z1482 85),(R Z6728 u118 118),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2342,Z7252,Z2342,Z2342⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z807,Z5471,Z807,Z807⟩,⟨Z1659,(R Z6900 u128 128),Z1659,Z1659⟩,⟨(R (R Z2641 u116 116) u119 119),Z7444,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨(R u8 Z309 8),Z4252,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1029,Z5852,Z1029,Z1029⟩,⟨(R u37 Z1910 37),(R (R (R Z7031 u52 52) u116 116) u118 118),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u121 Z2982 121),(R Z7739 u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z578,Z4592,Z578,Z578⟩,⟨Z1358,Z6364,Z1358,Z1358⟩,⟨Z2194,(R Z7152 u108 108),Z2194,Z2194⟩,Z3270⟩,⟨⟨Z706,Z5093,Z706,Z706⟩,⟨Z1513,(R Z6761 u118 118),Z1513,Z1513⟩,⟨Z2378,(R (R Z7277 u108 108) u128 128),Z2378,Z2378⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5550,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1750,(R Z6925 u108 108),Z1750,Z1750⟩,⟨(R Z2776 u56 56),(R Z7476 u118 118),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4360,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z6044,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u37 Z1972 37),(R Z7052 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z7763 u52 52) u116 116) u118 118),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z616 u108 108),Z4676,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1390 91),Z6552,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2232,(R (R (R Z7168 u52 52) u116 116) u119 119),Z2232,Z2232⟩,Z3373⟩,⟨⟨Z722,Z5150,Z722,Z722⟩,⟨Z1537,Z6796,Z1537,Z1537⟩,⟨Z2415,(R (R Z7303 u52 52) u116 116),Z2415,Z2415⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,Z5736,Z924,Z924⟩,⟨Z1815,Z6953,Z1815,Z1815⟩,⟨(R u121 Z2934 121),(R (R Z7527 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z489,Z4436,Z489,Z489⟩,⟨(R u85 Z1188 85),Z6114,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2093 121),(R (R Z7078 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3150 121),(R (R (R Z7819 u52 52) u108 108) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z671,Z4918,Z671,Z671⟩,⟨(R u91 Z1422 91),(R Z6664 u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),Z7192,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3434⟩,⟨⟨Z761,Z5181,Z761,Z761⟩,⟨(R u27 Z1560 27),(R (R Z6844 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2447,(R Z7359 u118 118),Z2447,Z2447⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,Z5425,Z787,Z787⟩,⟨Z1629,(R Z6877 u128 128),Z1629,Z1629⟩,⟨Z2551,(R (R (R Z7393 u52 52) u116 116) u119 119),Z2551,Z2551⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4188,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z982 91),Z5799,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R Z7017 u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2954 57),(R Z7696 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4536,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1330,(R (R Z6280 u52 52) u116 116),Z1330,Z1330⟩,⟨Z2161,(R Z7130 u108 108),Z2161,Z2161⟩,⟨(R Z3209 u118 118),(R (R (R Z7843 u52 52) u116 116) u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z691,Z5064,Z691,Z691⟩,⟨Z1496,Z6732,Z1496,Z1496⟩,⟨Z2351,(R Z7256 u128 128),Z2351,Z2351⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z815,Z5478,Z815,Z815⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6907,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2700,(R (R Z7449 u52 52) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4276,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5969,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1914 37),(R (R Z7036 u119 119) u128 128),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7751 u108 108) u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z590,Z4604,Z590,Z590⟩,⟨(R u27 Z1377 27),Z6493,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2219 u108 108),(R (R Z7156 u108 108) u119 119),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3277⟩,⟨⟨Z710,Z5100,Z710,Z710⟩,⟨Z1517,Z6773,Z1517,Z1517⟩,⟨Z2382,(R Z7282 u128 128),Z2382,Z2382⟩,Z3604⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨Z887,Z5641,Z887,Z887⟩,⟨Z1761,(R Z6929 u118 118),Z1761,Z1761⟩,⟨Z2817,(R Z7481 u119 119),Z2817,Z2817⟩⟩,⟨⟨Z471,Z4380,Z471,Z471⟩,⟨(R u85 Z1129 85),Z6058,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7062,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R Z7767 u118 118) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z640,Z4700,Z640,Z640⟩,⟨Z1394,(R Z6568 u128 128),Z1394,Z1394⟩,⟨Z2236,(R (R Z7172 u119 119) u128 128),Z2236,Z2236⟩,Z3380⟩,⟨⟨Z728,Z5156,Z728,Z728⟩,⟨Z1544,(R (R Z6802 u52 52) u116 116),Z1544,Z1544⟩,⟨Z2430,(R (R Z7316 u52 52) u116 116),Z2430,Z2430⟩,Z3645⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4116,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z931,Z5754,Z931,Z931⟩,⟨Z1822,Z6983,Z1822,Z1822⟩,⟨(R u121 Z2938 121),(R (R (R Z7548 u52 52) u108 108) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z497,Z4460,Z497,Z497⟩,⟨(R u88 Z1232 88),Z6148,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2106 121),Z7084,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3166,(R (R (R Z7823 u52 52) u108 108) u116 116),Z3166,Z3166⟩⟩,⟨⟨Z675,Z4960,Z675,Z675⟩,⟨(R u91 Z1426 91),(R (R (R Z6692 u52 52) u116 116) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),Z7204,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3443⟩,⟨⟨Z768,Z5214,Z768,Z768⟩,⟨(R u27 Z1570 27),Z6851,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2457 u40 40),(R (R Z7366 u52 52) u116 116),(R Z2457 u40 40),(R Z2457 u40 40)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3814,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z793,Z5444,Z793,Z793⟩,⟨(R u88 Z1634 88),(R (R Z6881 u118 118) u119 119),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2587,(R (R Z7397 u119 119) u128 128),Z2587,Z2587⟩⟩,⟨⟨Z272,Z4212,Z272,Z272⟩,⟨(R (R Z1012 u24 24) u52 52),Z5820,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u101 Z1894 101),Z7022,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2974 121),(R (R Z7719 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4556,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1350,Z6309,Z1350,Z1350⟩,⟨(R Z2165 u108 108),(R Z7134 u118 118),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z3233,(R (R (R (R Z7849 u52 52) u116 116) u118 118) u119 119),Z3233,Z3233⟩⟩,⟨⟨Z697,Z5072,Z697,Z697⟩,⟨Z1503,(R (R Z6744 u52 52) u116 116),Z1503,Z1503⟩,⟨Z2355,(R Z7262 u118 118),Z2355,Z2355⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z824 u72 72),Z5488,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6913 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7457 u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u8 Z354 8),Z4292,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6012,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z7042,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7755 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z602,Z4624,Z602,Z602⟩,⟨(R u91 Z1381 91),Z6512,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2224,(R Z7160 u118 118),Z2224,Z2224⟩,Z3317⟩,⟨⟨Z714,Z5132,Z714,Z714⟩,⟨Z1526,(R Z6777 u119 119),Z1526,Z1526⟩,⟨Z2392,(R Z7286 u128 128),Z2392,Z2392⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4052,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z901,Z5709,Z901,Z901⟩,⟨Z1773,Z6936,Z1773,Z1773⟩,⟨(R Z2830 u56 56),(R (R Z7487 u118 118) u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z480,Z4396,Z480,Z480⟩,⟨Z1138,(R Z6076 u108 108),Z1138,Z1138⟩,⟨(R u101 Z1999 101),(R Z7067 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z3118 57),(R (R Z7783 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z647,Z4732,Z647,Z647⟩,⟨(R u27 Z1398 27),(R Z6630 u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2240,Z7179,Z2240,Z2240⟩,Z3397⟩,⟨⟨Z752,Z5163,Z752,Z752⟩,⟨Z1548,(R Z6832 u108 108),Z1548,Z1548⟩,⟨Z2434,Z7347,Z2434,Z2434⟩,Z3661⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,⟨Z935,Z5761,Z935,Z935⟩,⟨(R u104 Z1845 104),(R Z6994 u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2942 121),(R Z7554 u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z501,Z4476,Z501,Z501⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z6158 u118 118),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2128,Z7089,Z2128,Z2128⟩,⟨Z3175,(R (R (R (R Z7829 u52 52) u108 108) u116 116) u128 128),Z3175,Z3175⟩⟩,⟨⟨Z679,Z5014,Z679,Z679⟩,⟨(R u91 Z1430 91),(R (R (R Z6700 u52 52) u116 116) u128 128),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2317 101),Z7238,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3452⟩,⟨⟨Z773,Z5276,Z773,Z773⟩,⟨(R u91 Z1585 91),(R Z6855 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2470 104),(R (R (R Z7379 u52 52) u108 108) u116 116),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z797 8),Z5464,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1644,Z6891,Z1644,Z1644⟩,⟨(R Z2591 u116 116),(R (R Z7407 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4228,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1018,Z5837,Z1018,Z1018⟩,⟨(R u101 Z1899 101),(R Z7026 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2978 121),(R (R (R Z7728 u52 52) u116 116) u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4572,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1354,(R (R Z6336 u52 52) u116 116),Z1354,Z1354⟩,⟨(R Z2169 u108 108),(R (R Z7141 u52 52) u116 116),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z701,Z5081,Z701,Z701⟩,⟨Z1509,Z6750,Z1509,Z1509⟩,⟨Z2371,(R Z7273 u108 108),Z2371,Z2371⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z829 u72 72),Z5496,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1734,Z6917,Z1734,Z1734⟩,⟨Z2762,(R (R Z7472 u108 108) u119 119),Z2762,Z2762⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4320,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨Z1114,(R Z6023 u119 119),Z1114,Z1114⟩,⟨Z1958,Z7047,Z1958,Z1958⟩,⟨(R Z3074 u52 52),(R (R Z7759 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z612,Z4652,Z612,Z612⟩,⟨(R u91 Z1385 91),(R Z6528 u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2228,(R Z7164 u118 118),Z2228,Z2228⟩,Z3341⟩,⟨⟨Z718,Z5145,Z718,Z718⟩,⟨Z1532,Z6788,Z1532,Z1532⟩,⟨Z2406,(R (R Z7290 u118 118) u119 119),Z2406,Z2406⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z914,Z5719,Z914,Z914⟩,⟨Z1800,(R (R Z6942 u52 52) u116 116),Z1800,Z1800⟩,⟨(R u121 Z2930 121),Z7516,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z484,Z4420,Z484,Z484⟩,⟨(R u88 (R u85 Z1177 85) 88),(R (R Z6088 u52 52) u116 116),(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z7073,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z3138 121),(R (R (R Z7791 u52 52) u116 116) u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4912,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),(R (R Z6650 u108 108) u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2245,(R Z7186 u119 119),Z2245,Z2245⟩,Z3417⟩,⟨⟨Z757,Z5172,Z757,Z757⟩,⟨Z1552,Z6839,Z1552,Z1552⟩,⟨Z2439,(R Z7355 u108 108),Z2439,Z2439⟩,Z3668⟩⟩,⟨⟨⟨Z187,Z4152,Z187,Z187⟩,⟨(R u27 Z954 27),Z5772,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7000 u128 128),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2946,(R (R (R Z7562 u52 52) u116 116) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z508,Z4504,Z508,Z508⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6206 u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2135,(R Z7094 u128 128),Z2135,Z2135⟩,⟨Z3183,(R (R Z7833 u52 52) u116 116),Z3183,Z3183⟩⟩,⟨⟨Z683,Z5022,Z683,Z683⟩,⟨Z1470,Z6721,Z1470,Z1470⟩,⟨Z2329,(R Z7246 u119 119),Z2329,Z2329⟩,Z3491⟩,⟨⟨Z777,Z5300,Z777,Z777⟩,⟨(R u91 Z1592 91),(R (R Z6868 u108 108) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),Z7383,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z784,Z5383,Z784,Z784⟩,⟨Z1622,(R (R Z6874 u52 52) u116 116),Z1622,Z1622⟩,⟨Z2537,(R Z7389 u118 118),Z2537,Z2537⟩⟩,⟨⟨(R Z192 u72 72),Z4168,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z977 91),Z5789,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),(R Z7006 u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2951 57),Z7691,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4524,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z6256,Z1307,Z1307⟩,⟨Z2150,(R (R Z7124 u52 52) u116 116),Z2150,Z2150⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R (R Z7839 u52 52) u116 116) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z688,Z5033,Z688,Z688⟩,⟨Z1483,(R Z6729 u119 119),Z1483,Z1483⟩,⟨Z2345,(R (R Z7253 u52 52) u116 116),Z2345,Z2345⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z809,Z5472,Z809,Z809⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6901,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z7446 u108 108),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨Z326,Z4256,Z326,Z326⟩,⟨(R u88 Z1032 88),Z5860,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1911 37),(R (R (R Z7032 u52 52) u116 116) u119 119),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2998,(R Z7740 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z580,Z4595,Z580,Z580⟩,⟨(R u27 Z1363 27),(R (R Z6386 u52 52) u116 116),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2195,(R Z7153 u108 108),Z2195,Z2195⟩,Z3271⟩,⟨⟨Z707,Z5095,Z707,Z707⟩,⟨Z1514,(R Z6762 u119 119),Z1514,Z1514⟩,⟨Z2379,(R (R Z7279 u52 52) u116 116),Z2379,Z2379⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z872 65),Z5559,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1752,Z6926,Z1752,Z1752⟩,⟨(R Z2777 u56 56),(R Z7477 u119 119),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4364,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 (R u85 Z1124 85) 88),Z6046,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨(R u37 Z1973 37),Z7054,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R (R Z7764 u52 52) u116 116) u119 119),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R Z617 u108 108),Z4684,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1391 91),(R (R Z6554 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2233,(R (R (R Z7169 u52 52) u116 116) u128 128),Z2233,Z2233⟩,Z3375⟩,⟨⟨Z723,Z5151,Z723,Z723⟩,⟨Z1538,(R Z6799 u108 108),Z1538,Z1538⟩,⟨Z2418,Z7309,Z2418,Z2418⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z927,Z5737,Z927,Z927⟩,⟨Z1817,(R (R Z6955 u52 52) u116 116),Z1817,Z1817⟩,⟨(R u121 Z2935 121),(R Z7529 u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z491,Z4440,Z491,Z491⟩,⟨(R u88 Z1228 88),Z6116,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2096 121),(R Z7079 u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3155,(R (R Z7820 u108 108) u118 118),Z3155,Z3155⟩⟩,⟨⟨Z672,Z4924,Z672,Z672⟩,⟨(R u91 Z1423 91),(R (R Z6674 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),Z7196,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3436⟩,⟨⟨Z764,Z5190,Z764,Z764⟩,⟨(R u27 Z1564 27),(R Z6845 u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2448,(R Z7360 u119 119),Z2448,Z2448⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z789,Z5436,Z789,Z789⟩,⟨(R Z1630 u24 24),(R (R (R Z6878 u52 52) u116 116) u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2560,(R (R (R Z7394 u52 52) u116 116) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4192,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z985,Z5800,Z985,Z985⟩,⟨(R u101 Z1890 101),(R (R (R Z7018 u52 52) u108 108) u116 116),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2955 57),(R (R Z7701 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4544,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1344,Z6294,Z1344,Z1344⟩,⟨Z2162,Z7131,Z2162,Z2162⟩,⟨(R (R Z3210 u118 118) u128 128),(R (R (R Z7844 u52 52) u116 116) u119 119),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨Z692,Z5065,Z692,Z692⟩,⟨Z1500,Z6734,Z1500,Z1500⟩,⟨Z2352,(R Z7258 u108 108),Z2352,Z2352⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z816,Z5479,Z816,Z816⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6908,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2703 37),(R Z7451 u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4280,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5971,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1915 37),Z7037,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7752 u108 108) u119 119),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z592,Z4612,Z592,Z592⟩,⟨(R u91 Z1378 91),Z6500,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2220 u108 108),(R (R Z7157 u108 108) u128 128),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3280⟩,⟨⟨Z711,Z5113,Z711,Z711⟩,⟨Z1520,Z6774,Z1520,Z1520⟩,⟨Z2385,(R (R Z7283 u52 52) u116 116),Z2385,Z2385⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z894,Z5671,Z894,Z894⟩,⟨Z1762,(R Z6930 u119 119),Z1762,Z1762⟩,⟨Z2824,(R (R (R Z7483 u52 52) u116 116) u118 118),Z2824,Z2824⟩⟩,⟨⟨Z472,Z4384,Z472,Z472⟩,⟨(R u88 Z1132 88),Z6059,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z7064 u52 52) u116 116),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z3105,(R (R (R Z7778 u52 52) u108 108) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z642,Z4704,Z642,Z642⟩,⟨(R u27 Z1395 27),(R (R Z6586 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2237,Z7173,Z2237,Z2237⟩,Z3382⟩,⟨⟨Z733,Z5158,Z733,Z733⟩,⟨Z1545,(R Z6804 u119 119),Z1545,Z1545⟩,⟨Z2431,(R Z7318 u119 119),Z2431,Z2431⟩,Z3647⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4120,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z932,Z5755,Z932,Z932⟩,⟨Z1827,Z6986,Z1827,Z1827⟩,⟨(R u121 Z2939 121),(R (R Z7550 u108 108) u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z498,Z4464,Z498,Z498⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6152,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2112,Z7085,Z2112,Z2112⟩,⟨Z3172,(R (R Z7825 u108 108) u119 119),Z3172,Z3172⟩⟩,⟨⟨Z676,Z5005,Z676,Z676⟩,⟨(R u91 Z1427 91),(R (R (R Z6694 u52 52) u116 116) u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),Z7205,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3445⟩,⟨⟨Z770,Z5215,Z770,Z770⟩,⟨(R u27 Z1572 27),(R (R Z6852 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2461 u40 40),(R Z7367 u118 118),(R Z2461 u40 40),(R Z2461 u40 40)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z794 8),Z5445,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1635,(R (R Z6882 u118 118) u128 128),Z1635,Z1635⟩,⟨(R (R Z2588 u116 116) u118 118),Z7400,(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4216,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1014 u24 24) u52 52),Z5821,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1895 101),(R (R Z7023 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2975 121),(R Z7721 u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4560,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,Z6311,Z1351,Z1351⟩,⟨(R Z2166 u108 108),(R Z7135 u119 119),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R (R (R Z7850 u52 52) u116 116) u118 118) u128 128),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z698,Z5073,Z698,Z698⟩,⟨Z1504,(R Z6745 u118 118),Z1504,Z1504⟩,⟨Z2361,(R Z7263 u119 119),Z2361,Z2361⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z825 u72 72),Z5492,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1712,(R Z6914 u118 118),Z1712,Z1712⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7459 u119 119),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u8 Z355 8),Z4304,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1095,(R (R Z6014 u52 52) u116 116),Z1095,Z1095⟩,⟨(R u101 Z1936 101),Z7043,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7756 u118 118),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z603,Z4628,Z603,Z603⟩,⟨(R u91 Z1382 91),(R (R Z6518 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2225,(R Z7161 u119 119),Z2225,Z2225⟩,Z3322⟩,⟨⟨Z715,Z5139,Z715,Z715⟩,⟨Z1527,Z6783,Z1527,Z1527⟩,⟨Z2401,(R (R (R Z7287 u52 52) u116 116) u118 118),Z2401,Z2401⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z908,Z5710,Z908,Z908⟩,⟨Z1787,(R Z6939 u108 108),Z1787,Z1787⟩,⟨(R u57 Z2917 57),(R (R Z7488 u119 119) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z481,Z4400,Z481,Z481⟩,⟨Z1148,Z6080,Z1148,Z1148⟩,⟨(R u120 (R u104 Z2043 104) 120),Z7068,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z3132 121),(R Z7785 u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z656,Z4905,Z656,Z656⟩,⟨(R u27 Z1399 27),(R (R (R Z6638 u52 52) u108 108) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2241,(R Z7181 u108 108),Z2241,Z2241⟩,Z3412⟩,⟨⟨Z753,Z5165,Z753,Z753⟩,⟨Z1549,Z6833,Z1549,Z1549⟩,⟨Z2435,(R (R Z7349 u52 52) u116 116),Z2435,Z2435⟩,Z3663⟩⟩,⟨⟨⟨Z176,Z4140,Z176,Z176⟩,⟨Z936,Z5765,Z936,Z936⟩,⟨Z1848,Z6995,Z1848,Z1848⟩,⟨(R u121 Z2943 121),(R Z7555 u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z504,Z4480,Z504,Z504⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z6162 u119 119),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2129,Z7090,Z2129,Z2129⟩,⟨Z3178,(R (R (R Z7830 u108 108) u118 118) u119 119),Z3178,Z3178⟩⟩,⟨⟨Z680,Z5018,Z680,Z680⟩,⟨Z1446,Z6714,Z1446,Z1446⟩,⟨(R u101 Z2320 101),(R Z7241 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3456⟩,⟨⟨Z774,Z5279,Z774,Z774⟩,⟨(R u91 Z1586 91),(R Z6864 u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u104 Z2476 104),(R (R Z7380 u108 108) u118 118),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z800,Z5466,Z800,Z800⟩,⟨(R u88 Z1646 88),(R Z6894 u108 108),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2592 u118 118),Z7434,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R Z298 u69 69),Z4232,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u88 Z1021 88),Z5841,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1901 101),(R (R Z7027 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2979 121),(R (R (R Z7729 u52 52) u116 116) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z560,Z4580,Z560,Z560⟩,⟨Z1355,(R Z6344 u119 119),Z1355,Z1355⟩,⟨Z2170,(R Z7142 u118 118),Z2170,Z2170⟩,Z3265⟩,⟨⟨Z703,Z5086,Z703,Z703⟩,⟨Z1510,Z6754,Z1510,Z1510⟩,⟨Z2374,(R (R (R Z7274 u52 52) u108 108) u116 116),Z2374,Z2374⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z859 65),Z5497,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1735,Z6921,Z1735,Z1735⟩,⟨Z2771,(R (R Z7473 u108 108) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z411 1),Z4328,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1115,(R Z6024 u119 119),Z1115,Z1115⟩,⟨(R u37 Z1969 37),(R (R Z7049 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z3075,(R Z7760 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R Z613 u108 108),Z4664,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1387 91),Z6536,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2229,(R Z7165 u119 119),Z2229,Z2229⟩,Z3355⟩,⟨⟨Z719,Z5147,Z719,Z719⟩,⟨Z1533,(R (R Z6789 u52 52) u116 116),Z1533,Z1533⟩,⟨Z2407,Z7296,Z2407,Z2407⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4084,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z918,Z5725,Z918,Z918⟩,⟨Z1812,Z6948,Z1812,Z1812⟩,⟨(R u121 Z2931 121),(R (R Z7518 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z485,Z4424,Z485,Z485⟩,⟨(R u88 Z1180 88),(R Z6096 u119 119),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z7075 u108 108),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z3142 121),(R (R (R Z7792 u52 52) u116 116) u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4913,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1403 27),(R (R Z6652 u108 108) u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2249,(R Z7187 u128 128),Z2249,Z2249⟩,Z3420⟩,⟨⟨Z758,Z5175,Z758,Z758⟩,⟨(R u27 Z1554 27),(R Z6841 u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2441,Z7356,Z2441,Z2441⟩,Z3670⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4155,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z967 91),Z5773,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1873 37),(R Z7002 u108 108),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u57 Z2947 57),(R (R (R Z7563 u52 52) u116 116) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z509,Z4508,Z509,Z509⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6210,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2138,Z7118,Z2138,Z2138⟩,⟨Z3184,(R Z7835 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z684,Z5023,Z684,Z684⟩,⟨(R u85 Z1475 85),Z6722,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2336,Z7248,Z2336,Z2336⟩,Z3495⟩,⟨⟨Z778,Z5320,Z778,Z778⟩,⟨(R u91 Z1596 91),Z6869,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29894 ok29894)
