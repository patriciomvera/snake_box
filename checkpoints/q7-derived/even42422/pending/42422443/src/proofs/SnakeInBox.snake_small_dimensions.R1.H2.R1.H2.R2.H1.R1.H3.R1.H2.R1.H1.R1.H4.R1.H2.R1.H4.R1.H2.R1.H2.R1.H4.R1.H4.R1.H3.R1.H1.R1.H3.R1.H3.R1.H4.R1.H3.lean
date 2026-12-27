import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s42250 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 141304224751809) (lf 990879885126303776) (lf 90119)) (node (lf 35737416622121) (lf 8265006121918684200988) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040845519) (lf 135799215603724) (lf 16040845519) (lf 16040845519)) (node (lf 9150666052578913616040) (lf 130849266237452) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1677910037) (lf 3359023) (lf 1062977062656868388) (lf 1677910037)) (node (lf 1515577) (lf 9371810772940340330536) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1071934784022142990) (lf 1794139) (lf 1794139)) (node (lf 140203773452463) (lf 8560009904213916385294) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 122606352326807) (lf 3342685) (lf 8781695117560772362300) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 9298276000423524368428) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025162911) (lf 103359462211635) (lf 123710025162911) (lf 123710025162911)) (node (lf 8121131109) (lf 9445795893325266255886) (lf 8121131109) (lf 8121131109))) (node (node (lf 1384489) (lf 1080969471201927232) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 9150666030031676768320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134156258156770) (lf 129749619998732) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304224768237) (lf 7305631313796454940698) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13423149208) (lf 3326211) (lf 8191345248612301635616) (lf 13423149208)) (node (lf 132503030849705) (lf 9371954881531346681884) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 12013043724) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941613) (lf 1044956066809085964) (lf 1941613) (lf 1941613))) (node (node (lf 102265185861787) (lf 3309885) (lf 1044931877553078320) (lf 102265185861787)) (node (lf 12953526425) (lf 8486529186987256873000) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 135800021352474) (lf 14967070875) (lf 14967070875)) (node (lf 70926084202577) (lf 792711604306575374) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 4362346527) (lf 3441003) (lf 1153042459476590660) (lf 4362346527)) (node (lf 12819226783) (lf 7896071253637961613364) (lf 12819226783) (lf 12819226783)) (node (lf 8657838175) (lf 135805658841156) (lf 8657838175) (lf 8657838175)) (node (lf 16443416757) (lf 1044923081459761172) (lf 16443416757) (lf 16443416757))) (node (node (lf 12550791341) (lf 7822194189957278826520) (lf 12550791341) (lf 12550791341)) (node (lf 7047028805) (lf 9371909869724328706120) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 87963346403340) (lf 131407143297191) (lf 131407143297191)) (node (lf 9445872513899808129212) (lf 8117414153830718210074) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2214715405) (lf 3375377) (lf 1062946276330831908) (lf 2214715405)) (node (lf 1482931) (lf 9150593953745941037086) (lf 1482931) (lf 1482931)) (node (lf 6376054807) (lf 130849266098188) (lf 6376054807) (lf 6376054807)) (node (lf 139104396091621) (lf 78067741655054) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 18143888187405) (lf 3162439) (lf 8560280138883256778800) (lf 18143888187405)) (node (lf 35738222026805) (lf 9150395803058917769260) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218715) (lf 1071955128343183392) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303419363561) (lf 8781496933888400261134) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 123708011454617) (lf 3473779) (lf 9445795924111591833670) (lf 123708011454617)) (node (lf 141300197744817) (lf 8412724202890844700724) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212065) (lf 135805658841168) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153058410315284712) (lf 1044931877552914452) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 59926403915789) (lf 8265105198911463276568) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925325) (lf 9298185950421209350228) (lf 1925325) (lf 1925325)) (node (lf 62129454227497) (lf 5369004044) (lf 62129454227497) (lf 62129454227497)) (node (lf 9445881518900173848766) (lf 8560280126788628873242) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1812127763) (lf 3326235) (lf 990900775847247908) (lf 1812127763)) (node (lf 417831) (lf 8264952085320225423400) (lf 417831) (lf 417831)) (node (lf 5839069209) (lf 1112492471583473678) (lf 5839069209) (lf 5839069209)) (node (lf 62129856897071) (lf 693632412504244238) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120958896808090) (lf 3293521) (lf 1062952873400762428) (lf 120958896808090)) (node (lf 95507501207548606221221916) (lf 8265096202707324796972) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976408625308) (lf 846773490995847216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2007267) (lf 1044913185855504398) (lf 2007267) (lf 2007267))) (node (node (lf 55528357437477) (lf 3383707) (lf 9445732885811436437596) (lf 55528357437477)) (node (lf 9445602263833815416992) (lf 9298239979323086733370) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 59930162520101) (lf 999877188910170124) (lf 59930162520101) (lf 59930162520101)) (node (lf 16846119099) (lf 120952453726228) (lf 16846119099) (lf 16846119099))) (node (node (lf 11879702671) (lf 6641602571436743295004) (lf 11879702671) (lf 11879702671)) (node (lf 15906611405) (lf 9298276029010826690656) (lf 15906611405) (lf 15906611405)) (node (lf 132506789404873) (lf 1153018270220419084) (lf 132506789404873) (lf 132506789404873)) (node (lf 70926889394241) (lf 8117360113933724549152) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286739) (lf 141303956250817) (lf 1071944679626932256) (lf 286739)) (node (lf 35737416605737) (lf 8412616103305648078876) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 135800021008396) (lf 6510223433) (lf 6510223433)) (node (lf 8255283307) (lf 999907975236206604) (lf 8255283307) (lf 8255283307))) (node (node (lf 12416458905) (lf 3309873) (lf 7305757426680649449520) (lf 12416458905)) (node (lf 8120639541) (lf 7896161319033439420456) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 96760446189588) (lf 6241869851) (lf 6241869851)) (node (lf 8855513644349823500462) (lf 792711602964299790) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87421577519247) (lf 3277151) (lf 108857020432452) (lf 87421577519247)) (node (lf 8523358271) (lf 8265006131814288850990) (lf 8523358271) (lf 8523358271)) (node (lf 140202699579551) (lf 108863664209988) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389566517) (lf 846761396367736852) (lf 8389566517) (lf 8389566517))) (node (node (lf 57727649128485) (lf 1080989262411497539) (lf 57727649128485) (lf 57727649128485)) (node (lf 126457663258823) (lf 9372062987713613070400) (lf 126457663258823) (lf 126457663258823)) (node (lf 57731273482311) (lf 84664811470860) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304224719085) (lf 1044919782924910618) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 3020136461) (lf 3178765) (lf 8781650066171335786528) (lf 3020136461)) (node (lf 132504104607917) (lf 9372026939125384740892) (lf 132504104607917) (lf 132504104607917)) (node (lf 7852433429) (lf 5369126924) (lf 7852433429) (lf 7852433429)) (node (lf 59930565189677) (lf 1044957166320730124) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 119859250970779) (lf 3408193) (lf 891809488611885104) (lf 119859250970779)) (node (lf 9150449853405299277976) (lf 9150666016837537234984) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057755) (lf 1112518860668239898) (lf 68725987057755) (lf 68725987057755)) (node (lf 62129722695761) (lf 8191147080333092323342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 53330676293657) (lf 3244397) (lf 1071984262045827140) (lf 53330676293657)) (node (lf 35738221944865) (lf 9371810779537410097204) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010329633) (lf 120952453726259) (lf 70925010329633) (lf 70925010329633)) (node (lf 974951) (lf 103358119837716) (lf 974951) (lf 974951))) (node (node (lf 128655344124076) (lf 9150359763266782461976) (lf 128655344124076) (lf 128655344124076)) (node (lf 15570903238) (lf 8855464086054305038408) (lf 15570903238) (lf 15570903238)) (node (lf 9076870068535266164902) (lf 891800691847462924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 70927023726687) (lf 891797393312874522) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 5436088335) (lf 3178773) (lf 990895278289027108) (lf 5436088335)) (node (lf 33538661720085) (lf 9298239963929923944478) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 98415820308494) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104396091565) (lf 891790796242714638) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 51129505521677) (lf 3293511) (lf 8560289146082511536176) (lf 51129505521677)) (node (lf 33539064504349) (lf 9297996777246626889772) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928845) (lf 12013043748) (lf 123709890928845) (lf 123709890928845)) (node (lf 132507057856689) (lf 990869989521653774) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1008911880453079196) (lf 3408249) (lf 1071977664975962192) (lf 1008911880453079196)) (node (lf 106115557105825) (lf 8855464075059188760628) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709958095008) (lf 1112518865231642718) (lf 123709958095008) (lf 123709958095008)) (node (lf 1153058410315186360) (lf 103358656905236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15906349229) (lf 9372026936926361485336) (lf 15906349229) (lf 15906349229)) (node (lf 128657491869900) (lf 8412724221582542372950) (lf 128657491869900) (lf 128657491869900)) (node (lf 66528037642313) (lf 129749620129804) (lf 66528037642313) (lf 66528037642313)) (node (lf 70927023841393) (lf 792721498568949792) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10182836931263069331474) (lf 3244321) (lf 122052099571748) (lf 10182836931263069331474)) (node (lf 1515699) (lf 9371756729744811786280) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 78070694699022) (lf 6510256153) (lf 6510256153)) (node (lf 110621361578709332567834702) (lf 8559982882616152113166) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 52229017165851) (lf 3277139) (lf 8560181066288524214332) (lf 52229017165851)) (node (lf 106115557187757) (lf 8265105209906579554348) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701911) (lf 135801497747504) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023651) (lf 8191345238716696985614) (lf 2023651) (lf 2023651))) (node (node (lf 10773348923201055662114) (lf 3309953) (lf 9445804950002544263272) (lf 10773348923201055662114)) (node (lf 811075) (lf 9371846814931498893376) (lf 811075) (lf 811075)) (node (lf 59930430971941) (lf 1152999578522468364) (lf 59930430971941) (lf 59930430971941)) (node (lf 68727731888189) (lf 130849266335764) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 105015240155279) (lf 8855211860285916020764) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376005711) (lf 9150666049822886068324) (lf 6376005711) (lf 6376005711)) (node (lf 132506789388489) (lf 990895278289027084) (lf 132506789388489) (lf 132506789388489)) (node (lf 70926084087873) (lf 8781442900588476366880) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 4764852231) (lf 9482770506747171569856) (lf 8707755003485306273824) (lf 4764852231)) (node (lf 4362477609) (lf 8412670146501176623132) (lf 4362477609) (lf 4362477609)) (node (lf 102157552558725185994768402) (lf 96760446189580) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040960235) (lf 1153030364848504844) (lf 16040960235) (lf 16040960235))) (node (node (lf 50031738740763) (lf 3408183) (lf 8560136023695180660784) (lf 50031738740763)) (node (lf 3825541145) (lf 9150539916047970631720) (lf 3825541145) (lf 3825541145)) (node (lf 6107586587) (lf 5369126932) (lf 6107586587) (lf 6107586587)) (node (lf 1974385) (lf 78070694576142) (lf 1974385) (lf 1974385))) (node (node (lf 7010483411371519295630) (lf 3514795) (lf 1071965570347876420) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 8855464071760653877294) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918371161129118) (lf 7986610244) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16712114405) (lf 1071941381091704852) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879653543) (lf 8855139800492854706200) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 891797393312530444) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224653501) (lf 8117360110635189665818) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 3154370575) (lf 3293453) (lf 8781713116566119088160) (lf 3154370575)) (node (lf 1080969475564880044) (lf 9297915704756752678942) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134155184283858) (lf 120958292295692) (lf 134155184283858) (lf 134155184283858)) (node (lf 110016824881924623630630988) (lf 1062977062656868364) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 33537319477275) (lf 3522881) (lf 8781541988576371720240) (lf 33537319477275)) (node (lf 11585104751532957909018) (lf 9372080988917983051816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057693) (lf 98417028661280) (lf 68725987057693) (lf 68725987057693)) (node (lf 62129722499121) (lf 9445525677347623534606) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 106113677910173) (lf 3162479) (lf 1044943972181082182) (lf 106113677910173)) (node (lf 96718788228421268288241712) (lf 8855337974269622157364) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010313297) (lf 122057803939920) (lf 70925010313297) (lf 70925010313297)) (node (lf 2023655) (lf 130849265975316) (lf 2023655) (lf 2023655))) (node (node (lf 33538393350181) (lf 9371810764144247308312) (lf 33538393350181) (lf 33538393350181)) (node (lf 647235) (lf 9372026963314640552008) (lf 647235) (lf 647235)) (node (lf 57731273498697) (lf 1044923081459761164) (lf 57731273498697) (lf 57731273498697)) (node (lf 141304358887647) (lf 891797393983979546) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 5436219405) (lf 3293461) (lf 1071960072789655588) (lf 5436219405)) (node (lf 103366442524850) (lf 8264916056523206393896) (lf 103366442524850) (lf 103366442524850)) (node (lf 6510272597) (lf 1112477078420455438) (lf 6510272597) (lf 6510272597)) (node (lf 8855504637150434525356) (lf 1044913185855012878) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 51131384569877) (lf 3244363) (lf 8781695110963702595632) (lf 51131384569877)) (node (lf 35738221977629) (lf 9298023798844391161900) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717709) (lf 12013142052) (lf 139103053717709) (lf 139103053717709)) (node (lf 1085498367919587504) (lf 1071934784022282254) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6644080675) (lf 3219847) (lf 1071978764487606352) (lf 6644080675)) (node (lf 141300197695665) (lf 9372062981116543303732) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 720654007852449804) (lf 7181492323) (lf 7181492323)) (node (lf 8389615675) (lf 1153024867290284052) (lf 8389615675) (lf 8389615675))) (node (node (lf 61026184060967) (lf 7084306414808068325404) (lf 61026184060967) (lf 61026184060967)) (node (lf 7315529805) (lf 9298185951520720978006) (lf 7315529805) (lf 7315529805)) (node (lf 108807751488355205487820872) (lf 96761587040268) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 70927023808577) (lf 999887084515000352) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10182981059645553180693) (lf 3195173) (lf 140746078945316) (lf 10182981059645553180693)) (node (lf 1564851) (lf 9297996775047603634216) (lf 1564851) (lf 1564851)) (node (lf 8120967241) (lf 990869989521514510) (lf 8120967241) (lf 8120967241)) (node (lf 140203907735787) (lf 720654008121032718) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 52228882915343) (lf 3227993) (lf 999902477678149692) (lf 52228882915343)) (node (lf 139100906021021) (lf 8855446056262632734764) (lf 139100906021021) (lf 139100906021021)) (node (lf 52232909938719) (lf 98418102501424) (lf 52232909938719) (lf 52232909938719)) (node (lf 2056403) (lf 9445723835731228196878) (lf 2056403) (lf 2056403))) (node (node (lf 3154452519) (lf 864783491928686632) (lf 3154452519) (lf 3154452519)) (node (lf 11953940561512800755778) (lf 8855401031261475225664) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 59930162274341) (lf 96760244633612) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889492541) (lf 1153042459476590612) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 16040452263) (lf 7379508363183486566428) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 9298276037806919712880) (lf 7449731143) (lf 7449731143)) (node (lf 136905372803273) (lf 1071960072789655564) (lf 136905372803273) (lf 136905372803273)) (node (lf 116061638501487749844697152) (lf 846764696245076000) (lf 116061638501487749844697152) (lf 116061638501487749844697152))))) (node (node (node (node (lf 1384601) (lf 3162371) (lf 1044923081460154400) (lf 1384601)) (node (lf 97318524526761) (lf 8265105201110486532124) (lf 97318524526761) (lf 97318524526761)) (node (lf 119861130461395) (lf 103358119960588) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846282987) (lf 129749620490252) (lf 16846282987) (lf 16846282987))) (node (node (lf 85232590957988797898440714) (lf 3391803) (lf 891809487940780080) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 9150548923247225389096) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 792718200235491354) (lf 16846135515) (lf 16846135515)) (node (lf 62129856946225) (lf 1062927584633061390) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140627843072142) (lf 3424615) (lf 129749620490308) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 9372026949020989390894) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051153) (lf 135805256138820) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980549845) (lf 87965493886996) (lf 16980549845) (lf 16980549845))) (node (node (lf 128105521225897) (lf 7084306412609045069848) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874311) (lf 8265105225299742343240) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777095) (lf 1044919782924828684) (lf 131407277777095) (lf 131407277777095)) (node (lf 139104127525053) (lf 8781442897289941483546) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13825720463) (lf 3244303) (lf 96762392346660) (lf 13825720463)) (node (lf 434227) (lf 7822230222052832739358) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 127555362160652) (lf 1761367) (lf 1761367)) (node (lf 110016824868412175078228012) (lf 1153051255569743884) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 51129237069845) (lf 3227973) (lf 1062946276331094064) (lf 51129237069845)) (node (lf 12819325083) (lf 7822230229749414133804) (lf 12819325083) (lf 12819325083)) (node (lf 105181121531399715726917660) (lf 87966299349024) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70926083956785) (lf 8117414147233648443406) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 123708011454623) (lf 3482023) (lf 8707863110767084290118) (lf 123708011454623)) (node (lf 96718788228420168508112928) (lf 8855392017465150701620) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 6510223393) (lf 129754385449040) (lf 6510223393) (lf 6510223393)) (node (lf 8121032761) (lf 891809487940616212) (lf 8121032761) (lf 8121032761))) (node (node (lf 59927477755949) (lf 7896161310237346398232) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 8855446078252865290324) (lf 876635) (lf 876635)) (node (lf 66527500754985) (lf 96760244764684) (lf 66527500754985) (lf 66527500754985)) (node (lf 140203773386943) (lf 1062934181703188506) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1225023082331373580) (lf 3195163) (lf 127550328700964) (lf 1225023082331373580)) (node (lf 466995) (lf 9371720700947792756776) (lf 466995) (lf 466995)) (node (lf 6510272585) (lf 806241099852414990) (lf 6510272585) (lf 6510272585)) (node (lf 1957999) (lf 5903651735997144842254) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682651) (lf 3178833) (lf 103359462277180) (lf 121506840682651)) (node (lf 68723839311901) (lf 8412616112101741101100) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265136760400524181660) (lf 135805256138788) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1007733) (lf 8781541969884674048014) (lf 1007733) (lf 1007733))) (node (node (lf 29140078338083) (lf 3441021) (lf 1153049056546455632) (lf 29140078338083)) (node (lf 9445602264933595545776) (lf 8412670162993851039802) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772475619) (lf 78069889089548) (lf 15772475619) (lf 15772475619)) (node (lf 16980598971) (lf 129749620391956) (lf 16980598971) (lf 16980598971))) (node (node (lf 11142328850567662002214) (lf 8855193845887406506012) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5167947789) (lf 8855473106447699329120) (lf 5167947789) (lf 5167947789)) (node (lf 132506789404901) (lf 999895880608120844) (lf 132506789404901) (lf 132506789404901)) (node (lf 70926889590897) (lf 6936768493214165762080) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 14429659287) (lf 3408169) (lf 1153042459476590628) (lf 14429659287)) (node (lf 1564823) (lf 8265006128515753967656) (lf 1564823) (lf 1564823)) (node (lf 12691900407449786155080) (lf 1044913185855266830) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140203907735759) (lf 7305631307199385174030) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521357615247) (lf 3195229) (lf 1153024867290447932) (lf 88521357615247)) (node (lf 7084401006900703232156) (lf 8855464070661142249516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105785658228184424664121374) (lf 999895880608145456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1728691) (lf 8707908115977032499214) (lf 1728691) (lf 1728691))) (node (node (lf 11745435815) (lf 1008900880973791243) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 9371954901322555981888) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081112293) (lf 5368872972) (lf 134706081112293) (lf 134706081112293)) (node (lf 114852675792889672658419772) (lf 1153052355081388052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 131403384938639) (lf 9297969746852769595420) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 98418102820912) (lf 7449731087) (lf 7449731087)) (node (lf 9150666052579048063144) (lf 120952453627916) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141304358969585) (lf 8781496943784004911136) (lf 141304358969585) (lf 141304358969585)))))) (node (node (node (node (node (lf 155655) (lf 141304224686305) (lf 999887084515262496) (lf 155655)) (node (lf 3288719401) (lf 8855301932278463594524) (lf 3288719401) (lf 3288719401)) (node (lf 14966972559) (lf 12012650508) (lf 14966972559) (lf 14966972559)) (node (lf 1925227) (lf 140746078846988) (lf 1925227) (lf 1925227))) (node (node (lf 2214797333) (lf 3440943) (lf 1071984262045827108) (lf 2214797333)) (node (lf 4362543157) (lf 8412616109902717845544) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 1071955127135223822) (lf 6376104027) (lf 6376104027)) (node (lf 140203773255855) (lf 8707583856803861233678) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 105014166282383) (lf 3162463) (lf 9445777904215524180028) (lf 105014166282383)) (node (lf 4362592315) (lf 9372062976718496792620) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 103366106153020) (lf 140202833862815) (lf 140202833862815)) (node (lf 8121131061) (lf 9445804900524521013262) (lf 8121131061) (lf 8121131061))) (node (node (lf 26940786663461) (lf 1026930672914726923) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023060679) (lf 9298239982621621616704) (lf 127008023060679) (lf 127008023060679)) (node (lf 134156258181349) (lf 130849265844236) (lf 134156258181349) (lf 134156258181349)) (node (lf 141304224768221) (lf 720660608143589402) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 106507) (lf 3547567) (lf 8781641058972081029152) (lf 106507)) (node (lf 132504104607919) (lf 8855464061865049227292) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241820741) (lf 7986511884) (lf 6241820741) (lf 6241820741)) (node (lf 62129722712165) (lf 1062970465587003404) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 119857371906203) (lf 3326269) (lf 1062946276330995760) (lf 119857371906203)) (node (lf 16711688377) (lf 8855464068462118993960) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 84667764465690) (lf 14698569883) (lf 14698569883)) (node (lf 70926084202545) (lf 7305703364793423233038) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 53330676293663) (lf 3539307) (lf 1062971565098647620) (lf 53330676293663)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 6510338081) (lf 108857020432435) (lf 6510338081) (lf 6510338081)) (node (lf 9298276040562678857908) (lf 1062937480237678612) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15772115119) (lf 8264916047727113371672) (lf 15772115119) (lf 15772115119)) (node (lf 7047094345) (lf 8855446071655795523656) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 792721498568917004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9335178535360133824700) (lf 8560136011600552755226) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 3288457229) (lf 3440913) (lf 1071953475719790628) (lf 3288457229)) (node (lf 1532083) (lf 9371954882630858309662) (lf 1532083) (lf 1532083)) (node (lf 103367511432038389123694614) (lf 130853897093132) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057823949) (lf 792711602964168718) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 33537319477269) (lf 3211591) (lf 8707854091473201627184) (lf 33537319477269)) (node (lf 35738222026781) (lf 9297969755648862617644) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 96760446189604) (lf 139103053766869) (lf 139103053766869)) (node (lf 132507192074417) (lf 9445579720543152078862) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 864779649745649816) (lf 3539315) (lf 999920069864292432) (lf 864779649745649816)) (node (lf 141300197744801) (lf 8855446060660679245876) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 140746078945331) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445854497302812360888) (lf 1062946276330831892) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 59927477723149) (lf 9150548914451132366872) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794255) (lf 9371972926716181774420) (lf 1794255) (lf 1794255)) (node (lf 66527500738633) (lf 120952453365772) (lf 66527500738633) (lf 66527500738633)) (node (lf 9408965512754617893054) (lf 8707854079378573721626) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 29138736029715) (lf 3391773) (lf 1044943972181000228) (lf 29138736029715)) (node (lf 417815) (lf 8412526037910170271784) (lf 417815) (lf 417815)) (node (lf 8120885273) (lf 98415820701710) (lf 8120885273) (lf 8120885273)) (node (lf 69826438324327) (lf 693632413309550606) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 120958896832669) (lf 3342673) (lf 1153024867290349628) (lf 120958896832669)) (node (lf 95509714830349899919622172) (lf 8412670155297269645356) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1826911) (lf 846775148047990832) (lf 1826911) (lf 1826911)) (node (lf 2007251) (lf 1062927584633421838) (lf 2007251) (lf 2007251))) (node (node (lf 55528894308389) (lf 3178881) (lf 8781713149551467921500) (lf 55528894308389)) (node (lf 565315) (lf 9372026955618059157562) (lf 565315) (lf 565315)) (node (lf 55531981545509) (lf 1044913185854963724) (lf 55531981545509) (lf 55531981545509)) (node (lf 2072701) (lf 122052099571732) (lf 2072701) (lf 2072701))) (node (node (lf 16040468655) (lf 6862963500321660567580) (lf 16040468655) (lf 16040468655)) (node (lf 15839494349) (lf 9372063005305799114848) (lf 15839494349) (lf 15839494349)) (node (lf 132506789404841) (lf 103358656905228) (lf 132506789404841) (lf 132506789404841)) (node (lf 70926621089889) (lf 8191147090228696973344) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 548883) (lf 141303419248833) (lf 1153009474127560736) (lf 548883)) (node (lf 4362477613) (lf 9150485866255372320796) (lf 4362477613) (lf 4362477613)) (node (lf 7583965257) (lf 98417028366348) (lf 7583965257) (lf 7583965257)) (node (lf 7449960547) (lf 1044943972181000204) (lf 7449960547) (lf 7449960547))) (node (node (lf 101165808427158) (lf 3391797) (lf 846773492338098224) (lf 101165808427158)) (node (lf 4362543145) (lf 8265096200508301541416) (lf 4362543145) (lf 4362543145)) (node (lf 6376087635) (lf 98418102239252) (lf 6376087635) (lf 6376087635)) (node (lf 9372026984762365821102) (lf 846754799298052110) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 105014032031887) (lf 3293535) (lf 999907975236206660) (lf 105014032031887)) (node (lf 4228341791) (lf 8412616113201252728878) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194702) (lf 135802974158916) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 7852564565) (lf 84666958954516) (lf 7852564565) (lf 7852564565))) (node (node (lf 57728185999397) (lf 1144046255204073539) (lf 57728185999397) (lf 57728185999397)) (node (lf 126458200129735) (lf 9372081002112122585152) (lf 126458200129735) (lf 126458200129735)) (node (lf 61029942616135) (lf 792718200033984524) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224719069) (lf 6936768489915630878746) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9887797121271134789642) (lf 3195149) (lf 9445732852826087604256) (lf 9887797121271134789642)) (node (lf 864788446912544936) (lf 9298275991627431346204) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 51132995510293) (lf 12013142028) (lf 51132995510293) (lf 51132995510293)) (node (lf 68726792478765) (lf 1062971565098647564) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1286173) (lf 3440961) (lf 8117459201921619902512) (lf 1286173)) (node (lf 1531963) (lf 9372026945722454507560) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 792721498770374688) (lf 68725718605909) (lf 68725718605909)) (node (lf 62129722695729) (lf 8560081961807954444302) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6510092321) (lf 3260781) (lf 1071986461069115460) (lf 6510092321)) (node (lf 70922862567473) (lf 8265042163909842763828) (lf 70922862567473) (lf 70922862567473)) (node (lf 6510321745) (lf 120958292295760) (lf 6510321745) (lf 6510321745)) (node (lf 974935) (lf 5369004052) (lf 974935) (lf 974935))) (node (node (lf 15704998060) (lf 8855247886883911794712) (lf 15704998060) (lf 15704998060)) (node (lf 647245) (lf 9150611991234194735176) (lf 647245) (lf 647245)) (node (lf 9076870067985174806694) (lf 87966299193356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 69826438225983) (lf 84667764604954) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 5436219407) (lf 3195157) (lf 999902477677985828) (lf 5436219407)) (node (lf 64324987297813) (lf 6641602578033813061672) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 135799215652878) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507057627309) (lf 78070694445070) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 51131384602653) (lf 3408201) (lf 8707863098672456384560) (lf 51131384602653)) (node (lf 68723570860085) (lf 7822284272944942678060) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218709) (lf 16576446500) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303419347121) (lf 999877188910612494) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1008911880453079192) (lf 3424633) (lf 1153042459476590672) (lf 1008911880453079192)) (node (lf 141300197728433) (lf 9298185932829023305780) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564941984) (lf 1153057310265835630) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8523849851) (lf 103359462211604) (lf 8523849851) (lf 8523849851))) (node (node (lf 130304812916909) (lf 9372062965723380514840) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 8486511197877514797142) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 130849265975308) (lf 66528037642281) (lf 66528037642281)) (node (lf 70927023841345) (lf 846764694902702112) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10182981046451145187346) (lf 3277089) (lf 127550328799268) (lf 10182981046451145187346)) (node (lf 1564857) (lf 7084387486198430908456) (lf 1564857) (lf 1564857)) (node (lf 8120868937) (lf 98415820800014) (lf 8120868937) (lf 8120868937)) (node (lf 110620845065368920025317422) (lf 8707556835206096961550) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 52229017165839) (lf 3408215) (lf 8781541995173441486908) (lf 52229017165839)) (node (lf 106115557187741) (lf 8855401020266358947884) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690001951) (lf 891809487940640816) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023635) (lf 8560280120191559106574) (lf 2023635) (lf 2023635))) (node (node (lf 10773348927599102173218) (lf 1080950779504255006) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 55531042054213) (lf 8412670166292385923136) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 84664140333068) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889558125) (lf 140746078945300) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 131404458762415) (lf 9297933718055750565916) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 9298240002412830916708) (lf 7449747535) (lf 7449747535)) (node (lf 132506789388457) (lf 999902477677985804) (lf 132506789388457) (lf 132506789388457)) (node (lf 116061638510497148659695712) (lf 9445525687243228184608) (lf 116061638510497148659695712) (lf 116061638510497148659695712))))) (node (node (node (node (lf 4764917767) (lf 9482770506746634698944) (lf 8781541979780278698016) (lf 4764917767)) (node (lf 7583703081) (lf 8855392004271011168284) (lf 7583703081) (lf 7583703081)) (node (lf 14430150867) (lf 98418102239244) (lf 14430150867) (lf 14430150867)) (node (lf 15906726115) (lf 120952453726220) (lf 15906726115) (lf 15906726115))) (node (node (lf 85231410240267290920763402) (lf 3424567) (lf 8707709976285125509168) (lf 85231410240267290920763402)) (node (lf 8120639529) (lf 9371900844932887904296) (lf 8120639529) (lf 8120639529)) (node (lf 8255135771) (lf 12013142036) (lf 8255135771) (lf 8255135771)) (node (lf 62129856946281) (lf 990869989521391630) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191075032088930599054) (lf 3162467) (lf 120952453726276) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 9298185929530488422446) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918370892693662) (lf 16576544836) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16712114389) (lf 87963346403348) (lf 16712114389) (lf 16712114389))) (node (node (lf 128104984289447) (lf 6198817661073102192664) (lf 128104984289447) (lf 128104984289447)) (node (lf 4899528773) (lf 8486457146985404858440) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 84667764260876) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304224522429) (lf 8191147086930162090010) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 81605370723245044522893318) (lf 3326221) (lf 9445804910420125663264) (lf 81605370723245044522893318)) (node (lf 1080969475564880040) (lf 7895981169550786134046) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16376307922) (lf 135804450734092) (lf 16376307922) (lf 16376307922)) (node (lf 110016824881924623630630956) (lf 1071984262045827084) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 51129505521691) (lf 3547567) (lf 990888681219424304) (lf 51129505521691)) (node (lf 12819341499) (lf 6862999537914772619308) (lf 12819341499) (lf 12819341499)) (node (lf 105181121531399715726983244) (lf 87968916733984) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70926084153425) (lf 846754799835119630) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 123705863954589) (lf 3211631) (lf 1062958370958999622) (lf 123705863954589)) (node (lf 96718788228421268288241696) (lf 9298059832039456702516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332555735073) (lf 127550328799283) (lf 53332555735073) (lf 53332555735073)) (node (lf 2023639) (lf 140746078584852) (lf 2023639) (lf 2023639))) (node (node (lf 26941055082509) (lf 7896107267041817853976) (lf 26941055082509) (lf 26941055082509)) (node (lf 745551) (lf 8265105231896812109908) (lf 745551) (lf 745551)) (node (lf 57731273498665) (lf 1062937480237678604) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358887615) (lf 990876586591518746) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 5436219425) (lf 3326229) (lf 1153024867290284068) (lf 5436219425)) (node (lf 1098981675520925874) (lf 8412490009113151242280) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5839167561) (lf 78068748419086) (lf 5839167561) (lf 5839167561)) (node (lf 9298240007368015970476) (lf 1062927584632930318) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 51131384569869) (lf 3260747) (lf 8781713125362212110384) (lf 51131384569869)) (node (lf 68723839311925) (lf 9371810775139363586092) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510330736797) (lf 7986610212) (lf 121510330736797) (lf 121510330736797)) (node (lf 1153054011731837104) (lf 1152999578522910734) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10699552943005363372067) (lf 3375485) (lf 1153043558988234832) (lf 10699552943005363372067)) (node (lf 141300197695649) (lf 8265006138411358617658) (lf 141300197695649) (lf 141300197695649)) (node (lf 106993846205060452603936802) (lf 78067741605900) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 8523833403) (lf 108856349327380) (lf 8523833403) (lf 8523833403))) (node (node (lf 61027123601455) (lf 7379454319987958022172) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436448781) (lf 9372026971011221946454) (lf 5436448781) (lf 5436448781)) (node (lf 108807456308923179341512744) (lf 891809487940616204) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 70927023743073) (lf 1044923081459793952) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2080579607) (lf 3227941) (lf 1044956066809085988) (lf 2080579607)) (node (lf 1466535) (lf 9371783751342576058408) (lf 1466535) (lf 1466535)) (node (lf 6510157849) (lf 990890333842407438) (lf 6510157849) (lf 6510157849)) (node (lf 132507192090799) (lf 6493974567954688507918) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 52231030431771) (lf 3277145) (lf 1044938474622943292) (lf 52231030431771)) (node (lf 106115557138589) (lf 9150593961442522431532) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364418591) (lf 135801497845808) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056371) (lf 8560289127390813863950) (lf 2056371) (lf 2056371))) (node (node (lf 6912548903) (lf 954855485616971816) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910847266882) (lf 8855446067257749012544) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 64328208785445) (lf 103358119706636) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889361469) (lf 1071984262045827092) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12819226767) (lf 7822230220953321111580) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 9372063014101892137072) (lf 5302181903) (lf 5302181903)) (node (lf 136905372803241) (lf 1153024867290284044) (lf 136905372803241) (lf 136905372803241)) (node (lf 141304359002361) (lf 8117414157129253093408) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1646745) (lf 3195139) (lf 1062937480238071840) (lf 1646745)) (node (lf 106114751783085) (lf 9371909845535072895004) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 103366105989132) (lf 1744981) (lf 1744981)) (node (lf 1958123) (lf 130849266335756) (lf 1958123) (lf 1958123))) (node (node (lf 85232590957989897410068490) (lf 3440955) (lf 96762392510512) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 9150593959243499175976) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 806241100657721370) (lf 14832853147) (lf 14832853147)) (node (lf 70926084202601) (lf 1071934784022020110) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8191210140077751713934) (lf 3211625) (lf 130849266335812) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 7379535397975390371892) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329693) (lf 129754385449028) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980549813) (lf 891800691847462932) (lf 16980549813) (lf 16980549813))) (node (node (lf 15637815465) (lf 7379454317788934766616) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 8412679177889687191624) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1062934181702746124) (lf 131407277777063) (lf 131407277777063)) (node (lf 9445872513900345131228) (lf 9445525683944693301274) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13825851535) (lf 3260687) (lf 990888681219162148) (lf 13825851535)) (node (lf 483379) (lf 8855247890182446678046) (lf 483379) (lf 483379)) (node (lf 6376054867) (lf 135805256138764) (lf 6376054867) (lf 6376054867)) (node (lf 110016824881924623227781164) (lf 1153052355081388044) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 33537051025421) (lf 3260741) (lf 1071953475720052784) (lf 33537051025421)) (node (lf 16845856923) (lf 8264952087519248678956) (lf 16845856923) (lf 16845856923)) (node (lf 105181121517887267174711324) (lf 98417028759584) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 132507192107241) (lf 8191201123528620867598) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 106113677893785) (lf 3359091) (lf 8781650087062056714310) (lf 106113677893785)) (node (lf 106115691421873) (lf 9371900851529957670964) (lf 106115691421873) (lf 106115691421873)) (node (lf 8657838113) (lf 135805524607056) (lf 8657838113) (lf 8657838113)) (node (lf 113643749955258445950943288) (lf 96762392346644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 59926672416781) (lf 8265096191712208519192) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291233317385855844362) (lf 9150593983432754987092) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 57731273269289) (lf 103358119837708) (lf 57731273269289) (lf 57731273269289)) (node (lf 9445881521099734106334) (lf 1071941381092147226) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543675923) (lf 3244315) (lf 129749620391972) (lf 1543675923)) (node (lf 516153) (lf 6862999535715749363752) (lf 516153) (lf 516153)) (node (lf 8120967255) (lf 1112485874513608718) (lf 8120967255) (lf 8120967255)) (node (lf 62129856929895) (lf 693632410356760590) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 121508719730843) (lf 3211601) (lf 990895278289092668) (lf 121508719730843)) (node (lf 33538661785629) (lf 8486403088396713525292) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344028) (lf 129754385448996) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 111830139851395718072385586) (lf 9445624756539425865742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 55528357404707) (lf 3473789) (lf 1071986461069115472) (lf 55528357404707)) (node (lf 9445602264933595545760) (lf 8855446063959214129210) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128658297356515) (lf 891790796242665484) (lf 128658297356515) (lf 128658297356515)) (node (lf 17114816747) (lf 130849266237460) (lf 17114816747) (lf 17114816747))) (node (node (lf 11142328850567662002190) (lf 9150341751067296202780) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7315628109) (lf 9150666047623862812768) (lf 7315628109) (lf 7315628109)) (node (lf 136904835916005) (lf 1044931877552914444) (lf 136904835916005) (lf 136904835916005)) (node (lf 70926889590849) (lf 792721499911225376) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 14429708439) (lf 3424553) (lf 1044957166320730148) (lf 14429708439)) (node (lf 1368215) (lf 8486367057400671240232) (lf 1368215) (lf 1368215)) (node (lf 12691792315561036808216) (lf 1044933529370951694) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 140203907735727) (lf 720654011073822734) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 105014166282395) (lf 3244381) (lf 8560280145480326545468) (lf 105014166282395)) (node (lf 9298023808194401697964) (lf 9150611975841031946284) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424395685918) (lf 999897535378866224) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9224480056518695862450) (lf 8781695092272004923406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15503532199) (lf 1080958476085649452) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848834) (lf 8855464081656258527296) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1099008067021611234) (lf 120952453234700) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 114852675792889672658288700) (lf 720660605190799386) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 131404458745999) (lf 9371756723147742019612) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 78068748238860) (lf 14966972615) (lf 14966972615)) (node (lf 8855486620552901755048) (lf 122052099473420) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 141304358904033) (lf 9445579730438756728864) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 286727) (lf 141304224686273) (lf 1044923081460056096) (lf 286727)) (node (lf 4362477615) (lf 7822320292945868685340) (lf 4362477615) (lf 4362477615)) (node (lf 16040714383) (lf 16576053260) (lf 16040714383) (lf 16040714383)) (node (lf 7449976939) (lf 108857020432396) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330428900450345598996) (lf 3506479) (lf 1153049056546455588) (lf 10330428900450345598996)) (node (lf 3825639465) (lf 8855337967672552390696) (lf 3825639465) (lf 3825639465)) (node (lf 6241869907) (lf 1112519959374577678) (lf 6241869907) (lf 6241869907)) (node (lf 9372026984762366017742) (lf 8781370833098833657870) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 122606352326799) (lf 3211615) (lf 9445795918614033694780) (lf 122606352326799)) (node (lf 4362592303) (lf 9372080991117006307372) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612375) (lf 103362079621180) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389566565) (lf 84664811470868) (lf 8389566565) (lf 8389566565))) (node (node (lf 57727112241189) (lf 1026937269984591883) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575865450695) (lf 9372026958916594040896) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1892455) (lf 140746078453772) (lf 1892455) (lf 1892455)) (node (lf 139105067180253) (lf 84667764342810) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 122891) (lf 3383707) (lf 9445723845626832846880) (lf 122891)) (node (lf 106114751766697) (lf 9150666010240467468316) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241820693) (lf 16576446476) (lf 6241820693) (lf 6241820693)) (node (lf 68727060930667) (lf 1071977664975962124) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 981886983952629915) (lf 3350935) (lf 1071953475719954480) (lf 981886983952629915)) (node (lf 16711622825) (lf 9150611973642008690728) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 98416626106394) (lf 16846119067) (lf 16846119067)) (node (lf 62129856716849) (lf 792711605111881742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214830105) (lf 3178861) (lf 1071978764487606340) (lf 2214830105)) (node (lf 17114325151) (lf 8412580087702768582708) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329681) (lf 108863664291910) (lf 70925010329681) (lf 70925010329681)) (node (lf 991351) (lf 1071944679626637332) (lf 991351) (lf 991351))) (node (node (lf 12483674284) (lf 8412490000317058220056) (lf 12483674284) (lf 12483674284)) (node (lf 12101532530700077023300) (lf 9150593976835685220424) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266394278) (lf 846764694902669324) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9445872510601273245884) (lf 8707709964190497603610) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 5435940877) (lf 3457297) (lf 103358656905252) (lf 5435940877)) (node (lf 1482805) (lf 9298185920734395400222) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 135805658841100) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057823917) (lf 846754799297921038) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 51129505521685) (lf 3227975) (lf 8781641067768174051376) (lf 51129505521685)) (node (lf 68723839311931) (lf 9371756731943835041836) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 98418102239268) (lf 121510733455517) (lf 121510733455517)) (node (lf 141303419363505) (lf 891790796243107854) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1008894837821505688) (lf 3252619) (lf 1044956066809086032) (lf 1008894837821505688)) (node (lf 106115557171377) (lf 9298167918430513791028) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345474209) (lf 140749501890640) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153058410315284664) (lf 1071953475719790612) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12685025453) (lf 9371909843336049639448) (lf 12685025453) (lf 12685025453)) (node (lf 1925327) (lf 9150666041026793046100) (lf 1925327) (lf 1925327)) (node (lf 66527500738601) (lf 122052099211276) (lf 66527500738601) (lf 66527500738601)) (node (lf 2105473) (lf 9445777885523826507802) (lf 2105473) (lf 2105473)))) (node (node (node (lf 29139004497941) (lf 3440925) (lf 1062958370958917668) (lf 29139004497941)) (node (lf 516119) (lf 9150395800859894513704) (lf 516119) (lf 516119)) (node (lf 6510256201) (lf 78073312083982) (lf 6510256201) (lf 6510256201)) (node (lf 61030076833839) (lf 8117261024846317568014) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302559) (lf 3162451) (lf 891816085681651772) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 8855392013067104190508) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690034775) (lf 1112492473865175088) (lf 53332690034775) (lf 53332690034775)) (node (lf 2007219) (lf 1071934784022380558) (lf 2007219) (lf 2007219))) (node (node (lf 55528894341157) (lf 3211649) (lf 8781713150650979549278) (lf 55528894341157)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 64328745951333) (lf 1062927584632881164) (lf 64328745951333) (lf 64328745951333)) (node (lf 70926889607229) (lf 127550328799252) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 97318524477583) (lf 7822194192156302082076) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9372081019704308629600) (lf 1695823) (lf 1695823)) (node (lf 136904835915977) (lf 891816085010481164) (lf 136904835915977) (lf 136904835915977)) (node (lf 70926621089857) (lf 8560081971703559094304) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 9518817198302440800262) (lf 9482770506747171700960) (lf 891800692518862880) (lf 9518817198302440800262)) (node (lf 62126769446957) (lf 9298059818845317169180) (lf 62126769446957) (lf 62126769446957)) (node (lf 7584096337) (lf 135800423710732) (lf 7584096337) (lf 7584096337)) (node (lf 8255299691) (lf 1062958370958917644) (lf 8255299691) (lf 8255299691))) (node (node (lf 1269787) (lf 3473717) (lf 8117414165925346115632) (lf 1269787)) (node (lf 4362543129) (lf 8412670153098246389800) (lf 4362543129) (lf 4362543129)) (node (lf 8255168603) (lf 12013043732) (lf 8255168603) (lf 8255168603)) (node (lf 9372026984762097385646) (lf 78069889269774) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122606218076303) (lf 3318163) (lf 1044943972181000260) (lf 122606218076303)) (node (lf 8523341883) (lf 8855337970971087274030) (lf 8523341883) (lf 8523341883)) (node (lf 8265145767599913156766) (lf 5369266227) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 7852433461) (lf 84667764260884) (lf 7852433461) (lf 7852433461))) (node (node (lf 10920940896786378440740) (lf 7379400274593406222360) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 126458200178887) (lf 7896161336625625464904) (lf 126458200178887) (lf 126458200178887)) (node (lf 61029942616103) (lf 846761396367736844) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304224719037) (lf 792718201376342042) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1171471) (lf 3244301) (lf 8707908125872637149216) (lf 1171471)) (node (lf 8855301943827497320616) (lf 9372062967922403770396) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 64327135043605) (lf 7986610188) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727060930661) (lf 1071978764487606284) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18143888236565) (lf 3473729) (lf 8191246178216592326704) (lf 18143888236565)) (node (lf 11585104751533025091634) (lf 9298275998224501112872) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725718605853) (lf 806241101060374560) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926084186193) (lf 8707655914397899292686) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87046201075363972919820312) (lf 3309933) (lf 990900775847329862) (lf 87046201075363972919820312)) (node (lf 70922862567457) (lf 8412616116499787612212) (lf 70922862567457) (lf 70922862567457)) (node (lf 8657838173) (lf 135804450734160) (lf 8657838173) (lf 8657838173)) (node (lf 2040055) (lf 122052099211284) (lf 2040055) (lf 2040055))) (node (node (lf 15704998062) (lf 8855274908481676066840) (lf 15704998062) (lf 15704998062)) (node (lf 745549) (lf 9298185943824139583560) (lf 745549) (lf 745549)) (node (lf 1908841) (lf 990879885126008844) (lf 1908841) (lf 1908841)) (node (lf 115457138711704186634616894) (lf 1062934181703090202) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 3288604685) (lf 3227925) (lf 1044938474622779428) (lf 3288604685)) (node (lf 93091568025198314593337364) (lf 6862963506918730334248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 720654009127665678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298240007368016167116) (lf 990869989521260558) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 33537050976269) (lf 3162443) (lf 8781650074967428808752) (lf 33537050976269)) (node (lf 68723570860061) (lf 8412580083304722071596) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 135802974158884) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303419314353) (lf 1044913185855406094) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1008911880453062808) (lf 3449251) (lf 1044957166320730192) (lf 1008911880453062808)) (node (lf 141300197728417) (lf 9298239976024551850036) (lf 141300197728417) (lf 141300197728417)) (node (lf 140752589668512) (lf 78066667864076) (lf 140752589668512) (lf 140752589668512)) (node (lf 8389615723) (lf 990895278289027092) (lf 8389615723) (lf 8389615723))) (node (node (lf 129754989985965) (lf 6641584557038233780252) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448837) (lf 8855446079352376918102) (lf 5436448837) (lf 5436448837)) (node (lf 62129453998121) (lf 140746078584844) (lf 62129453998121) (lf 62129453998121)) (node (lf 70927023808625) (lf 87965493919776) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10182981059645284720658) (lf 3457315) (lf 129749620490276) (lf 10182981059645284720658)) (node (lf 1515687) (lf 8264979106917989695528) (lf 1515687) (lf 1515687)) (node (lf 5704851481) (lf 78073312182286) (lf 5704851481) (lf 5704851481)) (node (lf 110621361578709332567638062) (lf 8781343811501069385742) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 52228882915351) (lf 3424599) (lf 9445624781828193304636) (lf 52228882915351)) (node (lf 139101174472891) (lf 9371909854331165917228) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701855) (lf 891811144321777712) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023603) (lf 8707854072781503954958) (lf 2023603) (lf 2023603))) (node (node (lf 10773348927599370608674) (lf 810740295393411083) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943860034904130) (lf 8855392024062220468288) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 64328745918533) (lf 87963077869580) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889558109) (lf 1062970465587003412) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 131403519221903) (lf 9371720694350722990108) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 9372026978707803340900) (lf 5436465167) (lf 5436465167)) (node (lf 136904835899593) (lf 1044938474622779404) (lf 136904835899593) (lf 136904835899593)) (node (lf 116061638510497148122693696) (lf 846764695439769632) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 4765048839) (lf 9482770504547611443392) (lf 990879885126402080) (lf 4765048839)) (node (lf 7583834161) (lf 9150539909450900865052) (lf 7583834161) (lf 7583834161)) (node (lf 14698586323) (lf 96765009592332) (lf 14698586323) (lf 14698586323)) (node (lf 1941739) (lf 122052099571724) (lf 1941739) (lf 1941739))) (node (node (lf 85232590831888008332066826) (lf 3522871) (lf 8781496952580097933360) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 8265105207707556298792) (lf 8120639513) (lf 8120639513)) (node (lf 14967087323) (lf 16576544788) (lf 14967087323) (lf 14967087323)) (node (lf 70926084202605) (lf 999877188910350350) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 8191210140627843104918) (lf 3391845) (lf 122052099571780) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 9150666020136072118318) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 122057803939908) (lf 1843297) (lf 1843297)) (node (lf 16712114357) (lf 792721498568917012) (lf 16712114357) (lf 16712114357))) (node (node (lf 15637749927) (lf 6641584554839210524696) (lf 15637749927) (lf 15637749927)) (node (lf 57729259987013) (lf 8855392028460266979400) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 990876586591076364) (lf 131407277777123) (lf 131407277777123)) (node (lf 139104664527069) (lf 8560081968405024210970) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 113811198828687) (lf 3162383) (lf 846773490995822628) (lf 113811198828687)) (node (lf 1080969475564863656) (lf 8264916051025648255006) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134155184283858) (lf 122057803939852) (lf 134155184283858) (lf 134155184283858)) (node (lf 110016382146554406048989228) (lf 1153049056546455564) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 15944730714125) (lf 3178821) (lf 999895880608383024) (lf 15944730714125)) (node (lf 105016045559963) (lf 7084360466799689891884) (lf 105016045559963) (lf 105016045559963)) (node (lf 105180088500219139439820828) (lf 135800424005664) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926084153393) (lf 7305757407988951777294) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 106113677910169) (lf 3285391) (lf 1071965570347958342) (lf 106113677910169)) (node (lf 96718788228421268288176160) (lf 9371846808334429126708) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70925010313249) (lf 127555362160720) (lf 70925010313249) (lf 70925010313249)) (node (lf 2039929) (lf 846773490995822612) (lf 2039929) (lf 2039929))) (node (node (lf 59926672416805) (lf 8265042148516679974936) (lf 59926672416805) (lf 59926672416805)) (node (lf 876623) (lf 9150548947436481200212) (lf 876623) (lf 876623)) (node (lf 62129454243881) (lf 1071944679626637324) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304358756543) (lf 999883785980477466) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1225005489071439884) (lf 3408153) (lf 5369266212) (lf 1225005489071439884)) (node (lf 134152768102578) (lf 9150359772062875484200) (lf 134152768102578) (lf 134152768102578)) (node (lf 8120885333) (lf 98415820439566) (lf 8120885333) (lf 8120885333)) (node (lf 9298226494919463764140) (lf 1071934784021889038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85837127663781805736230924) (lf 3293515) (lf 9445795912016963928112) (lf 85837127663781805736230924)) (node (lf 35738221912093) (lf 7822320301741961707564) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053717661) (lf 16576544804) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153054011731804336) (lf 891790796914212878) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 24741763391523) (lf 3391869) (lf 1062977062656868432) (lf 24741763391523)) (node (lf 141300197630113) (lf 8855301948771138011194) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 792711602964119564) (lf 15504023779) (lf 15504023779)) (node (lf 8255266875) (lf 5369266196) (lf 8255266875) (lf 8255266875))) (node (node (lf 61026184060943) (lf 7822176177757792567324) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241755205) (lf 8855464099248444571744) (lf 6241755205) (lf 6241755205)) (node (lf 108807751488355205487591464) (lf 96762392346636) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 70927023743041) (lf 1062937480237711392) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 5838725143) (lf 3260709) (lf 1062970465587003428) (lf 5838725143)) (node (lf 1466519) (lf 7379562412976084877352) (lf 1466519) (lf 1466519)) (node (lf 8120967193) (lf 1112510063769780238) (lf 8120967193) (lf 8120967193)) (node (lf 140203907735783) (lf 6936696425724523053070) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86441664369572614550765582) (lf 3342681) (lf 1062952873400860732) (lf 86441664369572614550765582)) (node (lf 106115557073053) (lf 9371954890327439704108) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664186958) (lf 990888681219186736) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1859795) (lf 8781650056275731136526) (lf 1859795) (lf 1859795))) (node (node (lf 6912532515) (lf 1116985074618007563) (lf 6912532515) (lf 6912532515)) (node (lf 11953940565911115702338) (lf 9150593972437638709312) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 107598678076773038304280644) (lf 4563566604) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 68727329366109) (lf 1153049056546455572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 16040583343) (lf 7896017197248293535772) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 9372081028500401651824) (lf 7449862223) (lf 7449862223)) (node (lf 132506789159081) (lf 108856349327372) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304359002353) (lf 8560136014899087638560) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1646761) (lf 3260675) (lf 1071944679627030560) (lf 1646761)) (node (lf 132503030849709) (lf 8855446047466539712540) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933445) (lf 103362079457292) (lf 5704933445) (lf 5704933445)) (node (lf 1925347) (lf 140746078945292) (lf 1925347) (lf 1925347))) (node (node (lf 102815008792731) (lf 3522875) (lf 990888681219326000) (lf 102815008792731)) (node (lf 16711622837) (lf 9298167911833444024360) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 1112485875318915098) (lf 14967070931) (lf 14967070931)) (node (lf 62129856913489) (lf 1152999578522648590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1318945) (lf 3228009) (lf 140746078945348) (lf 1318945)) (node (lf 12819325087) (lf 8264979113515059462196) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051105) (lf 135805524607044) (lf 53332690051105) (lf 53332690051105)) (node (lf 16443547861) (lf 87966299193364) (lf 16443547861) (lf 16443547861))) (node (node (lf 15637881001) (lf 7822176175558769311768) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 8855401035659521736776) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1071941381091704844) (lf 128108608413863) (lf 128108608413863)) (node (lf 9445872513900345131196) (lf 846761396904886298) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 113261375897743) (lf 3293455) (lf 999895880608120868) (lf 113261375897743)) (node (lf 417827) (lf 8855301933377975222302) (lf 417827) (lf 417827)) (node (lf 5839151175) (lf 129754385448972) (lf 5839151175) (lf 5839151175)) (node (lf 132507057873125) (lf 693632409685622798) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 51129237069837) (lf 3293509) (lf 1153018270220681264) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 8412526040109193527340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715324264476) (lf 87968916832288) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141303419363565) (lf 8560136005003482988558) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 123705863938201) (lf 3391859) (lf 8707908146763358076998) (lf 123705863938201)) (node (lf 106115691421857) (lf 8265105214304626065460) (lf 106115691421857) (lf 106115691421857)) (node (lf 70925010214945) (lf 130849266335795) (lf 70925010214945) (lf 70925010214945)) (node (lf 141303956283625) (lf 990888681219162132) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33538124849165) (lf 9150539907251877609496) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695949) (lf 9371954912317672259668) (lf 1695949) (lf 1695949)) (node (lf 66528037642341) (lf 4563697676) (lf 66528037642341) (lf 66528037642341)) (node (lf 9445881521099734106302) (lf 1153006175592775706) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1812111379) (lf 3277083) (lf 130849266237476) (lf 1812111379)) (node (lf 466967) (lf 7084360464600666636328) (lf 466967) (lf 466967)) (node (lf 6510272537) (lf 846754799298174990) (lf 6510272537) (lf 6510272537)) (node (lf 69826572574827) (lf 6493947546356924235790) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 121508719763613) (lf 3244369) (lf 999902477678051388) (lf 121508719763613)) (node (lf 68723570810925) (lf 8855337969871575646252) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976811278492) (lf 135805658841124) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023669) (lf 990869989521752078) (lf 2023669) (lf 2023669))) (node (node (lf 55528894275619) (lf 3539325) (lf 1153051255569743952) (lf 55528894275619)) (node (lf 9445602264933595480224) (lf 9298167921729048674362) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 78070694395916) (lf 1876069) (lf 1876069)) (node (lf 17114816731) (lf 140746078846996) (lf 17114816731) (lf 17114816731))) (node (node (lf 11879702695) (lf 9297915703657241051164) (lf 11879702695) (lf 11879702695)) (node (lf 6241755149) (lf 9298240000213807661152) (lf 6241755149) (lf 6241755149)) (node (lf 128108608659657) (lf 1062946276330831884) (lf 128108608659657) (lf 128108608659657)) (node (lf 70926889525345) (lf 7305703374689027883040) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 117658348617879) (lf 3457321) (lf 1062971565098647588) (lf 117658348617879)) (node (lf 2023575) (lf 9150449844055423057960) (lf 2023575) (lf 2023575)) (node (lf 12691900407449786056728) (lf 1112516660839645198) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 131407411994799) (lf 8117288046444081840142) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 122606352326811) (lf 3277149) (lf 8707854098070271393852) (lf 122606352326811)) (node (lf 9298023808194401697948) (lf 9150666019036560490540) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025195735) (lf 1062947930162167856) (lf 123710025195735) (lf 123710025195735)) (node (lf 2007157) (lf 9445777878926756741134) (lf 2007157) (lf 2007157))) (node (node (lf 15503581351) (lf 900818886352986164) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 9298185939426093072448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757943210210) (lf 122052099080204) (lf 129757943210210) (lf 129757943210210)) (node (lf 114852675792889672121417788) (lf 6493974574551758274586) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8781505959783715618958) (lf 7379535384781250838556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714439) (lf 98415820259340) (lf 16040714439) (lf 16040714439)) (node (lf 9150634525732254580904) (lf 127550328700940) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 141304358904001) (lf 891800691847757856) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 548871) (lf 141303956250849) (lf 1062937480237973536) (lf 548871)) (node (lf 7583703087) (lf 8265042150715703230492) (lf 7583703087) (lf 7583703087)) (node (lf 1071978770998018190) (lf 98416625664012) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7315742819) (lf 990900775847247884) (lf 7315742819) (lf 7315742819))) (node (node (lf 10805780631) (lf 3211569) (lf 846773491532791856) (lf 10805780631)) (node (lf 3825639449) (lf 9150485872852442087464) (lf 3825639449) (lf 3825639449)) (node (lf 8255152219) (lf 1152999578522771470) (lf 8255152219) (lf 8255152219)) (node (lf 9372026984762366017710) (lf 9445453619753585475598) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122608365609119) (lf 3244383) (lf 9445804925813288452156) (lf 122608365609119)) (node (lf 4362592287) (lf 7822284274044454305838) (lf 4362592287) (lf 4362592287)) (node (lf 122610245099679) (lf 135802303152188) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389566549) (lf 792718200033984532) (lf 8389566549) (lf 8389566549))) (node (node (lf 31339370061861) (lf 1080980466318344203) (lf 31339370061861) (lf 31339370061861)) (node (lf 117661570236615) (lf 9298276011418640646208) (lf 117661570236615) (lf 117661570236615)) (node (lf 61029942616163) (lf 720660604922314764) (lf 61029942616163) (lf 61029942616163)) (node (lf 139105067049149) (lf 990876586591158298) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 221195) (lf 3490055) (lf 8707863089876363362336) (lf 221195)) (node (lf 132503030833321) (lf 9298239962830412316700) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704818709) (lf 108863664209932) (lf 5704818709) (lf 5704818709)) (node (lf 68726792478821) (lf 1153042459476590604) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 119859250954395) (lf 3375425) (lf 1153018270220582960) (lf 119859250954395)) (node (lf 16711622809) (lf 9150620980841263448104) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 135800021450778) (lf 1810525) (lf 1810525)) (node (lf 70926084186217) (lf 8117360104038119899150) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6509830173) (lf 3195245) (lf 1153043558988234820) (lf 6509830173)) (node (lf 1581121) (lf 8855301945472603127860) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 135802974240838) (lf 53332689952801) (lf 53332689952801)) (node (lf 1040503) (lf 96760244764692) (lf 1040503) (lf 1040503))) (node (node (lf 15704899756) (lf 8855211858086892765208) (lf 15704899756) (lf 15704899756)) (node (lf 15638012103) (lf 9298167929425630068808) (lf 15638012103) (lf 15638012103)) (node (lf 9076843046387410583718) (lf 87965493886988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 2089087) (lf 9445579727140221845530) (lf 2089087) (lf 2089087)))) (node (node (node (lf 3288604687) (lf 3490065) (lf 103359462211620) (lf 3288604687)) (node (lf 33538930286629) (lf 8855473070163815612446) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 140754065293324) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104396091597) (lf 78069889138702) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 33537319477261) (lf 3260743) (lf 9445723854422925869104) (lf 33537319477261)) (node (lf 33539064504365) (lf 7084387488397454164012) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766813) (lf 103366105989156) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303419347177) (lf 78070694838286) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8265006124671624773784) (lf 3375481) (lf 1062970465587003472) (lf 8265006124671624773784)) (node (lf 106115557171361) (lf 9371954894725486215220) (lf 106115557171361) (lf 106115557171361)) (node (lf 140752589668572) (lf 140754065293392) (lf 140752589668572) (lf 140752589668572)) (node (lf 1121531563521933496) (lf 1153018270220419092) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15906250925) (lf 9150593950447406153752) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 9298239993616737894484) (lf 1925339) (lf 1925339)) (node (lf 57731139051561) (lf 127550328438796) (lf 57731139051561) (lf 57731139051561)) (node (lf 70927023841401) (lf 9445804907121590779930) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 46732801155093) (lf 3490079) (lf 120952453726244) (lf 46732801155093)) (node (lf 93696104730989123072213014) (lf 9297969753449839362088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967253) (lf 135799216046094) (lf 8120967253) (lf 8120967253)) (node (lf 69826438291535) (lf 8191048001141289992206) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 18144022454287) (lf 3195219) (lf 8191246184813662093372) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 9150539918246993887276) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825498701915) (lf 98418102403120) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056439) (lf 1152999578523009038) (lf 2056439) (lf 2056439))) (node (node (lf 10773132750418941878306) (lf 3277185) (lf 9445804944504986124382) (lf 10773132750418941878306)) (node (lf 680003) (lf 8412616123096857378880) (lf 680003) (lf 680003)) (node (lf 59930430971973) (lf 1071934784021839884) (lf 59930430971973) (lf 59930430971973)) (node (lf 68727732019293) (lf 129749620490260) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 131403519221927) (lf 8412490002516081475612) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 9150621013826612281444) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803301) (lf 103359462211596) (lf 136905372803301) (lf 136905372803301)) (node (lf 70926620958785) (lf 8707655924293503942688) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 2617368583) (lf 9482770506747171700928) (lf 8191246169420499304480) (lf 2617368583)) (node (lf 7583703085) (lf 8265096193911231774748) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461298487368) (lf 12012781580) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13355992209000642732130) (lf 1071965570347876364) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 50029859676187) (lf 3359031) (lf 8191201142220318539824) (lf 50029859676187)) (node (lf 8120705081) (lf 8486457129393218813992) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 16576446484) (lf 6376087579) (lf 6376087579)) (node (lf 9372022478413690945710) (lf 891790796242845710) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606218043535) (lf 3342687) (lf 1062958370958917700) (lf 122606218043535)) (node (lf 8523341871) (lf 8855392014166615818286) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194654) (lf 12013142084) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980582645) (lf 990876586591076372) (lf 16980582645) (lf 16980582645))) (node (node (lf 10920940896786848227366) (lf 7822122132363240767512) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 61029808365639) (lf 84666958954508) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304224653533) (lf 792718202181648410) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2080497671) (lf 3260685) (lf 8781695102167609573408) (lf 2080497671)) (node (lf 1080961229026328744) (lf 9372080982320913285148) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14765695186) (lf 16576544780) (lf 14765695186) (lf 14765695186)) (node (lf 68726792429613) (lf 1153043558988234764) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18143888236557) (lf 3506497) (lf 8560181059691454447664) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 9372062974519473537064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 87965494042656) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926084186161) (lf 8781442890692871716878) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 88521357631641) (lf 3342701) (lf 999907975236288582) (lf 88521357631641)) (node (lf 70922862469153) (lf 8486403092794760036404) (lf 70922862469153) (lf 70922862469153)) (node (lf 6510321697) (lf 122052099571763) (lf 6510321697) (lf 6510321697)) (node (lf 2089207) (lf 127550328438804) (lf 2089207) (lf 2089207))) (node (node (lf 1417261) (lf 8855301930079440338968) (lf 1417261) (lf 1417261)) (node (lf 876621) (lf 9150666034429723279432) (lf 876621) (lf 876621)) (node (lf 66527500755045) (lf 999887084514967564) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358985951) (lf 1071941381092048922) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 5436088333) (lf 3277077) (lf 1062952873400696868) (lf 5436088333)) (node (lf 93091568007182266614972436) (lf 7084324435803647606824) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108007568553853078) (lf 806232303759261710) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298240007368016167084) (lf 999877188910219278) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 51129237020685) (lf 3195211) (lf 9445732861622180626480) (lf 51129237020685)) (node (lf 35738221977645) (lf 9150449846254446313516) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218653) (lf 5369126948) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153054011731837160) (lf 1062927584633323534) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2617548835) (lf 3187075) (lf 1062971565098647632) (lf 2617548835)) (node (lf 106115288670369) (lf 9372026952319524274228) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589652128) (lf 693632409685573644) (lf 140752589652128) (lf 140752589652128)) (node (lf 8389615707) (lf 1062952873400696852) (lf 8389615707) (lf 8389615707))) (node (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 6241787981) (lf 9150593984532266614870) (lf 6241787981) (lf 6241787981)) (node (lf 66527500509225) (lf 846773490995822604) (lf 66527500509225) (lf 66527500509225)) (node (lf 70927023808609) (lf 87966299226144) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10182981059645553156114) (lf 3178789) (lf 130849266335780) (lf 10182981059645553156114)) (node (lf 1515671) (lf 9150422822457658785832) (lf 1515671) (lf 1515671)) (node (lf 8120868889) (lf 135799216144398) (lf 8120868889) (lf 8120868889)) (node (lf 110621361578709332299202606) (lf 9445426598155821203470) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 34636696870927) (lf 3211609) (lf 990895278289190972) (lf 34636696870927)) (node (lf 103916399599773) (lf 8412724198492798189612) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825364451415) (lf 96762392371248) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056419) (lf 8781641049076476379150) (lf 2056419) (lf 2056419))) (node (node (lf 10773348927599370633253) (lf 810740296400142376) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 11953868503918762827842) (lf 9298113881832055013440) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 64328745918501) (lf 2416082956) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889492573) (lf 1071977664975962132) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11745419407) (lf 8855220867485170778140) (lf 11745419407) (lf 11745419407)) (node (lf 6375989319) (lf 9372081021903331885156) (lf 6375989319) (lf 6375989319)) (node (lf 136904835899561) (lf 1062952873400696844) (lf 136904835899561) (lf 136904835899561)) (node (lf 116061638510494949099438144) (lf 7305757417884556427296) (lf 116061638510494949099438144) (lf 116061638510494949099438144))))) (node (node (node (node (lf 9666409167489918418951) (lf 9482761497348356702400) (lf 999887084515360800) (lf 9666409167489918418951)) (node (lf 91882494649641645491191848) (lf 9298113862040845713436) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14698602707) (lf 135801497583628) (lf 14698602707) (lf 14698602707)) (node (lf 16040943843) (lf 127550328799244) (lf 16040943843) (lf 16040943843))) (node (node (lf 85232590957989897477251082) (lf 3359035) (lf 9445579739234849751088) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 8855401018067335692328) (lf 12953526453) (lf 12953526453)) (node (lf 14832853203) (lf 135805524606996) (lf 14832853203) (lf 14832853203)) (node (lf 62129856946257) (lf 1044913185855143950) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140627843104910) (lf 3408231) (lf 127550328799300) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 9298239972726016966702) (lf 12953575583) (lf 12953575583)) (node (lf 6510338141) (lf 135804584968260) (lf 6510338141) (lf 6510338141)) (node (lf 16980549861) (lf 846764694902669332) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416589993) (lf 6862945483724127797272) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 9150539933640156676168) (lf 5436416071) (lf 5436416071)) (node (lf 128108608643271) (lf 999883785980035084) (lf 128108608643271) (lf 128108608643271)) (node (lf 139104664395965) (lf 8707655920994969059354) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11678236815) (lf 3211535) (lf 96761587040292) (lf 11678236815)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 16376365269) (lf 135804584968204) (lf 16376365269) (lf 16376365269)) (node (lf 110016824881924623630434348) (lf 1071986461069115404) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 33537051025429) (lf 3195205) (lf 1044931877553176624) (lf 33537051025429)) (node (lf 12685107355) (lf 7379508371979579588652) (lf 12685107355) (lf 12685107355)) (node (lf 105181121531399715726983196) (lf 1112497970349654048) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 62129454063665) (lf 846754800640425998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 123705863954585) (lf 3309935) (lf 1153030364848586822) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 8265096207105371308084) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8657838161) (lf 135805256138832) (lf 8657838161) (lf 8657838161)) (node (lf 8658034793) (lf 96761587040276) (lf 8658034793) (lf 8658034793))) (node (node (lf 33538393350157) (lf 9150485864056349065240) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 8412724220483030745172) (lf 647179) (lf 647179)) (node (lf 66527500755017) (lf 1153009474127265804) (lf 66527500755017) (lf 66527500755017)) (node (lf 140204578824415) (lf 1044919782925271066) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1225023082331373582) (lf 3162395) (lf 120952453627940) (lf 1225023082331373582)) (node (lf 134153036538034) (lf 9297933724652820332584) (lf 134153036538034) (lf 134153036538034)) (node (lf 5839167513) (lf 792711603165724686) (lf 5839167513) (lf 5839167513)) (node (lf 9298240007367613317292) (lf 1152999578522517518) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 103914654638235) (lf 3342667) (lf 891816085010546748) (lf 103914654638235)) (node (lf 68723839311917) (lf 8265042159511796252716) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344076) (lf 127555362160676) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153054011597586608) (lf 8707754993589701623822) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 55528088969251) (lf 3416479) (lf 1071984262045827152) (lf 55528088969251)) (node (lf 7121298999747529801888) (lf 9298059835337991585850) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772459235) (lf 846754799297871884) (lf 15772459235) (lf 15772459235)) (node (lf 17114833147) (lf 120952453627924) (lf 17114833147) (lf 17114833147))) (node (node (lf 11142112670088899641358) (lf 8264898035527627112476) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7315497029) (lf 9298185957018279116896) (lf 7315497029) (lf 7315497029)) (node (lf 108807751488355205353373736) (lf 990888681219162124) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 70927023611969) (lf 1071944679626670112) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10671562903) (lf 3309861) (lf 1071977664975962148) (lf 10671562903)) (node (lf 1564839) (lf 7822284270745919422504) (lf 1564839) (lf 1564839)) (node (lf 8120770585) (lf 999877188910473230) (lf 8120770585) (lf 8120770585)) (node (lf 132507192058031) (lf 720654010268516366) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88521357615255) (lf 3178845) (lf 1071960072789819452) (lf 88521357615255)) (node (lf 139100905906333) (lf 8486529189186280128556) (lf 139100905906333) (lf 139100905906333)) (node (lf 105784551419033653416149022) (lf 990890336124108848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1859763) (lf 9445732842930482954254) (lf 1859763) (lf 1859763))) (node (node (lf 6912598055) (lf 1116985074618228776) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 130307766132963) (lf 108856348934156) (lf 130307766132963) (lf 130307766132963)) (node (lf 68726792364093) (lf 1071986461069115412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 16040452239) (lf 8264952078723155656732) (lf 16040452239) (lf 16040452239)) (node (lf 6375989263) (lf 9372081032898448162936) (lf 6375989263) (lf 6375989263)) (node (lf 136904835670185) (lf 5369266188) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304359002305) (lf 8707709967489032486944) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 13490266265) (lf 3318163) (lf 1153009474127659040) (lf 13490266265)) (node (lf 106114751783081) (lf 9298167905236374257692) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995624981) (lf 4563820556) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056427) (lf 999920069864292364) (lf 2056427) (lf 2056427))) (node (node (lf 120409073885339) (lf 3277117) (lf 999895880608284720) (lf 120409073885339)) (node (lf 12953526441) (lf 9371954888128416448552) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 98416626008090) (lf 16846151899) (lf 16846151899)) (node (lf 62129856913457) (lf 6936768483318561112078) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 53328528793625) (lf 3309929) (lf 1062970465587003460) (lf 53328528793625)) (node (lf 17114325179) (lf 8855274923874838855732) (lf 17114325179) (lf 17114325179)) (node (lf 6510338129) (lf 130853897093188) (lf 6510338129) (lf 6510338129)) (node (lf 16443547829) (lf 990879885126008852) (lf 16443547829) (lf 16443547829))) (node (node (lf 1044936280432255142) (lf 6641602569237720039448) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 57729796874309) (lf 9150548940839411433544) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526599) (lf 1153006175592333324) (lf 131407143526599) (lf 131407143526599)) (node (lf 9445872513900345000124) (lf 846761397710192666) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 113261375897743) (lf 3326223) (lf 1044931877552914468) (lf 113261375897743)) (node (lf 417811) (lf 8855446048566051340318) (lf 417811) (lf 417811)) (node (lf 6376054855) (lf 135805524606988) (lf 6376054855) (lf 6376054855)) (node (lf 139104396091627) (lf 720654007852498958) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 51131384569883) (lf 3342661) (lf 8191345257408394657840) (lf 51131384569883)) (node (lf 1548349) (lf 8855247897879028072492) (lf 1548349) (lf 1548349)) (node (lf 123709890978005) (lf 135800424103968) (lf 123709890978005) (lf 123709890978005)) (node (lf 132507192107185) (lf 8707709957593427836942) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 123708011454621) (lf 3424627) (lf 8781713137456840015942) (lf 123708011454621)) (node (lf 106115691323553) (lf 8855401024664405458996) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490653) (lf 130853897093200) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956185273) (lf 999895880608120852) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 59927477723173) (lf 9371900836136794882072) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794253) (lf 8855464092651374805076) (lf 1794253) (lf 1794253)) (node (lf 62129454227529) (lf 108856349065228) (lf 62129454227529) (lf 62129454227529)) (node (lf 9445881521099733975230) (lf 8191345245313766752282) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 5570207763) (lf 3293467) (lf 108857020432420) (lf 5570207763)) (node (lf 516147) (lf 7896017203845363302440) (lf 516147) (lf 516147)) (node (lf 8120885321) (lf 846775145766289422) (lf 8120885321) (lf 8120885321)) (node (lf 69826572574823) (lf 6936669404126758780942) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 103364831715482) (lf 3260753) (lf 1044938474622844988) (lf 103364831715482)) (node (lf 68723570810909) (lf 9371846803936382615596) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298154428528259072156) (lf 140754065293348) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2056437) (lf 999877188910710798) (lf 2056437) (lf 2056437))) (node (node (lf 29140078370853) (lf 3359103) (lf 1153052355081388112) (lf 29140078370853)) (node (lf 9445602264933327044768) (lf 8855464078357723643962) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162520133) (lf 990869989521211404) (lf 59930162520133) (lf 59930162520133)) (node (lf 17114816699) (lf 108857020432404) (lf 17114816699) (lf 17114816699))) (node (node (lf 12819243183) (lf 9371702679952213475356) (lf 12819243183) (lf 12819243183)) (node (lf 7315496973) (lf 9372026976508780085344) (lf 7315496973) (lf 7315496973)) (node (lf 136905372803303) (lf 1071953475719790604) (lf 136905372803303) (lf 136905372803303)) (node (lf 70926889525313) (lf 792721500716531744) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1253401) (lf 3506473) (lf 1071978764487606308) (lf 1253401)) (node (lf 9076653869361316282518) (lf 9298023796645367906344) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12691900407449651839000) (lf 1062947927880466446) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 140203773485231) (lf 8191075022739054264334) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88521357582479) (lf 3293533) (lf 9445732868219250393148) (lf 88521357582479)) (node (lf 9298023808194401632412) (lf 9372026947921477763116) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025195679) (lf 1071955129416925232) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389599349) (lf 8781713106670514438158) (lf 8389599349) (lf 8389599349))) (node (node (lf 126455515512999) (lf 1026926274868174912) (lf 126455515512999) (lf 126455515512999)) (node (lf 98531217785703672605851654) (lf 9371981922920320254016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155989721314) (lf 127550328307724) (lf 134155989721314) (lf 134155989721314)) (node (lf 114852675792886373586534460) (lf 720660607338283034) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1450033) (lf 7822284264148849655836) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 78073311641612) (lf 13893165199) (lf 13893165199)) (node (lf 9150666052579047833768) (lf 129749620391948) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 141304224751857) (lf 87966299488288) (lf 141304224751857) (lf 141304224751857)))))))
set_option maxRecDepth 524288 in
private def p42250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46928f8c73323e1493e0379249928a213291fc857129e22d2476c94d11d9482e30e83c88c33125490546178c32185c37d4e099c1248fc924805122661ddc89652499c1a1ddc703523f9c120f949289255249e48fc3b183b707660eac24a854109ba135c05580d9083649247028f5f1f62017492e802aa4930fb492c9248a4bb20a4416894f128a215c4268099059601ba92ac3e524aa493e929924f225e0fdc9238ed4a4b7487c13f873f102d493e1f4924ea4ab494492a924d24b30f9492bc1050071495692a80511c1949561f692491c121dc41f583bf07ca04140288e11244a383a928d25100a2014c6d45253a27644d41fa912ea2770fac1f4913aa47b01740344e09a47a3824926ce0500863b52912c54324491ee63dc8510a46b1ec434550138c360f22807ca710582299a7c0c51b0971382691e90e5247a38247c0923b01f2381405d8fb09f03382491f923d2476039408280f924993c6e1db83ab125b24b448688310055382678d83e5007248fc91a892d121a20c4492894f10ae494c7c08e0907ea0f9401d900f03ee383a807c04d20253826807804d1c113e060868f81009a3642929c3e5007203941db83ab23f600ac6bb501383ee404a91ac3b5075618dc91a804d1c194946806804d1c0947ee1db83b323f549361db83b507660eac899912f1f6218dc1fa8925226a253c42b924d012d3c6e78d8da9018635da78dc0c7019a3c6a44fc935113d20ce4528832a47b0fb491e924980a2356a91ed23d07d24924082924f80a23822926c2ab249707dc91c524987d60f940299013248f07dc01d486b926a21aa47cc95111f14916495919f0971490e24a8510a48312543d8853f0a2148fe0d881b920c948f61f680511ab648ee1f280388e331c643ce52398c3606b291bc4a1014548d61da83ab20223fbc0dc8636a4670efc1de92318e661cbc285522f84e61bdc2d2522d87820ef42cc86c30d11247e48f8370a45703740a6522983da00ea7c0c105021a3e0242ec93510b9489e362868aa44b1ec428852238a56357a910c3c1077a1b042cc8684a43f0d0c1a9827ea2f745ec31b521d8a56387a90dc8170cf62042444c90d1111486690c921b0a3e14ac8b0521ba432452c28b9152a433148429b852d2285466e1f0919aa42f03fc081827ea42b0f7c015917b0c69484e486892c8a27144c1e1850ea4230f141e3850ca3971cbc18f91ca8f7f1cbc3df520f81ba10c2906c26f04d6046a905c54109b9235e46b83baa41347e446d52079066229447147458e5a1d128e6c951124d463e396918e849b47341265205854e463a157c23b055d0446137826b0221480e453895f92c2257a900cd55009e3a928ffc48f01e202521afc27906bd47f609f835ca3f7017404a51f992a222da8fbd187124947d604a91f3a2fa20a28f8c07b082611328f7c833114a22fa8f6c045217947ae481894f11b1225e4b08896a3d3390c79d80451ae1479e73b91e5808a3ffa8f1c0bd1e15478685b90af072242828efcf191aea02bc78551dd8aee1bea08bc1170499472639682a52391476e39685ef0e85476638d8254a3af03446ca424d847209328eac72f0eae1eea8e9cda91b4e0e446d551d18e6217642d3487d927221f28e7c8ab129725344a54f098ebe1ef2445c7170f3d095e1208256822f222c4a44113822609e408b48b19e1202f47a64823904622c249dc72d0e2a0a743a14825904a24ec36d45a78aaa169a8e6c8a91117255c44551cb8ebe1efa447c825111e099a43dc8ab129a21ea8e4c70f0e85471e38f8254a38b1cbc19187bf0f821bcc8e1c1e704fd4706121872f0ebe1bea129c24104a509561208254855b08ec15651bf8eae1ef24d4d1bd00d526864d48467134146f645d91bb926a213a8dcc41308651e9624d80a284a3090412847a18f4a1b7c3d051b793a229741648a6aa36b1ccc03c8413089546ce39687111379460e53e8a7708ce29e24e5c305066e099c8c188a68b071cb44e5457d8afa1b842c143618846109c726435d86c209ac1ae51b196f22f7c3f28be297e32e045f887cb17e50d461a8834104fd247e45e85d3103f207c48f51af925223be4a288b884ef09dc1ac4883916e2544477475d84ce220c4a688928e931cb415287488ce3159c3538be8886f1ccc33883c9082e14143ae844b04f21efa217c42f0dc610da54cc17b0b5126f61528746937726ec4de89c308a2271a544c2a70e91272e1538746938b271454c8a9b08a22a424e2c9c5152a115454549c588b6119c54449bb9372270422a89ba9373116c23389b8937f272c4e28455137d46b60be85550b4946ae3888740a35301ec284832508961bc43df51a783c61a228d2c3d70ace18d28d1c4b9234320bc8cfc93511f946761b183d70ae20dc28cdc6150791466630883c8a32f0d8c1b8816d232b22f443bc90d10ed464e24e86faa32312841e4518f8e1e1d128c6c1890ad605a28c5c1e1007546264ab893ca30f253c46051858d3218d28c1c961111d46064a78834a2ff021c13f517d929e215a41bc85912a220da8bdc92d121a20c28bcc82d10e7251443942658ad218d212ec25d04ca0cca383c4af0e0e1dea8bbc4010d1945d6398817b04fd45ce18f875f057945c6202803ea2df0a8409d808a8b5705f42d5516d82f616928b5c0790895064e0cc819304fd0cc614182c10661) (q (ReplayFast.packedGroup 6 0x23c64a2891c91d3251447848c5928a23122a9c94f0aa523364a788cc904f253c4134819929e2062473c94f126123964a789028db7250c36d48d5927e1b6a469c9410db5183e491860e91a3248430745539226154a208c8e70821233e4748410919b239420843bb91a60eea449c8d10775224646783ba90db23541dd4827919a0eea133c89304cd2076448826682a721b40a94017904e005a006c81d0019206e40d800c90432084006481990320032902c3d724b1476e3969204a37f1cbc8df51b3854a476a2d3c7310b4d46a639791a8a3571cb48d549bd8e5a26f28d6c73123592a663988a988f771cbc3dd47c38e5e1f0a3dec72f0f791d1e39687468e871cb43a147418e5a1d023e0c72f0f8116ae39885aa8b471cc42d1516d8e6245b22d2c7310b4916a639885a8a2d71ccc8b544498e661122225c7330895113e399844e83f310140fc46ed8dda48ba2f7c5ef236520ae4158de6a3eb0ffc8c54909926a242245cc023016a01748fa802a905743d41ef882b21ca422c6838d0324fa02ac7a580b51f3e411c0e090d906c6109c2b8922d06ea0e3c1d088b921e625140cd8929004218d404480870c0a43dc0f192a8a45b43d482390d90ae20d8c24d8d071a060dbc92c88b90772180c302894521ee24a448383fd03c618ec1e4922d21e615f495687a501ca03f407b90f1255202241a7814d0a2a151426484f921f24abe3e58b6aa55b078c1b18181123e161434492ab844e069a954d239057209fc953c5a102fd4a9687c92a38e6e175a944c5970df54a0e1fe83c8a4a71264929527da1ea0f7c0118f4b21b20d8c2139047038215c401591ef06e9213e87a83df004603647cf8f4b00ba436493e838f084e0e84879819b004201fc823806b0382213c941802aa4fb43641b190f507be008c93e482b9bce20ac75b928901563d2c05a92971f3d286e3d48a1a906b065c0c89217106a050a944c8c121ea379c86c8365251121364a2884d00d54a8621f83bb06fa233c4a888c2a53f0ef41e184d8a52f03e43d2529583ca09fa49bc90d126d4a2694d83df00464a22945c7a90cd949ee2029228906b485c10f8036905720ac2a2908b06aa00441b290f507be43644608835015605247a580b5084e3e7c1b780fd116a43c44a7843f252d23061c990d8906b43642a28355002200941b290f5251643cc366819b046649ec0e7894f106a2304498837d087210fc8788495252920ae6f390d9005a43d4415908b07264364008836521ea4a7445a894f11820df421f92990a8243c294ec3d706e24a6e2b89046a53302ac6838439087e43c424a850f1e133e7c05a8f4a8a1f03f40a4850d0a1e029419f84011e1122de19f81eb046520ae45b8ec31aae3adc1e880231d660e4429b840f11b62544415802b03823a2a94bc8c106f949ee1eb882924f54a56012803301ca143428784010f4e43dc949c6050cd94a462c585d0a51f100424a85410a194a360228dce916f4a3445b8de6a4b30dc4704d1af0c6922de946836507a20e5c6f18df324b2103c46d8951116e38246b9528d87be00941b2804521b20e4c7a5927d884e49f41b7528b87be0d942b3928986e249f645c8945105a49ee01592678382411a92cc5371bcd46260cd8020a27f186c0f181a6a273099c36d9189112107e60fc803a876f0edc89f913924ce4502929c4970df545ce8b99284a283494c1f783f122a144e61f383e90d6244e289fd259076e44fc8a083e724fa49ea943c0e5007149f6026927ca4c3067413f40b1a4c2031c05852619b5602ec7c1513f87ca44fc3d883b70d224a1289fd261227d225613388b3112944fe1db869107ca44fc3d8928490b3254442c528583ee49b2941c935105d4a0630e81aca4ff1cf440b527d9c321abc70e527ba0361abc80f5141a4f644cc35c9140a4f71abc3589136a27f49ec89983eb227d49ee34c86b1226949e6250810d014549de4a8882aa4eb49d405f80d11c7949d672680b71cc949ae121917287630ecc1d883ab085612ec1b788fd91fa24d445d4fbf9f7e387c05f8d969f7f02ec0698fbea4d31ddc31b525783e609fa15ec243063a0af2928c1f722e149161da83b307561ddc9224a898e5a2a2278dc2430579215e42b806b129e2122704c42706dd0ede70483e7076e0f9493483f31d6e0fbc878810507e249ac87b444d8a5a12e21dbd2691c120fcc1f783e724ae3b7c77183b701fa398c22680bb1ab911361f383f307de3b7c1f88ee5020206e463783e5076a0eac6ae8f1b0c6e1d8c3b887771dce3b742a187b1092a142c2268ee124a23b1a226c6c110261134098841309b50ede70483f307ce495c1db8d5d125b033472543b79c120fcc1f392571dc60fc477283ef1dbe35740dc83b7076a0eac93a8edd0eee24b293ac3e5076e0ed41d592411dce1dc4496c92d0c6d49ce399844c9233253448c5257a4d238241f2924724ad49c60a4814505420d62937c5410291495e1f883ef07ce0f9492b9150a48b491431b493d927a1b6a936c61b0d1549ae0fb803c90cf244443340b18162364a934ce0907e60f9c9318e0924c2499e1f29246a4c30fc41f39260a4cb013470d5261a4c2386a931cd5d009a39ea930c04d2039497e29784b4a4bb12d492ac8f911b5249e493895111b5382670490e500a23792425c951109509e613c8356a4a30edc1da83ab125a) (ReplayFast.packedGroup 6 0x4a1649b866aa4fb0394910922d1f3d48be072860507be008c414922d1f3e02f4910522d81fa48b2910d17d0912488404a41ed926a43d487b819321de07b491783b7070b0f7c1c2522f8c0a0f7c01188311052484c93386370ede43e42a1922da1e2120c914c82706c64362912c425096948860058826943f109425e49b98912253602e8098928b162c1bf491f86fe19ac30bc937119107b60c990ef21ea185c87a83df01560e1405590f703da439487a8605032643bc1ef80231a06341c4188829105a484c49b9249123e18dc3b790f906aa052c03f808701123d2c212806b0016209c240848321e20fec28887a70f6a19b4334894304fe073c2c2817e909f1b6c41cc89d055907b687a819321de07b430bc14906aa3d2c87c87a1019e1dbc2968a1e876f033c7a541ed87be02ac0f68385a4ce00aa0f6c0ab00220d940ff860507be008c08e8d011a0a20c44149213126e461c4138487090a120c87881ed0b1e162c8799267124618dc382876f09521b6c87c882306aa1b345b98a3f060e0cd20f6c66907021e9c21c8512832743d442781ed07ca064c348838521161abc355869921f243cc87b86171d6e0edc2cc89448c2f15141f28d031a0e0fcc1fb90e521e2166424a87b10a16488434284450c321e2c30b4385907207b41f283851d6e041487883f5245243da1c2c83901ca07b41d990f507be0fdc8789267070920e60c981ed109e43d491d8eb707ee43c42a089b8832707b41f2819310723adc460c10521e20fd492390f69073247c87a83df03da0ecc0c980e510570fdc878838581fa3e7c45c8f4a832707b41f28955126a07b41fb90f107e643942a083e5092a143422383f921ee1ee448f83b5109e43d41ef91ff092a15041ef8d031a0e20c4416921311de18d431b855d0ec6136c20d90d9234a0dbc879838f0d8616640c985fa83db43d46818d0710561a441c2894d0a8a04e487c86a70d2a1abc87990f7211620e475b810301fe07b40c98232907343d4415894d0a8a43e4357908b0d4e43cc2a090f1070a04e409b80e50d22489441c88c5033600841d390e5087e2302912c19b046600840e783a700660044872494d870a20ac42790f51a06341c4a6908b0d5e1a6487c90f700863adc07f81f9242e487c8b9c089029925361c290f507be253475b80f91f3e499c8b9494d929a0e144158691109e43d41ef922524ce49f491688b5026a0d548c390f90d4e43cc0cd8021074e43940159299118148961c2882b0d22213c87a8d031a0e43dc34a869321f243cc1aa9224929b0e144158691109e43d4681882d11de48bc87b92851d6e101407c894ca50b24d493ec69107be499c916813506aa43e435390f3033600841c783a721ca43641b2929ca45b340c683814d00ee02247a59259128648b292cc0e5020e03ec8788f9f2483123c45c522f8d221a5434c869321f2422c87983551a06341c912c19b029a08cc03b8089064248560ee827e870b213c87a83df070a499c8ffc7a51e1200aa4dcc9b921ee489449a89b921ee340c683814502920224043833f06aa09fc4a190f903ce1a9c4b090f293731a5434c90f91372422a1c2c82b109e43d441488e523fe151487c86a70d2a1abc87990f7211648542a090f10a2a0e1489d522d84fe079c119438581e2123c27b8439087e43941fe8599074e0e12912d2511d6d485675b917183da45c28ffc84f227620b4924814500fe3d2c05a805d00d6109c86c415d82ba20624dcc355029120ae87a83df123e20ac75b89b923f703e47cf917392623d2a8a0c3c5034d26e64158eb7109e43d41ef8023137215142a090f921e200e420283ff006e43dc87281cf0c0a1ea41b2866d12662244247913b8f4a3e7a4dcc82b1d6e213c6818d07028a05240448087006e0c540f7827e92d30ffc01f482b808620aa4b3c27f12c3166c0bf49578c0a0754336495580723ada4a8c1af0469253e2cc8388929b45cc9254945874e0e224a1c191032e09fa460c01111820df24a0c42700d524fe1ff80389273078401b484f9e9603647cf80ab21ea0f7c48f802b105245f4427908b12720f948fd80e50072010c75b4939815643d41ef8f4b123e00ac41480d91f3e008c49c8eb7126200e4201840507fe43c487b90e5091e181449ec365104d24e642789358086422a498c0e5020a22e4469c48f21e1054e0a988d2909f02ac427491fa4ce43d233cc363123d10de33c84369247008c90a4921880248923dcc4010f711eb601391fe8e5711d44dc45938e52164a1b7c36306dd0dce1b1837286eb0d8c1ba436d86c60db21b8c36306e10ac611d82b088871cac221473b8e4a1cea393c7270f590e061b283808137009c04d4093804e024a04cc0270131025e013809686f70d941bd437f86ca0dfa04ac0270129093e11c824e80670094019437d86ca0df2198c303066100ae011802a91ab23548a04911880a4a1246ac3e7227522ce2009240913b22cc44e48a5929a2352133c94d04cd20864528820914722944514861914a2182429c8a510a520fe452883e88232544208489192a2224240dc951103521c64a88870802f244400b48479222211a0a9c93902a5211649c8844923b255c49e491592ae2552489c957122922664ab889890c7255c431488192c22202486c90d12d1228648688a0919f24d44674903926a259a479c93511e5))) (q (ReplayFast.packedGroup 6 0x48ba962c3d525bd47ee48284f6813f027c9628eb6813f379c86c83d9013e4bc48fd893ea58b027c0558de721b20f64015882922fa4bc496290ef126a43646f383d9013e02ac015882d11de03bc82392f321e6071c0cd86c925ba08d297bc3ff00754bd60e3819b0d9208ba979c56b0e163d2a978d0e521b2379c1ec809f015600ac977c82d11de4bb2468c8a511a14bb67a592eb87264ba6213836ea5cf0e5497047898f121bea972c3e125c71e3c32652e18ad60dc296fc42b06dd4b7609d8021071e0dbc2158f4aa5b71f0c40952d980ba3e7a96bc31f25ab1d7c3e151dd8af24772969c5550b494b46209844aa59f184435f8650a59b22ec8dd806ea59721741dd52c78aba1942961c6110d76194204fc09f1d6e379c0d780ef208e06cc84592af8c2a45fe0f081a69787123c46b88610129027e6f381af013e411c0d9913f2115190e2448098813f379c82381b3211643dc86c83d9035e03bc96190e5013e43cc364819b074e08d409d8020813f43646f383d921ee411c96190e501de18540558d031a0e16b42b581a703563d2c0ee81df258e43bc070870b0856027404f82bb1176467c3238643043e250c0a592cb0a2a43c45e0c4830969191e044917e8c873d2c86c90ef085603bc6818d07085e248487883fb07924b2c13f834f046a1b2c321864721f21ef45e192af17814b2e223807c9243120c49052c980de056440c52c787c2036478d86df0dde1d642bf8654a58b02ac07780d91e963e7c02e87ad25654b0e1fc80ef1a06341c00892bd21e61b240cd8235045e0cfc098834f02760e4c0ee827f00fa3d2c21c842706fa4b0695f836ea57b15ac1ca92bca57f461c45a52bd86e2162c45a918706fd4aee18d8f1aa57313dc95bc909118d4ad61aa8543046208d40ef8943010e040450f45d58baa05842e852b3a1e24ab624a83fb233543d687a9266a53b1ec4285527d880a491a933c05d0172025291dc761057948be02e8094a45b12242418f9f01fa43c2914c181046518ae21984de8c4f189c25d462988560f6c3158629232312ec47e870aa1eb48fc3854981916a12244134955880246424a8cf1b2501248628b84b4905720dc0194821855606aa2ccc14b00fe01aa1c2c48909063e7c93c90f083db214c497419380de056441040ef9bce43d41c283e501de064c87b81ed248e3ada0f6d26701ca0ecc1ef882a83270fd41fc90f1020a3ada077c19321de43d41ef9267130243d4077838507ca064c877895512a243dc1f283b507e60fdc87290f10b3207b484545998d221abc35590f921e61ec449085991a030f1c34241ed9062484c933869107be07b431c855d1a0243cc0cd8599074e17ea680c56721b125461fc923b1d6d0e160c990ef21ea0f7c9338385130124f60f18232870b24f41c280e5032643bc414922f1a0124f687b893d105203bc87a869921161a5487c83550d2643cc348819321de4a740cd8950927b43d43028385032643bc1ef893c9a033adc08280f921e23e7c2418d00927b008c93e922d017a3e7a1c2c93d24a243d40c990ef24ce0f7c1c28980876f0d540a143859d6e24f487a819321de03bc417919f070a0edc31283b907be12e428b90f1245243cc49a81e30336341429690f8a453100430186910d4e1aac87c908b0f62078c3454a1f86aa052a1c2c82f233e20a449e90f5032643bc1ef802324520f7c1c290f90ede3d2c067852d143d24f687a819321de499c1ef893d13014a6e0ef827e927b43d487b860524ce20c490983df127a18e494d90d8927b43d40c990ef01de18b441688ef07be436421183749183066c11940ef81de3adc49e83e5118224f41f280ef12a922661998899115124f687a80ef1d6e499c0c990ef07be24f4072810501f243c47cf8483017a3404910c829005534060c990ef017a43d41ef802322fa488404b86050556492c87b493d81de3adc0c990ef21ea0f7c49c908b0376260487a819321de03bc75b893d24a243da49ec8291d6e0f7c01186050072100c1ff90f121ca120c49e40ef832643bc87a80ef076a0fe41fb90f721e224d493383df03da18dc4978833130107b63b792ad0a8643e2077d0f503da499c1ef80ef245e064c68052b183c6341294ec3df130148be7a58829105e467c87a819321de24d41ef926724b2033c07280231a06341c93e83b911723e7c0f180fd01ee43c44a18d0521f21dbc7c04d0586aa1b1411940efa1ea064c07783df24ce340687789819e9625ae067802a81df03bc49a489b89422482385c42b06e903be0f6819321de43d41db90ef253a03ba226c8230db503be01183df24ce25ac0f186090c0e0ee4417919f1e9626040778f9f089a48bc87881490972146c20fc35521f103be1ef882f233e2604933882922fa20c49098d011a0a22e44dc80f101de0ab4878889b255a18ec25d870b083e2292956c7630ede43e41aa86c525531ec4409529d80460f7c877926712d6078c1dc882f233e3d2c0708981089a43c49178517097148be6818d070ec61dbc87c83550d8a204c0a582330f66021c4a149818a2a4892226c82f233e128449090f90ede11321c0c585070125ae0ff8831242620cc08e8d011a0a18d431b87050ede1d9c87c83550d8a0e1446b836906ce25ac4c086db060e208c19a43858902120c49090f083db064c87790f521ee07b41db922f0709) (q (ReplayFast.packedGroup 6 0x3adc86c91f502aa0e4c87240ef80c6379c07788d310af436410f809f1bce3d2c87780cf085e109c04489d51e96033c1ec904704a227cc0af816300561b868f7870a81df379c07789348a1f46ec41740ef8a1e4394077821f1e96018c86c842700fe379c04f8d031a0e1b2487b8f9f00ba02d442b86e0a277492442d50f78f4a04d407d88c121e7077432346e1a62a4aca0aac21f011209448238f4b02aa43642138de707b20dbc8f786e08a1f03bc1f0821f1bce018c0aa90d907b2027c1f9801125da0e4c45a918706fa0dfc21f858521e218643c791db0a1e234e0cd89348a1f17fc32085fc843f018c0aa90d91bce027c6818d072312143c75b8021033a065490b893f006e050c0a290e5062a0d642a28393043d05760ae806e8a1f018c0aa91892116010c6f3441f8e2a4bea1c2c0f1117105560318de7013e03bc1c783a721b243941ec81551d6e4ccc87883ef087e0e1403f92ed1e9622d445d8427230e46ec479847b06fa145428b8521000643bc87c806b07c21e3c05a930109b90e1620f908b1bce055475b9047036643641ec838f013e3d2c213838512620dbc87791ef23fd107e03183a721ca055475b933321e210fc1f78de721b20f641c7809f24f63d2c87b8427070a0dbc87788b522fa239446985150a8a43e43d484f509f6123c89d41559bce018c86c83d9074e43941c7809f07e60044021908b083e4bb47a588b5117622fc2139187237620cc1be904702aa43bc21780cf263e25aa20fcf4b00c6411c1d390e500220fcc6f390d907b20d8c1c78023013e109c1b788b5117622fc8c391bb233e20cc1be815521de033c4b5841f259212d402e8481245a028c7cf415580c60e9c872843f21e210e46f390d907b20e3c213836f117e20cc45d91bb116a0d8c011809f01de341c1f086190a8212543c792990a1e00ac96c92c880c7379c6818d0721e6018c95280891e964cb487b815521161a7c82381b3031243641ec83a10ad624c433c893f0b164392986c43f265105560aa90f31bce027c86c83a1043e43cc952815500c64ccc6838d03011243641d0807f1e96109c87890470ad6379c1ec8371117623cc98690f906aa22fc4198251013e1b840c88545242e0522952c06302aa379c04f8d031a0e008482390d91e960f6441a908b036624c401b814302f2496614f819e926303e44988f9e80c705548798de7013e3adc86c83a1043e018c49a421fa1b23d2c21390ef085e033c5024063a1b243cc823856b00c602241288de707b20e847a5842706de22fc41988bd103e0554077821f21ca1b840c092a48dc303bc7a58de7013e340c68386e123fe49643238615038e26360ee81a68dc300a44f8815f13a5087e07783e1208e379c75b90d907b243cc1d08f4b084e0dbc45f8833116a461c04f83f300224af41be90f7087e4c4c878802b0c3215043c7929880c7379c75b893521b243cc0aa8021208e15ac0cb8de707b2008c04f80ef1e96094498b90ef019e1c2c21588b5117622fc8dd883312d606bc30a821f077a018c8728389227e069c8b691ad0dea1b8421a8a1080c70d8c1ca8011131a27c403192c8843f03bc30a81550042027c6818d07034e06ac0ef8221043e250c329814301ee1d6415e5317a1b243cc0aa8021208e15ac0c08de707b203bc99a90e507420dc445e881f254b4c6498b90f70712071c8b6861325494cd682390d907b243cc00892bd263243da1c2c09f070a0f74067842b06de22d445d917d233e12d428a814501ca03e49338f9ea6670414998c40300714cbe21f892126164ca2996c40503f23c2690b80389283123c96e41559bce43641ec8941211605541c790f3208e06cc2b58371117e20cc015932301f23c22995c5850ba54c8e49f83a8a60b151426e4941a1e64c8c0aa927b21ee027c8238de71e960e3c87990d907b215ac1b888bd116a22ec40f917d237623cc982929711a63e7c03f805d016a2502982d0d9071e43cc2a283a921f2109c1ff87370d364c142e884390b0a0e32469c09f252e05147cf80e5020a234c96e532987e2162c1bd41559bce3adc0aa8934a64f47bc1b84155a1e60554991441f813e1454296841f02994c9632983c90ec6120425d5323a1b243bc211838f1bce0f64823856b06e222fc419809f1e9610bc067896b142200744ea815f13e64c8638f8256a63f01fc00f8071263b057c4ea531b81fa028a98cc1c7227d4c5e1e283fd21ee071c95241559d6e379c86c83d907520e3c87980ef1e96109c1b788b522fa05548cd8495093643c47cf931580ba02d43d65313835e44fa0aacde707b20e3c213836f117e20cc45d88f3237622d48c088bd103e21dc1b1809f01de340c68383e5078a0ff41fd90f721e2411c2b581c7254a006c0aa91ff0056039492c80b51f3e069c07b81cf03ba09fc019834f000a05340b6854500ca4c3487c4155804605540af81a7039e4c4c001802900dd4c4e8c088190066017489d53118d964c3e3c78652a61b1cdc290847ea54b0f8495286530f1e43e439b869b0bad4a9634886cb25494c2e46288faa613207c2eb5307887e0df2982c5150a8a11e439b90f8a607071c328530189363e7a97fc5a50dea112a95ec3f125794bf625282bb014d4bee14e8744a277039489d52f98932126c78d52f38c2a071c0d352f187c219343ca925307914b7e07292dd816a) (ReplayFast.packedGroup 6 0x441f980328b3f167c1c64aa985be0b245ab45c180863b1a261c4c3028a126c24a83c30e264dd491d8aa906a60d0c1aa811b2472170403d827b0b5a0e341d4819f00412aa624d923b0cf7204440b867b247116fe1f4851f081d16f62df85bc950f06ec0da81b91b7518b63168abe950b0f1c1df86bd0c9926ee38192d88e573ec47028f5f221244bc76a868187b20e122e6c3c70786172e398872f0d0917260df8db88b831a0433b880c88af26ec2e085c908ba115c5dd45c9976a11a45e745c188de1cac2318bb28b7f17042e485cd0b7e2a922e4c5c11552171c5f445c18b92173c2e18aa28b7b16f42e08ba90b8a2eba2e0c5c10b962eaa2deca85150e16f45415323887e3762940c7330936125403d811b247609c4190928124a5489e24c849b03ee4d440a3935d2495471630283eb104d45fe3d89226a2f7035c313508181ca10e427d507b83761a6431b507381ca1432831c0bd0912025282cc48307d22242826c3830d1d1386008837e89b7136c1df84e0a07f467c25e421984324dbc7e94f898f5213e2797c8e51169086610c906a99af0f7c8bd802a94370d2411847a581b21e9250cc43f137b00441be4835894203f42864219a0b2371c028903f008a3a5c4de9083106a4ccc83d821920e6120c1f583d300463cbc9b483bb233e4dea41ac60522fe420210ccdc700a240fc4de908307d6011474b933320f60f4c0118f2f19b2335c10c9081209a45fc82c8a19106a008499180e501f23e2424792cb25b928668268dc7008a3a5c999907b00a240fc4de908326d2336466b80870112340c28f83ff20c6113c21f8a19026e151401b9085238a286a82cc36320b145fe30181c722fd413610c90811b8e011474b933320f6014481f83d31e5e03647c4848f209a22e40728938a09b06bc95742199b8e014481f89bd21060fac0228e97266641ec1e98f2f00464da410c860501b203747c4904d091e070c45c802b01ca20a449f882706ca418a9c0c9b900de0b2c25d537f8eee12ea933c48924cd4df630a81aaa6f71094490537991fa12ea9bbc8a312014dd61a6814ca6e72184480537186de23f425a536f9b8e013c8355369a6d2371a9b5c0f900714da679780ab019e02d406090731f123f4c3d280f91d2e0114835522f838a08aa46bc3cd06dd1eae1d480208c4f0efc9b3421b8c4e0dd210cc3d11b8e235c0d7936b009e26f47e99083266618141f5869720f63cbc0158831105224dc8be8219006e039407c8f89091e48ba10cc1ff039e087410d82190cda19ac50189d90f561ea40b9828b10f5235e9b488d70d2e49ec84148d783c20f440118621007600dc1f283c507fe100c20280e520c641ec84183650c0a4dbc0e1904d03520aac15b8f89091e235a9b7ccd919ae27a402786cf1fa60d5408180ff26db250c115536b9b8e4da6028903ea6cf0adc05349bd808a49ec74b46578f821eec13586df0e8917de2fb89bc8c9f193c1e08656a6cb19dc9b1c17d0b4921ee0c7887b066d07ee0fd810300794d861d380eea6bf2054409870f13794d761898f1a86130c24199535b8cea1f02375c6dd0dd610ca9acc09d057947ae1f4840f23d613d29abc6110ca51efe3ab87be9f03120c7c05355892a10041e453538a32103a9a7c58b269d45de3d89176a6a348ec91c534f8ba6207c464534d8eb206aa9a5c3250f854d2629886a1081d4d1e2079345895218c29a1c17f242d223643e888c92270f1c3284879922621e29a0c53f253b100494e533f8776467c259533d8e5a17e299cc0d9267111461be845108ba01aa99dc78f0a8a13741e3864ca67303f40a448e386aa08d241fc83f11c54cde41388d8a2e31e3c26b4eb587da3ad2875c40f21cf231446e4fef891222425e1c05d17853ad61f383e907d63fbc87590891d6a439c0829170a66b013c031518d8ad64634993d19506e14c7e1fd8388a40b0d8c2b386ab2409255630d8954a50b1c7c129486da50a21b298bc1cf0d11187e0da861e91af235c43080968c3f1814980893082d346540b4410f9a06043c01c449f893e187c1e45301a42621b253dc58b14f54bee2b88374a5df0f5421592c511fa2f02976c76f0a6a12f296cc2890e754ace0728094a54b4b9c8ca918ca533159c902529580ba234c8778849075a45f404a494f87ae0dba3afc05d129d0c7e3af831f0f79497e201810d007147ee48a8778a117467c1dd483d926e20f27f8c85923f51146232845106f93d2e462885a9bcf108c92f49318ae24392031cde700c63fc44988eb71e960ffc845518587c21942878c8330055436603d844e9e97379c0318ff11e96422e86c908aa1cb18148c250d99262462c75b4f4b92623adc20190f11e9643946f380631fe243641ec92618726495e04184270a4610fc441c36f110611ea916c19524c147fe0f092f4a117013484550f787ea209a681c0391a0600ea877c42711a646f41b75047a64e00aa7cfc8531201341e0f792569a070c8494a4bc18a3a2f0244ec89d0db5253e0748945891e025249ac3f1128924c66f3806300823fc210fc425043d234e213821e90af0174035421f810601aa077c3fd129d027e308928280c7018c04f885680c703bc75b821f0112018c6818d07032a191c90b815583e600da04fc0ef1d6e3d2c6f390d907b2027c8238155211606cc498893f23fe4bbc872415581de)))) (q (q (ReplayFast.packedGroup 6 0x70431a539f86de23f4259539d80f6112a9cdc4a1088a10629ccc105127d4e5e47d939591de0db29c9c7910c9d45c624a853f22e14e461f09170a71f12548cd513da2aa0e4489e4ff7819a03047fb535d892a0fec285532387fe0e1a98fc2a106b549fe0b0816305cd49ce01b81e503d2191a4dec3f31379491e213806ea47700ac41688ef25d1489e05b805d0f5947ce0028166a09f214445082e68a07140c19287c095af2b5c7468e970ace3a6256bcad70ad615c477c4ad79d9e15a47664ac9a4e64c7c2254ac787ae0f3470c4ac387b20f4c68749eb80ba02648f9802a93c709044f189eb15860b344f049eb93c60b2c16489ea9567322c1248cc493c7090c1208ac915660b7c4f149cb84860904923427da44e09f24d0c9a115e2102c56b49a18812103456e467ba646374a31dc78b24fd173606e82fe84f709ec5688ac305822b2213dc27b158e0b2c55a427b858a0b4c559401980324d7413d83c7078618ec3fb88050b9a413c345463b84f600643c9863b098e052231dc49b092a48ec4e5923903ee05ee03b811a80334d740bd827b0c760d3440b881124361cbc3d986750c8e00640bf463b82f6126c24c89a104f619ec1a1938f26ba48e40f886eb0c8d18ce31983af0c754e3e9a8817b04f6126424d84db134204ec33d536fa6de30040258c2ea6df010c0288c6ea6bb090c91c81f703c631629acc1f103ea09fa9a8c0dd0f26136a923c0dd069a1e4c17e4a8583122a8a0bdc17b092e2a1406e87930866136a542c17b04f60a9c3a386c10e5a126c1e383c3150a176c344868503c649ac0d5924703ee316492952478aee073262cd38b18b12a161e3859524a6090c91c81ab03c607343c78a848b2b16542ad417b84f61b943c587130e22136c54280dd02f61cb41e3904f039a069a913c1bb0639413e0f88eb783ea191a0bdc27b0f161c4c26d813b0dca1cb41e383c303c61b1468288130d1205ec3d98646934715c42b48dfc934349ac9ae88108d030624124816e898b0924723427ba44e0f0c24d849904f6037492384c701561254240904f098a1a049a88a850af23ada395c3d70ace0e7c1b84681878e06bc0d544c58936126413d80dd209e0efc1e183c7248e131c26281af0352078c316872b138118b635e9356898b489c1e1849b093209ec06e9247098e131405584950d0218b41aa81e302964d6491c4723a3de00aa38fcdef008a3afa316c9c1039a47a438f862d0e4626840228e8904923a7a4d0cdcf049236e2391c063049240e2316c1cd0c5a052c9068251134518b61a982510e462b0c55e88090c591c7e38f87111342268e55d8ab908d2267a4d0c9a100ce2b9c23a8ae0934326844d1468189020efc35e8a8526ae15742bc81c70d01489e1e183c7093609ec06e9247098e131405584950902489c91c81e326de4d440d58a85035e15749c78c5924a615dc340c6811ba237546ed8d551bb235c46c583cd073e03c402e8371247e0252340c6811d4a3aac75083d3073e411a340c0451e7642d47c78681213531666788c59008a304a9c7c49b092a120475b857724a64e2e9c7804300a231aa75bc55d1d6e271c9c5938ca71f30ac0258bfca71b37dc0258d58a7174e2c02580631b8238546c98e17049203c402e8189012a05bc439c87310b54e2e6ab8d5d1aa6358c1e6839f271309240c4938786e24e168ca816e9d6f157402180511d223adc7258ee104920624763816f07b24e0e43b883100554dd62bb9252a6df1ccc3968456a6d3353c02e8d4ca6a30f1c13d80dd244e06ac91c81e303994a066b0804b1bb1489e24d849904f60374827d35926ba052a13dc27b26ea489a5d2c43f173109ee24d8495028a483413d8ba524760d343c9830109b6371e3908254974b09ec1e381aa8e571cac5cfc5c91b9d271e6a6804b1af127064d98ddd1aca012c70c49b3936642e40228eac936701440218ee28e57070c0e09034863b0c7484981bd20810c760db81b3209d09f65438def0362372213dc4950936051413d872b241a0c7491c811b03e2078c13a827d033e05341a681cd0f1e2a142bb85bd24a51cae91d82e9029909ee24d8145078e09ec0d59375247509ee0a2849b04f607140f1935084f74dd413d44c39b8e15c4718427b84f6051424a849b063a046c03d83bf09864cec0e6427b828a125424d831d023609f413a920d078e0f0c2de92530aaa09ec36085770d12078c0d081cd069a1e4c12a82fc84f712540a2849b063a046c13e82750b7a494c2aa83c300f6167c2ae81af04f603941e389b30d12073c0f1857d0f1e136c20d848100420e3c39589c11ac6270e0258dda938301144dbc0511d5526d64da8e17079a37f24dac3d907a6445a4d9c6bd0af916f63c5871d09b50c76190831d2471130e360814509360f0c91d9239029a19dc404838d075211de23b84c30b7a26d422d89b68b7b118c22e8ba4898711dc5cc89b308ea2e7a23bc4c308ee270423889c288ef11dc2398bce8987116422f8461138d09ee24a849b028a48341e185ad0986136c3c9878b24764a044e5811b04ea09ec13e92532472167c0f1819f0b7a4b662d683a88b7b16b41e383c30e8e05343fb88050d0a15542de49cb864248e2100c20102e2272a261c4c3175f125c219472b8e562ebc45a837321363b1c0218df6975f46048be8b571cc6392c96e8d5c96af) (q (ReplayFast.packedGroup 6 0x1afc1118cb91882328c06e881b0c32348c69782b5091e03c41c7809b247e0dc2a16c7990c2a1952a13c3e11a5134ce364819b12b632e2111c0db056e4e8c11182fe90370d8c012823f047a004440c881b116a230c1b89427072234caa15c1dd03be191a9edc3e127b5256e1a4823490fb21f44ad5429836e06f466152d5a5aa5056022804319dd4b560e38045282a4bbc1ec823d047244fc6209429199e06f46918d330ad6465c1c792d4a85301141b18025047e08f4008881b118634cca13c395126950969048370a82b505402294251a4550560e392ef008a0d8c012823f047a004440c886f284e0f8430a86c9047a08e4328855d282a333aa13c045001a34a2a12c3a725a94bbe0228062a5ab011415a51db8936036426e4adf826e1e9215ad2ef001a34a41f0804319de010465c91db015602d401480cd1946018c24d879903960d2404f861909ba137c2e68301188234bc2a28721056a4b5420f8d4323721ea45768adf08be2c0a8edc0411972010c677800d1a520d8c012823f047608f411c91db19465094049802f103221249235425847e08f411c885f10b621dc924806900fe00848c48ccf030234cc2b5816aa3b70f841ec823f04720364213806f237620bc45d802b06de0dd40d7855d074234cc364819b2312193c99d91db0c01508e18a81fca8431e64882540f8c2a194a006c00d117646eca0e92ef808a324251cc48309ed003602284a7085e0f6401282391922033c21592c525de0034a07804300820e844249249005e33bc65c8d3322fa23ec8c48643280602246518d2f01fa425c1288a38a83f0adc050541d8856502aa0dc0cf258a46f49774643817a190aa0cc42307264e82a0bc23d047215aca0ac1bd02d9504e0f18230a823078c9d14643847e08ec321540f871e0f64022842306de22ec8dd940b1921503607d833f0291502e11f8239019e01ba26cc4950a821362a03c23d047205b2927d24f1059003611f823d06c64bbc8dd800ca5df08fc11c842b00dd310662080451a79441e11e823902cd24c60da8930a20b126c06d84dea2070f341f5869d25ce43fe904840ea1f3031497750ed85da0bc40a1509781fa425a871c1c50566077c0d250978942035c05150538c2a0acc0d44ffb8a4610fc1f784f69f4f4b74213885b11de4e827a8c42725f53b0e87c8df39be60f4ca038ffb00a2011484b8ec324f64ccc88390ff07d6438c1b191f521da3d44881851f087e24e493d91071be6008c07280f91f4e123c27b8905112218148ff91049ea337cc0228ec300a2425c87194071ff64ccc87f83d321da078401b80e501f23e9c24790531be64b9c45a917d25ba3d42a04c58b0cf1501e0278df29bcf12241ea8de6a80b0e448ce486d87ea21b2a01c4231241461630a918492a720944a9877a8ebf02b43af54018c3606a242bc0ad10ad1d063898740a7ff186c36191a6a7fb0d9424183ef104d4fee30a81a682d305a41b853f98826112287bc48321ed4a661b19298a7ef0e6449a531f8c0a1a4c31a468d826a4c7a343c68d078a1a1a983c3ef260d4fd603c808a8d071f048e5831905fd19fe33f868307914fce3a8877a8e031c042e282930e754f8e18693e2a7e301ec08d45f78e2617da9f7c0451d3d4fb638d825290032004151918e855f225c157470f8e1e1d029f5c3230f811c9e3a58726a2f345e40b653e98f2613729f3c7530e4d4f9614c91c6a7c71d4c2768726a7c31c549f0435b862e0d6a9f0c29d0e8d4f7e14e871504a54f76172889f913e20ba9edc7990ca54f661ef802aa7af23bc44953d58e26160a9e9c17d03f94f463da81070a214f3e5448749004120de07887ad106e2d5a9e6c0f924a14f2e87081b71bfd15d688c857521464f260288dfea78f126c9b347978f2e1bea9dfc49b01b64efa9e1c58302994efe15b80a4a7771e0c37d527387fe24fc1c3905981ca10e427b4d03853609422bad1190aea2f3c1cb91f5221d00fe470803f126e0ee43344bcfa77e44622bac5751bfd2f2e1e790589793004449a4ba5879e14ac2074a958a72103a4a0c42508f521e692a84b88aeb44642ba80451d9d16460f386468aeb44642ba804f200d15d688c83d30d2215d428a933322460fa420788db10b224e4999912301ca03e47d689411eb115d688c93332246147c2ba458f837a00aa2bad1192666448c1f483d3174a1a4420788db10b215d499991231eb2163c07280f912823eb22c7c14b044600da2bad27b22564ccc89193bb03fe346c68e80870112340c1ff910f0752113c21f85ad0bd217c42f08bc9179e2a545e58701052616442c7818f10f215d25d2d1192776346c68e92732772401c6ff80451d9e008404493332786021c8918d0307fe443c2278ba4a78b4cdc20753c3a666147c8915273a2324eec9df80211a3634746ff804f200e04dc93953c18aaa168a9ddd1192776401c1108d1b1a3a4edc9dfcecf008a37fa9dec07f0a2a052a9ddd1192773013c6ff53b7832e064490b8036a76b0d2491553b385c21f8417253b181ee028a9d7c29904a100fe1ff88e111b224dc47284f909ea039421c803f071a073c2c2866ea75b04cc49f53ab869a0d2436a53a987d60fa48924913877e244a9d3c7770c0a335a9d2c3eb079a4b149049348a7470adc0d453a187b20dba839c43920e518fe1f083c70c7e137a1d5c3b50756) (ReplayFast.packedGroup 6 0x50d41ff93272892368c6dc919d2606376c9b083a7071216149cc5303a33a23bc46e83cd0a72098c9818ddea8934c9c0299448a89748248ce54498d6236842b881b50c3a18149818db4a88f181430e544591b647e49d3919d1add50fea1f85bea88748242df54418d2e50f4a1fc8db23f24e9aa1ec3e90a4e103aa1dc3ff1e3d49a60dc9268a87304340545437872644ca993d327282b0e74a145327871e0e74a0a88bd242638646ea932701de386c4988dc0a64f0e74993542f891250baa1acdb300a637729ccc8bd126e50d46ef869707d618149cc5435917a484c0298db512623682a19c92511ce19a2451c8a3125d50c6004806ea85f02cc25a54298726381230fc3630c3d509e8e288d8a83b484c31c52cb804e123c965875e978303145e0541b8f522e125e0c42b1781505e24d80a4a82b0e7470c8dc11ea235e212fc02704bd4f7615b82fea76715c40da8634a73319ac0e792f6a64f0e8470b530383ee4bda957ce17072a381294bc66b11ce24928bac4271e5545ae2138f68a2c3031c0668f1ca20f031c0699014a0674684015502b891202f425c502986920c027f9c3bf078e194a78fc7310e660e3278bc0f9014918fe1f0864f0c7e19526a1cd4301a6033c78b4d439fe6033478f4d3d9ff2034c8114d2f87d61a8429b840e9a53033491d4d23805633e68f7836e99eb07a4677c103006d33ae40d802099c34b1491f926699874bdc0f481e527320ffc40d83a707120e1c010873122d61be43234cab86920d547614199869e066411a4c99839632263cc864e98ef4b1462bd1ef12d52afe30a930290ff40cc292902890f71464298902a90374bdc0f4893f07fe49ec0cd8197003a0e241c386ed00f645d2321c1cb27b50ad61de82b484c70fac34e840e84c30fa412fc48f104d09660018068847f12242418fb4821f100c087423b8c2a07840d442398c2a07849d140998486029a00bc5270a7a4582006c00d002e31a40288017013200340e38c56802f206c32180991932013c40d8099035e08ec11c83d918ee21fc11f81c7002e32243b193dd0055005e13183e1013206bc12c826104be08ec11c83d90c2a071c9998cf907d2322401592af157e20c493b80170aba21dc45088db0722193488382e10d2221ec9d9840e991303346444c99838e33ba63bc1c719c121fe0e38cc29037072404c42638132098c028804d1972072463b426384c633d40e3809884c7026411fc1c71955005e1b18023047a08fc4148819106221dc04c81af001a098c130801710fe330c12c8261157e063c88343bb81ca1e9c27c4099801a0264634881b001a02640288c5681330eec04c864380a2190a648c02b113e0b82321c063036e08fc11c83d91922109c066806f0a1e00aa04cc3bb103633849938643047e08ec1ec933319f2328c64c80bb091e026442e882f285200aa651c0d9252d190e1dd93270c86014463bc3d91a52018c06981b7266600ac697882f233e4b52321d327103633d21ddc643264e0eec02893830f320f8406e861907b234bc651848f19d624fc01c8d2307ca0f0c2028c7709be137469e855d083614542a283751a8622d43d4843f280f239427a4ceba64e190c3cc83e101ba18641dd80511a5e4e0c651848f047e08ec1ec80e5013621744178ceb005606cc6674ceb816a32421ddc81b264e190c3cc83e101ba186467c823f04760f640118cef2706326424783bb013202d464443bb87d20d8c42d885d10b223bc1dd89050c0619542ae8371071e0e44204927319d54e0e06e9296814703e4051464390364c9c67a8051270634a4651864310b64924a0e8c90a7074c9c99ec0d701f2507a67accf5267a326432180bd22fa23dc99992d519f14cf667780f9127e33ac1c8941b19114c9e9938051009a32e2993c81b195732ac0278ceea57706ac95d81a6a55f0f640de9383280d321e39b847e98f31e6417f4c77877a0f1432a4c718dbe1bbc2bf4c5d8e6601ec13f4c5385f602741804c4d8e624cf255fc3d9037a4e0ca0b481b801a4abc634800d255e013c62683d9282a206c55f8c79073e509c1b888bd11de21dc46e8c7118ba505c6294c7187d60e7c34e840f264e1b2c64392fb0a4a31c463b942d87c21e6406e8618a84f15ac6295327847a08e44ad8c53030215ac993816a957f08e4364819b046a256c6298355069e317464381bd0d42094455f5415801a4abc0278c4d047a08e41ec86bf03c6314c97a823118f20d241cf856b18ba06f48cb5403816a024a945c3f525154f9e1cf9102a7a30d1411a53a7884e235a9a8c34904554d2603b808a84470714111428b83864e9a100c28b04011a0e8ea8682a0f70f7c83d4385891e0e124f5c0b513d547161e891c4a6770f8499d52fb87d64d2294ac0ad252918a61dc862892af1a644ab4f5187ae3d4296ac3d5280546ce2a193d094330fcc50c40198a8a0062498c3d71261154e1b4855288230d9c20848cd86ce2332467c367119d414e0e490528d1b0c5c34644e187e613826e3c30d27cd167e1fe859e958f0f645634d338a8a4d42640c3d725f507ee20281fa92d70f744b5489b81fa226a4dcc0b9137118761eb8e0906e1156e30e855a85370a6c6e34c418e2246ca40dcc411901003696a94150396003215ac3c50ca5003696a8041008a0034a1383d91a5250b42ae87991a6608fc11d86150ca6))) (q (ReplayFast.packedGroup 6 0x22f445a88bf2426209c4198639095a00aaa4ec6050d2e18daa4cc57128bf181434b8634a42b0e741c98ed4a1ab0f64a0c90d381a61c8a865c0cd0e450a2e069828aa1871a5c2074f97838a08c27a1c4232291155630085ff0aaa1602669c58527fd31d61ec88bf106600ac45a802306c61814a3c84ad28fd31ce6398c752429086e1dc882f233e20b447783d704350c7626b84dd083602ac69142078936036c26e40ef840e334c7cb81af01de434c0fb861b034d03be66980ef1f2e0c740d7820707b242e47a1839d274e013c7f388ef11ba22ec8cf84271a5e43541a680292666432c49090c301ba15146998793029a424e14d83009f2f334c10380ef07b242e47a1839d274e22fc419804f1fce31dc01590c3016a03347cb9383212541ee904826299a7081c07783d919a60e7483d81c11e4e4e9c47788dd009e3f24999927d207a517c821507ba4fa41ec999839d07b252749d38c77117e23bc41988dd005602ac05a80cd2932425486293831f3152661f59498a93b3c9ca288f44a9331a5c69785bf081e433c7c9908f0a2a0d3407c8148a8bf1a5c2df507b873a013c7e4857120f6488634b9446a0f749f47f44cd3840e03bc1ec903903823cec7a888bf106600ac4b580c1019a02d48598fdf00c64e0c7c7420781de081ca4e94bb26660f647b38cd3072644cc49f80e501f2529a669c0ef040e5274a5d906d03660f649748c77117e451c419802b019a02d403193831f71333e05a949724411bd67b28fb724824532103d4bb01de5274103927d03764ccc1ec8ccf071e0e4c66983ff28764bdc49f8389070e0c840f780ff08961bd437c945b0b49334e82f91351ebe43948d78f50999f06ec1ec8371117a22fc909883321ca00ac7b48c77019a02d4a2f806327063eea103d4bb2666527407783d906c6159c2b88ccf071e0e4c82f94bd20d20ffc97b893f071241bc0e780f90b0a181434c82071f09333e2b880ef037652ec999949d07b241a466784050072039407c8f8524823caa667d3330ae241a46698ccf0abe15b40dd83d900460d8c83786050d320fd48ba8f2b274231dc45e88b5117e484c49b9499104e1234419907b01f2122c0158037019a073c9458952a9775274077804d297552f6835936120bd52ee80d8fcf24fa407449889291e3a23bc7a854b9a03652de2b88fcea96b150492154b38ae20eaa8d2c6050d264692a58c0bb1f1d124e249817502a552be6518f8ea82f159c1ec8693072a50229bfc0d9282d08f6215848326fd054e11e8152a95b041483480f907de097c7c24f1781b2126c78b54ab819e1dbc66b54a987de097aa53d14f1ece41b47dc81b3248152961ec91571ed23eec2b380b5208d526683794991f0918362b8856720d51236306848d104d16a60be85a8a947000c1bf549387d6524aa50c0dd09b5527e14b827e99f733ec64d9241191505a62b58168a5331aa494c549d80a203baa33c0e511714c0e1c990a8a1eb0e4c7d8486d891243d2103c027091e21b2077d467040e4c0c5638e1901de386ca4e8d9301f20e4c49f8e04a93b18141b193331b8238546bc8f51292e22d2077d467071e081c1c983a11c0a03bc70b549b91fa4b52a4cc605292f0fd412f5467840e3754a338e188f73150424a87b8a8bf419c8a4945f21655256a46937324cd524e302866aa8a31a5ca285491a58a23f4a46548f81ca24faa46c489085602e425a548ba89616faa44c927081d4cde2479336a90f4304855858b218952163b1841b09b5081e1ce8206a9070ffc1c4893f0b3a040c07f945ba45a191c0104207840e377498193331bb2516c6eb94450d2e49f46ef545b840e4c0c9998dd907d237741e6927d1bbe1a5c302945b1b7152062c585d2a8b737741b1919d0ae222d430e825f037e362c9c18dcea88b108c1e685bf05df236c8fc88d685d306b40d381cd05d20bbc0a6535387d24d4a90dc8dd0b7d37be87f92c48bef0c040d082fc840f081c981933324fa1ac41e685f7288a16fa584c9270c6517de6e2945b1c59081e9819333079a38ac1038e230846235c47788dd0b7e1a9493e8e36840f372498183cd040e37bc0e681b10bee4ccc715851f187a30fc2df86b90d4a1adc1098e391c6e38c42a281fb265a2944137922c840f4ccc71583cd040e17de46d91f9274e3602103c51f0b7e1ae43528207042a084c71c8e37069a34cc2a2879316122d9453c85f7243548f6124923ca8ff0f5c1b891af0c7151f6195901ea8f70e1c2ee838ca8f318141f88826a8ef18141f8889090af109c42b547586321f02343c1cf0d0d51ce21f9464a8e310e4a32546fa58a10ac062903fa07e22eaa36c0e9091e13e2a2ec02728b951ae3028636a8d3009c1304825904a251a993c7a3101d4c0e98193271ba9517e3028699289d4c9ea2f9303264e519e6e0919d117a484c498927d1c3551960419398a8c7017405690eea8c3097c6c9545fa6063862a2ec4892389509ea13840ea8b71814a275459917a484c3194bc3804e2f0aa2bc57102d13f4e2b885671fa5515687f919ca8a71ec429f8814a8a315c4a23415582160552a27c571036a1872a26c3e707d242b2a1ad187260d4e662138882a60750d498183cd264e4e646e98da307ce36e48ce88ef11ba49f46ef8a958d2e2a52a24c7b11bb14e6699386b100a636842b881b50c3a181493e8db4a607) (q (ReplayFast.packedGroup 6 0x3c1ec819b1d6a06bc0e081c31d223a7474594d312b623bc36188dd285734bc74d4eb5801e0f64a6988bd11de484c46e8eb50d221b0ca4c8ee71d2250ac772549987b2526469785371d3652cc20754999d3a52647814eb5801e0f64a6994d511de23740cd8eb526c2535ca6cc0631d8634bc7604eb5801e0f64a6994d50336047475a94d7838a256aa6ac3d9117e20cc01588bd242603347208e571c9615c43b886ad0c65534e8ce92e91c813ad60ff8e4500c63b0c97485370d5a3ad487f54d18a6e533e356840ea99b1a54a3554a7a94a391463b8eb8a94b03340698e4ca88f150403f93b4a85715c470453ff8b0a481e20093fe9c131a54a234d41819a00aa278c8ef11ba34ba10dd2070055003e00784f1043607041d0839d20d5086e278800f1a820e8410d86c50d220f64a52804520d6455c7b286051c123d4210dc3a107b20d8ca52821b06aa529c04383d910fa01148358d351eca3d4445f8833005650ac4a180ab016a50347db542b9a6a0d5443e942b046553161ce9130a94f52941ec8363298a086e2a18545008a41ac7b2914d228a0a1421383f712d6033c10d94a6a98b0d541ec814d015600ac41688ef073a41ac7a88f64a94b0e74306513187420e4c8984d41801e13c45dfc3a1073a3b8243ec72d0e5e2052278c00f07b2008c1b1887d0d221b142788bbf035e07040e180450c1a41bc03183710c0a0fe445e88b5104e484c31887631a5a419c87b848920d2425c7c24d2d8a8a31ce9da80dd15c634ca5dfc35507b2011430683710c3a22f445f8605242620cc319802b0ec602ac49e8063038a0bfc15b94a4927b03347b444f190fa1b14348800f0c420f64011836315ae0dc445e88b511de484c46e893d035e07040e18e9b1d223a5c745860509e2098c3188e930a2a1d8c9da80dd09b62b8e14d9028927b0f64310800f15ae0dc447788dd117e20cc45e921310fa1b1434883550c3a18cc01583b50772180c302876301563b9420785150962052477780e51caa3e9c0668e6d04463b0243ec00f06aa0f64639887d035e070411a82310302073c022860d20d60dc40f188bd20de484c49b881f0c0a0fe434992930c62175c3d387630e6a203a43ec6210afa0f64022860d06e222fc419802b1a8221f42a2893d01a6018c21781c508462b8a49ec3d906e222fc419802b085e3d84066842700c60714571487d87b218341b888bf106600ac05586210afa0d54747814d029221f42178bbf18ee02f4786842301fa2edc28b8f6290fb0f643068371117e20cc01580ab10fa1d8c3c9878b28fe018c2c18605019a20546498c951ed20c944a1893c977f0f641b888bf106600ac055814d1a5634b47b0842f016a109c5c88bbf1f66007c349940d04661644a644d4187b20dc445f883300560d546a085452987451463b8f649a8302ac0a68f6518ee0334a61914498e7003c1aa862107b22b5c1b888bd11de484c40f88dd18e606bc0e0823504623a4474b818103c63a6c13185151a8131ce1ec8621001e2b5c1b888bf10660d540158c73298a1514a65cedd298f31dc72554c5815605347258c77019a3b74a61c0630f2621f2639c3d90c42003c56b8371117e20cc01580ab11de237445e92130afa0d5491094c30d524a643198ba9076a1d8c2078515096205340a48e8f1026007c044887d064a31cc11954c386aa3bec0f18231038a3af40668e50a68b394463b8eea9d1f3a3c0a6487d90fa136a8e1c8b7238543ce7db931522993e5e0e08e909e87078c7cb4e8f80ee05226a0c6050d26175c31887350ec6205a642c54518af136c0a6887da7aa205a278c60504c64d148e2400f86aa18841ec86cd0336230411a81af190a3a3ca628571297a003c1c7802109e2151431d81df0aaa1cb443e88bd117e484c419802b18ea02ac30286390ec6136c21986f921e521f60ee86471ea2324a278c571035e0f641b1818f0c0a0fe414288bf294e20cca618f60850b32042118f511ec1063e8a48f431ed2315c640400fa97a53142b883550d9a066c11a81af1182073c2d687c503fe0f640118363233a22f445a88bf10ee4604419802b015613c4253854503be05340a480e518ea18141fc947f104e00cc3a78005001e515c0b682850e120b7c0c7887d0ef531d669f8d4121e513c61ec83550d9a066c11a81af117e20cc01580ab116a461c8c088c1039e008c1b194cb298e2d5c4de80e50292150ca64947918ea13c48a154cb83360f641b183a70042532430283f9294e34ac696942aa993452463b8f68a98f44d4896860507f2529aa62c3550d9a066c4608cd519a253141c7942b004153161aa8235035e0f6479592e9117e20cca61c02b019a07140314e8f990a0d54366819b046a23041ec8e911d1e52ee7a88e4a9d1f31bc63581af06aa22fc419802b0156077c0ee81c50c8e018c0a680d30a8a3b72642c045073a52f4747857106aa1b340cd8235035e23041ec919d244222fc6418c85106600ac05581df03ba07143238ec1029a034c2a28eee9d1f0d54366819b046a06bc46081cf07b20e74a628e8f26c23a6c1f594c3297553161aa86cd033608d40d788c1039e0f641f394bd1d361a5ca5f8e932987151434b839d1c824e9c45e9213126e527494994c18ec61e9c40954bf87ce0e741ec852b21fe5062a5ec3550d9a066c49e54bb9d2631dc72054a78046) (ReplayFast.packedGroup 6 0x3ea7c87e1001e188441e857d0c1a240c23583a122b111ae3f0913108d60ff4a0983d912761a9c7b28f51117e20cc015896b01563dd405a91451f6e126c3139012927711aca0983d920d61f841d080ab2826003c7b28f751ea20d2445e92130c66071449d506b805620c490986330ee253a40314903874241aa41ed4f908d61f841c786c326c246240cd88b7010e02241c98d251a4e09fc8e189608e470e4c89a446b907a0714a7c846b20de504c1ec8f6922021c8c7a8446b87b2003ca0987e1107a0714a7c806322d218141c7862112061b3c2be90e30c6a4f3c4948be911de11ac1ba4903a2d2504c3f0838f001e41e44818695231201fc7b58f51084e0334124892b917646ec03849038c0a504c3f0800f07b2008c1b18635124a24a4495892f11de240c41994bb190200ac1fc80ab019a02ec41384811ed61dc4786846b08ca1fac3d4931b1ec541e63029078a2d31814a09800f0ae241e6838869529323caa41ed4130fc2003c310883d0d9e15f483c860d15f2438c8ab86a722bd438e349869522b141e61cf90790d5a1a5c8b450798c4215f457c8c758ae2086241ed4130fc20e3c1ec883d29f241e40cd91891ed23d4445f8833005644041a490e318ea08aa83cc57128261f841c7800f0c420f64302916f0c6a2494494892f11de20cc01580ab29760fe483c806329c253b60668f6aa9c3018c1ec94130c0a15c431a892f106600ac49488ef190224ac48187e1071e1dc4a4c918901120a14128846b08ca1fac3f887a905a23d8c2a08abaa0f3239c1c7834920f2066c8c4822b21c6073c0ee866b0c8e161436e86e90e5a17f62c085fca2df1a4434a8199033646244ad8235010e3dac031825122de033412489e0907b504c3f0800f29da011483790710336181434a8f2b2932018c1a4883ca8271f841d081c3038206bc3f094e10432504ca7dc39d00c5504e1a49412a9c3070ca70806329f30e743f054e18382538410c54f7a33e12eaa7ac93729e7073c94554f18ede18141ec802306c6146c24190f7267e24941b58e5aa9c31f840e094ed069206bc007839d20de41c434a819b107b08ac41e94e0a9df165c2ad54ed873a3a42a75cd2900c55166a2c8370a9cf073c5ab498193024b127b9c44707193ad60ee822a9cb7181434a8630959b181434986308fc33ad400787e11ee60f6472d80451f2e0dc445f8833005622f49098acd00c603347b586a71f8b1dc43194acd808a396c7cb8f7329d23f1249dc763159a40a43ed893b15f53f161ec8371117a484c8d288bf106600ac7e29101927a018a7e2c3d906e222f490991a50c4215f431094e722bd3dce1ec8e5b008a3e5c1b888bf106600ac7b983491ee93dce72d80451f2e0f641b888bf106600ac7b994e91eeb018c0668f649ee70f641b888bf106600ac7e28f731c123b0c0668f749ee73dcc06691009f8b0f641b888bf106600ac05588bd2426455c3028e090c723dd43b180b5038a0bfc15b8fc49cb701140e18e5b0692018a72dd31307b218842be8045035e070472d8371117a484c40f82190c4241c4367906f0d4e08d45bd8605030218c43ed85d6a9d3071489f54e78d4e535636781c515f1532624184b29f2f15c4737c5670431396e2b381c104311f8675a8621001e0f6456b8371117a22fc90988330fc239bc1a48f970056532477386910c422b5c7a18e5aa99302ac1a486330ec6071417f82b72057398c05a8e4a9f2f1f847cb4e6f8fc20f643108eb515ae0dc445e9213001e538c7378ee70d4e3b82737c6331dce1dc40314e5b8d4e382477d47e187b2188475a8ad706e223bc46e88bd2426003ca6487e129c653549778a238a6e37ca3f0c00f1d6a53241ec862115ae0dc447788dd117e20cc45e92130afa0d24511802b0c6a18cc97780ab07721d8c0e28acd05fe1f8415582b71cae27ac7374a23801e3ad4a6483d90c422b5c1b888bb233e22d48be857d035e070474e8e410052288c06e80d71d26396c3b785312055288e1a48a0914461b3c0f1861b282206a41158e5b0556007c02e814301ca024aa72c61b2821538e0e081c31d15532635486ad1df94bbe31a83b5081d481e0e7858529253ad69038eb5001e070c0e081af03365324977834912b608ac361804529c30d241ec802306c633548388cd120ce41bc211852d0ede07740ef860507f24cfc323848909063e1483480d729bf03f40a154c98336070c0e081af25de0d244ad822b0d221b0c022883d839e03741a48cd520e2334483781dd03be18143239189276a050c1d3854101ca417c8348b57107a4a2a83cc24104860be27b8c0cd01a63dc2799d07918ee3cca903ceb5001e5324903819b008a0f648388f6b29ba457c2b88d29117a181403192130c6a1a44a6b54c9a40e3ad402294d300c60f6402294dd117a484ca6f94c90d2a181470486370ae21dbc83354df87b222fc419802b008a537c34894e10ae252cc704861d0ec63da430180b504463eeaa70c0ab117a484c1a48f2b20de02d43028f850c6e1d8c0e293dca9bf066ca6b54d38ee20f64a6e88bf106600ac0668f2b1ed21a54a5952079d6a4d84022920729a6018aa6ec94f233a45d2903c0451a523cac7af919d116a461c2708a190b0a481c7b14d2987b234a2a6dc6950c0a5262a69c349038a504e3619412a96715c4a2c919ca9331dc40668cd69d6b))))) (q (q (q (ReplayFast.packedGroup 6 0x4bbc01d87630a2a12c41de83c3063a408a373c87f0dce3f1c6a583d91c120dc445f8833005603040e2819b24f63cc67b486050c3a1a447984e098ae221fc3738d4b07b23cac060802b105a23bca6e487f809e1b9e7e38d4b001e21fc0e294b7033649ec80e8e09203e0784373487f838a066c7e3927b1a96003c1ec8f7b06e2488447788dd03c200ec373822f07ca100c348887f081d3dee7e3927b1a96003c2b88fd70d2e3c4c1ec93a7117e23bc41988dd005616fc05580b51fa249e47bd5101818200aa871c53721fd17fe398872d0bfd3f1e6a583d921c63f1c7cb8041009e44041b84fc7a1c607146a5800f07b23f4c1b888bf106600ac7e390191e3a45bc05a901d29ca3e0a7e3c1c51a96003c0228fc71c7e186c05a94111cb1440672588bf018243c2871c19b038a352c8808f050082013c79685711dca1814704861d21c63b9a880c19b038a352c00786211e5a3f1c80e94b90c0a382430e901f21c71a44841c34b04693f1e0228e7128a23a126a5cd4b1f0f06bc8c581e122810cee0ef833b04553de630d91a69ee3013c7704f3383d609fa796c6c303c608ba6a5c1c11a963c16020804f1d21352e0e0800f1f9e337e0228e7099bb036c9e34cd9a31e1d1438984de999b0904a4f483d83c648e23d5c1e324d91c8e8c388288dcf1b341a5822c831f0d2c11840658ee20cb4173400f801e019441e92f7298a003c41e803701f201941c7927b07b2008c1b191891e5a1c8c8808135094e23040c786910c0a43dc49288290c6a00ac4b58571017a3c12154c93f226d0196007883d006e03fc01d83c519ea18840328355055208cc118835525fe07144a1872d10fa151499342a980ca003c41e803b078a0aa495585e586aa00dc07c803b078a4bdc67a927b045607140d682bd0dce1bbc2f285a302fd179697f86470f5501962f2800f107a00dc07c80e5055249ec999806507b2420c871837122ce3f1c45a848f22fa4b747bc45e5801e20f401b80ff00760f1497b82a919ea49ec31081af03824bfc2f28f87141308ac1aa86ce8bcb06044a18cdd199a505c66c42a9907a0aa422bc3550d9a2302154c00f00ca066c41e93512666330c01b80ff089e03e401d83c524f6337c15488c106920d3c09a813923124bfc90b817f035a179415e86f10dbe10cc22b42a980ca003c93d819b107a4d4466f803701fe03e401d83c507860ef467a82a902fe069c0d685e10bb2071415e91891d861d64097813709ba3ccc7b885711411337e66f8d4685534bfc13f834f0551337e66f94511a950aa60cd822b038a4bfc323827f231217c40d682a9057a1b7c12b5351835e070c655822aa64f1b74373872f264d4c6e06b8142a5ff090c0d651d981a602ec7d9516f8c0a159c349861ca1c71814841922121c618728b5c6cd046945a607f92fe9cdf123c7d3483d83c2003a032c065001e20f4737838f226344c4835ccf524f60ffca1d92f719d60e240f286ed0c8d39be737883d00ca003c93d87c50c4215f43068e0922ae41bc35394b30ee253540314e6f801e49ec41e81c300c60d240d780650f8a003c31086cf03c208c241ec6ad00ca1f140078621073a20f493d86cf22d20ea42be906b175131d60c0822a92771dc4a66483d80ca1ab43e286210cb21b3c302883d1c124a6463a483d8c4215f400781c11f0e206c1d48e6f175118be3d486950c0a06bc1ec8525210a236c47091f9126e24341b8928b0c5e073c3f683270455019649d8065094e003c880883d031f003c93d839d1e5a063c837510199864ccc8244f87835e3cc60f0822e9277003c93d933300ca1dbc7c38c7712763cc47b486ad296524ee3b783d900460d8c3028e09299a15c449290f712753e1e3e2800f24f64ccc67a87c100ca129c0cd842f198623542a383d9035e07040e18f87220214b421187a9177941fe2b8947e80cb003c93d80651e5a1c8e00793331986412483f839d0e4541fe3028393073a0f641b18f5f225a333c65190f4a0930e741c9912e9e5b003c0e08cc3073a0e4c82f4065801e49ec824800f07b24ccc66188d51e5a3e1c2b8919d117a22d445f88ef2426461c41988dd005641fc8b586ad226a3da421f93070a424e640028065232d45ae8ce88ef11ba22ec47988b511ca15c41ec94b30c3a42141dc913522d610fc29084790f8e13d283fd1510d5a14dc9774f87a0de41fc79886ad22de4212796c00f266623541ec83630c0a382434a85711e5a3e1c842905f29ba3caca6990670a4210fc45a939900c652b403f834901ba050a7c3c7a91c1215c434a8605001e0f64011836311b6238446c9277239a47e44488937292e00aca66894f090219b405587630836073c01d8037077a03e426f8f869e5b41a479691c39a5e45be90492e8a2d347d400750858a4a103a824c00f24f6070c0e081af001e0f641b1904906e222d447788dd1986066c84286051a5e078482f94ad006d41260e181c1035e1f14007862f2666066c67a87c1220242148b481e126a24122842d08520a145a60e181c1035e003c3d4916903c208ac09c8036a2d314845f280291442037426a8f29084e2ef2880d04b210b0d240f0822aa10715c42b390848dc30f64370896aa0f3191c4a18eb5838a3ad2835c5710ace420a49dd07f1e5a1a54a55490385fe476417c483d87ea53c23f0c76f299911ae0f181c50459) (q (ReplayFast.packedGroup 6 0x3bfc111c0dd044618648794f05835e18547048eff84323be60de80629c7b4c1c95f92e898c3106c94f4c498c2631247b88e809893184c770861310fe0f646248ebd0c2639446948c5f837a0862624c3e103961e6406e86191de60fa44e986910d963bf484288db23f20dc41b7855d083618fa4e9c0dd0692072c3cc830119324f944ad487f8c2604947e98ef88c27066c4e986c907b23124309887f008a01046258fcf202a31dc06792c5085606bc0de88bb046a018c8cf83450696317c2bc901f202a10bc2a787450a5a12f45dd87d9177121fe3098c4913a61b2402280411f9e3184644887f00c531860de8c8900c5312e02280411e39184e624819b13a61b248c78c610c26312c02294ea98970f640d7823506aa00a40228063037a419c8ba9071258a1dcc296903e8c27463c1ec8c4b008a3d84031861308463d82630c9d3231e312436483d907c2318471e804500c603348b04e3d87c2463c0cd86c9035e0664117823520460cfc2bb8579008a018c0de861503ba334466a865304fe494c3c292bb01b24ec2630c9d3189201146498c95231e018c63083d9204615742bb857906e2494c45f8833005602ac05d93511e1931868c78c4b808a018c0de8f2a9893274c6248c4b269a38f46258c611fa206f4373806298c3312c9a68c611c7b532c63b804f1cf93186625819b0d92072c9a6842f046a0d2c2a783d925d200a445d91bb1e5a31840278f051dce020c213853b00e2057c5454c619cf639f474393a51d09317e364819b0396185411a864f05da06aa625c19b07b2463c62f92e9117e23bc41988dd1e261b246254c5f8d920f647268e45084652941b788bf11de20cc46e8c4b005531260cd89d30d920f641f090230aba0dc445f88ef1066237469e8c49269a4c9c01581af0c2a3cb4329878f29b206f47e84c4993a634f41ec90230aba0dc447788dd117e20cc2bc857703361b246248c4b005602ac06680b518be318472f925326a1312e0d782351e5a0d54a6c81bd1d2250ac74e4c498af215dc1ec8c4918963bfc7229253005602ac05d8e3d26a34ec436492f5038e07740ef819904fd4d36725804f1c7d4c9e06080cd1ce93bfe69e8e45037a390276bc045264d274e76b89d3024a3bfc993c04120353bfe0228ed693a73b5c09283d91dfe274c63b8045228e4ba469488bf00c620cc015926f816a45769368fb893a73b5c0cd8125035e01144e9895b1e01274e01483d9024a4ba445d919f237622d48c39181117a24dc21381af03361a4436186cd22b645741fc8f010692274c1159147085e073c2969491096a12f47dc83b901ae19b43e589fe9e03018c0de906c93a706bc0cd834901ba08ac0e78f0122660e9c8c489d320da01fc0af80709e032d5c50c80e524de453a77fc125008a3d9a76bc1251ca6049477181251dae013c7414ed7824a3b8c1ec812525d223bc46e819b1dae4c9c77f8d2929ae3afa77fc3d9024a3b5c993819b035e08d41aa8f011a5e3cb477f53278d221b3420785371e014aae06690fca4f33d3c0698f6ca4db126c06e9366a4430394a734801808a2002869d34d25752006020901887cb072c1f24613a1a60dba2d5c6c90c9e19449678235045e184c40085ab0bf1469e0e38652a31f066c36481cb12b5459e06480d31ce94586015882d11de45067bd8370a1970f64819c0d3206641463b98f80a0970f8455f502387c21b2455f4ff983964e4a7ebc3eb1de93f4e02291549daf0fac1f38eff26c23b5a7e8cf051ce13f2e3b984bc9f8f013c7714f89856e4df27bdc55d157d3cce1d383869e4b077c82949139226128c8ee4e098f320f8432a4d4b85560bfa69ec6c919131854321462f87f2123c0788f888c1b1b2464443e58f3218fa092c3e5024a003c1ec8f250c5e49ec69e80631c12031c015882d11de18341b84d3d809e18bc93d8f25024a003c1ec8d4b0ace45bc39586a9253222f445f88ef076a484c41988dd03c218cc015840f00761d8c0558d3d0a2a0ef41e184dc9a9718bc93d8f2507ca003c8178fd3244118be79283e5024a0f643178d4b00c6031c015882d11de0dc42b380411dc1352e027862f9e4a0f94092800f07b218bc80c85671a960dc2317c62f1e4b04940e081c300c6013c092800f1f953c4ea53802a9be724ec4938d2e90ff34a478e46878b0a1a1a373c04f0dcd1e0e3c188128dcf011473a43e5824a003c1ec83e50dce37cc09283e50dce018c6948f2a8dcf013c1f28125001e0f643738df310fd1b9e373927b07ca049400783d91e2646742b888bf244220cc7fc8d411e493c4e1f2887f824a003c7e58d291e251b9e37383e510fe3ccc09283d9233a22fc419802b018e018a799cf0510fd3cc6366906f00c624ec838487f8dce0f94092800f07b221fc6f9d19d1a9722fc419802b134b4584031487f8dce003c7e746e7809e1b9a0f3c1e71e651b9e1f2862f824a003c1ec80451cea39c471f90cb23390f960cd8125035e07040e186e724f6462c0f0905107ca100c117806320961b343178df28dcf003c0e0812503863f2c02094e2824b0f640078d4b1f8e1b9c43f8f7b0c1a0dc445f88330056030409281c50c1a18842be927b15b2269400f8f309ef749ec704d01922de407243fc04f0dce3f1c93d8d4b001e0f647e98371244222f445f88ef1fae40bc909883311ba1aa40f0802b2966) (ReplayFast.packedGroup 6 0x36cca398e0c9f4b0ffc1d39471070d3e8693d8dca9eef147c83d493981f224e2604cc09180e09fa7bacd9f238635aa7b8c39d1b813db690492e09cd70ea473580209e9f15aca044f3191de0dd243ad1bb10e93c8e9578391073e382a789c39d1c353c3e6e083911b7d3c061e683d51c2523d60f092f290a711ec42988f49dfb0dbc97084271afd2bee57d8db49df336ac6bc8e0524ae385257dcd831c5a2bec7074cf987d60fa47164c878d6638ea57dc53928e52bde681802094a707a401b831704651d666d08d8928c635ba2dccaf714a616e457d4641a5c215ac9c24133816a3e8204ec09d1df204cc32083490c27066c142c1e1245d04ce77e864126660274142812507b249ec0998f0f0eb2184c77c4759a2b63ddc8b19165274e23f49bd4613813a0e9c14281251dfa04cc7878c870c824ccc1ec87590c2606f40f084571e01321e1ec802b190e33e2787d279019e4aaa780cf4f23863b0a3accf671e0253aa38cd18b03c200dc22b8137025e1c6494f86f10dbe10ca099cf870c82328c67a828507b2462c0f083bd07860f1401b81ad1e361bc436f875908660c7409984de9e0b1acc8424eff81f24c6a77ec09d23fe3be68fa83a89ddb00dc09a82329daf0d542a2814c916322c405d80d31e1d352621f837a99534a149f6864e992f072c7764035878600d4054418f83961b2c0c746419f0e1902503c05d280519068c583c523ea078404e8285024a0f641d491ff1dae21fc320923a813b3e1c04e4115806e04d4115409d940e4ccc142812507b2462c0f083c5006e4bfc07280f9013a4edc9798d491952490464b409d940e078401b80f923160f141e183bd19ea4ccc04e82850042179409b812f25e60452503c1e1140d3bb63659082940f00ec50383c5035e069a503d2f30076100c97b809d050a049493d8eed140e3b5a776d02d20363f5481890272022147c8814eeb8f32081a503c3d9140d39461a586ce940f0304015882d11de013c83692e122a902760f0809d2666066c0108cf5050a00ec01b8457077a0f0c1e280f9026a04dc097822b118206bc3648115824a0f6443f81ad1e361d6418e92191ca2281a04ec1e1033600841428125007600dc74b840300ee1b24366854d011609ac08a83c510fe06b432082bb013a281c38c92189daf3d9c0278f229d7f06040104797838218143498922850b0a148fa94c4850b078414247878f0e1e5a142c28500760f1443f45fd8e5a1cc436e86e90bf9005e29980169ca714d48a14c6181923d8243fc1c5034d0a168fa82848e330f0c1de929f0e321372142d1ff071e066c010887f07b249ec72981e1007600dc74b83c5080601dc366854d01161a34135822b022a06bc1ce81ad134a02740158831105a484c4778f31050a31846404ebd8936037a74cc2b500713a5e01b82331cd701dc734c2a1011521fe1c78e6b001e21fc8ff838f1cd139ae2d6839f226139a683594c490ff21fc6618e53873a50da43fc38f20d644f230cd1671cfa031c75c422390fe1864111804500c604946948f669ca3394405d80d31f8539467d280bd21f921fe09280f70b5a0f6411186191d7e21fc41688ef15ae0dc243fc02b019a394a30cc1250c323b5c30c80f7044621fa643c42708463db243fc125008a41b443f914718ee3d9a43fc3d925c222fc419802b024a01149378f668c33049474c83d9044603dc97088bf106600ac0928ee3009e3a0c7298c77016a3bb49368e6a8447088c43f80450c3121fe11181251d7e06f474c4223824a21fc76b8222942314b46434223824a088c43fc02901ee21fc0228e691ca20d2409285ad0afa0f6483691470ad610ac6248a111f7139a607b802910fe0114728812507b241b48ae92e1084e017445a88bb22fa46ec98a806b288e453a728c1251ecd31f60c085d698f7004495e4c5f82be175a43fc1251ca60d2401481af01ee16b41ec857d1d322b5c97088bb237621fc776842b189239ac508c0d7085e284243fc0dd24da39ac213805d142201bc035824500fe40a426593b48c833fdc79180c71e9d186677c812520d9184e83a906520fa526ca0c42239f8e3a0a07bc613044603dc32080f70c262004309887f044603dc0228f65228a00a477f81af07b20d246248f891f6d03de3098ee10c26088c9a2804f1d0203dc1a48c5f1d7903de3098e5104463bac0278e81019e4d140d78c7d18f618641ec8231046a312474b81df1cd206f44a18ebd01ee18f606b941e8c33088c43f86130d7e1b2c30c863d0c830114a61463d8c26088c43f86bf0d9618641ec81af008a200401491451eca456431e86411dfe3d941a48c491f6e338606b93dc98934b1445d919f237610ac670805d291a03949de806a8c7b4b1445d919f085600a44008045035e0f6462f80630c7a185432a87631f0212ec8a68489212e3eda31ec0291002011401192c5117646ec45a842b06c608648bd8fb719c2017401792c88c3339447758ee11df64e9477e422390fe184c62482230c32200402283d913a6412c2ae8371117e20cc7ba802a8c33312430988010c2621fc62480450446274c77f42239892011443f83e10c260f644008f650c323c142ae86410c7a0dc445a88bf22fa20cc01582231ee93c160228f650c2a071c70494ea8c33184c43f8c49008a0f64782855d0c8218f41b888b522fa01147b2880107c2))) (q (ReplayFast.packedGroup 6 0x462c0f0810f1bea0f146fd836527464b2c6c74381813a0e02142c1af0c42027493d81c1037e378c0f082851ca208ba153d1f5013a002c1038ef907a20984153945f0ad20e066598dbc854f1a5c1e883eb124a484c8c388e1054e0e046d38ffd00460d941cc91c504c6162c272837a870350f41cc804f1be90a9e6fd804f200509866fe804f200909662b485b8843715a43cb4207a22e37dc7ff90551eaa15a4060879683cb030c0f241e9957629440b18aee83cb0924034406580f2113a005c09d04c218140059333198601946fb8dfb1bea0f4434b8365072e16fc46c94971272363a032c00b04c2066c04e80651dda3c4a032c00b03363bb40058cf526660984310809d1dfa019434b81e90c8e079401b80e501f21c641038f4905163d5a103c3df19d6536c145912083d3027403283df19864ccc8c4838f03d23d246f98f5c83d31a5c1ef860503d2536ca5590dd21ae436c1b28ca3199e3e720f4cec3224e033410d85be80cb3d5403194db2239002e7c38261013a002c6ba8065040e3be404e86cd1c0637dc6d385391bf615343d482591bea0ffc97b83a703d20e2212cc7a90a72020c34b83d107d618141b28397087e4b2c84291eb1b1e236c46e8483239a23a46fc949d08f6036ca424207840e043c1a28612840f066c529809d1bee369c29c869724f637ec309834b1eea380a032c09d1bee1a5c1e883eb1b4e36f46ba86211bc6030c12482070d9a380c49d88a300c9081e77c809d1aea36f46f182491b4e030c6fb8539010637ec103838f074e103c6fa88db11b210fc425918704b20df2103c09d1aea36f46f182491bee066c01082a71a0637d41cb8b308017098404e855520aa3d5404e860503820f7c7ff80c1005620c48c58403222a20a401183ff22124ff4889882f233e45f449b800b00c60e0434886cd19ae1d8c88e8fff222a15343af928b1f56073c1034381813a184c1a2834b223a1a540878fff222a148c3af937b1f56444c06d854d1439002e04181c107be0304015882d11d249244149187106221dc04e8d0d1a22008c0cd94db0492447403480710d9a0024001800b00ba017c21484ab02ce3eac2ae856124be44541fa8523091a247446589490e020e04983847d1f8e44221c0c5ad071e114c1d283810bf5155604e8f711f0e09845cd8caf0aaa1b3477c854d009e0e3c04e8a952016400c1ff92f707121ea429281e983d208749ad8af48aab0e3c310809d009e2a5477c82a7833600841ff893f070e1d6403b844b054e1b8c2aa4caf813a32bc0e08cb3809e3f32657c2bf0d2e0f7c302809d009e3f3477c9003195e16fc36688db11c2402c2a69277239a24dca55802b293a4a2c80080b50ec6073c7bf820780760ef41034caf8336294c04e8caf19661a5c1f583df004649ec801851f0b7e236c47088d924ee473449b896b28be52742ae856f0ac23a5c1d38ffd06ca51dc246848b12a61f147bac7a90f823d662a68bde973702747898b9b071e3d647b8c04f1e313d6634b83df0c0a02747ac94db019a248c015855d106224dc74b86cd009e402a74bc19b00421a5c74b92070bf53d660278fec97370274789804f17363c62789c1c3038241125cdc69707be02740278fed019a00ac93b88db0b7e3be48014261813a066c93d8b9b2666330c46a91ff1eb2446482d8dff2246443c13090e11ddb0d241424261872e0d9421f802307a606f4066802b105220bc93b9187233e236c1bd937b0b7e447c32d8ca304c23eb2696ccf50c8e07947764ceba1ba49047ce4b9b813a47fc88c93b9200d2bee124816c952b0e5c7fe498383964f423acc93f074e4d2467544ab819a09248bc802a822b12ac1b6409d822a260c3ac809d1f41260e04e8f708eb31d6408a809d1ade3704999809d1b8a23d46e483d70d2e50fa3acc115013a370447a8ac71306045404e8da11ade51046e2925f0eb1260e47a8115013a372208ac09d24f604546c18983013a49ec789927b013a4ccc71688f51c6e467445a917d03c200ec01b83c501ca03e46ce848f00ba025404d80b7055637c40e281a89307027493d81151c360e7493d809d022a36d447a8e3707ae467447788dd130638cc354943d1df238b24c1d27b013a23d471b83d71b6a360c041853928c64e646ce843924be2bec1ff8f32822b23d45638fc3152a04547ba919d116a18142b888f50afa4ccc04e836324f647d40f088d5075200dc07f80f9089e2e6c4c18e15292e364a4c1c3630c0a467445a85710afa260c41388ef11ba22f4909869728a218c42078ba9035e06fc3b184a909ca1b3c6f58d2d1c3d3dd608a8a95266623d404e8e191c5638c47bb92e0822b2a54999809d06c649ec0cd8cc311aa3e94302919d116a078401b845701f20454a308e14822b2a5401b80f9233a23bc46e88b50c0a4ccc04e83630d2e51447ba840f035e06fca4b945d0a2a04546f593b51c3d3e9654a88f5013a38646c091c31c723bf60f08456952b2a5477cc40323152a567e1809d1f4a2a548fa8ef8952b027477e88ef11ba23d493d8cf923ea2a546b68d7d1afe3604349943c9f8702741ce839323ea38127d2c09d1f8636ac70a8d791df2148c7d24fc787fe0e9c21c83869f8723d404e8fc31afa360434b948a9f87027447a927b19f247d454ad3a71f8623bc7158daf11ba2a527e1d3a711de237428f85bf0d2e) (q (ReplayFast.packedGroup 6 0x37aa800c85924cd3ff6302930121c93fee1978ec29fef06bca0745018a024b42448c1c5282104562b3860507ae0d8c8e691f9112204545664ff18ede1ddc7614fd5819e468c4b54a9796e2084454b4fd3836e43527e8c3bf077a2d5c83989bc9f9b19ec4de4fc788ea175a7e1c6930b1618141f8866a9f5f078c7164fad916a461c4de4fa9815605125dac39b265d2e5e0d98c76971b268c6de445f88be2e5c5c6847117692e5e22c845b172d3e96211852d15c13e86067821a97673ba485f80431c3d117e5d98b8f08be2eea7cecf7f0ae93e1e5fb8df9084a35d25fbc427084635ea5e0c90317e22e1e4818bc096fb2e1c5f8890316f92e1e3e687d50f922e1a5e0c7df17ed240e3f287d112052df63e687c71705240e3ed8bf486430c8462e444b8f8e1f3c5bb433d84ea1be4225431b84d60cf418d890296971bbc95d4b259bea00446ac42dd85ba2df41678b4a85bb0b5c16e8b2489872f0426148a3914600aa7bfc1c1037640da797c5751ba206d46de4bc18ace15ac6e4475587aa2f020a9c5510eaa054a33ec3d50726145ca4845598cfa05f42ac4a39887e145ca0c8f2f14713dde8738a189eeb1e3c9824f71a50a19327aec0cd12451a26200868f0d121ec436b4f5b8aba193a7a9cc710c993cc630283db0d3249a2789c0fd0f493c062a192a89dfb0f848b84ef9801603da127c3f7087e4ae44de4067850e019c12745e78bce46aa75ecebd036e06cc8224ebda10e06f481b47e99d7a1fa45ba87d517c53bb61e6943e9dd7013c7ec47e98fa61fa45c44ebd8fca1f8c3e68b789d2f018c0258dce9cd737a46b980b91b1934b624a929d23e222ca67dc03b064200e2676c753055931fe1f0878f0c5930f63898744986b301c605800f1ca1301e6038045186a3a5c63f4c359cd6301c02883cd1816002c67e93330bca343461a803901ca33ea61ace6b0016301c0288cfd1a1a332c67183ff19da0e446948c8a984f0ffc1c44c079806302c75e8bfd266630d469683e90bca301c735805d187a306c05b8eeb071e10241c88c27127e49cc072890510b20252775ce6b1d7a2ff40058c1318164ccc61a83cd19ea310c352943e987b332c61e4ebd987a00b474bccb118b139ae7358ce700a23082735c00b1cb73084728c04518c534b6139827104d209d41218483091e30c478b8c089a43100491a4d1d8f32528268dc0d90131346630883e126a9345e276866c9a23002c0774d0d835e313a685c61525fd028612180f901ae02822f2c2430bc933d6121924a99d71f0c4064ccb8392313e121937c9817313c0298051181532b61688a5a963f0b4c1628b1e989f32b462780450092302a656c00b1959313e627804f17f9330e1c88222996b0e74111483d848620f2659c39d072e3422658c243038e4df204fc3e1013d0cc62509438849b0b041268330995b32b40278c12995f1c249f9409989360262650c3dd07b2444a003c001000e47123c1c6cd088e11142cb859d0f05042606581088f6b205c409873f0f6a09fa3c1c3510a7e18ec37d87af0f0515662ac85a4991f452c28e915288530f5c2144c8d8b1e468425e4c7991b647e48a04b9b8af24dd25ccc39102492a563668b9494a70f0c26f493987b23c02493c3cf1796236c9a9490fa30e2122465c92b06dd228e798882c90c30f84775415b82b6206240dc3cf25f51f8675e84da8f2f10fc70a4759a1e224ba38cc3db0fc11c063b78e5a8dc724d48fb86348b470344084c7770979027638d82568017027493d800b1a42002c04e8c250016027408493331a2e344ca1d8d0b19960f4c2d1810f1a31168e04e8c8f2666345ca1d8d0b06ca07848ff80371a3a03e42d18ca08213002c04e8cb5184a002c04e804f1a25002e04e927b0016347c084800b013a49ec8fa91108c27123c7f892dc8bf7100c9c745b9819e25ac8d0937a8213002c04e927b1eb649ec04e800b1c0249ec04e800b20ba0ddc88d804f201216e40e0912b23fe04222dcd27b013a013c8049333224a0f4c0f0803701ca03e49208fae8017027400585b923ea34222dcc09d19923234610809d1a1e2b0c2dc8d152666013c65845b986ca090c04e85b9193e013c65885e581f200e41e180a88b73090c2d1823b1a35168e30281c1199d15561f887a90a4210fc27d423b838e08ea1e2c0bb0b1d042667a927b231607841e28037276e03e42f288f5035a21fc3678f1b04661bbc1a785a32685002e0849333013a002c8fa81e1221600dc7a991091bea3e1c07280f907a649047d4400b8212002c93d837703c24edc1d480210bca4bcc3678d2c89cb043c6e2447d8692072c63c445388b6103a214c3df07a237da1d2c37b0cb616fa153c92704c50a163658abe84c3218448741099f0e0422087c3990d3a0a14085c39b261904268fa810f013a042447a8dfe82130a9c04e810f0016078413083a5006e039401d840307a602741cc804f1e32401c80192411efe042c084894320060ea42278e6b0466147c21f86cb0a9a2e62130c09d04c10e960278ffc854f47d404e8df71ffe3d54005910903c2027401d8403222a00dc072911701820e6c15383ad087e3fec95b9328854f027488b802b054e20a21c0c3c5077a4c42153d18726190a16462921a840f0e64a40410f813a002c15381af0c0a081c1f583d1070207040df82851aea369c6f181971036) (ReplayFast.packedGroup 6 0xb141698a5aa22333d43698621180e3514678827104d2090c1208ccb189e0d6403186490656297453582cb14fd443e3108c0703123342885d20f011533d667a90e9220620f462c51038016339a874d38b21d2014487e4cf58d7e33d287ecd111a1d339e6888ce6a1e71dc4a5950f1872e103a874cd11184133d667a8c589c7f01246aa4c4ba1d235b46258e3ea1d343a46a680491af143a6625804f1c9543867738d69009e3a1a86ec0e5006d24ae280842b125542566c78df9017235d2848c42b13c9423618b8315006d42260678a36a10f014488c504181de270281ad0411f2e40da7ecc0ef21453f060278e769f7f01246a94fa99e4637f27c5c0f120f93cd66d68e130092357a630cc611e393bae0278051008a39ca529c3bd14a53a7e5b28e129cdf39bc74f8f3524ea3bac0258f609e6b3ae402580629dd749d405b804b1f653a7e0818f3d016e3e42737ce6f1d3e012c7354e9fa4ea391405c8e5e9cdf018c06880bf1e1939ae08180d3017e362a6e7c3bd077e14426cccfbf1bd52e9e1fd838c945728ac3ec87c7145120066718801174d33b60058d6319cb3be47664ce39d0220046d848b19b3237b405f8e208b77359c0248db4826716ec67188b1019e04ca671c5bb1cd52f9e05d80d31f811b9e37390e8816302c40314aa7898637f2517c72d0e5e2032515ca2714561f345174aa580824792550c0451ced171e70c85c3809235922ddc5bb0b8635ac05f8d7a8b8702dc8eb45bb819a22c22d8c5bb0b62171c2e18aa68b772a842db85bb15492a8655085cf17cd2e9e0248e1696cb375c0258d5e92bb25742e0d38d00a217024aecdd12136011475048979046429434b909a90471ac434c911a8bbb4f2c0dc81bb1bc5102644b8cec86870e4c96a930b260d06561e894268207018c6e790f11fb2040c99993ee8207373c03193ef032a42240819087071e37ac6e790f11fb224fc07280f91e6a39bc7c54103881242446e781952112018c1e981031bd6008403f8f35210e147c1d183428813373c0ca908900c60f4c0818deb074e008403f8f35210e147c1ce8343a732011421c90dc832b37ac6e78063008a3a7c79a908721be42348708eeb016a3e2a081c01d21e23f6479a8dcf00c60f4c6f583e9206a06046728ce3210e0654844928d1d3e24fc613932301ca040c07c80ff0b0a10e47c5922d0c264244204856b081a19e20cacdcf00c64fbc6f5806324fa147c6f5903500c63cd484380ef032a3b0c1c88dcf07a6470c84a41958c42373c86f908d072243c47ec8ce519c61f142a2878f174e17744ae882304b62d9414f8343265a42548819091032a438490b86471f51437e241851921bd43c699a8dcea1cb0f6c9764eeb99463baa870d0870722011474f80ef07c20f4c77692e90d2222fc419802b035e49f430a90950ca6470c3c78ec2a1bf033c1e9839108564dc286ed3231d3d288e1ec837088b70f54847412580c604946f1800b008a3aca092c06321ba437c35490e107ce0f442b390e50e5623bc46e840f116a461c45e881f024a18846888d57179226f46f881e308b63414511445b8302116c2eb50e580c6437486f81250c42369468890e4a1d33694872c0491aad438686b81251bc9437e1cc839f21ad437686f90e9173237b286dc1e328011d6e3ad87baa19f10fc2908478946f15c451b50c781a6411a85ec17903f91d769b08eae83af1d740eb50a7880a4662847c0b918911c0e38189bb210747ec4a44feb8c2a06a27a3ca19257e46725a2cb4505822dda58bc423272e12f2524cb1700622922758d35f04650936147870304991dfe7a3877f214d378607886129467017405b806a929b017405a89a927411dfe3bf8a33218e25347cd8de119463ac26f0d1ed1bc1253602e8a33218e378405a90bd079a0d8c2138891116a22ec45f804522fa46ec4198eb100de00ac99980ef035e433c1f4848f04be3bb44a686030d220b1c9ed8ec295db0e4c50c4a9980ba11448324a339bc21dfc519933323da3ac251bc1c1114528ce86784831bc2033c21583d91466145c9b84a35929a4dcc83a4a33873a42f23bfcfeb1bc2013c85e4415882a029a3bec3d728ad0a6614c93ec8db3178c54c432182f20c822eec77d0db21dfa19cc241053209fa19ac5dd25a5096e19c825b0669045e3818117137513ce8e789ba89d313a45748a3509e62bd2274caed146613a451b4aed89d613b4576490396fa2fc44818b849e9b03240608f4ca0fb0f54a4a4b7d8f4e2df2225c7d10895228e1ec88a29eeb0f847ba4caf859632ba380c3db0e0116e61ee85b89ddb0e74776433b838a0cea306c1cb0c1941ee1b294a8a0eb0f54a46507387a2517a835c3d1293941961ea949092af0f3c9a9487b8a6621ea11cc1c5047121b61ea886c8e1b0fe44ab40678e1a019a676c30d19d932861e98ca09ff31b2c7fc47b9820e1ee2448c39d274d1c2e30d88908a030f54385407b80f6140265dcc0b197534e66038d38807f0fd401f505d8a5e416e21183d5209712249b84a3987de28e25d5c7371755411607392948e3f018c38f90e0a0630f3c2959224a04f03c4247851f049d408e03f8ed68e3f344438f50118b0a10e4680c7b1253a100468049418a2e2502805c697292540264729272a0070d94a3c4ebb880245fa6f5c0631bd6400c847800b008a3aea801c06300a2)))) (q (q (ReplayFast.packedGroup 6 0x7a411b8c0b048606bc120834905f2035c055812b05f61ffc04c86c50dda272c1e886e50dee15ec139827104d209d40e08c391862300c60481a5044216c46248c20813334e40458099046f33440e08c2a81331b3469c808b035e302c095809883d307a40e081c3198d0266605808b013207a660781bf183504ae1a4812a813307040078cc88117022c005809882571bcc372824304820bec17c80dd0f35048e1ff93230bc20e3204cc09918560264635808b196234e404580411976003c6874099980e302c04580990246332204cc0991cb604a66038127873a5142091c00f181d045e00893f6813333d469f8c070c42022c0ff9103186a310a045cc59011609cc134819f19ea026469f86f304e243f43638cd10f7a30ac6a290fd19e201345618cbb266617946498d31194a02d4015882f199604a48cf806320a234aa050c2f7029902666038c590c4243a4673408b99ea1a4404c808b180e188436880a1024603bc68f40a18142045c603812728a2012c62a41278096318a08bc3eb180e18841e88c0b01de4ccc68a85e5193e16fc28f8027091e236480188e51a120e9c93940a198160e3c050933319660cf499140a180960e74631408b814202640458cf50de61b9413882690df2045c0938c6b21fa1b1c6878d45025634ac21a842b19960d64031879f06561dcc5b7412b99ea022c04c8117024e31ac87e8cd10d8e09c437987bd1a7e0284094cd4504e209a41208ccb06b2018c1958249165217ec3d48d30824f00b462c40a18142324a08bc6d1221e34d2050c09900a2300a04ccc8b0d2233d46788c070c421b4c05082bf19fe1bcc3728241022e026467b87a30eee034455989f88133301c3028099193602dc15f8c070c42304c66b8763039a278a08bc69119ea33c460386210da6028415f8cff0c0a0f446058243048202ac0938cf70a8a346c08b8c9b18260174491855d19ae00ac3b1882d198a2acc13d924903d201bc40484671581049e603877720d624bc419896b182502866788c0b0206272c1a68cf7014202ac06b8c131936322c244896b105e467c81840a199fe33c4603824304820bf43b1906b125e20cc609896b1915022e67a86910486090488887c5011633fc6788c0b180e049c08189cb069a33dc09482fd0ec61ffc835892f106633c46058c1312d604ac05e8c9b01423162095c2430482276c4e689cf049a2742094c103180e1814605811d07a22fe411b80ab01ae304c64d8c8b091225ac49189eb1052335ca2e87050ea20da41b38971123a22a412d412799ea022c6788c070c421b442d69111057e049c08bccf1180e18840e6408b822e022a093c2430482293452582c10596293c26a82c88247012c6414117980e1884874408ba2221f1467a86910486090469f86451a721b4430285ad022e0c9c0458123023a049c094806313960bf469587f50ffe0f6c31b892502560a0c1448a7314de13cc184428985060c0c19988ab114e252c4af89bb12ea25dc55790f71b8d04ae121824112da25bc52d8a6514d243dc14783092406371a094c243048204a41618cac8253090c12089cd0582273a093cd390156335c615408b822e0c9c888824304821d8c88f806305fa022c09186e50df2272c9078d2b1856324c21285b91516150c698408b822e33d432286d11a7204ac04541239856013465d408b8de609c467a91110a2a0c9c3b188110f86049c88f8063064e090c120876305fa324c28a88110156271428285090152329402e808b139634ac61584af12d62a4441684751099022e13482751976022c0948123132504ae67a8d3f222217c43fc85df024e447c0318605192604ac4e58d2b18560f6c25484af004625ac4b98a8f152620a43338826825709a413a8cbb011604a44cd84651339049e193824304821d8c88f806305fa1b9437c920f025632ea08bccf50c8a1b442d691110dca09a437c8275048609041ab8063055e1d8c08b85f11012201c53a82fd14f211942398a772216266208bc5ad055e018c3e286e50df2090c120811714ba29ac53e87511376251c4a48915195e129c2048a810ff629e4383843114ed045e3e28241069a1ff44058cbb022e292c53082f5024e273208bc243022e295454d82f5024e276a08bc709051226ec08b89471292257c48a830d149a29cc53682f50e96273c258877a861b32bc062851d05ea29641868a508a3b275c4ef830d8a3a0c3439342af80c61f14121824109aa200c1a687fd100a32ec5588a7114ce295c5568753061a0bd414489bb13ba045c4a380ad055d200e26a80630f8a090c1208a4f14ba29ac53f8a7d0f260bdc3fa8289137634ac4e88a81022e251c05c8753061a0aba1abd111110e0d5c26ac8090ffe29fa1abd1110c8a33d43688887057e16b437986e50486090416491b714fe200c3d184d523050b2615f87c504e209a412182410ffa20144058357156229c45338aad153a0b244dd89dd128e04c44af93e31461221e15f827104d2221c404880b06ae090c120899714b6298453282cd139a11d409d8994932f0b2c16f8a6d14de273c09d8475132d221e121824114ba0b2c535464599ea34fc888869104e609c436386ed1a6a332c6858c4f00c6073c0fe86490c8a33448078217110e0e3c2d88c27101229ec6924887910e47e46158ac325c2343a807c2430482403c88fc2430482) (q (ReplayFast.packedGroup 6 0xf54a37429190120a4406380cb018635ea2d3c68b0b4e1a12454c3d52321224e2958b8e911f109c7b047d3911e1f4c57a87cd15e51f8e6728eaa8fa71f4c3f18b02911f2bf457f87cf15e1223630a864c87e30fc448f48099a860a446b680d11b590c1e6d38db71b56470c6da429185223d344048de88523350c6d2418da72a224a039c073060e223a033c291031a2234033419587d6065219bc205060a0cda112c29f044a0d62443cc410c9d215624a84dc909b477c0bd8da7015a363a0bec73102fa09fa345c68502fa1a2a41ecc712695202606280cb1ae51d2e29a8fca8e4f1d2c3934807924a239c38648059736429a3fdc3a10ff30ccc1ba47578ace0e84a2c474197b62f743ed8b72868f15149f4417b8eae02d43fc80cd00c6329c65287f501820c2405583471f7a05ec7d588090c7f3dd436387fa82f70d343c9854502f618fc3a0881127c2072418047419eea1264a168d33069a1e4c2a2934b25ae051c14d82fc8c7f1af4642417b869a1e4c2a28ca7194a18fc3a088110f621ecc0a6814901124cb40bd47419a660d342a2867f8e264f0a31fc34d0f2615143688c56868f1d5c05a87f91f1e03041848347266620121a3c757016a3eac05a87f50eae033403187f90cfe3e3c40483e1068e1a443518fbb03924d5a1a3c0b50eae1fd431f8fb7019a018c3fc8f8f1f6a20241ec8ca7194a030418480432056201c97488bd116a24dc47287410d764d849968fb104de0d1c0ce843f089e2a5a3a0c521194e32947dd83f50f521d047d8843f0aaa13d407283b929e600da403cca7194a43d43a0c3ff0f3919fe7c78799100e3eaa31fc757016a3ed43fc80cd00c61fd4060830901563eac39b85211f1e0f6421384f3074222f445d890d11e6433c23f84791f6201fc21c88090cfe1e6431f467f8d6a329c6528327068e1fbc3d48fbb265a201231fc8090b5a1f1433f8741235618fa404cf8f100f03bc402467f87c21cdc7c786b50f8a050c0a6880717022f145f88205097e140c33f8b14900f16b43e28f8f0daa0ff42cf838d26ca00ec402c0431cc51fe6066875700c61fd406080b5061202ac7d5800f1f721e64a1689d3231e072c7da86cb0d7e3edc81486831f7a3eec20f87370f5200a458147578fea030405a8309019a1fe400580451cbe002c7308757285a274c73386911dd9200e3e188108fff1e4c3fec34d1e011fe63fc80b5008a014472e8d111f191fe63fa80c1016a0c2406680ab0c42301c02280511cba040c64e93331f263e343fc8f951dda1a4493e8f990d423e6c7ba87fb97364cea3fcd3331f263bb464e869d0d663e647cd932d0a8a0d348b947f5819e02d47d980511f22002c0228e648f7f06247a747a38c2a1e7e0e493da8f3b072430a919b173638223bdcbe317ca1f6c5bc47618d7e4d5a3abccb51cc118ae37886df0ec218aa3a9c7910d8e193a08cc26f04d604623a5c74b15a21f1c567474b8fa21f2c5804727960a2b4c3ed8b028c5b1e440e4862c8e2b0e8c29582628e0f0c4c18a92388e0b017418446f99176467c45e921301a21ddc25d83b90c611bde0f793fa8de70174244842b258a22d445d917d2376467c9c045078a0e4e72376c5e322d90c5e18b81188dcb1ea4945866f0772161427a8439071518fe0e4863e8863181421846e3873e4a62333c42b06c612d447b88fb104e23bc30192c70a01198e041847e8c8b066c11a45e5838e0e048cd45cf836a040a2d8d0d30ca515ee9008e728a3b012c7414509937248fc280450598a250ec65b44f387424ba226ac1b300a23f3a258cb0d27d62ec2257c52b09530f3c92e840e88cf157497244358d8e4c3a184cd8706123df40288f8286133e0c00583091cb110c61f58697268e4712204c6110d7e190a1d2c6050d260e6c37143578e6e0cce98488bc861b0f6495e4309808a361a17ac3d3073a108c9d088bb233e0bd40288fe31242033c78a42f781de3baa17ac3d30a560e7421182c900a23df492f8eea859302f48254215842a084c1088a02842b276410a89d0855f0c8c3ab87bf237e1e7c68c879c853b0a8c3a142898dce018a12ec6ff0b9e1cea042c28d10aa22a412e808484f71c5414e825484eb1c4c8dc427388262b22138c75b23aa194a134c07f0041090e3bb906a84830ee41d78517084612ca11bc43f07720ebc1da83970a3e08dc48484f50cba198c2df90e706f508de1cb843f075e0ed446388df074907a61f683eb1acd07861aa8f00834b09245314129813232c41218d39001604a400781a48253078404c8cb11872066c11b8d3918561a5c121808b0dee1b941208581181e15c40948b4902be2a8a0f0c237013232c469c82430016022c37b86e50b5a1a4c2b3857f04d207846158c0f181604a41cf81af03d22ea400e895a83c334e400781e084d331ac61a8bfc849b0f6463d4243849a308211bc099046e090c69f8d1f180e003c621424d8132002c7288d0e846f026411b883d198108de11b8c43048720f404c42379816010404c800b18d507860208cba834b302c65d804118d502666788c070c420262095cb7d17822e2a04ccce718b1022e04c81a5198a069404c812b19fa022c0e08c12834b022c0d78c4f034a022c69c81b5181d069604581bb0366343466d412b9a1a022a04cccb11a72022c0d78243046e026460781a503c230d204cc08b1a72) (ReplayFast.packedGroup 6 0x169e35f86110c8639f420789570a6239fc4e584010b4d1d861c08391060e0a4477c804500163a143b08e7d19be1e641f0869d0b1601141c883d30ad64b8495e93e70cf222ec0018515030246ec64b8b87092a215418e84d70156057c20d806f18951d861c88ef9008a002c742869d18c5127643d9024860f0e0417b8c5124fa0a441c08c5518b601446288fe9060e07241f0861518350c1e1838f1487030a446d98da7139e12740e583e10f321d846da83811b4112764e78da723a636846d68af71b6a318c24e8db10d6636dc0c7c1e3031d12766d68af71b6a1afc0058d5103963034605819b192e08bc2a781cf0846235c45a9181230e2d5c4de8a1901ca10e46d7851308023f443db850d093a4b3a57bc00b1aa200441e683e7257a36c40cd8c971b6e1a8417749cfa3a636844e7927d18a1273e6d38da3079a36d435287bf1b62314462b83e10f32072430a85fb1c12194c6d7855d0d8e0dc46db88ef11ba247a231cc8b18a90c1e2fd8eed1fc50a464e78c9b139e0f341c88291190601140058ef918960a249938c84852336cc148800b1aa235b41e6830725d622d48c38aed1a3236ba183c00b1aa235b41c883cd060e4bac45a918715da36bc24a85e4852336840058d511b4a35b41248391079a0a446d6842b258a232c45a9187137a0a440718da51b4235b4124842f13e6118c9ef8a14939f31544e78af7072201440818f15193b06f46944af780a23f224e7cdb318a249f46288da3139e35b46da86a50bf63bb46d74805a75e2bda2cac6bb0c220f848538805173616524e7cda51b4235b412481b107220f341f380e3052236b421592c5117a22d445d8877230e46ec8cf806f125e002400189cf254a465c0b3837f1b6215740c085850d8e17e413d842f13e516ae0058cc28703002c6a8801107c230341c883cd18164af46d8819b0d9208bc2d581cf0aba2e6c1b888b511de46048c388dd16ae26f45768d2f01ca10e46d789cb070214fc2864c9b9b4e322e00591e6990b15ac0de90469907002c66f4b038f622c0a631c3e705dd316e0288c4f989e3f8262bc39107ce368c6d68db50d4a0bbe21182ef174931566d380511fb531467758da300963542627c2f51b4509961e886a904c91a1e34384e0989346048c38fd098874de41b64c398d8a3de261ac483095130c62448bfc98371a4435086530f1e1dfa609c397204d20e61c890648c1f20e43074c0f9f3e01ba604c42b0969127624e91dc8973120c28c84b89807073c86e4bfd884614ac5314bf98d8e4b925f8d24900e116c630a85b09783120c28c8a62971f07040df8da497172c0c4aa926a970f39fc2928e868b4f3fe43d885a696df12549a048058c2210141f0880525e12d263bb83d10c6e4914a444b1581ca043493383088f031e043c44b0d9af22c161248dc0960710043d54b018c2a06b2233d24928610f1e1e384668de702e43794afda13e03bc7544af395e642742138f3c95e7108c2128f3695a30e742074acf863e34648e542f7959e0bdc02880431ffe03bc73d42f7959e3f7c17b8fda959f0104027804d1d4a344484d4ac19b56369c6d1804b1a223542559c17b00552ac61b2848325412abe0788521049d2ab61ef931e954701047524a9d9a0e04dc01b4925808a3a8a229c9251252484c8c388f111c24ca422992909537004c0ebc30f03ad2a5e0228eaa95270d3440b4a91801642622e7c1bf0b9d2a3e0df945084f309bc13c4a7f8a6e14b4833473b87ae51aa147c6ff051e420c39d4a7d990246bc5254a7ba1aa42ca53cc0ef1bed29d69b78c5b182e01146794a73a082428a538c0ef1d5d29be0778dd091331a5c6ef42ad86062264156472f8e5a1cbc407489781de225c8514a6d808e010c6d54a6b9baa01047ef42ad8ea20c0c16282ac9003426c2b890b8862f20046718ee1009e358a03bc077062d29a639e86fa94cb378c3bb8df88e2b444c0228ec8847b034411e434781ba0d1a149c3cf0e290976149825c83c31b140f04a59a1d204a23eac7d514b1293e1ce8a4e90af020c42b4507882e141a3dac87d0f6926061ea89808e530f4497741538e52054a255c1bd0955298e1ea937094c30f446f9423d87b608f230fc3d70c3d29663488b8694af0f747ea4a558166417210fc0c5043d294629f8d2c840f1a74103410987b60422527c3cd238529360e194da891b0fd42464a4b87ae4eca442c39d28891a060d8868090cf219c4424a31946205ec6f180b71b1d28c67a48f0b017635d24fccf9d1e5d278e8438dfe8feb1fd484a49df83fa069a4eec3972131276e0288da693b3301c687427784da09da4ebcebd1bc637440d88dbc93a3011476849cd872627324e7c9cb1c3927361cb911c9397272c870800b0efe014c0288db6939701140248db6938b1c8412b49bb8012059a4cec011072638f24cdc39312ed26660218ee6932f18147cb861c92ef02dc4bb4995a34212ea4c9c38f211d25de1ea86f292eb4c547a58a18863b0f6418e4307860e35b24b9cac7085215d21afc26f06bd25c67098dad1e6a014c0058dd692df3ddc2df496d9b2635e405c8e1292bf08640e081bf1bd9252e93b8949819a163a04fc49b013d251e24480b92061234e89d88d2925f14c47e5492387aa120c28d939e923f0fa4842491587d23c12473c6b30efd1fd63fa91e31ead22ae1ea939e9013))) (q (ReplayFast.packedGroup 6 0x273c022804b285a07c21a1c161008a012c1a18d70894b39ac618434382c2012c0818045005a25741e6839106ee01244e78343094a2d94068842b258a22d445d9187233e26f4497877f113619ea252c161005a25741c88377008a012c30883e126aa19ec7d68890868705840258103005a25741c880450c22362c4bb8e9f07c24d540b080450096362c016895d072207c68138dd882c30d0c0f884150396184435d8643005a066c64b8961094a37047098dab1c3a14d42a7842f17ee312c7d28a8b018a020c0af8161125512962d6890e83e30d0c35d81f103c6286a251c4a51225127e0218dc083e30d0c0168c5914ea07c40fad17b094507c6797802d12ba184435d81c927b624e424f81f1008605ec8598f8f00ba069c0e78837216a0e4c21592c5059222d428a8c4883e33cbc016895d0c221aec0e493db1272316453a8e13034e25b46c981cf03ea07c402e8647106e38542bb8021035648b415581010a1243b47ad4577871e423c832834d0a5a387224fcf2f005a257462c86bb0c2219442bc8577093e29ac021817b14be42ca535ce1312da297e11f8e7892c32a946fb43439a160d0a487c02d0f2f0e4c07b47078336462445b85ff010e022432381e712c10d0e1a1841594da29aa1a1c343005a257420a893900c63cbc3cb889b0e0e375474f8dc11c3a4bac068832b18aa22f23cbcf2f127200b4031801106ca39bc3cb8e9f1336364a3cbc02500863d2c015903921663e3c414882d08561b8402e815da4920572383c0431e9629ea1a1c02d12ba105403180111e5e1c1c74f8e1501a20d0a38bc0d106561dcc7c0937717311c1e0218f4b216616e485a46fb9e96010c85a83851f1d10560168c59082a29b46ea8aa31fbd105668c84148d0f1a1c0218f4c8d0f42d47c78aaf0efd1056016895d1e5e0f8462c8a7500220fcc35d83770c22243c24d80d91d7a3dd49d88393089e1c1c32886530aba1c5c2bb87850df6106420a87a508362b3c0728373116a46048c3868700651c1e1bb844f072600b462c8a7500c606bc6948dd51b823874124832b0f2e2cfc59082130e0e48b452f490f9e5e00b44ae80630726243c0d78c7f1e963d3679a8e149e97010c7a4c1bd2071243e4878d291c29243e6948dc11b26092402e80b7084e2bb4487806e9e6b364c70e8aaf891e2aba797cd7900863cea78ac42b1c953c2e32391889e0b06f41ec83849d9f02fc6c94e5f8a5e397a75ec3e104ae1c843ca84de9d4746543404d3182f602ec7864ca5835e06dc7514ac38b2a2b0c6988ca52482324a75dcee10e6e3b9a756c62113b21652551c59515453a8e9ed8062913f227c17347238e464c1a743c421085a247273cc42b0d764d5c96187630aba22a2251c1c91cce4b0c25184a523b9399e06b93669ccb146c70e4e5f8846298a72dc06318ae51f47ef488b98e2222a72cc1c30376040a728c407233538f685080ef1d5538260058ced07223b3262ec0d3019e3d223bac3e12841172e35c8d688acb1dd42b286308b371ee41aa887d16de22cca2981010e7e079c62e859b0b9532b61f086bd195936a61e78519299128261bb8da8845f28241174df38a6e389a6e3c3cd079e37e26d4c3991f5136965278d7c9b0f3bb46b84663884a198a6a2c6151a8707249d14d3f9ab24ccc6fd4d3984922caa69ac69d0d6e377a696c00b1acd1ce60c587390bad34ae0058ec09a4b4d7c471460f8a8a2182185c30b0c1d347e0058eee9a373acc7648cdd1cc1345602e80b700dd343e2988d689a1b1a5c3508e389a17078c97a4d0980163a4a50dc1cb143532c66589184991332247594cff849203340384cfd8bde205a67bc4231d4d33d684b8102999303e466442ad858a0ab2678c4911149339e9fc8449092e135a672d0971b1d338e0f98cee99bf1884603859492cf4d644b34cdb81b2425c9384cd181a64142580c2ab160133260e78036998f3f647564cc58c2a4f6c2d84cc38d9a238a660c00b1c8132de30d81e31d7532ce3c78a2f0c7d172e36291768b2b101430886bb0b961652658cb9b233532be30a81c91c1132b630892e298af315c3bf832d0205327e24a840307912266358889899370a5c1284c8b9d1a002c81b4c1b9d9e002c851449f8c36100424f8c1a990b002457d4243837e090a631c249084a318a641c24900e1318e041807098af0ca47fd4c5591422e6260dc4010b96464c1e44c0d85560adc4dc8d8e973306c4124877305cd2e3e0138fee970f0e7c97049cf852236a44e7800b008a39e21ddd251077624424e7c2911b5201447ee45a7838e31fa229c60507321a741e983e70ad2114c183c1c104c90ace8cf892e83530acc0f981a885230a4418385a71732322a2d3c62105ed0c1e14891d30b4e0c1c6d383e71b42501447788dd139e36d40f181c50b5636dc1a586c5046111ae1a5846a95ef06bc79649cf8c4234446a88da1280a23bc46e801107a20f9c95e94511b6206bc0cd85ab1b6e1d861a5916a8b570f44a6845a78522474c2d38da5060e369c3108d111aa23684a028b8f116a461c27085850b563de42008aed1b5d16ae34886c529661dc46db45a79b4e36d46d08381971e5142183c62115810a461c08307052216ac803429185220c1c645838085230a44183838107ce0e44022800b1df21d8473885ad008a0f4c97088ef11ba169c359818f1395) (q (ReplayFast.packedGroup 6 0x4e7c45882df0c81162606885889517034496a49258692249253dc355124b1afc0f181c7046104ce0999319068115de12480cd0aed10160de81b302050d061a0924d21510d061a08d5b0096374a1a0c051124904ce93e813306ee0d0498c840494d7243c6e04a5f837a441c29a4a0b837a14d24ddd2c5085622ec45f919f106626ec02090f90e9638545818e1c93773f3c4a48daa922710fc59e4405882a1012487ce9100823f3a1a0c13306ee273c0298049009e4c646aa41eb83d61ecc1a08eb091a3146c241886e90eb482448a48738d663bb2437c42b14c51ff624180d109511e7e3b18da88edb0e441cc8a0900a24282099d27d02651d4605d85348df70cac5cc468781a614d2099d3190265183e7918df68b9737ec90e8e1f20b6365a2dac48913d5119e12489490956119c4164589879a10ac96288bb233e24bc6e6889b1782371229ac56b0a130f64823449790ea01ba224d3f90892125c26f43438d7a1e443fe413382662572185c6b705dd059e29886b3081d04ce0b38391079a04cc18583430a122d9429a8d631aa635542e592e70d6e23bc46e909711a114d61c883cd06ee012c6dc91e91bb614d45c38d8b116a461c4de90970cf514261c883cd07c250b42848d631aa6358497388ef11ba18b448a8d688a130e441e68377009636e46ed8b87116a461c7e6434386160e441e6813308aa012c74b83431b72375c8f48ddb049203442b58b87085625dc45e88b5117623bc6c58877230e46ec8cf88dd09c201bc49780090efe05ac44d85b512ae376222acd631aa635546a684a51aad0d0e1858391079a04cc1bb804b1b72376c5c388b5230e26f468c867a86170e441e68133008a01447558e431d124b9c45f88ef106623744a4810306163a9c0fa85ca861750b475489150efe31fc30781af1565059e0b3813306ee18444ae89390686018c1858d5d1d3e370470b8f230ad64b8445a9181039235e40d381cf16ae039431e8d9310421422185c6590266059c1a1861106163b847528e911dba392c1ca8b968617018c49c83650c420fcc7978043207242cc85b856b072a4b8445a918122fa461c270858906163e3c31e92211a850c2e067842b00461224284805d1302418c454875106150d0e49c8377068637546e08e171e4612946bc41678266059c3488455285a037435e837707524f3c66e868688ab25740318377068637546ae8dc11c2e3c8c6bc856b0d020624437887710e2461c45e891b137a0dcc22a85d68d0f1bec6ae8e1707361a1a37dc6fb1dc240ac75d839b14151bee0218f2f1f1e42dc85a839b12e9059e09986111a321e7c4ae80630df6126c0b346fb80c61bec06c8f7500c625741bb8ebd068637546e08e171e4635e470e82490d6a0ea4598434387b21db47708ea51d22392c0c4839506851db61ec80431e963cbc81c90b7019a15ac1ca90468df725740b3c1671baa35746e08d931c2e38546bc856b016e017434088730f59059e1ec81670df60e5477046fb87b2059c7708ea51d22392c252c189068706c4124864082cf1bec7974161894a362a099cd0b24fa04cc0b0837712ba10141a1876d02ce35547448ea71c8607d61c88c7721be06f467a8ea882cf25743b68391068624e41bb8161080a316453a813300a23a7c6a989c702ce07d46ab4167836201442158249258a034445e88bb11de21dc8dd919f11ba01bc49780091ad2059c44d821311a3255c6b0476d92ba0d0c1bb81611aba3a44752874d9dba06cc90a94c68d7710ac1248577937601ba1a1c37702c210144ae8c5914ea04cc06c8d190c7e48541a185771aaa07d40f8457780a215dc6b08eed1a990d0e099837702c2101453a8c5912ba48541a18ea503ea3a440d980630ca334a47254595809a37da2a8c309009a364a099c13302c20ddc93e84058af6498c02989ce8267154493e8161026610142ca85cb8b96014472e8ea70a6a47a22e5c391079a3a7c6a68d4f211e20e41a68d0e8b2b188460383e702c21aec30883e1285a1e6406e8cdf0c9a29d44ae855d173618fc1e6839109ba137c28a841b06da22d445d88ef11ca23cc46e840f0aee39743bf8ea9219e123c21f87cd09e915de02885ca880b10142a8d27d12b91016202813302c20e4493e855100a23a7c6a68d4f12ee355a2a8ce5d1d4e47a44bb8102880b04cc0b08cdf12ba0f341c881f11a9a354c6a793691aae092405b8427259a4ba20f8c0511d1247a464e8102826704cc0b0837703e215447638df721363d5482a91131f5610149998039194206cc11f94668aa30ddc0b0813303e249f47528d5d1d22392c76e81b3072631da0f8c6bb0c2250b49ed8343035e15440f88ec68aa3101401c80e5158507c61ec83e10f3219342ae93db035e40ac90a90468267018c0b081f1026649f476389391aba3a447318e4b1dba163c124805d0856493a0f8c16103e23ab47634343985616546ae41f180c605841bb927d1d4a35747488e4b0366485469441619a1605841bb8049139e01140258621180e00b453a834303e207d46c541f1805a25741e68391009601146088c150c4200441f980250d760d94308865903e22d9424485771bb21004211852b11ae4e7c45a9187104e26f41bf874d087a16142a886850f621dfc3b688d08aef0e448134535879a0e448478839069a14c43bf41f1805a25741c883770092) (ReplayFast.packedGroup 6 0xc240c7c3d50742108c28b82c8813f04cc9b08019031e027c1ad8b0d0512013c1e68e711d020c245c388bf106601441e28e73081239d2144c35b0266063c9b080191a3235442cf8c7f00a6071c2bd418f85ea013c1ad8d5f161a04cc0c782f50a660f349b08d631aa60e7497088bb233e23bc46e856b0032014c6aa86bf0c320a243a580c518951d2e0e586bf079a2ff458b83b30ec6059c32790e10f620d2c56746198846032c3a58b0321c10bd60998b0d079a0d6c9b080191ce2354473e8e81073e2e1c17a852b084622fc164883306121c2c30c418f961a0d6c09993610032063c027801902664d841ad8b0d031e0f346b18d531abe35845c385331176467c0298d5508464b54a1780cb1a9e1c2c144418f879a39c46a88e7d1d0239fc5c3839f07d222fc477883311ba01440b3857b21c2063c30cc6190b1e39d2586c35b00323f046ac435b80920d6a567cc970bde203a1adc0192632314208cc11906b52b0e03f8ebe938701244e14aa38746531488649c3809e356a48dc39d17f923460218e909153010c7254873a0723a946ea90b51e763c147c746e18a0223f460443439dba1b8472543338efe42cc86590b482c345148ac90cb2299051e21588a880330584099936106860064204814712ba23444398409013e4d844e183d90ad6246c7738ebb1d4a0e8435a818906664b8248dc043285a3e3c85a83a1091e03c4473cfa71e7523469b08dc11c2e375470e856b03120e8439b86b50bae246c8fc837303d7109c6bc401982660d0c04f816126c20ff403181eb0032257446888e710e721cc74848e780c6239c4e1d0b7124b010c77048e7837a115405d8e6300863e3a468cdc11c2e375470e856b0742062439b86b50bae246c43886811af107ae09981eb06851fe61ec802b105a23bc27984551e5516268a68fb701e21bd222ac3a10a690d0e0b0813326c216241a18d5d1d223b8476e8ec7124a0e8475281b3298d0d0e2c4816102664d844738939068611543fc936111a2270c1d080430efe42cc2968423059229ee84b8f8e8ff324e46e08e171baa384c70e856b03121ad41d084230e6e1fe222ac9250b110d0e9b08343124a11544e1d36111a20e8402190b3216a108c2418517136f298c257c0cf1e7511563c8834d068624e46e08e171baa384c70a81890742108c241851725c2298c45a80ab22fa072422a82ff095e364c155800901e2026a473c589124a25722c4c16102664d8403185891aba3a447708edd1d8e1d461d081bd0d0d16260b0806302664d8498c8751194225742c488d1808642da2c4c58910e7010c81c45898ad606f42c447519b82385c6ea8df70ad606240d883a112722c349c345898742431c1abcd291ec10586099936102c216241ab942d0812051c2cf89b707a60c2c4ae80510d7b0e7c7448ea90c5b510c5c3459f9ac6354c6ac8d611ad215ac1e6839f284a24521abc5890266058404f93610b3e0d5c4db895d073e014415981031d121d4472e41eb813e4d840f5459f8b120584099936107fa358c6a98d59073e15ac1e692e1117a207c1ab80191aaa35a41858189254507ae1fe8d1903d5051e3cc80dd285a027c65686bd0a8a0d342de8813102e15fc2c187b30b3e4fc40a3458982660ff40b0835700324d844ae80450b11184679381b71e5116261ce89c306160f341f6804b1b721dfc8718b86803300648cd435782660ff40b08d1926c2027c0f5c1eb154907c64398dc483d71afc65685450f1e0d540f5881704de1c443a341eb8d7e32b42a2878f06aa07ac40b811b0e22160c50f4161826605840f88357124a16222e5c0cf11a116261e9936112ba014467b8eab1d123a9c1cf8b870a5622ec164919f1cba390c067937b212e3aa21abc04502c10ace2028e8b036e3a220f8c13302c20acc022936106ae26dc1cf81f086af0ec41cf83571d263ae464e8e4c87630e7477c43578d7e0ff41cf835714f616247458e9d19821dcc35982ef01a60ec22c4c39f07a62e1c0de88bd1d863de440f87370d6616142ea435798ee39043438e4486171adc47342b382c225741e98a7b008a3b247468eb31c8e3b4c0698949084a0acc4174161a632371c099936102c22574567839d167a358c6aa8d690ad64b840c486b706ad05860b0931902660d0c2c4895d26c20e742e58d631ac235546af83e90615172e1ce804b1bae362c29590651ae1162622a8160895f4b8445e88770ad605a40b581af048a0c0222ad17b0c59058698c8dc702664d841fe845502c225741ce84af0432354c6e18db91b1237346dd86b707da02fc2448531084612a2257c39d167a358c6aa8d571abe353c0c4852b0362122455141619b8e184435e895d073a16242e587b10d0a16140b082191aa6370c6dc8d891b761adc1f680bf0912108c2574161873a05846b18d550ad6062435b867882c32b0c1ce804b02c12b3e5678d528b130fa41ce85891ac635541858d5e8b131624561c04b1bad16261ce8483009639ac5fe44559b8e2b0c44d895d073a115474b8589167b0e744e183ed25c2012c4778dd70efe23740b34ac392ba2b0c9404b2180963582561cdc7073a115474b8ac3159f012c6dc4ac3873a270c97088bb233e012c6eb8a8b1ae12abe0f08d688b9736642e545899b8616246b74873843237344398d6e954b1afc0e390db23961eaa551c42317fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71c57f429983fe0c2a136c7c50f32190c06e81cb069240a43ad841f025505860ff8129053205847098e151bee30bc136918f0336018c3b984231246071c18a426d853205846fb8e150032386c3d48e130f8a370470b856b0d3609b40318773038e23445fa888b17d9058614c87d50f8a058488a914320d2155c8c7806324321dcc06984231919155e14c816120d2450c88a914d04da1d44031426d80321f141a4826d1435058614c87d50f8a1fa435a87a90fce018c2d7906702c216b407b92190a8e0e3c4028f61085e09242138b3682c3419c0de87c5003205842b5869b038e2be42ab8afe8b5f0fd43d481ff0252120c28d857f21962d543b98e9119aa06bc47f88f711f624dc48688e511de13e401885af043203dc0cd8315a5ea0e3c11a831503ba3c2a2d7c69b0fd619bc2db85af06e11ad63f482990f8a00648a4906f0afe1ad403147e985321f5488990550fce1fa403142cf81a61b8214cc019059e33e414c8e2d1bf6387c38ac6a105dd0a6616787d50f8a006429287150d421ea414c89911b8621d4710854717be277ea3a93eb1181264614c80190faa0b3c38a86a119f20bba468d2d727d63faa14cc0190f8a1f5416787150f521a842928df91ab21f9c6f1877305321f0419291d527d6292214ccde317be2fd40e38299027e28a40688d7485332bfc11a829917091c567008dcb1c4a21d4719918f1be21dcc1ce842312450b3e00c8045059e3b2c77a8ee90d420fac17742cf808a1f540ff8019059e1f9c38a88d11d2624e643a8925873a03da43ac39f10ea29b2468c6a111091c5602287d506161c5475987e9837a40ca3f3c7c500321ad61a48a1b231e09b69f5826c859f3b4474d8d1f0afe34ac8c78efb0d660e7c536920912ad09b61368b7485330b3c14c8b4e8ceb24e48a444a389464d9a2bfc1bd2195155e63887ba82c3058410c81bd1c2d0c2e64580451b7909b60e5826d2392256a14ec30b0d6a2e5c85b426d80320a74136855728ea151c00c89250cea28340e487d30afe20543a1c1b311a115fe29285311765155e2a389fc84db0a7400c81c90c9e1c442bf87430aae09b413589de853b00640e583490c9e31c43dd812b0e220a723ebc991144a11bc50947cf808a3a9a24ec7e9093a1f3c3f387d717e51f3e24e87e9170a1f3c5c0492586161ad44924b978d46455a5c4ca250f9e28a25c3d1490a3645425bed1170d36446a5bad2190a8e12725b0cf6f017a3c4249cd0cb22a11f5665089390faa37da0bac17514492c5670d80431dc91ad634d86b521750c2e35c830b0d424342308c4050c212b461ea8c0882cf0f3c0b346638a5e198a2b2c3db0ac925be1cb896e925f0f8466247db879a2b42082c10516290bbe1ce82ee851f1f6c14747df804e24ba3e4c7df0f912d761ec8d2296ab0f746684a6d879a2e1a21ac3e1086928ae0258a6c85230fec7b9413586ee0a4203bc13500ed199e1ea86668dcb0fd43724981945e496a37cc3db0df11d5e1eb8756832b1a5c0ca468980321a22497c36313011e761e7892e851b332c3ce4073851a01ca164c3dd059105d639a8a2a82a705d40a94b538b723d7a5a6c13d00412d166f28ef921ad2cfe080814a9667381407b91089547273c80642cb86560b2a52acaa3298a442214ec29d14a92c6e28f909e9553266470e4a6b8a4214dc85a487b87ee378200bc01710f629ac72990168ceb2f6c33a8bdc802f005c647901e94d714a428d901490f714f443d8525204129566208234941b283428d85312169283685f8525216527f690c87408ceb1f1c5ef443787fa19d421b838c8fcb2954031427984f239a23eeca6b05972d5459382cb17050cce1998dd4859b27f45548b1b059a2cca3a0c7410fba2f843f28b7686670ccc84d47dd8fbe1f743ec8b748f931f243ee8b7893fb28344fe82cb13e12cf61fe867523520e32591c9391f7a452c1648e1c8f9701140288bfd1d4d1dee3bf804b00a235a2225c77b08962f843e58b74962f2c340314925a16e249470b4b0d8206012c0288d5696072c0c5a28b5c96072c0c16982cb16a52c0e58e82c51645105620a8aa598a23bac0298e3e82c3385c0b0911694d72c7c5a682c116c122c64588be71f4602f487d4a5f873a4282481c90300c5295652a8e1301a235e252ac0d3019a3d82481d1d91d9e384a40ace131cca38523eac3d31b8d1f463d88543102912763f491b117b61f445b9412b96fa04ac48187d50fb22e2200bc017093926ee79d80b71f1d0d6e2b5835a92c315ac17a474b81a221ba25cc3cf09711b868d0858e8d7f026c00180328b4f29546c5459f887213d2144c0531ba104ce0278dd0803349f400c409f9c2e1cdc70e401982660a241fe938f003204cc04f828907fa10542d38aa485130a2404f857b02664d8400c83170d7e167c144809f0dc203240208e6309121862370c6bf0b3e0a2404f8d93091202cc30c46bf813e006435f80630e1610522bdcedd0082384a20ac41524c615ea35fc01902664d8418b859f013e29ac49c82890dc2384c6ae80cb0742105404f8d5d00321afc4dd8d788dc30e8452f46198742397a2cfc09f00321022299c42508cd10264b08ec686b73a8c28042f587aa1b82144c019013e36ac80a8fff07aa04cc9b090191f9e39ec20a86bf0ea2018c38583090512405c1d08423059214b4581901e8513) (q (ReplayFast.packedGroup 6 0x34a47a24187801601820c1c7a300c20fa4292801901da23d46ef90c509063d1406790df10de2b44858838f201223da0b0c0610032002c82140ed8016429203bc0431c2901860f880611c2a07c40308077216a010c76f406183e201dc3e28019062a1ea42d786a302c20d8c3d2849f061635741ec81b30f46018c1958183039e074c0e8820300c2398c06c849b030e029c07d831f15fe2e141128aaa80c31e8c03183d9078a02ec414882d249201841238b0119210186011836307b212348be83f50176097c30581fd01da01844a241fd98d231b440e8e4b04920174743806e83071ea435187a300c60cac6ae87c50032060c731818701f61f0458c8b8504ee07f20c3c49b01b2018c00c937f1c963af42db41838d460cac0d9802318d231b41fa87a9078a123c418882911122434472848d04be085c30581870306148427c87ef0fda13d407980ed0dfe10ec89c430b83e20c542d787a5093e1a8c3d487c500861e8c03187e90616364c24d80d90032271c75e824914762d3c07d87c0861716bc18a81d503e205843d2849f00861ea41fa86a30f461f143f483e1091e018c0d887c50032271c185824900ba02dc41b80951c0a217c42d885d074e21dc924883b096201bc019836b000a2bea3f4c063003203940788d9301b2126c9bf8ebd1af216de18f85b68f4b05842d781f10faa1e943f4806311a23b742bf8d5c91a3010c70987171af11fa63d283150b5e1a8c3d481f10f8a00643f48d5d0366072457f888b8f824fac82947e982c216bc0f887c50086384c40a87e7026e364a3f3c0f120fa35e23d2c5af03e2127e24f8e908b5f0c543d481f100ee1f1400c909b1baa16bc3d187e90f4a03ec3e087e68fd3040c81c8dd507b23a947c783c510522394535862e8fcf040c81c888b1e751e9624d80d9020640e400c937f1d7a3cec18f80cd049227ea2d7c07703e240e46ea909b1d4a2834859857f00c604dc7c780f120fa3cba18ac1f100ee006458a90ba83e301dc0f88315164201dc0f88051062b16bc75441f1862a0f8403b80190a4a07c435087a90f4a01440258d59079a1e8c58b832b073a34bc46d88e123f224341b887ed0aba1d8c44647cd97be51d45b947a5803201dc0f887a50ea237423d2c01900ee07c40228ea10ea3293c8f44643808a377a18ac077062a190c75480511ac1190e02585af808a376218ac16100ee0fa418a86a10b5e190c028868d85de357a321c6a107d20bbc75345af8096058403b83150d420fa402282ef1bad12760228db8862b00640f8c1f11d5e09b60288d6683e301140258dde82c301dc4ae413783923e22095c54717bd01de03b81371c2a006470d87a91bee35743e28dc102c209b403183e11af2092418585ad13be04ac1c783a7080e2ccc0a0cf350936466a095c4270a421f148c48805011207c45a38b3b187a0504095430b80c637046bc82491c2a006470d87a91bee1f1470b83150ad61a6c5f68299a6422d3a0f8c521084e2d1c2658b3a826f01dc00c8161026e07c414c830b1b4a38b2185c01906160e7424e4557949e353224ec6a1079a0f8463c891e861709b43e28d671be2277c1ce8d830492224418588b5230e286470783a7100a2cd2185c39d0a4a3bb444884270f9a22d445d918711e6286423f8e0f00fe0e9c8c4429983e20f3414c8e2d0ea238a214cc3cd10ea38cc5278d7e83e309b43e28dfb1c021a843d481f113be378c6ba8249169e095c12893df0f2a0a5c09541f19bf638043d483e10f8a37f418a873717e64f7c3a491ab169e2aac0b18bec826f006403b87c51b7a354c6e58dc5079a1a843d4813713be0e744b78bb1074e36fa09bcdbd0f8a07c203bc01902c209b41f087c50532018c2ab83d9061616b407b838f00ee066c4ef9189100a01fc0448643026e34c42c7882d249212747da923d1ec5127669887a90fce392c29082490b5d04de3e280d909361e9466c868d026e12723f3c7a91a62163c41488e50a4218bc2d782491e19190e1ec8f69084e25242878cfe8b13036424d87e880ef16b407b838f00c60f840cd91891e56109c06680771ef6228a03bc1af046a24bc03b87a48617155c00c816104da0a640318643037a0c2c8a685890a6a03347b1458987424532185c7c502c20a6400c826d00c6155c32187e7037a0f8418a87a911a21f140b08299003209b403185570c861f9c3d483e1062a0f642c487a9003209b403181bd0f8a0f8418a830a91a30c2c770458980c606f42c48f651117036424d8249019a1fa675e89fa86171a6c18547e7837a00648ab87e7127a14d23f3c3a122ad190e00c87c502c20f8418a829920de41a410c87a90d361cdc5f991ab157d155e00c816104da0a6403183e10f8a07fc0949055222a446c68981bd0f52155c29089df0c860e9c20386b5838e32c2321c19b20aa018c8c48d031eaa092406685af968e2d344fd4557a22a006488d87a90f8a0c545be830a8533155c2d689250b5e00642ab816104da1f1414c89d10d421ea40228eb3037a277c18545b784922d3a2abc01902c2155c2db86430d6a1f9c0228ef28fcf0f4c3a8c39f09e313c453646b5808a3bd2321c0451d2916de1e9893907a60f8410c839f122a236c8fc8f7b1445155e2ab85af808a3b2a2abc7c507c20c54136829913a21a843d480451d6606f418543158eb61eec8ea8f528617) (ReplayFast.packedGroup 6 0x9c457a4017803240743d487c5002e152c0ba8fdf0d461f345ef888b1cb505d63e2854b002e006480e87a902ea1f345ef87c125ae47549f58b5b17ba0b14829806282eb40546d5817500c615fc7e74175803240743d4800b0396006480e869b20321f142a580170c8a072c6d5801928ea2bd4014819b1442243c54f82f302be2d1a030c061006a006402986b907d214944e7813913b601441238db4827307fc5524061806a018409c81750f8a00646ef8da30f520b520bac00b0272060c030803502e90b562a685250f8a04820bac1c70f8a149400c85bb0f520f840ba42779ab201246d342538a0628f20c3c1af0ca5060e0308525006a1f1400c854b0272060c13b800b04a6061c6ef42a186ba315c5b942538032094c7f44277801637420c3c7a902432f7c3e687c1064a048451f41838a4a1f142dd87a9030504e601a806100321a8409c813b8016377a09cc6a10b75018601a8019027604e40c3800b00c2013c129c3e90a4a273c123c7db007f0ffc3d483e90a4a00fa0c3c13b006a002c0278fda807f2364185803f11ca073c2c2896921020e3209cc13b006a00643508138827700d409d804f154a0f4c02289391ce105d61388f58827700d40278aa08273002c030c04f1fd100d63e2801900c200d409c813b222a45440c390b50d46091c06c8f171c2a3d8c18f87a31bd60cac0668a0306260d6415182a1171205d43eb84cb1439091e70a8fb5216a0f643d18deb036e02ec0158829105a45f44778247225e4bac7b1424787fe24fc8cd80e509024b747b1413b806a00641238061003223d401a8051213e04ec86642479c5a36946fd41618a6e1f6a09dca4f1e7d04e601a80610f8a04ec3ea8139222a450c70a933d1bd61dcc06988f5216a06dc015882f233e3d8c2159219097904ee01a8061027244548a1823f22861f1490c8e1511ea42d483481b3044a3d8a09cc035003204e470f8cf91bf61c54716413980a2018401a813b02720fac47a90bf05de427a09cc03500c2006409c413b806a018400c86a10273002c8664035827200d46518060827300d40b082470d4604e43e2801902761e8c031825302c21ea409c82470d46018c195827717090b2e05b8d7884ef018c6e08d790492326c5a7413b82c2091c351813900c21f1400c827700c6094c031832b0d461ea43e28b851a6228a409d813f13922f7c84681ff06b20a8c23a8bf2853347541358f71059509de3d1803482571e8c0314035848e04e40958063065600d40b086a30f521f1400c88150a8e1f32095c035048e04e40b080610f8a205435187a9025500d60b082470d4604e43d480610f8a006413b80630532094c07c8063036e2bfc9b58037034200d214cc27700c60cac35187a90f8a006414c82538f824b5ca3a87bb23aa09ac36f825305950a664818a29170a04fc90c8bde84ef1a8c3d487c5003209dc30a81c903521f0457f81b320cd09de35187a90f8a006428d8615039206a43e08bdf15fe09dc09f820b1709091e09c81871baa04e40c382d5048e05843d480610f8a00643d180630532036478b8f3b063e03345144299830e04e40308161048e0b5484d829907b21e8c03190a91f1e40e41e2882d11de4bac79d429987c21ea43e2801907fe1e8c0318615233640e424c849b0f763e3c05d8a291e76131c12482990c9904ae00c8615039206a43e0812a853b08fc2478fb2848f04e4030833300c2058409c824705aa0a743d18187194642a41ec802300c60d8c1fa8f8f091e02ec81c858f1052461c413865b2606352214ed43b07fe04a43e2801911ea0a7430a919b173653bc97842d582720184199813905aa04e4030833300c2091c09c88f5141a42cc24181371f1e02f479d9039044a10ac83a82f500ba0594607433391ea375216ac06300c21f1447a8f4906650b0ea47907c848f04e403088f5213504e603087c5003210ec12382c3079a0b540b086a10a4a1ea40308bdf093e0e7425884c1163200dc10281391709130635083cd123e238449b81cf046e4a2a258c051149e35da24fc6a10a4a0fd41ff803b039e0c2c207838f127e0e1c18ac50723350c2e1ff86a10a4a0fd43d488e111b200fc49b88e50b0a4a2c1c683b90b3d0b0e03087c5003210ec12382d503fe058435085250f5201843e28bdf00a21e8c6f1832b05862e146fa81fd087e09bc2278bd285ab058403087c500320c2c123818708760f841e686a10a4a1ea45ef87a302060e7448f88db11c247e448683710aba185432687630982133c3f68a2905a23af45a742c3a75a4bdc49f8a2902722e1416a82c315fe06845b1430b82c21a8429287a900c21f1400c8247030e10ec6e88bdf07a61e8c08189d7061608dc84c83ff275a4dac18a443b8f824fac677430b86163cda18acf8d017628a2185c98b019a333c51480d91f1909de0148a28848f058435085250f521f1400c854703071f345ef832723aa195c3a0416180c200640b081832236091c8378e1b00c606c419580190cea018c7b483d9019a2524124882d192249241558f171f7601749234247830600643d18b870306006470d816120de06cc88d914909063da4112c0cf12d64684568418382c200640288e010d7201440c141fda11a0d620f8c2ef1c49060e7768d8282c3018400c816111ea42ea0b0c0610032060c0b080ed030e377c1ce84050206))) (q (ReplayFast.packedGroup 6 0x1cd4028851f073a1f6c7768a1d16e6237406a88e910c6021423f457b82da03bc0bc80770ef62a1c0e686b10a8a154628f8af08233147c08c454b81ca4efa0b6d04102da140e07784148963181453e416d81de2aa40bc80ef00ee140c0b68d5d1b82131c1a093611c361a6430284b11e5d05b611d84a700863a440b693611dca1a6430284738962392a0b6c0430ae231a4636834107de0b1490a919d0a1222f445a88bb242621dc8c3837d000a000c3be816d0426292ca598e4b0772182430382df0e12109c467895288cb2bc456e847308b211944d38aeb236a2b92294c57d039a2be2281c17901de08ec2be8f970a063b843558af908ea0732281cf970afa08ec02184751c2e07343558af882f305e428189e28a3b014c28e451b87aa108c57683932581140e07781791381133e28f84cb873a1306a2587da8963109c53e42418eee09021fbc6ab0d3245149b091488777108c64088fd05e50c6640b831910190906008802507de0e4c5768ab1261609020bcc4b10d6205e403b83f700a237e46fa895d000f120c28c83e9072e255c46c918711ca4c1c1dd80071c010fde25886b100ee03bc02883f6896305e403b84b1098203bc6ae8e051b82131e1c98f46898312c407784b9837612e2258c179085201dc6fb91132212008c0dd895d096220a44b58f548963120c20bd00324fa446a102c417014d05e603b81790d62014410280ef07ef22145b2420580a2014c56086b107d210a44ae8df907fe4dac28c84831b1e009c6de81b5040a0e3c1d389570afa268c46c89891ffa23941dd8e00840b0ffc9b58d8f127e03942419273120a40046ba417980ee08ec25880ef082a047425c8e1d1b82357474f8571004a0fdc241861f1c364d842be8e170d560ccc57c81cd069a2dec1028b1102f206840cf8b5f05020ab43ab44b980863a442b88342896310a46fb895d05ee0ffc49f936b01ca3eac9208f54893f0e5c1d18e0a80c301849bd449792ae495425c44758a8a03741a684090cfe34ca17ed2d705f9119e7028b53225910262a2879315250d668a285b91ec90d161ef83db1c250cce2b48a8486270f242ac838c86174d3c08542f389060f6c28b877709650bc6124805d092e05ba175c0bd19ad0b561a68efe858b10fc76a42a1819a119a14cc5b91ed509c60218edc84a7392c2dc8edc848f384c2128d78847706d40dd8dc083cb10ac37c92c483070114754407780ee060c0f24239884614ac44880d1207d08b64558625031907966ec804515f9060e03b8051009605d66fd80ef1ac1048664281e482330e745d14077a16a445407780771dbd0326124889e816302c4027804500163a12058cdb5009234b2030c06116c2360a030c17b1c4a02e46ce401780c2005c01a80b1202e385402690b48163018400b80b1009e014c6ec40b1806a018400b8daf00a23f8a030c0170162018470a804100163b7a030c0170162032403040e980923582064c04f016300d400b8daf202e01140058e7e80c301240058d60802f046406483e1002e14a403080350f8a006416a87a9016203a4031835d18ae05d46ea8041024105d63e286a3053104863e28c5706ba3a94123801916f21f049f58325006d03a61238860816300d403080170192046416a87a90a521f1400c87a306ba315c0588dd51b261a8c07487cd04a62e12058c061006a005c064811902420b540ba87a3016206bc1fa87a90a520f64015882911ca51b42a88f8e82eb0b543d483e10f8a006413887a300c60d7462b8ad3170a1a8c7a48dd48243046400b80610b2a426a08cc00b00c2005c06480350f8a15340e380190242018c17887a9065a0f8429487c504e205d45bc8183023235720c1c041037a3a42090c7c5003214a418587a90a9a0f843e281cb04e21e647f98c99045a135c5f2871d0fb21f245f183450e89032600b852900c200d43e280190a960324031812105420d740c191490d4642ca0c1c32d0a521f143b98b7723aa2de43d482c4823303ac08c8a428243048400b80610192018c3ea8183001615ea0c1c18307ea1ea429484830196414447b88e509f203ac0058d5d0afe3a420c1c0192292386c2bf906e8243005c03080350f8a152c00c8183047503260308017006a1f142a58239003208ec16a87a90a52048416a83f50f5214a435190b3039237540208ea51e76032401184830eaa199c47b83bd11ca4a1c27c42d580320b1693290ba847714a43e2909b22361a8c19787a90f9908e601a87c50a96005c29480610032072c11c82f3045b1f143e68bdf064e47549f58741110e08b211cc2d5006a1f142a580170a52018400c82f306161a6c17583131c263c9411c823b0f82364c05982c4862714a43e2801906263c9411c823b0f823ecc05782c4862714a43e2801901923c9411d87c1058b0b1451042eb87ea072c29480190c2a3c941758e131aba120c07584f9120a23e43aa8d7885d71f143e0854b0a52010476e8ee1019228840cd81ab05d608d2185c01905e10bce3d482f19c3601040058ee485ab00d40308182858b0bac17887c917c9060e0058408802f018401a87c5003240747ff87a9002e0f840c18fdf0d461e8c031835d1cb60a665c287c125ae1d6c14c4183806a01840c18ffe848f1f142a641838f8a005c00c901d0f461ea42a685210f8a36ac03183e100323f3c0de81c702eb) (q (ReplayFast.packedGroup 6 0x19d2051c17900ee028c8a99115229a0e840958ca306b104ae88a914d0742450c7b18c77036641a2051c07702f219fc00c80a307c204ac88b911d0d3e15143c7847523b6018c7aa8fab091e18a4275893f01ca415444692dd0aba217c43b868089d7445c1fa83a92212162c21f84eb21b22e72314d117071e0e6c884862925ed04ae03b83e10032328c0c7835922b23ef483881b3025611521acc54508ea018c69881b7078d063e1c794c5184e4c8c1ff92f7127e4d8c283920a814701dc0bc867f0faa028c88b91130d3e145c7aa842f019e10945098bb517724eb488440a382f2028c1ac81b30432419c0c78f8486b30d641d087f902f63d8478684230a2e0b22051d36b0786028c05580d700c606dc3fc83588cff00648af91512236455c1d08675229215141f0878f08ea476c0318fbb036e02ec1e34675a236120c211851714c6033c7b4417980ee05e4554877e82f319d404c8cf3213642d433f90b30a8a0f843c791db1f1e05e424786f9074242dc31f80dd10e6018a37cd0b30a8a0f843c791db11ce3e3a095c0bb025519fe84d84830846145c33d83a1216e40e48f480cf0b720bd40d784050aba1d4a33dc483136d19d600c86750cf615141f0878f145e476c0218ec718d63b9476f8e6306c60f6431f80ab01ba392c0318427036e228c667855d0c064b9233dc0431dbe3a440d982528ceb19d42a283e10f1e476c0218ee11d8e398c74881b308aa02ec08d80628ceb010c76e8ec71dc23b7c24184230742145c53182c901a6398c32dc13700c5195e451817b23d119161e9804523d23a9c7558e5d073e423a314cc27235a223230bc6292189061e7ca8f41292e2acc301818689db040c7a28949208513ae01b81cf0b522f6452384ed09d619bc30b93288c533d1486f90cc8c4b360c6f88e2d1c4a1464241874a85e3364c6bc82f11b810f1e3c783e1063a0f1c2844319863233aa30fc763035e0ad22e4cf231c3638146ae8e131c2e35e496292bf179116ee78a8edc82f33a940788f8e810b036407c81790112051203bc077010a29ca2bfc75f2276215a2a8d27d214911961d18a5e849f0e744ee416d875207e40b6824f1c7905b62be86a902da2ea2127d0af2142131c10c41f9a3c20e641cf909882db15a481a406d9176465c8dd800900d901de042855100ee05b45378aa482db0bdc03bc0770aa205b4042877f049e07e41928d871ba10c963548464849f01dc042877f02da15440fc834d07a2093c6eb854501ba34cc0a6841b1ba201fc1ce867b0b75093e2a88077010a1dfc0b681f91ba60d3408e82bf0cf6093c6aa8055108e22bc12d8d71084a0c9493e8898864b2dc49fc8b6c849f0e5c28c84831826093c50c8d8b01ca231c06b814311e635c403f894083f30d341e881290afe1e4c2a280dd1a66102424e872f1026106c38984751d1e05340a4827508661cfc03f83251e661bc413f87c303f20d044ae8391087e16ee28f88828b6f033c818457f87a215fc2db80ef127e03e479b80e51efe49047c645b7808a008c1e883e912ba3a9c8f4836309061464067842b044a12d4314908a8aff15fc077909d1e6e3dfc2dc457f808a25741a08ea721be47a22a8c0850aa20bdc6ea4551810a37540b6877f00ee0f7c84d80ef1d4a15446998409093a11d413a8f3b1e6626748544551a13642cc211903921123cea24ec3bd07860d1a0b6c0850efe01dc0b68551093a151484d8dd11cb216dc0e689a1074e15fa2dbc95d1ba23964674849d0a8a426c84c8b1b087e07340948af115d2225c227826f265915fe85086a92142374472c857f206d16be398838a8aa30bdc6e8449da13612746e84529884a1ff224ec1031cb2427424187770a32295c79b416d81de10540b680850efe01dc24e80ef0b5e14a42a883411aaa131c6dc45298206376c35485671b7206fc29445af9cb215142db85af074e07344d045b79cb203bc0818341072234a48f445af808a39640778eab0d5216562b385288aa315149b083a71132046224ec0851baa0f5c08190391e76200421382a084834c0c11ecd291e7505b6042807702da03bc11e86970d52102c120849708cb11946ed4497808a1d743f142418206125c1a083d71d3e09046aa4497808a3a9c24180d30f9511969b08898847b05b40778103073a08f2230ca971bb508f623080450b9208f2230cea71aaa1ddc0698496847b011474f8777296612720b6c3d7020642cc6ea80d31cb200ac417919f047a3cea042c08502da278a0fdc46109e9046e06e85450f260d340a48e8f10260c9408d41f79f56123c6fb81bb004610a40e681b52236208c1fa860512f6209a0dac1f7122249ac91c417981b2126c07c93b11a0e00da0b6c16d08ca1ac4042817900ee06d4029805114b22b0470185450aa2037423a857b0f260d340fd81f91d1e26022a8c1cd0aa115ee06e85450f260d34204881304f60bf20dac1b5037636f2232c08500ee05e488e857b1d8e119417b8df688cb10a46fb81bb0b3e15142ca81cd082e44249b083a7104611922cfcdf70a8a03741a681491eaa039407c92411f55105e6fb9055004610a40318ca31f56123c1e284171051165682a8df70376445c23a86ab0aff15a4294457b805a05b64ae8085a08205b40778aa502da01dc0bc857b01de1dec06e82bf023a1ac41f484a70a8a34cc1a684090836) (ReplayFast.packedGroup 6 0x188460381191c5e30dc1ce863f0f1e02ac06e80d91afa37ac6cb842700ba13ac6e24119879a0d8c3108c0706b21a941ce8eed0b7e30146c288d90c7e151406c81191ad60e9ca3482371aed0d661f08621180e38ec6c18359073a1e3c21380ab01ba03646f88d9d00ba13ac6e54359988a18fc71d4187814601dc00c81fb19f218846038179030e38046fd8df90d4a147c2178f87130e25741548df505ab10fc1cb823706b1061e0518077003207ec67c82d506c61f540518077003207ec3108c0702f210bc0c382a9073a3e1c2d486a51dda261c6bd8d77046e249a2d4c51f1c76360c3128e251c1e41941a6843f1b3a220c03f8efe830f00640c3457b85de2d920fdc179014601dc6158e1d1c2a37dc61781fb07c218fc3c780ab01ba03646bc80631b26109c02e84671aba0aa470284ed87263704275c249111a01bc2ae91bb11760dca233c05d078f1eb442d9249160a01ba0fdcdf70032385461587d51c26120c28b81fb055238141c9843f1af219f43a5939908ce364a0fdce130a2e37dc21184831c3635740128d79085e146c70283a7078e37047c58d9303f604dc3a5806283f735e470985171bee108c24187d507ea0d8c09b80630fca2a2c12488f711f6239441392490cba07ec03843c79af22ee46e08183069a084e0e48b6d04162b920c1c0630fca09245098b39275e2d320bcc0a300ee00640bc8dd51ba2376c6ec8d351b0d05e605180770032060c10981791c0637ec6fe851f074625741e383e10a8a1e3c23a8ba323b628c41d48a1d127e04c4446883d10250f1e6fe83a31bf6147c7008cf90faa37e47c3810f090637d425483ff26d61fd2109c183014601dc00c821307c20f1c71785450f1e11d48ed8d7d1bd6365c213889100ba02dc45d91bb00de09246e243c7873a0f3410786a51dda16fc6bf88db23f24b846b7421399f2084c16ace2d1c3e1a94177421399f2083c3528eed05de35ea107cd831c661adc7764187830e1a9477689c6830f012c6b34183814601dc70e8df71c2e0e8470a81831af2109c6e0856b06e622f443b868108ea018a0c1cdf71c2e0e8470984830a2e35e4437896d026e1f92051c0770032188401180a3180e0f4c0c1818705522354107824f0efe0b5458d909f214a426411b8365087e0d6484e83e10a8a1e3c8ed8f8d1e6e184c1098cce86b30d9424189271796230c482837b0cbe13d216ac621180e0aa412782d50a8a32cc05583c7035e185421a42d58c42301c154824f07a60b5485f90ad0a56108ca0c82c911763e4c8cf936b1e7e033c63b861f09790b563108c0705520b5485584831236033c79c42d58a3e188460382a9049e0f4c21f8af30c2e235c4418237116a22fc03f835920f620cc81d8f3d1f22252416a810286b30d8c011848327ae5062154c3a72876520a0c3c18301460f4c03b801905520f84107877f08ca15143c791db030e2c6c850909f214a3cdc7c68263021e123c46d909910b24b7c49f418788ea040c2a283e10f1e476c00c846507a60d640c38f3f1fee34a20c3c10308ca0f4c28f81870d3a098c77688db1e0e49dc05d86110055061e1b183d31e82224445a88bf1066061a1accf4521a213b48f784f28553060c0518077003201442328af300c22c6c850909d2752427c8528f370d3a120c06784a880c32bcc23288d711de237403090cd217e0a4c864406195e6119446b88ef11ba22ec8cf83d30a3e16fc15480f900c21a748608f9520ca3d02030cf4500c24312154c3d308ca2bcc46b83e91176467c45a8363085e008c49f8037075216a45c9948709064b5406788271e8a08dc79c418380ee028c0c1820f0efe0aa44ae8621180e151465980dd0587040c02291e9073a0acc69442a992ba11941e98019008a1f8c757869d0d7908fe1f68fd68307028c107818312ba0e7402291e91d4e033c24187ca841f014405141798d4a1adc89440a380ee00640bc80a30efe0264679909b216a0f6410790b307c215143c791db1f1e123c11f863f01ba3cec03184270533185497290390aba0a8211fc54507c21e3c8ed8f8f213611d40c780631e7626ec1e38fa7042706bc0728e98841f108c28b867b26060ffc79d936b05863e3a051c0770146083c1099153047e4452109c07702f2028c10780190c420a644ec911d2236344c31f85450f1e02ac06e80d91f563d5402e848f00c606dc1fa8d130c4227641f09055111a09242ae85791736095c26b841b054201bc1d78851109221dc49b917d02de4b7410982031a2e2d0a14cc077047e3dac6518fbd02f60a6430a8ca48533109c1ec924116ba03941c982a8847f15141f0878f23b628bc00c857b111a018c2ae81b71a62228c20d842709ae324c5cd420f82f21f5414c9153222a450c7b1842f041e0ffc49f936b01ca41a47da823f036622e2107c423209244bc63b8fd3041e082c031834d16d90a6614c9113067b3d542dc81b320a90a66051817900ee006419e915f2432452c1fa829d0906008c9b58f6b05320ef406781af0ccd0cf6275829d853a18a41c7839306b250ec1ff893f184e4c8c67d80ff0b3a0cf4a2d46298c523d84833817b084e06cc5ae46298846145c1648a6302f63c32275c0f9127e1f541ac839309d63d8483381b31a52196a275c43f0726108c28b8fd31106119e031807f05a90d6623381b320bd04ae8a491350726)))) (q (q (ReplayFast.packedGroup 6 0x22f4909839d042a2d9416583619ace24c46a942cb809601446ad83e708021ec45b7843906f616142d442998c764eea10ac0772666270400f807726661dec253842f003e1ac403b93330a86012c4ae83610a562ee200fc077042a007c3bf82cb285a3bf420d8f3b1baa018c84d83d905310b2e6ea90b30a8633cc04c909b09261e441a68813102e1ebc16583fb1e76425c7c78511216e0e9c799873d07121114944451187ba0e8484742cba6664c0c8f4845b0595124e84d90b30a8633cc6ea809908e242a41fd849309db0e9c799855f0711124e6ea83599e76018c85b83a106b234a2238c06321aa0d662029038803f085403b83591c3a007c0558493092a3dd200fc07706b2387410a801f07c2150c3c791db1b2635e477e841b285a37dc14192ad1c090a0e02e84ed00c5007e03b83591c3a085400f87910a860d3440b8e130032386c615811d1bee1f5423883fb1af210bc84b8d9305060e9c7998389088e16743da42838846385c9f0869f09e62db45e38b39116a0a0c8be859488e3384c6fb87d50032386c9998d5d07f2381400883931af24bac84b88b51176364c8c391bb1531007e0318e130a8637dc3ea8423003e35e421785111b2603843798a0f08e228549ef8dc1049227ca288c3fb0a8630bc61584a101fa4e6c41a91b30a22111c3d785131c2e0e9c91691dd071218042cb8a688a270d6c6e0445f9026205c93593e10fb9007e7098df708461f542a180191c364ccc6ae81d5185e30ac70283931af210bc2e4897725d2364c45a84a101fa46048c38fd109c226f42c284392422144c3d7841923ba19343fb87f30296117c00f85f886b3085403b861701560d64a16849500c63dd4a764625a0ce02f47c24617842a01dc999835915520f843c78efd083650b49998063036e2574308c8a30aba22321acc07726660d644cc4595855a26e21acc07706b208543c88543069a204c3d78817145e4ccc3ea859507f63164021895d0c3e3b747258e63211e0e3c1d08389070e3b842cb844514d116563ea834d0a864ccc021895d0c3e3b7490a8e4b211e398a1acc0772666266403b82150a86018c0db933306b20fec78f804318d63b1c7258d29071e0e841c483871dc2157e22384450b2e167490f87810f69102621284231ea90d66031895d04e23f4c1a0421580ee08543bf8dd50a860d6425790b30abe018c6998409093a1c4c79d91b9106a05ea2afc0cd1e750d6610a877f1baa42e42af85951a66106c1ac459580c6396479d909b07be350441688ef084e320481c455fa17242cc79d842506b3426c16aca3720710b2e30f8f8e842b01dc16a8e191c3a08541ac82cb1c350d167898d928597181434c84931e26364c16580631a66106c1a244938a861f941a6861f12d90d6610a83590abe1ffc2498e1886b308542af8a511a660d622afc89b12d90d161238df6842b085470d8e190c0a1a646bc8df7084e091e53e8dc0842b085470c889b26c2364c70b855f069a3c043b187931c260d1424482471bed157e70c821509274d8470b86ab00c606e42ca8df6848f108c1d08567188508562a193331aba386470286111c361a640ea8493069a187c6c98247092a127406e91b313de42f410a42478c0a0fcc1b280251c260d141238489171e400c49988f70e1a530425d44939c324ccc6ae8e050c22386c6bc80630c2e384c7898d9300ba06e40ea86050d320fcc0088365004a30b46fb84290b32109c975839314fa187421e88b510320fc42af856d0926209a30bcd791c3638641ed8f31125223bc9758df68c2338649998d5d1c0a0fcc1b28543004a30bc61584010f62226c6c98359069a3c043b187931af2091c7098345091212ec47b917d104e499c30180e51a421a2c75b814a86b338149998d5d1c320d647098b6f087235e42cccdf708524bac1c98fac86b3018c44d8d931c0a37dc4cd8d7885ab01dc999899900ee4ccc4e082d500ee4ccc1ac80431dba3b9434c86050b3218446994599a666018c49693331c963b1c2138a371d210d6699980430c2e0d64031834d07be06ec2a193330c3e398c2448e4b12d6109402e88b9105a039492485988c3f03f406b81488c2f4ccc0218ee50d320a2a308c41b1d8e29f474843f7a42a19421acc0cf1c950b5603b933313820d6403b81bb05aa4d84308834d1e021d8c3c983f7228a1d5c889461180ee0d6416a93610376226c99980630086398c77080bb1d8e14a61d085288b53186c34242d5a66616a41a68f010f260b522d4c3df03764ccc03180431daa392c6a0882d11de4bac76345298ace14221acc07726660d649b085a9069a3c043b189c1037614a22d4c0772666270403181b700ee0d649b093330eee14a60218ee10d561d5c7634359a66627041ac80430376226c9998e63017a12241a68f010ec60f7429484bb120220cc4b58e4a8a5310947254359a6660d0403181bb2666010c86a8ec685ab384c13890b2830f3cfc7a28f41021e3ce20bcc3a30a5614a208cc51f05a9028e0d9802a80ef01dc051817902321dfc04c8dd51ba2305c1ce81871bae0f8431f878f0156037406c8d710206362c21381fb80ba13ac6dc41879bb2147c6e8839d090635c4832874b1b1604dc081411982f2028c03b80190c4207ec603818707c204647018e011bf615143c786a50a3e25741548df5087e339c5e6411987c2) (q (ReplayFast.packedGroup 6 0x5b41549099049e247c47088d9126e23940dc860503771554601928a83731544750416d8d5a0f44232816d123e00fc2a841618126007c35680071a2205846aa8db9073a14dc1f684c082c33444049801f0d5a001c0b085ad008a3a240e0839d0a6e51440da84970681058635684651f2e288c45e88ef242623740228e89075605820dac3d107ce0e4487f9404800f001c04993c92082001e00f8093037606e461086b903f6001c6fa82a912b9001e0dd81b9036a024c1e8801f0d720f9c1cb804b12ba16ac69f88d9000e23946fc927d1c0218142aa907b0a96363a0fdcdbd0f8a37f42be8b8d042906e6049801f1a2206ec0dc81fb26c2012c2ab8d6683f7024c68881bb003e1ae40258d630e6e1f142be82c71aa506e600f839d00960d041f385ab11b647e4a028d52836b024c00f81b90bba07ec0dd8de3184225741548df5072e298470093cd036907ee0dc85dd0126007c35c81bb1bc637f419587710e6e14dc3f88965239a1dc45c686328373024c68881b91a22007c35c80510096355c1ce87712966354a0dcc1b9162d06ee02880938126426c6888ea521720f5c00f8dd51e7606ec34a86a7217642dc9b090a926064bac45a88bf230e20cc57689bd216a10e420081fb12d62acc8598541106906ee0498dd5217206ec0fdc1c1207106ee04990b92136375479d81bb03f642cc162903905973cec84d84271baa344475290b907ae20047a88657117a484c31a86052176425c9b090b5098e42a2162d09b217242dc29482c399ba05ea0fdc0cf08560b520fac0cf0ede25aca55882f077253da0ddc0931e76375484d90b9003e018c72c8a4d019a42ec694852926064d8485b41538812223a0a3cf970afa2faa049c09320824462049c01f08521abc0a381f50376024c0a98ec71eaa4ccc88a85b92226037499991150f8a49f49c1911b087605ec3d48a2882a7007c35781bb1a22392c213815301ba109c6888e91146e4f1c0bd41f7884e3b5490a92eb16ba22d445d817b11ca23cc84b93bf1dbe039474882c50a42433c1f794b30f8e13ea0a9ce4b1dba07ec21780cf01ae284a049c14703ea06ec00f86af0852018c0498ec71eaa4ccc5268d41222a446c41493cd03ed024e3b88d111c9603340494147803e054c02181471af237046fb84270d5e3d4453e82cb116a0ed430186052302461c70d93611c0a004416183931c2a0dfc2a093550802161498b8fd0828f37dc6bc84270d5e1f14709842f0ede14b45dc8547212e35e47098d9312da12240a385711b810b2e6e08df70d5e1f1404f8e170afa0b1e33887490665085639b83330e922fa20a9c01f0d5e018c19581b90ee2010c6fb82151af21d5c70b82c71c2a3c4c6c9805d016e054c70283a726c20fec1c48e1b0b0a0fe40ea8605252e1cea0a9cdf706c60094214801125d60e4c2cc88bd116a52cc21e92131142461c40c86330c6e0b8c270856d02a50b1e6fb86af0eae385c1618e0526c2386c39d87a9100d0b0e21f8598842b1f143d08e13170614b45ee91fd0fca289a0fdcec71dba392c731902b0b761dbc244899512d507d653c8d5c812734440158831242618cc2b88e9080ef461c27090111379007e00f807726661dec1638077003e024c3108c0700324ccc4ae81f503f60fec10a8ddb1a6a4e3c2a18dd70a56108c2178bb883f701dc99982c703ea355400f895d073a29d4049801906820b0c165942d07c2125477e878f1eea3c4c081841b0156362c0fd8d708597377c9998d55073a150c3108c071bae14ac2118d71085e224441c8bb9116a362c8c09187094203f427089bd0b0a197c3308439177a3f4420c92110f5e47742ad87890c990b0e00880191bbe0f346ed92bd1b7107d600f80772666257416380930c42301c00c80451d5e0fac0fa83fb042a3aac34e82ef271e3a9a0fac95d068207d4a1682c283eb01141ce8ea719ee14ac1648e5d23d207d474442c780ee4ccc00f8051009625741ce80930032359c35281e9138e109c1778b65285a0f8424a878f1eea3c4c58680ab26d213ac6a9421587f63c7c2a184ec812701dc99989c1042a0b2c00f8077266635541f691e90efe150c04c8dd1073a109c44888b5117645f48dd836107f60c941778b65092a46cc0498ddf058e0e9c7998389172a111c222859d08661e2c4c042c79bb611d45cf916e8127226c9b088b31b16376c23a80e500ba040c05b8093012a01bc1dc82c70dc50d8600f889111de237445d91bb116a461c8c0839d00ee4ccc6aa83ed004a29d41e8877f0a8602641a0801109c226f42c284391a02377c44c811720060bbc3ed8ddb09022d947898d8b00ba1144055808f016e2d5c08181cf069a12743c98e8f23661ed4916817e859701dc9998215003e01148f4877f12ba0e7444888bb117e467c41982cb06c229c41bdce89038251421b0c3d12666226c9b08e5d1566251c72c84751d4d0b2e44888bf1066109c1ce804507a2150c1a083e7059629c434b82ef1d4e3c4c72e8ab3129a396403f834d24550b2e45f88331176467c1e8889b1cba2acc4a38e591d4e294469940b98a56109424480b90951085603b93331382007c03b93330ef6085400f807726660144025895d138e2d9444888bd242621dc16583610096014499993611ac611d42b38b0d0d02354a165c0772666257400f80510096271c44888b5230e) (ReplayFast.packedGroup 6 0xe8c05c41e587fe0f8c36886770ce60e3428392828003082c0b4802d0faa0014003869103ca014469f8df51aea0fa428c8483000200643638e011c061ea430a8dbd0e2e378c0e493fb0356073c606885f10ba216449b88df120a19bc40d837909e900061b2802d1a7e120c28c80070d2215d493e8e01072e16fc0ca88d9000250d20f2c20b02d200b43ea800524fa079469f8e011bea043c6fe420b82d24ccc00280070d22082c0288d7b1dda387a105c169266603bc00c800503ca33e4003869105dd07ee6bf8d7702ba35ba0f2c051000905a62e0800503f61f5400280070d22014402589c702d2079434893610d82356c3bd83e7072214c46f741698096014400386911ac60e7c96288ef11ba255c6b08169003207960f482ee82d3358c00f869113821b442b3889b03ca353c58b834d08b504ae1ce8423112503ee2b89386800b00148898df702d21704002c007000a1f1400f87d501f603bc999812b1af2384c70a8815090618546e0871700c607240d582ab056e364c4b68a3482574ccc00c808b0552082c03181c9025641a482481b31ec631dc8a1412ba6660aa43e2843b0416018c90c854702561ea457a80291442035c14e420b836e082c896839306ad082e0db90cb1fa644ba07dc20b1aba384c00380050f8a007c3ea86911b82084429684230482384c30a81c901f6385484b8d93091235e44b68821146903ee00c8d5d0a3638141d380fb0fce364a120c0191c3607547098063065606c43b987e5050623fc47d8889114223bc10b927f06e908466e080070f8a007c3488e190da61dbc11d9361285252ca105c271000a1f540218e910a5a108c0d9820b1c96094c11283251dbd082e03182cf050503ee31e8e671a8a03ec1e193d30711007e36b80190da900160028df72226007c0b4d333067a44520a2d27d0da1007e2e080058faa001c0458005003e03bc99982a90d8e151c8a99219226e452c70e843f14720e4c7e9842311060394591806300fe035c0a2401f800a001c348801f1c3a384c36386c10846386470d8605048d007e0038005003e1b1c4cc40058faa001c348800501de4ccc00c818f02d2384c70b8e151c36145c1fa84831b8206242b592e102ba19e445a8e050b0a23941ff893f20b20e320b4d333031e001c0778019011605a40db8063275606dc03181b3035e4ccc8338cd520d2338c37b84230a2e191c1648eff1f0905a6999818f000e03bc00c86d50faa10bc0a9816927561e445ae80ab03920bfc5658301056e0844122862502f619047b2418f81de00641c794c525ee4c8c613893f03de45a20b4c0ef0032001c3f28b5d071e53140c792f7184e0ffc1e0864b03de16949b58b4a800b090470b83a11c26108c6ae8e1d000e37042b58189000a08ec0d88e1900c600649d587911c3607542178d790416116c5b58a77160e364c9f280d70bed00161208e170faa0e846e092e1116a460445e88890312384c6ae80070d2205a4002826d1c360fe40ea821700660c9c0728d7906b6116c031863d1b2509b61208e17074237040c4856b1c26108c00c857d085e2e4400e8a8c84831d0c0218ee11d2215ac1a14183847606cc836415d872a1efa00fc9c11a2212e2003c241000e007c01a83fb271e0574003801f006a4ccc0c1801904da37446eb8ddf03d21c52136c15d000e007c01a93330306006413686a1058909b600f8007006a4ccc4ae8183003e001c01a815d266600643e7821385de0fac162415d830640e400f8183000e00d43ea90b30a5a426c21182131baa12bc9998ea5004a0d8c79d81371f1e122483a907d00ba0bd447b88fb005e0572109d0b31baa12bc08186e10505060e1208007003e00d41fd938f003e060c00380350032084c1f586b92666138c028804b0d1a34fa109d333009609b20c1c241000e007c01a83fb271e007c16a86a30482001c01a933305c60e9c1098ec71dba3574748852d084606cc2178e4b177208940c183258912425c73142138482007c0038019006a4ccc16a82e307f60e9c1c4859d0d4607540218df71b82384c2968423138e10bc5dc8b0f0306508c10942e38faa1a8c3e2832500863b1c7708edd1d223aec17143258faa37dc70b8dc11c26027c171c56b0312108c3fd42d5800e007c01a801926662c52141c0630fca3f2a120c007003e00d49998283003209044ae8751058b190c7574241800e007c01a8283213640e46ea82c5285a040c2028240858b0a0c854909b000e007c01a8dd521664c0c211852d08e20b2453d4283800e007c01a933305062574999804b00a2001c00c8d67003e293c4e34283800e0b1400f8035285a4ccc3e2806312ba0d0416382831cc6357405d83d9036e00ac41688ef25d622a2141c007003e00d499982c50682010c4ae942d00c60cac1f087c51b8206c47978249058e364c02e80b7084e0a0c0378763209d0b1e2a080fd26fe0ae466d42c5858a014400f86b9000e00d4999801912ba07a42bd42c5800e007c01a93330faa25741a082c51aba1d3474842c580863cbc1c98dc11c264ba429688bd20ca22846c980fd0c7a018c3f286fa842b14b425a41fb80a23a7a0dcc3d1169249141dc8879081d05b61f390f082c30fb41f48d6081270fb46ad4007800e024c53940998d5a1dbc58481668127024c00f86ad07a2001c04c81611ba20114750933315fa))) (q (ReplayFast.packedGroup 6 0x38546fb8dc11c3638143078e170ad60624185400580a200140a0804319c649f49998001000e022c08e90551a2600dc97b82a907fe24fc0f7801f222e466c07f92170f8a15143c781510312126497c921f0502018c3e188111eaa03e4152824914ba299c1568a5a806f001482a81b3008649f488d9333222a050400080072212019c3638f55223a10ec3d4803701ba33740e4817b13d900de9999115000e1b1c88e87a91eaa0fd482a80010d22018c12480cd0b12148421f8fab0c26123c07284f5006e241448581cf24ee24dc05183af2515019e002814100860004003801f02a20f842a2878f23b63eac884927d2236445c2c590552666445403180bb07520e6c08588c31eaa212c124805d00d201fc03340f984ae4f7c12882970dbe200a033c80500421b64597400580a20f640a0804326660004003808b000a0aa41ff893f003e4dac072815100c606dc69887f90de900160a0804319c60004003808b0262001406e8caf19ba07242f485eb0dee00843238d27192a1bac1c9842702f62812002c04324fa4ccc003814102621b1c21d85ad00c606dc0ab80f9071e17842f885f500364ccc03181b7025e0f6400080070d22328c698802b16ba1424418882d08362434477800506561ea4033826f089e26fc290846f0fdd019e12881fd16522a045bf89b102c605cc03340f9800e018c0db808b00021b1c0a79333025e49f40ab843b07b203e40ce8089010e2a720a7cd27029e32520ced333000e018c0db8001025e0f643488021030206742f18ca303fa34c40158831105220b444488ef03d6001419587a916d107ae1b190f5292e07ac19587a9042e19945bf41eb939a44da07cc0070d8e4ccc0f5808900ca07f407c412fa09234a47b140f9810e022493e93330d8e10ec671808b025e192437b84e90c8e039407c8ca724823252097c3e123b604bc3968d470a42112a097c61507c2341c01b81ad025e18ac78d41eba666001c010819d0be607f40a590d908ed055e89a8f69029f0e4c694413182820004003801f02a200040a08007003e1e3c2a283e10086338c93e933300c606dc0c783a9063a20141e1849925f200ec01c87c3059a07bc098812f10220084152819e8283010c93e800701161b4436982a900a20004688800713f215d44b99333222a44242cf841680970924066806880871704021814f0002001c0a0815703d6012a0fbce2f1dda3612025c001029e010c0a08157000e007c0a883cd0096354c6b18d5703120e7c0d88641049235320f5c6c70096359c0c1c5571ad1055e00386910da6060c699841b009635940ab8d52830709f40258d651ace0e74a288d5282d3036497e41578962359a0a0c051008717040a78001000e05a40218c2f030605040f28174828337040c180070d8e38746ae8c2f00c606c40a083a7255a38546bc88050a42109c12481571b2602dc2334157874e022c24d80d92762055c0ea85e3245a0e2c56482b90409075656f802082af0f848ed86491575050600381830d8e3874031832b1b8206c46ae8e1b03aa00941b186911c0a00441c98d79084e09240a082c71b26017405b806f10a221248dd8889103222ec10b815706e505067028d5d1c2a101c0a041839c36370400386911c3207ac258404382d2053c00080070d220f640c186c714ea2c540218e911dce06cc0fb83a7255a079476f80631c9614842138949106220a44168877126e2394924857704061b920fbc17507ee018a0f2c3a70f32037465785790bb20e2c1c491b914a5060e0038691162a26cc021860508e63a420bad42d080e0a320b4c14f0002001c00f86d10a8a1e3c1f091db02d2370470b8d93031215ac0a88063036235e421380b705e105a63c7854507c2476c0a88063036e010c7488ee11cc602ec22a415187c2151406e8caf068e34cc2de8bae829f170400c89c1000e000400c818326c2007c4b98691029e05a413e815082d3001c34880010032007c2a2805101ba34cc1a68793029a271c9ea804b10221ec4776817482a31514028839d1f2e15f40e68b0d15de012c6a98d63289e4674a59851f031246341dc88b51ac24e1c004917d113622cc16f92b31a9d053e0c193611f2e001c00c83fd06ee25cc32c869102d207946168c291b82385c0c483a10eae4b848c69205270e19e445a8009029e05441dc86090e1216142c9838d122e10e448e841d11990796000801902d2060c9b08f97000e007c4b9869103ca0374699841b278e010c81588a283cb05a47cb806300863a447708189074211543ab82df270d060e00c89c1000e000400c89730d220794028804b0682354c0da85370a3e1dec6b086c114a234cc0c141e5800e000400c89730c36022c0f28c2f1aba38146e083f3002215c41c984c706e2385445a85410f724d548c0918709c20df47e885850872073c9478689020248b44b3808905d10796000801902d2001c4b9869103ca082c36080431dce07dc725420b8002001c0f280dd003205a4a628f97008614249e3902a83cb00640b48691039a018c0f286c100863b9c748921521e507961d4857d298a3e5c56c418384fa3e5c791804b162e271c6b193891aa505a611d81831c3100167b592eb226d0006002820b000201446fc4001841605a49998005000e022c348800125ee0aa41ff893f26d6079400c93a900a237f46ba8d8f0423) (q (ReplayFast.packedGroup 6 0x42c79d88c323f213ca0a2c037000234446e88151006e3444000814521320d9484d90a307a24ccc0168afd000e1a4412785bf11b6236447c815724fa42943698605292e12749b58f8c82af3cdc84e8af3019e24820a8c151028b00dc003808b055205120a8c0371a2200048518dd11cb2040c84d83d1266600b457e80070d22093c2df88db24ee350479b4037806e2572098c3ed006620fc207403782620004003803700321b1c3bf815102ae1d446ef4157806e0004098815102e6001a0a8c001000e04c401b815102ae079400c8cf302e9055e000813102a200dc6ea8ea5004a001c363877f06c642cc29690391e7610bc0678157212e3e3c244907520fa017411282f511ee00bc0ad4157a166108c3bf852d216a151c7c58a0f01ae3e3a01bc15102620004003897302ba055c0ce8ddd073a06941a093610da60b146dc8037035e51420d2c6911aaa25bc6ec8541073a03743488db9036a14dc3bf86c1069a1e4c69982c5029a514414d81af060106760ae81310b5a00045398045073a06741bd8496833b05740008007008a29cc09883411d120e7434881b5038214dca28877f0d823aba0abc15d000e0004348815702ba04c400080070d2206747538213297e4d841a0419d808a05760a88131000240e400080071baa42e434881c1059505460988001000e054400c86c70efe05740ce8ddf149e35c20cec15d0002001c098815102e71b1c3bf8019008a0b145278e4282bb00040ae8dd5020640e4202823c82c702dc078805d0c5e09844a2415d873a0e3c00081031baa0f6481c8f3b080a109c6a08831105a21dc9248577158633fa0a8c0010262001c0a8815d02c626cc0818e59008a34a472141639bba36e408186910b9e52cca2887711bbe1b043bd415d873a05460038001020604c43488dd5217239640a8815d0efe1dc4a59903882bb000485c80070d221b0485d86050c3a200481c41518002001c0988103217239640a886d326c24c0a0a8c0012172001c34886c12176181481c8f3b10023d720a0c0cd146d04c600081311ba204c400380010282054400c815d1bb60e7c6aa8ddf0d2235c44488eed116a37648c38bc9255a374a0a8c1410262001c00f80010d221b440a8834d02ba151406e8d330f2605346b893d51dda5124408415d828204c400380010d22055e6aa8dd707da0bba0a8c0070da2050409880011bba376c2b3839f02060f342be81cd1b72173c30d8d71049203ec55e818127be069c33b8258829f09241d488051659050609880011ba904c64ae8131000e007c000814102ae0374699815108364f1c0228e89198e2b5c0a7415782061184022839f1d120acc29a80cd23d105060988007003e00043488141069a1184022839f1d123a9c53688ef11ba255c75490970c890506098800108c20e7c0818461008a3a2475382b30d0d04c60008007003e04c40a08151000e007c699841b01ba40e485b856b21724f1c0a7c1c10cad050600083588263000481c90b70ad6001c00f90b302620d340a090b5212e3e3c2888f3a8283120c79d80cf0a2e0bd2098c103080a034c22a40ff912248242d540f9891e03c435f406787d208fa021c389071609cc94f40378a8a0e9c06e849d1a660d343c98f330712104c2e683010bbe165c39091c11021009e2b88fc4800b001c00f8793069a34cc06e854501164ccc0a686eb01124f5414d932d05fa2042000c001000e022c3488043005a4ccc93e8ce3000a009ca1d92f705520ffc49f81ef003e1b448cd8f090c8e15143c7815109324be41a987c3102203e4152850700420e341c78335006e37dc69f80671bc500de01b83cd010a04bc7768dc5094a37aa042cd731afa019e28f8b02806f370470b80631af215ac0c481a4804f0014021927d266600b400080070d22235401b806701ba4e0c0428df71c0234fc6fa8d8f06ca0e5c11b851f087e009c2478195278a15d41e586c70f3232bc224843b1c0617a43d48ba0810b001c671933301161a440778caf039217a42f586f70042191c6178c371dda3012033c007008600dc999927d11aa001401680010d22019c6fb8dbd1c0234fc6fa89d71bc635d41248365072e08dc28f843f010a380c3d480ff075a13d4482890b120e21c449b88c525164c1c10191f281ff00b469f87a90a3e34bc8f588e1091e24dc6c780a399924a2a042cdf7005a34fc28f89d7184a001c04586910d8e15144b981cd010a16fc4bc93371b1d019e003933324fa235434880ef0d8e019c0fb80a31be2293c6b940a3a66607dc93e832b0146293c7768e2c81470f341ce8d831aee35f411b85210fb610fc3d488db11c223648f591f9121a41ec24088d70fda35ac8cd841b0ec603645294067a66623543488e15185a30a46e08e1b1c0a018c6bc8e1d0656109c2908393087e1ea403383ad075e13d4482890b120e47e449b890d118a23a41b9928b0fda1fbc983847b0ac615cc0e981d10eca0a540018013112a104436d40679af24ccc70a92e9116a239427a848f1946364a01bc04324fa0004003801f0da205440008007008649f400f8545000a4ccc0168691006e019c6de8d3f1bea378c3b683a9100a147c69c8d7480cf001c3488043266649f400280371e460f34051806701fe04bc25284e51b7d04be7768e2881ff083c71640a39bda37946f8815d1b75019e0fd8d82806f) (ReplayFast.packedGroup 6 0x85e0ec80010a82085c127c01b2769085e1c78217046f50140da9451117637c48dd8f13043b092401b8d9c842f00040cd838f0a824ccc1e88d591c02378c1248a611c060d5436684571e26330c31d8d8f04ae0acc0d08b43137a006c22e821683b300040cd8541035e06fc661818b06924ed406e822b0636077432386eb246608da0c5cdf1049e378a047d33303d200046e582191ade36f46a98dbf06c60e740128011149e22446e688b508ae3c4c8c091c5039e36245ab805d011e098208bc18b1b8501564e7933300020f4402a8117031737e47128d5f18f6381a08bd05720ee342408b906080ab16b42be89cf266600041e8854105f2268c17f92d907462ea456c86cf044e08a410e87c515062d9c585830b031606141828337114e22b4440884500aa00441d281d8861737d48b782c0860f35d48b78d8285ff16b42be8001035e06fc09293b501ba0ea41d18ba90d9e0bf6699879315c50be66de8dcb1aa636fc08bc72b257e045a050c6c5069207843e880a10f1a160a179c6c508e90b8e58485aa81430b8c1a481e10a860282178cd5300923682174c52b1be50b8e36283550f62150c69242df8d521ab471a42d586aa117a167cd810d5235fa165ce2b0d5238a2163c2190d523722150c949105a49244149187106221dc0668249037a0a842bb806f0b66528a162c78f0a8a135a160ced9008a383a159c8c3118a212c46e803702d90aa600883eb0b16063c1d783f1054b073c979429d89363c4c72842878a6e147c7618dcd1b0a38bc12480371e26367a0b8c00b06ee273c18b804f0d3a05c201bc05d016e00dc034417180160ddc4e780490a7205c46a942858a6e37320b8c377093e002c0ff83eb139e0c5c02485c70b162ffc5fd83d10c0a15a40b688e111b224dc40f91871f8619a42e9873927ee05c454d41d787d616dc21283b900de01aca05866b0cd20a1c0eb4207838e1b2c14288e30aba06041034281879e0704140802a852f0d240e28ce0852b1a9434e8fe48517263496942838a5614e46d64281895a41aa13ec559079109ce3cc860d0d920ad4a3d427181ba072c3cc9029276a0a6c68e41b3839606cc3c886cb159e3fe2116c52b08460f341b18571045a0bba136c53d299d09963c786cb02b909861e692e9116a22ec47791872376237422887da84b31dc41284253890614643bb83cd06c6108c44282f3267e188c9cb4251837e52ca01fc03f1b6d093e5278ec283a300646b086c9002e35a40fd878f01ba147c0e88d56848f17946b442418a82383c2cd8e10847f15046e5859b1b9908f62178b90847702fc48d423781ba1362112c3390601085e4d589af058226b2109c1c31a81083e02e8249016e1eb442d924900de11b4034420b875a13e20f6c1ed00e108160df8264840709244cf41fd8d921ad20fdc6c90a8a18fc1aa887c816b398405a8e4683f307141a48c7483df147c71441eb8d9a14fc1a887b4823f013c08f41e58e6616ba0e9cd0d1c6d07461aa85451026205c96b93df160506ee34881bb0d3a321a0ddc0171c6906e6712869d1c4106ce96b86830f220bfa0d2c51f1c55067628f921c831f1a7408b839921d5061e0e08759060d05ce06b8349038a0adc67082f90e3605ca0bac1c5045608c42f1838882e74bf43cd415d8c2a469a0adc6ef12a1042647c810882af096c3b3844c82a31d8c3b78aae828b05140e0870b1d1505163858d56823f3a0c00c8e8482171a5c14540bb80ba122405982f50a0221b408f89a881471ddc1ea85711902028c45e83b92839028e1ea93791901022e6bb8e071ab636441f680b880c3191c0a5403788d201ba003c519186900163bb852b03710006003808b0d22000401b9333028a0064002909b213e42949d48dd100460f4c58d80a30002001484d803726662c6c0a280611ba20f4c00c90a5213e4284232815b04c6236c47c815680c300040818005213600dc999814500324ea4852909f000e022c3488dd100460f4c58d806101470aa43639099049e1dfc1b2823702da4f14470848f126e028c7c640618002001484d803726662c6c1e9814500324294850846504c6236c93b903712923cda002c145003200dc9998001000e022c348810b01760574154800500c205420aec10b079a051400c8037266600040038691289a093c0ae86c702e61dfa0aec0bb02160f340a28019006e4ccc000815b00c205720adc005006d02ee0858037266600040038691017605466c38dd88177001c01b815b01160aa4999818f07fe4dac000810302161a440a880ba82b7042c0ad8001000e0514363877f006e4ccca2683cd00321a4412781738a6e103c46d88e111b247e449b88e525d23cfc79c8f45046e06ea0adc10b079a051400c8037266600040ad815d9bb637646ef810f1ba5056e0a2801902160f3401b93330002061c0fc800702061a440a8c0cd26663bb48648a0b207902ee7a08f271e0e02ec505410b806e0004003808b1baa054408582a907fe24fc81c8005216e4dac072856b21663e3c4368f3a8217000401b9333216a051400c90bb07ea0f6400390a902161b1c79d877f0f524c0c21f92eb14d6172c45a90b311ca13d424794ae82a300dc9998001000e022c081815105520ffc81c90b7031e4daca588a0a82a3000408193031e763d24694410b800242a40a28019217600dc99990b5216e))))) (q (q (q (ReplayFast.packedGroup 6 0x372c0128777037e08b41dc907e80ab04740ff8054800b009c1f1800b04ee02fca748004817f009c1f180051bf2380434b80bf01730fec6ba8349001635641f681ff0252425c6c78211017237f41c7819b1e6646241c481750676111c044817c817f37d41b2800b1ab200941cb852b032a122467240059bf2378c07f8e01017e37d49b08dfd0746001205fc397000b32dc4aa8dbd1c06363c0df86ad017e001207fcde31bf207b407f88da83db1a5c0058d5907da37e41498ba51bfa0e3c8c48dbd1aea3e1c03f824301a209240f640ff9bc647341218dbc804f081407f8027043a07849b0839d00160f4418b86a90452079c1da93130dc508a60058da11aa246741f688ef11ba32dc2d589ca843b078400589cf1f7e273c00589c307ce0e44a0288ef11ba085e0c583d104d9062e65b89ca81ff009c07f818a840b009c281802702e1062e28181719b4e0446552805314dd03fe01380b10316002c01380ff1896002c13b8c0b02220fec1d38f331e3e0e2422284470b3a165c3c381eb149e272a088c00b04ee1a5c1e889cf02e2270a07fc027001607a40c580ff07f604420f3c39f009214e46a98f6d0fb50446013800b04ee0c5c1cf84c30d2e181424a83d11896079c0d78371117a22ec4779213103e46ec46e8631081e1d8c28a85391b4214dc21389cb0696081426d88550602189c39082552372044428642058156036c382815f80de01ac0af8fc683cf1a5c4cb41e1801609da0c5c00b004e02c4013827703160e743738049151e354a0ecc43907a2312c13b818b0a720e74a32418b9b420e741c041718a7205b490492ea82b73a342628eb281ff002c18b89cf01fe012429c80b113864f9c6a940ff9bea05c47004027800215040ff812901fe0fec78f80270f72056c9da80870112191c4a181e7254d056e01380ff26c20004999857d196e0b7c0a784c3073a052e3dc83fb1e3e07fc094913f02960d3c1148ba91ef216841c1827f02024a3a0a5c7b907f63c7c0ff81290a82052c0c889430c8e2cfa0a5c1e30c361ee41fd8f1f03fe04a4119814b254e191a0a5c3fb0a8200840a58b3d209a4d720a7c2df1b7a35645c68de31bfa380c0df83ed0ee20e8c1714027800203fc1fd8f1f03fe04a42a09333092a0f440f48027074e066c1c485850b3a3c2c19f81072366052492180dd0f4e0c7c1918125046608ac34881af035a180c0a7839d0c3a15c46e58a611b99053e7008e03286624ea013c0010a82009c10c8e331bfa35fc1ce9451149e053c0d78e35276a037417e402781fe00040ff8129094e1aa4013414f843238cc4af9450824f38446b48d851b3e0f9c008805d016e0982092c18b1ae503fe00081ff023a129c02a402780020fec78f8541004e0d249da80dd010e052403bc10720f1009e2a085ad0afa01dc99981e907a203fc3678127073e4b8445e88ef242623740ec81bf004e469471d40ff8ad24ccc0f4800107f63c7c24a83d106aa46cc04780ff06c60e7c97088bd116a22ec4779213126e46ec46e840f024a307460c8d571be235cc6c6802528a22b34213805d238a06bc3a78491029e08ac0ad894305221bb4118414f8f8a00040e781dd2016191c2c38ed712a602ac384806e824b06fc18391a5043903fe1e88e011bc635d46c78605049208141d1892924264924470803704c5023e2a0933880ef00041e88dcb1ade36f43028891084e159c52786e3117a37340d7921306aa2b343b18c730ec636ec16e82d704ae1c845b540558252273c99980550d221a5c35486ad0816023c07f8df91abe381c6e18e27233a150c03b40ff88021ab435486970d224ccc000854101fe0494120859b1c0635a48ce88b5230e334c2704125800232dc16f408f9c4a00042a08e011a5a31147078e331b9638ec8ce835508ae22d40e7918116ae03940ee81df0296006c7854055939e04a402a808f024a370a03bc0771169049604780011bf2381ca0288bd242653a465b8de91c4e06fc013408f8802000424a85410f7248c404780ff024a066c361859b0e0e0e3c0a78349276a1644119414f80021b0c0cd8541024e15c48ce88bd117623bc90991bb11ba2bdc30e94b30e520ed478981d90ee2053c6c241d98b563b0a0a7c2490ee200dc6cf41279aea378c70182490ee214dc5a1809d17b904960008dfd1f5253a465b812512be43cc71a40ff8002196499982191ade36f46a986c31e1e0fb407f823e811f00042d6857d011e049ca74808f0b5a000424a84010a824ccc092814f1e461caca5988b50ec61dc48c381e11ad238444de81e3247210e4947850b106a1edc15e414f800216b4092808f0ad237d46ba8399029d049e2d68001037e53a4092408f8b5a4ccc1e88dbd1aa636fc791872b07da22d4477918711ba26f4207843916de0a1202ac9cf0252015404780011bf238947108e071b8606d41c8945103360ba40d78cc2811f1504000808f042e0be40cd85fd024e35d46c18d77036a0e741594127a666076411b8df5024e0b0211bc1d90002066c11b830586920bfe19d8eb51e1508de1cb8001046e20147008de30492298459886cd1c050be60008aa70afa37f47d48e331afe2ea4a2884270d9e06bc4af8b910f264ed406e8ae2842f023c000838f0752066c10b8d751b0635dc0da82b3a8a214dc0d78cc31b09085e1c7933303b2085c6fa94510581) (q (ReplayFast.packedGroup 6 0x1ecc4a1400581aa344405d802701d2149c03a819b01aa3444002810901f2354c0888d2d26c21b0c6ad81b50d5a11ac6b441118a4e058434b84ca8213009c06a8d1101f2354c6ab81bf0ae204741e8839d06e222f445d8877237602c462540f98092009a074c027000a035468880e881eb16740ee817e804f009c03a89cf26c236d434b80d51a22001407c8161073a03d2013c00500ea035468880f9021201d40cd80d51a22009c6a98d5f110a0eec34894d71aad009e002807501aa34440b0802681ff0e3c07d4027833603fc34894d7073a0094013848304a608b46dd40279b86131c0134109800a01d406a8d1101f201d400280d51a2205840848d53073a147c26086970d5a34b4a5e8d68821301d40cd800501aa34440b085ad021203fc34886970d5a05f46558235022207fc0949361008637c408d8e3a822307141ce8dbb098e2d12084c0750336001406a8d1102c203fc34886970d5a05f40848d6f1b06131c9b08d76821307fc0948d11112222d48be918715da04249b08043244e3672084c2c1297a384207fceed099e35ba07cc1611b5e0e740cd8dc5233a23bc46e85ab1c5e115c66181af28a23eba06ac075000a37ec06a8da70222078406ac0d50002066c34b86ad1c024ac470140d581aa000428f800b1ab2308461283d112de37d49b083a71c0235d407c8de301f70d240cd82fe81f337e400083d103da495404540d58002066c07c80d51be903e6000800b1ab2308461283d112de304c34886970d5a363c7008e0301b2341445b85911dad03566de8001001635640cd83e9184230941e89361074e38046ba86050086363c06a83051bc5035607882bf049202dc107880512fa2f0a021c3a72312021c0cd80d903aa010ca06859d1e15028e0df842b01a2028a059c12f1afd01d603a8d11016607fc05d40b380ea130c688800502c20f441ce80b301aa067407c88ef11ba103c35482c71ac638840128483045903e68ce836d0846370a06ac0b300ea130c2be8d11000a058406a86910d520b7c16381ef1ac601246d8854508ea37b4167842704922edc4e28b4081eb0f4428f94551b4103561ce83d10a3e509420740b380ea0e74688800502c20f446b082cb1bb237148ce82ef11de012470f88dd1b5e103c2d585151c5e0d546be80b31bd603746998793038a424c9da40b387a22a3c0df82491c5a03ec36281e3245101d603a809783fe000405940759ba2002c6ac804904ee00146fd80971bf2120c1e88dfd07461aa42df88db239a009428f8c1f184615f46de8b8d00ea0afc1a480d529d2380206ac6a907a218143808195159a15941b4836702ae25fa03aca6500ea378a04bcdd1001635640248277094e00146fd83d11bfa0e8c35485bf11b223948c088e1103e236c42c91cd0a3e0fa460f8c230afa36f45c6873901ea0afc1a481c524da363c24780f109ee13e422080ff055603e404b809b039e0c3c02e822b01aa060443285d302ee099a07fc1c50692173486d8763159a380207acb8d1b7a37f4354800b1bc6053c0df854520e62f543628e00817f00046e880b380a6369a002c005016603bc05dc001082902ce002800102e102c60418120814310ac05d40938a6204c2045c4250b4501d60df863280ab0f9c1f68ec4804f381c9b080fe800b009c002807500aa25c4141800b073a0afc04582f10016467447788dd01424d844e78093042d028600583d1016207a4861408b80160f4418b839d0d52022c114804903ce0ecc1da891b0dc602cc0a28d4e8117002c18b86a9073a0f4405881e904c6079c46d8d51004a045202ac07503fe04a404583fb1e3e01540cd83a70712167419d8f0a80ab00141ce802700ea10bc5fb805506c6002c1e884c30afa235c4c288bd116a22ec4779213233e237421880bf01420ba416f840f07660fb40a884b2817f07a471986a905dd022e02a8075000a009c05f819b073a002c04983d1212e0714661895b05d21a44207808b11b606d447c8d6f128e362205fc39d0752130c2be8bf70479015603a80050016009c6af83ed073a35ec44888ef11ba16ac7138055017e38949b080a0817f0014013839d0016357c1f680751af6224447788dd0b56389c02a83fb0692150c30f8d9500ba22d42178bf7004a0d8c34b91c5090246cc05f83a7152902fe0058d5f004a0d8c44888b5238a120447788dd073a0fb41e88697081e18142d588bb237622f440f92131c42159c8b7863107c60f240d78e21186604740ff81290afa370c5b5873902be0ab40558b591d1e068c9b64075804e01d44b8800b0dce001414180f5017e4d841ce8777004e32dc2a78204817f002c04980bf0d5a062a07ac00b0dce1ddc05881e90d2e02fc1fd80f503b23cca07ac3d1062e0e742b382a7159902fe1e889cf073a103c46d8423021101d60138005017e05d49b0839d043a100432c811d07c607fc27181e3196e404c261857d05d21e847f882df1626051c5eb843709fa13fc5f78bd1148a0c4403a803103b6219c07a421d9bd238843548cb71b8609647134205804e32dc261857d0f420b7c5eb82510a623732049c3e7012505f636e86e90b0231320bac055017e001401383e303c632dc3d08ff102ea1b0c5c5923882eb0e741d484c30afa2eb205fc005004e03fc1ce80be81ff37a47128dc3073a2a3a05fc00b03d20bbc34b8d2d1be2) (ReplayFast.packedGroup 6 0x3bb46b74111800a00046fe83a31bf604442df83af0a3e0f8430a81c704ca380c3d4811524da363c31781a729ea242a08ac00500020f841328e03006a071c30a8de31bfa380c39b8dbd000a0f8400c8d750492045432a87950e1e475412b8b50822b001400c8c710bce4c843dd8b508223236447288e1121a00140008dfb0a3e0f8400c8615038e099470180350f521cdc31787eb0fde363c3b18cdd01b205a432a8de30f76179c16c8a2c804f00141f68019004e04540888e00822b009c3ea819d07da04541ce840f11b647e45fb836e822b0fb40128df51bf204646fd40278002001400c802d080e009c364803500fb00141f08621180e07f41328c46804f009c1e68005003201f4716896f1c1d01f6013807d000a0f840008265079a07dc6d2887512de382a03ec027000a000479183cd07c20fb400c82191b7e37146e58bc9031e2324292881f040e3732013c005003200b420380010c42301c6128df51bf607f40028001003238041f08dfd14122f2446488c7103e24248cd82070936380c6c785250c5d00761f68027003a045403e81171b4d04561fd83a70712167478f80050c42301c000819b0d923c2c19f81df0465007601383ed003a01f408a811785de36b208ac027003a369a03ec07d004d02e63658ff90f2233f464b401d80fa02e41ce801c82174b841b784231c41007600280010faa0fb42178bf706de23bc46e840f05d21b2c5ca801d038e238a084c2ef1b8502e603e80011b7a37e408480b91bc504266fe83ed074600046fc8ba511b6212c47c8f871aea084406882491b1e1e7403880fd1c0601fc085407da55a001203bc78f0d960b52013c9cf004e01dc03e81088223001400c81f0821300040028bf7038e000421780050d92066c8c78019198608d40cc8ae505d204946548bb9167204fc16d8a1280fb024c01340778002001401386c903360fb40168621180e30946fa8b25072e024c6fc8ba511b2461c1be8439038e4bd46618199039e077c0ee80770c8e09fc072807c812700141f080010d92463c0e38f130b6101de3ea802d164a37e40498e02804f001400083ed0752127c01383cd00ee50b42178bf7172a1b2c17487db11b647e41b74077800a006401383cd07da00b403b82ef022e388203bc027093e0ea40168111021235dc5278076822320142a080050032372c6c18df1049201dc29b8b2a82130ea44028541004e0f3424f83ed0212063c59582191bda09246bf4109804e127c016853700ef00141f0800100323c4c13281270249009e0028001093e00647008df51bfa2f2446188c9118a212c40f88dd052637e41f0942d040e0a1c1544005800a0424688802703fe000428e4027804e013c01381091a2200142e14069849201c4034836b001212aa013c1150212344465a8109000a0f3403b840b022a10340138db30222388c211836f1176467c6c090651b36001484b82970f3e38aa088c3490d2200147a181c503a6238c0cd8474804f00142058db3000a1c7c6e480271c4604446c04121891208ea088c109079a108c1b788bb233e46ec0028249047203443798a8b0ee601c46cd8e2b1c7201fc07e810b8a86287a013c0051b921c7c6c08109000a34446b28c3f079a301c2138891049222d445d88ef230e46ec46e8d151b3603647898e2b15da38340218e310d3a245471b8e3907fa009a03bc115021600146d981091a2200146b283ed021200141778e23022203740028c3f0692301c28a81a502923a3c03b814c822b00140008fe682170454085411b879a37ba08ac0050212344408a83ed1ac9045617781088217042468880051aca0014711810907da001408581118fb6236c8fc88911b01042e0028dc9000a1c7c6d98537021200140d28e391b020d544488249011e22ec6cd91bb006d04260028dff00a200146ff8045183503e61fd83890f060e1a02ac24916710016002805501d20bdc00280551a2232d2074c00f0001015602a80510009035607292dd06110156002804f00a902665488ec480ab001406a812900aa02d4000809900160e9c63380fb0002002c9b08ed10d2e391c63383a707a23acc402815b021629341098ec91da620b42a280430d9a49247308037168502d67ed800b1ced02662be800501aa322c0e083d10002002c56b8ecd0d520e8c05a8ed107fa078c04c8ecb0b7e236c47091cd103e18cc0748ed31a0a30e40c0932a81d31cdc3b885d703f23aca013c3550d8a009c2a28e8e81331aa4000800b000a070406a8cb71da6052c1f18ec912aa02643b78e61076a0baa05ac3a30d52000400581c107a20fac3028aad030e484c47085ab052616fc7698ec91d960d5404780b480ab001406a8c8b0382273c000800b00aa3b141cb80e91da203e4000819b00160f4479681e3038a115c7598ed30b56236c4a58e4681f303540058ec5072e38242be8ad707521aa456c8ba9044e1b140108ed315122eaa074c00100163b141cb8c8b08a61f8c00086970c0a002c7628365072e070401183d101d205b40ca88db11b249dc8e6906b05021d8c76480f91d96525c73082971d66084c72340f98002002c7898ab31c8d03a6000819b0016145428f852b0a6e3b2c7648ed31e260d5436684571986391c0bd863b0342071466b825702b63acc58f8b2681ab0114002407586a21b3429f829903d5009e0f187ab1a0a))) (q (ReplayFast.packedGroup 6 0x3fa2033c0b30026001c0028621023e004c0038005003202d477780b31d36001c00280191da229b447788dd117e20cc45d919f00020e7c1e9852b08460b24736810900ce3bd40b389211e0602ac069835503663b02084c3d3000e001400c80fd1caa252431e8ec0816b001c00980050166188408f80130166001c00280191da20e7c1e98e9b016a3c0c43a8ef5285a395464e8ec0816b00040808004816702cc00980b50173014c0058001000a00646da40b58166002c00980050032377a059c0130133001c00280191acd023e04780048093001c6ac40138026014400980530091025e2118d5e8093012400981ff0d4a0fac04b8001022d025e024801303fe00043528097079a00142fd8daf073a36c43168da0812f004c0ff8001000e3542024c01300a2025c009c013009e02641e68013009211946ed853904c6236c8fc88911ae102660248133002501260098049073a001c67683cd001614e413188db23f24b840278d528093002c0098007009e3562009c007002600042328295016a3f9462780011f92001c00080b5079a39cc00292e111de23742df80158bf63f8a009c3eb000e002c009839d19da1a7400a804905de39f2047c6cb01650126003839d19da1a740244077800e1a32024c00500160fac003804905de39347498a4f1dda32747788ee91d72150c1aa80b88093001c6a68d5f2446046a00ac39d002a012203ad2ad139d0126003800b139e33b434e83cd009239c202ac00703050056003800b073a33b434e83cd002a01547208049a5c223bc46e8d2f0b7e012202ac69d149e3bb4024c00507c2002c0038265255a3bda00ac015000a001c005839d19da1a741e680491c9239049f3810f0a2a14dc72782711cae3c4c03b8e44809300141f083cd00160fac0038a4f084e4ba447788dd04c6145413882651db63b0c1508e9c802b0014003800b073a33b434e83cd1aa64b8447788dd04c634bc2df85151ad2358413883550d961e3c6ab808f08bd004e00583eb000e3b3473b869d00263b2414988db24ee23e400580071d9235646458e4707a6001c10885b7129239842408e671d65004e00580071d1a002c0038e470026002c0038ecd07460054024800507c2129c00580071ab20f4c1328ed31a5e236c93b89491566023468d40498016001c0028d59003200a40de8c891d661b2c956834901ba1e6418086831da6107c76587370f5228b200ac1c70009004e00580071d9a0e8c6ac83d30d3a31941f583a90132162c0878ecb00923b2414988db11c2236447c884b126e461c9fb8003002a004c72380cf03ad0126002800b000e35642a08495285a001c7598e47000a0f841e98c8b100a056c15081bd156e2cc420d864909ad0116002801900023fa2013c6cb11c5001e0248045000d00760668068800f0014003869100aa007401380191b6a1a946d18005002e36dc03a810187c2099203acda7139e0e9c2a48dad085e04aa02ac007003a009c4e783fb074e0e242ce85971e66111422384391e3e00143108c070032369c6da83cd0d4a1a841ce8da31b6e066c03a8dad0506108c1348882804f001c00e8005003236d434e8db0803b007400280010d2200b43108c07003218540e38027033a01f40dd81b906aa238c11881970322077c080839d00aa1a747168c450906191c211851b123622ac70780ab0ec60edc15a864f06420a2c1c640558d2201f402a4101800a0064700869d1bf901f60028001033a071c00b918f0336238c7018e2f1c4e3b0c241839d0e96361202ac005000206740e386910c42301c00c81bb037237f4714839d18760d544718483084608c448d88ab03be02ac3b1894303663fcc9d888b0804f0014348801700021884603801907c209940dd8c4700fa4bd420381df03ba0e9c785401d800a006400e87d5004e0154712839d08460dbc45d919f0846001400c8001188a1a443108c07038e02cc71d86b31c66463c97a81991be2077c0ee81210f3a09fc6ce80ab09424ec2059c0050002071c3108c0725690156013801d006b1a743508691000a00043108c07038e00d402a918f03364bd40cc8ca911c608d40ef81dd05d2389c6238ec304fe108c09081011b3e10bc6c292370492021609f8b3680ab001400081c70c42301c61d92b51c6900d66e682190336238a013c00500020064700869d0d4237f4701819b038e330a00ec00500021a440e38f13125d001e00e80071b4e36bc7768d6c800f00d401380050002001c02a83a70d9210bc5fb839d172901561f68035000e06743ea839d081e236c8fc810b006a001c1f68108800f00d40138005000236f400383a7231e1b248c48de3085e3e1c68180551ae9001e00280010032380401a8df91bfa0a4c46c88e511c224346fd819d07da071c0038e030f521cdc31787eb1b1e1dcc7c48de2800f001400083a31bf637e400c8355010a06cc0558f87000d02166f181791ae900d6002800107c202143648035016609940fb40b3810a00143108c07004e00041d381e500861b2401a918f1b7a37ec6f18d751c06363c28f8545041e2e8a042c005003202cc7008dcb1c5a38cc1e688751c76001400080190f1e1b2c1aa85451026205c23a92d727be3bb404240b3800a000408883cd07c2099408a8119024a21d40594125873a0f343168e3482330e741e68e2909e238ba08ac1111b8a) (q (ReplayFast.packedGroup 6 0x60e0028f6282ff00147b4417d800a3d820bcc0051af105de0028f6a82eb001464a4171800a3c720b6c0051e75059e002911a82c300148a8415f800a45220adc00522bd055e00290b482a300147ef414f800a3eda0a6c005203d052e0029014829300147d54147800a3c320a2c0051cc504ee0028fb8827300147dd4135800a3e12099c0051f6904c60028fb2825f00147de412b800a3ec2093c0051f1d049600290b6824300148a6411f800a406208dc00522b104660028d36822f00147af4115800a417a088c0051c09043e00290a88217001482a4109800a41a2083c0052071040e002907081f300147e740f1800a419a076c0051e55034e0028dc0817f001483740b9800a335202bc00500ad02d60028dd48167001470b409b800a30ba04cc0051c95025e0028ee4812b001473d4093800a3b7a047c0051dc101f60028e9080ef001476e4075800a31aa039c0051da901b60028d5c80d700147714067800a3b9a029c005049238645638571233a06fc036404f800a00046178d5d18560fe402783a7008646246e08d791b2637dc03f805d06c6109c0338e19158e18144a788b51176097c8dd8e15146601ac1fd854100c602ac1c48349029216740838f0a809f00147028d791b8200146fb8427000230ac61780671c32253c2638053117638548dd804f01f6018a033c0051bee000461583e1231e1b24031824900aa013c68a80171b26387406c81fa80ab46ec45d8f7b06e5014e0028df7084e00044a784c7117638548dd8541009e093c031404f800a092468a8344808b014c027803f000a01546ae83f91c2e30a46168dab1baa35e402c8df710820e8421382a5255a385403380751b26126c7ba8e1d013e011429087a90d3622f445a88bb126e243447288f3251619bc3f7847f0772163403984f880eb001424780f100ea216c477804480eb001402e8095013602dc155847d00c5019e00280ab01b203740338d9300c6000c1e34055800a01546ae4067800a02ac06c8d9300ba03c441587ac80ab001470b8dab1baa04a402c88431bee0e840028e191c2e37dc2b38d79084e0d8c21486930c0a0fe40128c29185a4ba40c688bd2426207c566874f00aa15042a28e151c3a027c245876b0ba2161c4524055800a37dc6bc8e1908524ba445e89370c0a0fe41b18025084e385c2b3818d090245bc0d788b500aa1a4c617865900ce385412f8d93276250344a1822f039e4a4c94584ef09ce3874811939880cf00146bc80551c32385c6fb856708524ba445e9213159a1d8c26d860507f20d8c0128427031a120426e83c1077a1d3c49b8693185230b403392930cd61e9c2c3935d296a46e407e86fd19e2364a033c0051bee386470b916f035e073c0d34055800a037403180051c32385c6e081bf22de37da029c1ff00a300140008daa809f001c024c0051c0a001470b80051e4635746bc8bc9084e230c8fc804586e615ac6e0403f800a384a01ac005223900560029108802700140008fde800f37dc002c00500a2001400a80b9000a07fc0008138800b001c00a80050026013c0224013802616b41d84005802a001400c813b002a0262003c015000e001400c80ed1da1005601a804f006a012401f80150016000462d4015806a013c01a8051002a00fc009800b0002273c1d3932308720ffc09a80070a0a00d41e983eb000a1884603861523360a347e4848109362e6c081830917f20f143bf88290f521494a034015807e002c0008035000a014400a4049806a013c01f800b0002118c01a403f806a013c01f803500920144059403f807e00d40038fc109c6004c003800500021b240cd81c7002e238c769403f806a013c01a803f009202ea01fc03f000a004c01a800718ce39dc7648ecb1d1a00048c7808f0d92066c0e38c5d1d6614ac7698235037a1a844f4813f15e100fe01a804f007e00d405d804909c600141f08013000e39dc00086c904ca005c769403f806a013c0038005007e000403a8e7e807f00fc024c0130b5a249201fc013000e39dc0498eca806b0154029803f006a002c03380550092375c6ec839d21f235c2033c055007e00d402480530016375c1ce800b24be169a02ac049007e00d4005800107d6368c3528116809300d400580be807f00fc0298035001600fc29c8049079a004c1ce805507fe3ccc21c94651ae101560248035001601546ec803f079a374c9308d7080ab00d42fd8004809300fc01a800b051100fe01a800b0002004c00380050c42301c6d38135139e0f3428283ff1b460e7435286150bf6466c6d78b9b0b7e2fe401f40358092034c01a4049800e015401a8049012e0e7400380051abe004c0cd83cd07d6354c03b86a106de35a445d8c972376355c0658c631a9900d600380b5006a01540098007000a1b2403e8d50806b015402483eb000e354401a807680ab019c02a80d3000a0f8400380130d92005c1328d6880ab019c02a80d3823a2a9202ac007000a300403380490026188460380d313860e9c07c805481a7001c002849501a61a8412340d38092001400980670a720e7436483e1079a31e40b64067800e019c05ac0011aa1019e0098007000a18846038d5100ce0742059c007000239ca033c013000e024c6a84013800e001400c801300ce3bec005800121a2014c8174067802602cc033800b009e0004002801900a2) (ReplayFast.packedGroup 6 0x4dec0da83fb00c902de0038349026e024622d81ee80cb071c30a80d104923454992806f03de0efc00480fd246e05ac054818105760ae411a88e30f7a04fc6e7404b81661a4436581ed013e14b42e884790b0a10e41c683fb0a8e2edc2f38bba808b4b1445a836307f2009430280a30fbe43dc03181ef212e06d2014c727005228b2021c0cd0492012c236806e8037006c00980011455006e0a085ad094e01140ff8129003605c40ba80910d92062c3cb811700860192048c1d5006f003c0c5401b816e07fc09481410b5a129c022801b006e063c3cb8aa30b5a03dc1c786c90336008403f806900c6072c4c193f504e500de364819b0cb200dc2ff806500860a72034c0cd07b203dc4a4850f00d101960e3892e806f1b242d6838f01ee00dc24d80d91eea00d47898016806f0e9c00a838f231e018c0de86c907c219640a4897525ea09940e38abf02ba06740ef80350bda46fc2a087d2803702dc0ff81290282129c022801b03ae063c2138a37058608c200dc01b074e079402180fb02f6066c1d3802100c62014124806513e204f401b4065837a066c1d3802100fe079407a8f0b067e077c22b88c112e605a4559850f0039006e00d81d9001e005200dc5ad00ca1e5c00d85150a8249b411d401b80ca4ed40cd801b0bfa03ea032c0110336018c0668249012215040c18021100a2d3403289f513e210fc1c9819c8123018c12480cd0022024406c8f1309364ec42278183100a27c44fb845913e9060e1c78223034e06741ef872304250246031819b01220084402807f049200dc1c98149034e01741ef82130a1e012a01bc223165605240d3803707be143c10941698aea293401a409180c60924066801103360fe4012838f044605240d3805d07be29341098035105220b41aa86cd08ae330c31d9181230e400c92481cf0342095c5ab845101222c7205bc0ed0282129c02281690d92129c02281ff0252066c2d680b901f2042c4e980f7084e018c1c783930042045403f8043026a02dc956810882d303e40a9c1db001e042a0a1c3df0425050605d814319ba050c0e184a7008a05040a9811f00c608c410741538936036475e8063037a080c03181bd01b2126c7ba865902a6062c0bb83a10ad6288c22a869b0e6e22f448681c71e2605a40c187bb0a421ea456282d10fdd054e06c8063037a054a0a0c4a7008a090411f90051e4240b47fa8427028108fe1058fed200e08fc78c424183c2082c0c58063034e08fe066821a840707ac0a9c0cd0492071c4f041438386129c02281530406050c08f8171061208fc0c783a10ad6288c45a917d255a4c540d9423f831e0934551414383961e641a480dd285a40a411f814301120a6c8e383e4847f48348e38cae847706740a48015087e21ea101c4a7008a080c11f90051e4240b4213817b146d080e0f0820b031605ec10141538386129c0228153047508fe105884d0436401a11dc0630476047c107c1bd08aa063a105c3a10445054e031823b037a082c0a989b5029e06540f58949084e092441692491a29054e1f08063037a08ec22a81490316083c13292ad006a054c0ce420f80c6062c12483a9002a20141cd81c7156d082e10581e1832a003c0f0420b88aa080e10d81a68387129c02280f9038649b406c849b043219640768063019a042c1d084272742088c45e8ebd1eea24340b48f1302061eec084869b0e6e14843d487ef13f60b4c3f541c3843203b409a810b07b20e849748223116a45f48c3931517920424956811482c7070c9ec41139ea246f442b40eb8106080a027c04f007d039e148827e81630e6c5e440558b160e6c56d404f809e047420a804f0092034c0bc80b10d92001c21383e1010609943d181ed00c6005c0618249255a01c4088839300a902c60bc80d303fa001c2b88f51117a22ec43b91bb10ae07bc0588cdd00c502c60df80b08093047420a816301a6001c03680eb00c601241f0806d023a099466e8caf255a07b404f81ef23561534089853b01ce2902075c0b3074215ac107811107c20fe413292ad03da027c0da869b0a760cb407587a90fde25944b191f911ca082c970420f87c202cc5e488c9103e09940f6809f0d364a420b1c0d3000e02cc2b583a103fa1814349919d0c3a22ec0df91bb00c633740f7885702f1013e01f804583e2013c022806d042e026c0008179000e0e4c088804301a607bc0b1918f00c6083c95681b482c7026c10b80010726044402181ef071e034c0bc8427231201fc0fe8f51117646ec51980fb29f5013e027804482a714840b140b780ba02dc519913b0f5900160028152847b00143f2423b800a34c211cc0051cb508de0028eba813f001404f4233800a3182118c005134908be0029106845b00148ad4229800a455a113c005194d08760028d3a80c700140314217800a30aa108c0051851081e0028e1a840b001461641fd800a38620fdc005203907e60028cb883ef001465e41f1800a36aa0f7c0051b2507b60028e1c83d700147b241e9800a32fa0f3c00518dd0166002805883c300148aa41db800a41b20ecc0052265075e002901a83ab00147b341d3800a426a0e8c005216506ee0029146837300148a241b5800a38520d9c005202d069e0029118834b0014889419d800a44520cac005222d063e0028ffe831b0014763418b800a3d520c3c0051a25)))) (q (q (ReplayFast.packedGroup 6 0x4e1c124887f00c501062b385ad0302061468281ed013e1a9c2e8861d0c0e164a018c009006201040fd404789360f22020c031005a07c400c818f0082047c9b08aa30f2e1052020c1f104161052018c0410032011c0258031008301040048206806300c402081790106109c027904503de1c2c031805301a5013e1c983a102224d84059404b808202d2018c041000d00260048085005a1052004c0090082021a012c025034d006e10581a6802b10940c540098012001c069802d009e108c25380150b5a02140bc842f0106031400d81fd00620e3c1c981110092026c0ff81290041012603180e30492263c68189f28063031404183d5084614bc1fc836f10de202446588bd11760ee42438249126e21ac4798663051e1c0c3e387d9025a00c4336401b82f2031404183d50846129c2978211040a15c40898c810036012c045892b03de22ec24081ed048a467c1a580e70ec60adc0e28c5301510026003802d002a013c06980490faa02cc21183a106de22d48c380b102f2044421183a106de22ec8dd88b50ad614bc108820521f2020c062896128ca087c03881b50772121c24284390012016c12583fb08860e3447585850aa62472045c0c50c0a1a543b790e511fe23ec90992490e3218c40b28070810f00b400a4085805a047400a40818392128a03cc0d10d7500761ec801c80370f5c00d4045819e011201bc32b006d00ce2a2803280cb0f84162405189c6005a022c3dd0a6500de0688b9880671b1c65940258f2e076200dc36307f20094302801a804f01fc034401ba7ae320200ac015082a00540f8801b01f20fe40138cbb03d200cc08f8037031e03dc3cb838f1546008630a86c9033607140108235130601440d5807905da0ad47994037802a006c07c81f107f2009c019811f0336052c0b881c503ae07044b5883124261c643b0814c806705c40a583dd006620b447784f3031d00ce067821b03ae18540e2842507ba25ac0c7836309e622d445d88bf22fa46ec0178309056e06aa017c02500ba00bc933402782e2052c21281f1019e0f740fc81f700c6042407181bd049220c4414882d0b7221dc4509181249206cc2bb80651a2a01bc0408309000612840539237055603941728c9100661dcc10040158002011401381ff025200540ba85ad006e075497a818b03ba077c07b838f1e1500560ff8129008a009c00d8087010a109400a86c9231e018c21781bd0492071c0cc8ca9157100560cd842507ba00541a481c51986256c0b986910116087409d81a7132603ea045c3dd001e07040fa8034802b10941ee8063021220a4416882f230e49248cf806500fe46241c783a7193a00540d389bd08ba022a042c01b004e01140ff8129010e16b405b918f00c6069407b808500d1022603f9188810f02e42d68153021603dc1c79189010e0224028c615038e4fec4c6929a808b009c00d8051008a013a073c4bd075a12da025c60507b608f40318065037e09243bb88512492484c45088fb0c720b9c17284bb0ade15841818489090a121c44e82b0808b05e421280d3033601140fe918f047a018c2178249038e012a042c07f00c30e3c8c4404b8d92330c0cc8235195207b44f9852d0109011610b817901360f6c025800701fe0112025c17900c6028c00340278002006c32c81ff0252012c03080ed01e203d40e38027038e18540f580cf0232065407b94c51f12039c0a7811b0356122429682ab1469009e0f58425019e0f740318109037a0924418882d0b7221dc4509249024215dc68a8181029e03f425080a90556009c1728773023503d607883dd0cb203d40ba818b0742108c9d088b5117e461c41980b10212045c0e58f8901ce051c0bb852d059103d6078842f022a03d4095402f805e064a07ac1cb084a033c1ee86591f12040c07a8c7712d6061c0a4882f01ce12248cf82150069040e0e58659071e0e840f280e7006a4f3c9fd869b0e6e14b45e28a15177608845a640f58cb2072c7c48425019e0f740818149044e4b1407388bd117604bc40f88f30b961cdc29680f508f204cc2c28439174d040e1a484250cb2423c244805d030e039c01a869b0e6e14b425a88fb249201bc478810281cf3c9430a81cb06921b2c0138ff90f22065c0c8828b27ca17bc40782fb01ce4b5a095c349084a033c1d48131002a295422d8a0501ae04aa098c3a90396196400880b10b160e6c18688c915aa2e4c40f80f527823fe401a4115884a033c21783dd00c6042429981bd049220c44168877249215dc0e385c5157209ec5734109847a163c031410382ca317a07ac69b0e6e1752078c1b902fa00940d28ca106c60e8421392e9193a22d445d88bf00c645f48dd8833039618547c4817b02622acc02e806f02b220640178821140d03b603080b703c2082c5e78fa1031502de0dd800f0349018610c80f101da0f7406780b702160e849628c77116a22ec0d79187233e02c49bd811502120fec03080630692116c84b813480c303c496288bb233e4dec084842501721bcc07a8135020603f42508355004e150c8d9819100c103d60788a7f1f9502de10c820b0215012e00d804b009d019611e8c8300c5012e0bc842501a602cc32c8007085e1f541d0856b258a22f445a88bb103e461c47980b1022201140fe804b02f2001c96288bb233e46ec45e88770faa109405b823d00c6) (q (ReplayFast.packedGroup 6 0xa7c98e89f2804f000c0058001005e07c40088063065205e406180070106109c013402f808600440178063036e012c001800b000208c41ec802b105a23bc9248831114221dc688800d007200840208249006e01e421592c50a0201bc4f985730ac6017c04e93df142e28543b48725104a0972020c0110006002c00080408073000c0258d110c2a010c008802f00c606dc005800104620f64015882922fa20c445083e100c606dc001800b000208c40268171049200e43b1878f04720b9a01cca5309be011c01c848101a9010e00180110016000402680f8805f0044001800b000201140088003001600046888043004200bc0274043800634440298011001600043ba804280a70044001800b00020234007804b1a220f64027802107c21e6426f8a5309b6120402687990006002c00081e909aa05c414681c90f4627ac00f880b1a95013e02684d502e20724848404b8006002c00080450021012602680108027000400a40118006002c0b680030016074c68880490006002c01280030016055c0e98d110c2a02d41ec801307c2012c093804707fe0042025c0030016074c2bf8012809317ec0124045809a063a021c04d061100b6004802c808301340b8402f819e08ca016c02d000500a693e80028037006c083400f801e07c40bd8170801f003c0f780ad02f1003e0bd80af028d001605a832f03d9000e05d8009001e01ac00c806d000a063403e802900060264004808f010601a469e806280530024007806b0032000c004818d00fa01b4002800907b20e8497088bf106600a40318cdd028a518c04c4029818e163a007c00900fa0024036818d000a02640608427146d0016004807d001202540078067008201ac00c809700da00bc00283490396463c3cc80dd285a1a0c814823701264f843d48028800b018c004806d031a00241ec8099129220b492488ef000a01fc279808f00c23be2020c0090085003e004809500da0104007806a808701b4007c00f03190106080802e806b0dd41b983d9282900c60048002805f002400c8002805b49f4001402180420744004800b00ed00860ff8024803b1a8ca0d400587b201a400e92e0800700140368077031a108c04c80cf000601ac51b807c8007001404c806d005a00bc04a808300ee14bc0c680cf085e108c1ee80970c4200c415f8021011e18641d084f309061214243880921de519446588b51176000c02d8709230e23cc5088779126a2564476844280430094002807503ce16b43cb80f700e60e3c010403180ee01b404c80cf009201f2017c00500ee0264067842f031a108c1ee802503fe0474007806b005e018c1a480d7231e27fc0478057074213cc42388bb115e23cc8cf825b25aa2844049807f29bd00be0c6809900fa011464e856b071e023c0448068805b001403b818d00da00940a28099005a0254007806b005e0d248c78bbf08b500be036818d00ee051404c802d012a003c035842f017a108c03180e1038e27940de807c804b02ec002c00b000200140a581d1009a00fa002c001000a03bc0e98001000a03bc00ac015031d006e02680d2802b01340034005800a00540a8816d03a600b409b81268023498408740058036004400a8005085e14bc0e481790faa001c0628083005a07bc92f802501a500b606288571f3e379a012c549036a2b84241937b05ea23ec0b28bf080370134008c1f102e213540084015803602d400d802d004900160028014805b018c19480cb01c605e42128083085e009e4c7827913fd00960f8801b803605440b68083084a018c117842f0092041a00dc063036e01340b8801192d616e441481b322fa04149984009801200440bf8009002200940188207005a059c1b183d9084e00d40678041017e009c1d084f30a6a006c45a88bb117e04e48be91bb005d009e000820701ee08a41c7918f2312009c031401b817e081c1d08c9d003501062538001040e033c0b3842707b2058428b848326f6298c48080bf074220cc084918f045100d6008800902ce0094018820707b2057c01a813900ba01040b0942d00c602fc4a48c9d0a1e010a020c011001204e402e820702f6109c1ec8385262a216c92488ef00de0dd40b280be806b00c478980110012009424d803101b23dd40ad81670002081c1ec80170d9208a427988bf1066337405f894900c500960088031001208b40b380e9040d004600c80108037425c0314011806200040088031005a006c0f0819b26c21b0c012800f0316042c0e081e31e5a115c46081c5006a0c9c031877102860334064401b806200b42d6820b0036062c214810b0afa07042b4804b00c60714385804121b605240d282ab0b69012e0f1861b0382050c0668249106206b443b88a1055605bc17281810ee2341401a4041838a1c2c06e817b13cd00460fe8011007e05e40188007009e001c00080d30146018c1a4870b012100460188001000e013c0fe83d702f24ba445a9187002202cc9b0811115da13849ff81b48023001c0fe83d7009e05e497488b5230e22f440f8427006200040ff811d001216b42b380d30afa186c0f1804b00b2210c48c804106ee0fcc0088aed06fa13841d481b5087216145c8854108024d54a74868f106a134c2688063100a49ac166404b8b5a06bc0df806305e60d240f6809f04561a9c63e404183c6186c2b383d70082) (ReplayFast.packedGroup 5 0x68c018404d89aa07c2025d3910f1e1f82001c1550005012664f80028017002c11c40478dee000a022c1230005010e2fd80028083309c001403fa646000a01ecd11000500ee01d8002803f002c00f403980160d7201bc1f3000500c601e8002805f0434001402b8806000a014c3ff0005009e00183ff2646309c97b893f0a0e09f2012c93f0005008e198800280434bdc001401b8f52148457a4015a666000a009c4bf00f60c4a006c005029a0006000800b8016000a002c029001a018c0188cdd00260134009811d00120f640018d11000a1bac0058031001a018c093816d28c60e841c98125021e0ffc1464013823a00240148179006200340318cdd001e0082006c00d0006002c00d400d805a000c005800d023a004c05a816d004a46ec417910107b20022009c00300160afc00981cd0bf600144e2800d08360ca401180c30492020c038885110924924450917d10d20b84155804d036a148c3af812d03de039424d893f014a4fe408884cd1225004e15f8005138a000c005800d002a031c013801302c620b4924804d004b001420d8003001600940b64027818e0afc4e285fb009a05b40ab82490a4627842668aba804b020c67f4013857e04740ea801314e5005600682bf023a05e405a8013849203ac19482791569003615f8405036202d2004c009002a002c0e9400980120632002c0030016001400c8d110026074a002c003001600940068063000a02ac001800b0002009c06f849b005600bc0038d110bf6466c0da83ff0222034c12480830a46109c1c9843f10a601c2017c04900570034001800b0002001401380df093602ac008818f03e234441ec802b233620b41ff88ef25d62a8a013c003001600040b88011004701340bc400d802200140138031006e02ac06d804d0006002c000802b105245f4688800d07b20d8c01182bf03ee07ec26a8171061217ec657805d036615742478ccf128a123445189eb0c1603cc210842d109d00ae1ec802f005500de001800b00020112017c04d09a9009e002800702f2000c00580ab004a00860018d11001600040f885fb19ba06d40f7875f00ba234a002c02f004e008401b800501a500de00180071a2205e4005800103e203140078775007d00860178007084e05e2002c027000600bc0038d110c2a07240d486f702f2026c005800103e2085c00889e5006e09fc00289ff06be0084059925903122752010c1c90c2a026c10b86c70ea610d4040855d004202840f740058006001c688800b000207c4002820d0412284c4ea86c7033d00de4f28003000e344404d800b000207c4137803713fe00141048791044a275201bc26f199a))) (q (ReplayFast.packedGroup 4 0x240038019008600bc65781c9008e4744008800503f613540d9800b0d8e00342a687c10035002e0028aa3023e0ea402a40038012001c0218003000a003c03180df154606cc00a811f0d8e00e4005800d0a9a14845004003808600240038019000600140fd8063154606cc00a811f0d8e00e43e0800b001a15343d4852116f100560028171002213541cd8d2900610026000804c800f1e8c00280070002010c0d94007800e138c00e83e1002e00242a2800c801300240f8803702e208c42138610800f0074011801500a2018c1f0802b03da085c0bc81f1000e00cc8ed80ab03de109c02e888d01a615742f685db0492010403791bd006900ae00a80510002004403181b7001205340b8804b04ea34a41c9838f007e2a8a011c05109c600741f0800d0032223463883190e221d1c13582a325b5007601180430f2a1e3c15780190002001400e402380321e3c3c28023005600ea011c0050f76000400e40158032013c3c780150046151418c86f10dbe126421980648047013c3c783e10c2a194c32681af0aba0024002804d02e208c421388a2802b013c3c783e1002a012429f88550046037a027c043002e003200ec0110072002c0d981fb003a0532026c00503e1004e2648012806f0134008403180020022017c03720a5008e017802b0046) (q (ReplayFast.packedGroup 1 0xa40128005062a0112002c3e1000e000c00281710012004426a8025004200a400f80270f1e0e3c0188d29084e018c5ae800f10c2004c88240038006) (ReplayFast.packedGroup 0 0xb4000803d0061000600080070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42250 : (runProg 6 (evenMask 217) (s42250,get4 s42250 0) p42250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h44 h66 h68 h85 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s42250 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3303,(R Z7447 u98 98),(R u1 Z8 1)⟩,⟨Z1206,Z5141,Z1206,Z1206⟩,⟨(R u101 Z1998 101),(R Z6032 u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2699,(R (R Z6999 u70 70) u98 98),Z2699,Z2699⟩⟩,⟨⟨(R u44 Z569 44),Z3536,(R Z7561 u82 82),(R u44 Z569 44)⟩,⟨Z1394,Z5372,Z1394,Z1394⟩,⟨Z2276,Z6161,Z2276,Z2276⟩,⟨Z2850,Z7078,Z2850,Z2850⟩⟩,⟨⟨Z757,Z3749,Z7728,Z757⟩,⟨Z1552,Z5506,Z1552,Z1552⟩,⟨Z2415,(R Z6501 u104 104),Z2415,Z2415⟩,⟨(R u57 Z2948 57),Z7171,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z989,Z4539,Z989,Z989⟩,⟨Z1791,Z5747,Z1791,Z1791⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z6914 u70 70) u74 74),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3186,Z7298,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),Z3327,Z7474,(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,⟨Z1234,Z5177,Z1234,Z1234⟩,⟨Z2126,(R (R Z6062 u70 70) u98 98),Z2126,Z2126⟩,⟨Z2753,(R Z7023 u70 70),Z2753,Z2753⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3603,(R Z7648 u98 98),(R (R Z665 u69 69) u73 73)⟩,⟨(R u91 Z1426 91),Z5403,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),(R Z6256 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2867,(R Z7108 u98 98),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z785 8),Z3805,(R Z7758 u98 98),(R u8 Z785 8)⟩,⟨(R u91 Z1596 91),Z5600,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u44 Z2441 44),(R Z6564 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 Z2982 121),(R Z7198 u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u85 Z1070 85),Z4957,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 Z1832 44),Z5767,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2639,(R (R Z6932 u70 70) u82 82),Z2639,Z2639⟩,⟨Z3208,Z7347,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3392,(R Z7509 u82 82),(R u8 Z355 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5295,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2177 44),(R Z6093 u70 70),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2790,(R (R Z7039 u74 74) u82 82),Z2790,Z2790⟩⟩,⟨⟨Z682,Z3642,Z7674,Z682⟩,⟨Z1501,Z5440,Z1501,Z1501⟩,⟨Z2358,Z6342,Z2358,Z2358⟩,⟨Z2890,Z7126,Z2890,Z2890⟩⟩,⟨⟨Z822,Z3839,Z7795,Z822⟩,⟨Z1641,Z5632,Z1641,Z1641⟩,⟨Z2465,(R Z6624 u104 104),Z2465,Z2465⟩,⟨(R Z3099 u108 108),(R Z7234 u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z1114,Z5029,Z1114,Z1114⟩,⟨(R u101 Z1892 101),Z5805,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2660,(R (R (R Z6951 u70 70) u82 82) u104 104),Z2660,Z2660⟩,⟨Z3262,Z7384,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3449,(R Z7533 u82 82),(R u1 Z417 1)⟩,⟨(R u27 Z1368 27),Z5345,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2232 44),Z6128,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨Z2813,(R Z7058 u98 98),Z2813,Z2813⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z3694,(R Z7694 u98 98),(R (R Z722 u70 70) u74 74)⟩,⟨Z1521,Z5474,Z1521,Z1521⟩,⟨Z2381,Z6449,Z2381,Z2381⟩,⟨(R u121 Z2932 121),(R Z7148 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z896,Z3881,Z7836,Z896⟩,⟨Z1658,Z5703,Z1658,Z1658⟩,⟨Z2548,(R Z6896 u70 70),Z2548,Z2548⟩,⟨(R u121 Z3150 121),(R (R Z7266 u74 74) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u85 Z1177 85),Z5089,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1939 101),Z5850,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2679,(R Z6981 u70 70),Z2679,Z2679⟩,⟨Z3280,Z7428,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3308,(R Z7451 u98 98),(R u1 Z15 1)⟩,⟨Z1212,Z5151,Z1212,Z1212⟩,⟨(R u8 Z2029 8),(R Z6040 u70 70),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u37 Z2708 37),(R Z7004 u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u68 Z608 68),Z3550,Z7634,(R u68 Z608 68)⟩,⟨(R u27 Z1398 27),Z5382,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),(R Z6185 u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2855,(R Z7083 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z761,Z3754,(R (R Z7733 u98 98) u104 104),Z761⟩,⟨(R u27 Z1560 27),Z5535,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2427,(R Z6534 u98 98),Z2427,Z2427⟩,⟨(R u57 Z2953 57),(R Z7177 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z1002,Z4679,Z1002,Z1002⟩,⟨(R (R Z1814 u67 67) u97 97),Z5751,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2597,(R (R Z6918 u70 70) u82 82),Z2597,Z2597⟩,⟨Z3195,(R Z7316 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3372,Z7481,(R u8 Z261 8)⟩,⟨Z1242,Z5189,Z1242,Z1242⟩,⟨(R u44 Z2133 44),(R (R Z6069 u70 70) u104 104),(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2760,(R Z7027 u70 70),Z2760,Z2760⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3615,(R Z7652 u104 104),(R (R Z670 u69 69) u73 73)⟩,⟨Z1446,Z5412,Z1446,Z1446⟩,⟨Z2332,Z6284,Z2332,Z2332⟩,⟨Z2871,Z7113,Z2871,Z2871⟩⟩,⟨⟨Z796,Z3813,(R Z7764 u98 98),Z796⟩,⟨Z1620,Z5607,Z1620,Z1620⟩,⟨Z2445,(R Z6605 u104 104),Z2445,Z2445⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7204 u74 74) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4963,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5775,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2645,(R Z6937 u70 70),Z2645,Z2645⟩,⟨Z3219,(R Z7353 u98 98),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3412,(R Z7516 u82 82),(R u8 Z362 8)⟩,⟨Z1324,Z5308,Z1324,Z1324⟩,⟨(R Z2217 u108 108),(R Z6102 u74 74),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2794,(R Z7044 u74 74),Z2794,Z2794⟩⟩,⟨⟨Z686,Z3649,Z7678,Z686⟩,⟨Z1506,Z5452,Z1506,Z1506⟩,⟨Z2366,(R (R Z6362 u82 82) u98 98),Z2366,Z2366⟩,⟨Z2898,(R Z7131 u98 98),Z2898,Z2898⟩⟩,⟨⟨(R Z827 u72 72),Z3859,(R Z7806 u104 104),(R Z827 u72 72)⟩,⟨Z1646,Z5639,Z1646,Z1646⟩,⟨(R (R Z2483 u104 104) u108 108),Z6680,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3103 u108 108),(R (R Z7238 u74 74) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u85 Z1130 85),Z5053,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z5817,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2664,(R (R Z6956 u70 70) u82 82),Z2664,Z2664⟩,⟨Z3266,(R Z7399 u82 82),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z480 u2 2),Z3471,(R (R Z7541 u82 82) u104 104),(R Z480 u2 2)⟩,⟨(R u91 Z1378 91),Z5351,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2236 44),(R Z6137 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2827,Z7064,Z2827,Z2827⟩⟩,⟨⟨Z728,Z3703,Z7701,Z728⟩,⟨Z1528,Z5481,Z1528,Z1528⟩,⟨Z2388,(R Z6456 u98 98),Z2388,Z2388⟩,⟨(R u121 Z2936 121),Z7158,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z906 u2 2),Z3891,Z7851,(R Z906 u2 2)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5716,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2554,(R Z6900 u70 70),Z2554,Z2554⟩,⟨Z3168,(R (R Z7270 u74 74) u104 104),Z3168,Z3168⟩⟩,⟨⟨Z1182,Z5098,Z1182,Z1182⟩,⟨(R u37 Z1960 37),Z5857,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2685,(R Z6986 u70 70),Z2685,Z2685⟩,⟨Z3284,Z7432,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3313,Z7458,(R u1 Z101 1)⟩,⟨(R u8 Z1218 8),Z5159,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2086,(R Z6053 u70 70),Z2086,Z2086⟩,⟨(R u101 Z2729 101),(R Z7008 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z634,Z3574,Z7639,Z634⟩,⟨(R u27 Z1402 27),Z5387,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2294 37),(R (R Z6201 u74 74) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2859,(R (R Z7087 u82 82) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z771,Z3763,(R Z7739 u98 98),Z771⟩,⟨(R u27 Z1572 27),Z5573,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2432,(R (R Z6539 u98 98) u104 104),Z2432,Z2432⟩,⟨(R u121 Z2974 121),(R Z7186 u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z1021 68),Z4917,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1819,Z5755,Z1819,Z1819⟩,⟨Z2613,(R Z6923 u70 70),Z2613,Z2613⟩,⟨Z3199,Z7337,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3378,Z7486,(R u8 Z308 8)⟩,⟨(R Z1251 u72 72),Z5206,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6078 u70 70),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2774,(R Z7031 u70 70),Z2774,Z2774⟩⟩,⟨⟨Z674,Z3619,Z7658,Z674⟩,⟨(R Z1473 u21 21),Z5417,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2345,(R Z6310 u98 98),Z2345,Z2345⟩,⟨Z2875,Z7117,Z2875,Z2875⟩⟩,⟨⟨Z806,Z3818,(R Z7772 u104 104),Z806⟩,⟨Z1628,Z5613,Z1628,Z1628⟩,⟨Z2449,(R Z6610 u104 104),Z2449,Z2449⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7213 u74 74) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z1106,Z5011,Z1106,Z1106⟩,⟨(R u37 Z1878 37),Z5785,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2650,(R Z6942 u70 70),Z2650,Z2650⟩,⟨Z3245,(R Z7362 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3418,(R Z7520 u82 82),(R u8 Z369 8)⟩,⟨(R (R Z1354 u74 74) u82 82),Z5320,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u44 Z2224 44),Z6112,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2802,(R Z7049 u74 74),Z2802,Z2802⟩⟩,⟨⟨Z690,Z3665,Z7683,Z690⟩,⟨Z1512,Z5462,Z1512,Z1512⟩,⟨Z2372,(R (R Z6370 u82 82) u104 104),Z2372,Z2372⟩,⟨(R Z2908 u104 104),(R Z7135 u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u1 Z840 1),Z3868,(R Z7810 u104 104),(R u1 Z840 1)⟩,⟨Z1650,Z5651,Z1650,Z1650⟩,⟨(R u57 Z2499 57),(R Z6886 u70 70),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u57 Z3112 57),(R Z7247 u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z1155,Z5077,Z1155,Z1155⟩,⟨(R u37 Z1908 37),Z5826,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2668,(R (R Z6972 u70 70) u98 98),Z2668,Z2668⟩,⟨Z3271,(R Z7406 u82 82),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z485 u2 2),Z3489,(R (R Z7545 u82 82) u104 104),(R Z485 u2 2)⟩,⟨(R u91 Z1383 91),Z5361,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2240 44),Z6145,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨Z2834,(R Z7068 u82 82),Z2834,Z2834⟩⟩,⟨⟨Z739,Z3727,(R Z7707 u104 104),Z739⟩,⟨Z1536,Z5490,Z1536,Z1536⟩,⟨Z2395,(R Z6462 u104 104),Z2395,Z2395⟩,⟨(R u121 Z2940 121),Z7162,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4271,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1735 u2 2),Z5728,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2560,(R (R Z6905 u70 70) u74 74),Z2560,Z2560⟩,⟨Z3173,(R Z7282 u74 74),Z3173,Z3173⟩⟩,⟨⟨(R u85 Z1187 85),Z5117,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1970 37),Z5869,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2690,(R Z6990 u70 70),Z2690,Z2690⟩,⟨Z3290,(R Z7436 u104 104),Z3290,Z3290⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),Z3317,(R Z7464 u104 104),(R u68 (R u66 Z181 66) 68)⟩,⟨Z1228,Z5165,Z1228,Z1228⟩,⟨(R (R Z2112 u73 73) u97 97),(R Z6057 u70 70),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,⟨(R u101 Z2740 101),(R (R Z7013 u70 70) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z643,Z3591,(R Z7643 u98 98),Z643⟩,⟨(R u91 Z1422 91),Z5394,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2310 101),Z6245,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2863,(R Z7092 u82 82),Z2863,Z2863⟩⟩,⟨⟨Z775,Z3787,(R (R Z7745 u98 98) u104 104),Z775⟩,⟨(R u91 Z1586 91),Z5583,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2437,(R Z6556 u98 98),Z2437,Z2437⟩,⟨(R u121 Z2978 121),(R (R Z7192 u74 74) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z1033,Z4941,Z1033,Z1033⟩,⟨Z1824,Z5761,Z1824,Z1824⟩,⟨Z2626,(R Z6928 u70 70),Z2626,Z2626⟩,⟨Z3204,Z7341,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z3385,(R (R Z7504 u82 82) u104 104),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5238,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,(R Z6086 u70 70),Z2170,Z2170⟩,⟨Z2778,(R Z7035 u70 70),Z2778,Z2778⟩⟩,⟨⟨Z678,Z3635,(R Z7664 u104 104),Z678⟩,⟨(R u85 Z1487 85),Z5434,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2353,(R Z6317 u104 104),Z2353,Z2353⟩,⟨Z2879,Z7122,Z2879,Z2879⟩⟩,⟨⟨Z813,Z3830,Z7788,Z813⟩,⟨Z1632,Z5621,Z1632,Z1632⟩,⟨(R u44 Z2453 44),(R Z6618 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R u44 Z3072 44),(R Z7229 u74 74),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z1110,Z5021,Z1110,Z1110⟩,⟨(R u37 Z1885 37),Z5798,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2656,(R (R Z6947 u70 70) u82 82),Z2656,Z2656⟩,⟨Z3257,(R Z7374 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u8 (R Z379 u4 4) 8),Z3443,(R (R Z7527 u82 82) u98 98),(R u8 (R Z379 u4 4) 8)⟩,⟨(R u27 Z1362 27),Z5326,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u44 Z2228 44),Z6122,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨Z2806,Z7053,Z2806,Z2806⟩⟩,⟨⟨Z701,Z3689,(R (R Z7689 u98 98) u104 104),Z701⟩,⟨Z1516,Z5467,Z1516,Z1516⟩,⟨Z2377,(R Z6388 u82 82),Z2377,Z2377⟩,⟨(R u57 Z2915 57),Z7143,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z888,Z3876,(R Z7814 u104 104),Z888⟩,⟨Z1654,Z5674,Z1654,Z1654⟩,⟨(R u121 Z2525 121),(R (R Z6891 u70 70) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3138 121),(R (R Z7254 u74 74) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z1170 u21 21),Z5084,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1912 37),Z5843,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2674,(R Z6977 u70 70),Z2674,Z2674⟩,⟨Z3275,Z7423,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u91 Z548 91),Z3509,(R Z7556 u82 82),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),Z5366,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2244 44),Z6153,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2840,Z7073,Z2840,Z2840⟩⟩,⟨⟨Z752,Z3743,(R Z7711 u104 104),Z752⟩,⟨Z1547,Z5495,Z1547,Z1547⟩,⟨Z2406,Z6473,Z2406,Z2406⟩,⟨(R u121 Z2944 121),Z7167,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z967 91),Z4341,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,Z5737,Z1773,Z1773⟩,⟨Z2578,(R (R (R Z6909 u70 70) u74 74) u104 104),Z2578,Z2578⟩,⟨Z3180,(R Z7292 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z1193,Z5125,Z1193,Z1193⟩,⟨(R u37 Z1974 37),Z5907,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2695,(R (R Z6995 u70 70) u98 98),Z2695,Z2695⟩,⟨Z3295,Z7442,Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3304,(R Z7448 u98 98),(R u1 Z9 1)⟩,⟨(R u8 Z1207 8),Z5144,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1999 101),(R (R Z6034 u70 70) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2700,(R (R Z7000 u70 70) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u44 Z578 44),Z3539,(R Z7562 u82 82),(R u44 Z578 44)⟩,⟨(R u27 Z1395 27),Z5376,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),Z6162,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2852,Z7079,Z2852,Z2852⟩⟩,⟨⟨Z758,Z3750,Z7729,Z758⟩,⟨(R u27 Z1554 27),Z5507,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,(R Z6502 u104 104),Z2418,Z2418⟩,⟨(R u57 Z2950 57),Z7172,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z990,Z4565,Z990,Z990⟩,⟨Z1799,Z5748,Z1799,Z1799⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z6915 u70 70) u74 74),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3187,(R Z7299 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3339,Z7477,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1236,Z5179,Z1236,Z1236⟩,⟨(R u44 Z2128 44),(R (R Z6063 u70 70) u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2754,(R Z7024 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3604,(R Z7649 u98 98),(R (R Z666 u69 69) u73 73)⟩,⟨(R u91 Z1427 91),Z5404,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),(R Z6261 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2868,Z7109,Z2868,Z2868⟩⟩,⟨⟨Z787,Z3809,(R Z7760 u98 98),Z787⟩,⟨(R u91 Z1597 91),Z5601,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u44 Z2442 44),(R Z6569 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z2998,(R Z7199 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u85 Z1083 85),Z4959,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u44 Z1835 44),Z5770,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2641,(R Z6934 u70 70),Z2641,Z2641⟩,⟨Z3209,Z7349,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3394,(R Z7510 u82 82),(R u8 Z356 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5297,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2196,(R Z6094 u70 70),Z2196,Z2196⟩,⟨Z2791,(R Z7041 u74 74),Z2791,Z2791⟩⟩,⟨⟨Z683,Z3644,Z7675,Z683⟩,⟨Z1503,Z5441,Z1503,Z1503⟩,⟨Z2361,(R Z6353 u82 82),Z2361,Z2361⟩,⟨Z2892,Z7127,Z2892,Z2892⟩⟩,⟨⟨(R Z824 u72 72),Z3841,(R Z7803 u104 104),(R Z824 u72 72)⟩,⟨Z1642,Z5634,Z1642,Z1642⟩,⟨Z2471,(R Z6625 u104 104),Z2471,Z2471⟩,⟨Z3100,(R Z7235 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z1115,Z5033,Z1115,Z1115⟩,⟨(R u101 Z1895 101),Z5806,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2661,(R (R Z6953 u70 70) u82 82),Z2661,Z2661⟩,⟨Z3263,Z7385,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z462,Z3452,(R Z7535 u82 82),Z462⟩,⟨(R u27 Z1369 27),Z5346,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u44 Z2233 44),(R Z6130 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2817,(R Z7060 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3696,(R Z7696 u98 98),(R (R Z723 u70 70) u74 74)⟩,⟨Z1524,Z5475,Z1524,Z1524⟩,⟨Z2382,Z6450,Z2382,Z2382⟩,⟨(R u121 Z2933 121),(R Z7149 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z898,Z3887,Z7840,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5704,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2551,(R Z6897 u70 70),Z2551,Z2551⟩,⟨Z3158,(R (R Z7267 u74 74) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u85 Z1178 85),Z5090,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z5851,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨Z2680,(R (R Z6982 u70 70) u98 98),Z2680,Z2680⟩,⟨Z3281,Z7429,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3310,(R Z7452 u98 98),(R u1 Z16 1)⟩,⟨(R u8 Z1215 8),Z5154,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2030 8),(R Z6042 u70 70),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u37 Z2712 37),(R Z7005 u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3564,(R Z7635 u104 104),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1399 27),Z5383,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2287 37),(R Z6186 u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2856,(R Z7084 u82 82),Z2856,Z2856⟩⟩,⟨⟨Z764,Z3755,(R Z7736 u98 98),Z764⟩,⟨(R u27 Z1565 27),Z5545,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2429,(R Z6536 u98 98),Z2429,Z2429⟩,⟨(R u57 Z2954 57),(R (R Z7178 u74 74) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z1004,Z4719,Z1004,Z1004⟩,⟨(R (R Z1815 u67 67) u97 97),Z5752,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2600,(R Z6920 u70 70),Z2600,Z2600⟩,⟨Z3196,Z7332,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3373,Z7482,(R Z272 u2 2)⟩,⟨(R Z1248 u72 72),Z5190,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2135,(R (R Z6070 u70 70) u104 104),Z2135,Z2135⟩,⟨Z2762,(R Z7028 u70 70),Z2762,Z2762⟩⟩,⟨⟨Z671,Z3616,Z7654,Z671⟩,⟨Z1447,Z5414,Z1447,Z1447⟩,⟨Z2335,Z6301,Z2335,Z2335⟩,⟨Z2872,Z7114,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z797 8),Z3814,(R Z7766 u98 98),(R u8 Z797 8)⟩,⟨Z1621,Z5610,Z1621,Z1621⟩,⟨(R u44 Z2446 44),(R Z6606 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7207 u74 74) u82 82) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4987,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u37 Z1873 37),Z5776,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2646,(R (R Z6938 u70 70) u104 104),Z2646,Z2646⟩,⟨Z3231,(R (R Z7354 u98 98) u104 104),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3413,(R Z7517 u82 82),(R u8 Z363 8)⟩,⟨Z1327,Z5314,Z1327,Z1327⟩,⟨(R Z2219 u108 108),(R Z6104 u74 74),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2795,(R (R Z7045 u74 74) u104 104),Z2795,Z2795⟩⟩,⟨⟨Z687,Z3653,Z7679,Z687⟩,⟨Z1507,Z5455,Z1507,Z1507⟩,⟨Z2367,(R (R Z6364 u82 82) u98 98),Z2367,Z2367⟩,⟨Z2900,(R Z7132 u98 98),Z2900,Z2900⟩⟩,⟨⟨(R Z828 u72 72),Z3860,(R Z7807 u104 104),(R Z828 u72 72)⟩,⟨Z1647,Z5641,Z1647,Z1647⟩,⟨(R Z2485 u104 104),Z6712,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u57 Z3106 57),(R (R Z7240 u74 74) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z1136,Z5055,Z1136,Z1136⟩,⟨Z1905,Z5818,Z1905,Z1905⟩,⟨Z2665,(R (R Z6957 u70 70) u82 82),Z2665,Z2665⟩,⟨Z3268,(R Z7400 u82 82),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z481 u2 2),Z3472,(R (R Z7542 u82 82) u104 104),(R Z481 u2 2)⟩,⟨(R u91 Z1379 91),Z5352,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2237 44),(R Z6138 u104 104),(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨Z2829,Z7065,Z2829,Z2829⟩⟩,⟨⟨Z733,Z3718,Z7703,Z733⟩,⟨Z1529,Z5484,Z1529,Z1529⟩,⟨Z2389,Z6457,Z2389,Z2389⟩,⟨(R u121 Z2937 121),Z7159,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z907 u2 2),Z4239,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1726,Z5719,Z1726,Z1726⟩,⟨Z2557,(R (R Z6901 u70 70) u74 74),Z2557,Z2557⟩,⟨Z3169,(R (R Z7271 u74 74) u104 104),Z3169,Z3169⟩⟩,⟨⟨Z1183,Z5100,Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z5858,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2686,(R Z6987 u70 70),Z2686,Z2686⟩,⟨Z3285,Z7433,Z3285,Z3285⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3314,Z7459,(R u1 Z103 1)⟩,⟨(R u8 Z1220 8),Z5161,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2093 121),(R Z6054 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2732 101),(R (R Z7010 u70 70) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z639,Z3575,Z7640,Z639⟩,⟨(R u27 Z1403 27),Z5389,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2296 37),(R (R Z6202 u74 74) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2860,(R Z7089 u82 82),Z2860,Z2860⟩⟩,⟨⟨Z772,Z3765,(R (R Z7742 u98 98) u104 104),Z772⟩,⟨(R u91 Z1580 91),Z5575,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2433,(R (R Z6540 u98 98) u104 104),Z2433,Z2433⟩,⟨(R u121 Z2975 121),(R (R Z7188 u74 74) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z1022,Z4921,Z1022,Z1022⟩,⟨(R u44 Z1820 44),Z5756,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2620,(R (R Z6924 u70 70) u104 104),Z2620,Z2620⟩,⟨Z3200,Z7338,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z326,Z3380,Z7488,Z326⟩,⟨(R Z1252 u72 72),Z5214,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z6080 u70 70),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2775,(R Z7032 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z675,Z3620,(R Z7661 u104 104),Z675⟩,⟨(R u85 Z1475 85),Z5431,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2350,(R Z6311 u98 98),Z2350,Z2350⟩,⟨Z2876,(R Z7118 u98 98),Z2876,Z2876⟩⟩,⟨⟨Z807,Z3820,(R Z7773 u104 104),Z807⟩,⟨Z1629,Z5615,Z1629,Z1629⟩,⟨Z2450,(R Z6613 u104 104),Z2450,Z2450⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7214 u74 74) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z1107,Z5013,Z1107,Z1107⟩,⟨(R u37 Z1879 37),Z5789,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2651,(R Z6943 u70 70),Z2651,Z2651⟩,⟨Z3246,(R Z7371 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3420,(R Z7521 u82 82),(R u8 Z373 8)⟩,⟨(R Z1355 u82 82),Z5321,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2225 44),(R Z6113 u82 82),(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨Z2803,(R Z7050 u74 74),Z2803,Z2803⟩⟩,⟨⟨Z691,Z3666,Z7685,Z691⟩,⟨Z1513,Z5463,Z1513,Z1513⟩,⟨Z2373,(R (R Z6371 u82 82) u104 104),Z2373,Z2373⟩,⟨(R Z2909 u104 104),(R Z7136 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z852 u21 21),Z3873,(R Z7811 u104 104),(R Z852 u21 21)⟩,⟨Z1651,Z5656,Z1651,Z1651⟩,⟨Z2511,(R (R Z6887 u70 70) u82 82),Z2511,Z2511⟩,⟨(R u57 Z3118 57),(R (R Z7248 u74 74) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z1157,Z5078,Z1157,Z1157⟩,⟨(R u37 Z1909 37),Z5834,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2670,(R Z6973 u70 70),Z2670,Z2670⟩,⟨Z3272,(R Z7407 u82 82),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u27 Z518 27),Z3491,(R Z7553 u82 82),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),Z5362,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2241 44),Z6146,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨Z2836,Z7070,Z2836,Z2836⟩⟩,⟨⟨Z740,Z3729,(R Z7708 u104 104),Z740⟩,⟨Z1538,Z5491,Z1538,Z1538⟩,⟨Z2401,(R Z6464 u104 104),Z2401,Z2401⟩,⟨(R u121 Z2941 121),Z7163,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4279,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1736 u2 2),Z5734,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2561,(R (R Z6906 u70 70) u74 74),Z2561,Z2561⟩,⟨Z3174,(R Z7288 u74 74),Z3174,Z3174⟩⟩,⟨⟨(R u85 Z1188 85),Z5118,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1971 37),Z5870,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2691,(R Z6991 u70 70),Z2691,Z2691⟩,⟨Z3291,Z7438,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),Z3319,(R Z7465 u104 104),(R u68 (R u66 Z182 66) 68)⟩,⟨Z1229,Z5171,Z1229,Z1229⟩,⟨Z2117,(R Z6058 u70 70),Z2117,Z2117⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7014 u70 70) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z644,Z3593,(R (R Z7644 u98 98) u104 104),Z644⟩,⟨(R u91 Z1423 91),Z5400,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),Z6246,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2864,(R Z7093 u82 82),Z2864,Z2864⟩⟩,⟨⟨Z776,Z3794,(R (R Z7746 u98 98) u104 104),Z776⟩,⟨(R u91 Z1590 91),Z5588,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2438,(R Z6558 u98 98),Z2438,Z2438⟩,⟨(R u121 Z2979 121),(R Z7193 u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z1034 68),Z4942,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u44 Z1826 44),Z5762,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2627,(R Z6929 u70 70),Z2627,Z2627⟩,⟨Z3205,Z7342,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z3386,(R Z7506 u82 82),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5243,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2171 44),(R Z6088 u70 70),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2779,(R Z7036 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z679,Z3637,(R Z7665 u104 104),Z679⟩,⟨(R u85 Z1493 85),Z5436,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2354,(R Z6318 u104 104),Z2354,Z2354⟩,⟨Z2886,Z7123,Z2886,Z2886⟩⟩,⟨⟨Z815,Z3833,Z7789,Z815⟩,⟨Z1634,Z5624,Z1634,Z1634⟩,⟨(R u44 Z2454 44),(R Z6620 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3074,(R (R Z7230 u74 74) u104 104),Z3074,Z3074⟩⟩,⟨⟨Z1111,Z5022,Z1111,Z1111⟩,⟨(R u37 Z1888 37),Z5799,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2657,(R (R Z6948 u70 70) u82 82),Z2657,Z2657⟩,⟨Z3258,(R Z7375 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3445,(R (R Z7528 u82 82) u98 98),(R u1 Z408 1)⟩,⟨(R u27 Z1363 27),Z5340,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2229 44),Z6124,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2807,(R Z7054 u82 82),Z2807,Z2807⟩⟩,⟨⟨Z707,Z3690,(R Z7691 u98 98),Z707⟩,⟨Z1517,Z5468,Z1517,Z1517⟩,⟨Z2378,(R Z6390 u82 82),Z2378,Z2378⟩,⟨(R u57 Z2929 57),Z7144,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z890,Z3877,(R Z7815 u104 104),Z890⟩,⟨Z1655,Z5689,Z1655,Z1655⟩,⟨(R (R Z2537 u81 81) u97 97),(R Z6892 u70 70),(R (R Z2537 u81 81) u97 97),(R (R Z2537 u81 81) u97 97)⟩,⟨(R u121 Z3142 121),(R (R Z7255 u74 74) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z1172 u21 21),Z5085,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1913 37),Z5847,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2675,(R Z6978 u70 70),Z2675,Z2675⟩,⟨Z3277,(R Z7424 u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u91 Z557 91),Z3510,(R Z7557 u82 82),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z5368,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2245 44),Z6154,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2841,(R Z7074 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z753,Z3745,Z7719,Z753⟩,⟨Z1548,Z5496,Z1548,Z1548⟩,⟨Z2407,Z6474,Z2407,Z2407⟩,⟨(R u121 Z2945 121),Z7168,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z971 91),Z4355,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1786,Z5739,Z1786,Z1786⟩,⟨(R Z2589 u82 82),(R (R Z6911 u70 70) u74 74),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3181,(R Z7293 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z1194,Z5126,Z1194,Z1194⟩,⟨(R u101 Z1995 101),(R Z6029 u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2696,(R (R Z6996 u70 70) u98 98),Z2696,Z2696⟩,⟨Z3298,Z7443,Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3305,(R Z7449 u98 98),(R u1 Z10 1)⟩,⟨(R u8 Z1209 8),Z5148,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2000 101),(R (R Z6036 u70 70) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u37 Z2703 37),(R (R Z7001 u70 70) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z586 u4 4),Z3542,(R Z7563 u82 82),(R Z586 u4 4)⟩,⟨(R u27 Z1396 27),Z5378,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2281 37),Z6164,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2853,Z7080,Z2853,Z2853⟩⟩,⟨⟨Z759,Z3752,Z7731,Z759⟩,⟨(R u27 Z1558 27),Z5508,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2420,(R Z6503 u104 104),Z2420,Z2420⟩,⟨(R u57 Z2951 57),(R (R Z7174 u74 74) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z993,Z4597,Z993,Z993⟩,⟨(R Z1812 u97 97),Z5749,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2594,(R (R Z6916 u70 70) u74 74),Z2594,Z2594⟩,⟨Z3192,(R (R Z7312 u82 82) u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3341,Z7478,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1238,Z5187,Z1238,Z1238⟩,⟨(R u44 Z2130 44),(R (R Z6064 u70 70) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2755,(R Z7025 u70 70),Z2755,Z2755⟩⟩,⟨⟨(R Z668 u69 69),Z3613,(R Z7650 u98 98),(R Z668 u69 69)⟩,⟨(R u91 Z1429 91),Z5405,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),(R Z6262 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2869,(R Z7110 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z788 8),Z3810,(R Z7761 u98 98),(R u8 Z788 8)⟩,⟨(R u91 Z1598 91),Z5602,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2443,(R Z6570 u104 104),Z2443,Z2443⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7200 u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4960,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1841 u4 4),Z5771,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨Z2642,(R Z6935 u70 70),Z2642,Z2642⟩,⟨Z3210,Z7350,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3395,(R (R Z7512 u82 82) u98 98),(R u8 Z357 8)⟩,⟨Z1307,Z5301,Z1307,Z1307⟩,⟨Z2207,(R Z6096 u70 70),Z2207,Z2207⟩,⟨Z2792,(R Z7042 u74 74),Z2792,Z2792⟩⟩,⟨⟨Z684,Z3645,Z7676,Z684⟩,⟨Z1504,Z5442,Z1504,Z1504⟩,⟨Z2362,(R Z6354 u82 82),Z2362,Z2362⟩,⟨Z2894,(R Z7128 u98 98),Z2894,Z2894⟩⟩,⟨⟨(R Z825 u72 72),Z3854,(R Z7804 u104 104),(R Z825 u72 72)⟩,⟨Z1643,Z5636,Z1643,Z1643⟩,⟨Z2477,(R Z6626 u104 104),Z2477,Z2477⟩,⟨(R Z3101 u108 108),(R Z7236 u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u85 Z1123 85),Z5035,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1896 101),Z5811,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2662,(R (R Z6954 u70 70) u82 82),Z2662,Z2662⟩,⟨Z3264,Z7394,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z471,Z3454,(R Z7536 u82 82),Z471⟩,⟨(R u27 Z1372 27),Z5349,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u44 Z2234 44),(R Z6131 u98 98),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨Z2819,Z7062,Z2819,Z2819⟩⟩,⟨⟨Z724,Z3697,(R Z7697 u104 104),Z724⟩,⟨Z1525,Z5477,Z1525,Z1525⟩,⟨Z2383,Z6452,Z2383,Z2383⟩,⟨(R u121 Z2934 121),(R Z7150 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z901,Z3888,Z7846,Z901⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5710,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2552,(R Z6898 u70 70),Z2552,Z2552⟩,⟨Z3162,(R (R Z7268 u74 74) u104 104),Z3162,Z3162⟩⟩,⟨⟨Z1180,Z5093,Z1180,Z1180⟩,⟨Z1958,Z5852,Z1958,Z1958⟩,⟨Z2681,(R Z6983 u70 70),Z2681,Z2681⟩,⟨Z3282,Z7430,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3311,(R Z7453 u104 104),(R (R u1 Z18 1) u2 2)⟩,⟨Z1216,Z5155,Z1216,Z1216⟩,⟨(R u8 Z2031 8),(R Z6044 u70 70),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u37 Z2714 37),(R Z7006 u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z618,Z3568,Z7637,Z618⟩,⟨(R u27 Z1400 27),Z5384,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2290 37),(R (R Z6194 u74 74) u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2857,(R (R Z7085 u82 82) u98 98),Z2857,Z2857⟩⟩,⟨⟨Z765,Z3756,(R Z7737 u98 98),Z765⟩,⟨(R u27 Z1566 27),Z5547,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2430,(R (R Z6537 u98 98) u104 104),Z2430,Z2430⟩,⟨(R u57 Z2956 57),(R (R Z7180 u74 74) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z1013 u4 4),Z4911,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5753,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2601,(R Z6921 u70 70),Z2601,Z2601⟩,⟨Z3197,(R Z7333 u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z300,Z3375,Z7483,Z300⟩,⟨Z1249,Z5191,Z1249,Z1249⟩,⟨Z2137,(R (R Z6071 u70 70) u104 104),Z2137,Z2137⟩,⟨Z2764,(R Z7029 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z672,Z3617,Z7655,Z672⟩,⟨(R Z1469 u21 21),Z5415,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2339,Z6302,Z2339,Z2339⟩,⟨Z2873,Z7115,Z2873,Z2873⟩⟩,⟨⟨Z800,Z3816,(R Z7770 u104 104),Z800⟩,⟨Z1622,Z5611,Z1622,Z1622⟩,⟨(R u44 Z2447 44),(R Z6608 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7210 u74 74) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4998,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 Z1875 37),Z5777,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2647,(R Z6940 u70 70),Z2647,Z2647⟩,⟨Z3234,(R Z7359 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3415,(R Z7518 u82 82),(R u8 Z367 8)⟩,⟨Z1330,Z5315,Z1330,Z1330⟩,⟨(R Z2220 u108 108),Z6109,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2800,(R Z7047 u74 74),Z2800,Z2800⟩⟩,⟨⟨Z688,Z3661,Z7680,Z688⟩,⟨Z1510,Z5458,Z1510,Z1510⟩,⟨Z2368,(R Z6368 u82 82),Z2368,Z2368⟩,⟨Z2903,(R Z7133 u98 98),Z2903,Z2903⟩⟩,⟨⟨(R Z829 u72 72),Z3861,(R Z7808 u104 104),(R Z829 u72 72)⟩,⟨Z1648,Z5648,Z1648,Z1648⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6884 u70 70) u74 74),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u57 Z3110 57),(R Z7242 u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5075,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u37 Z1906 37),Z5819,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2666,(R (R Z6958 u70 70) u82 82),Z2666,Z2666⟩,⟨Z3269,(R (R Z7401 u82 82) u98 98),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z483 u2 2),Z3483,(R (R Z7543 u82 82) u104 104),(R Z483 u2 2)⟩,⟨(R u91 Z1380 91),Z5356,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2238 44),(R Z6139 u104 104),(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨Z2830,Z7066,Z2830,Z2830⟩⟩,⟨⟨Z737,Z3719,Z7704,Z737⟩,⟨Z1530,Z5487,Z1530,Z1530⟩,⟨Z2392,Z6458,Z2392,Z2392⟩,⟨(R u121 Z2938 121),Z7160,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z908 u2 2),Z4261,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1733,Z5721,Z1733,Z1733⟩,⟨Z2558,(R (R Z6902 u70 70) u74 74),Z2558,Z2558⟩,⟨Z3170,(R Z7280 u74 74),Z3170,Z3170⟩⟩,⟨⟨Z1184,Z5101,Z1184,Z1184⟩,⟨(R u37 Z1962 37),Z5859,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2687,(R Z6988 u70 70),Z2687,Z2687⟩,⟨Z3288,(R Z7434 u98 98),Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3315,(R Z7462 u104 104),(R u1 Z104 1)⟩,⟨(R u8 Z1221 8),Z5162,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2096 121),(R Z6055 u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7011 u70 70) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z640,Z3579,Z7641,Z640⟩,⟨(R u27 Z1404 27),Z5390,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2304 101),(R (R Z6204 u74 74) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2861,(R Z7090 u82 82),Z2861,Z2861⟩⟩,⟨⟨Z773,Z3776,(R (R Z7743 u98 98) u104 104),Z773⟩,⟨(R u91 Z1584 91),Z5581,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2435,(R Z6550 u98 98),Z2435,Z2435⟩,⟨(R u121 Z2976 121),(R Z7190 u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z1025 68),Z4939,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1821,Z5757,Z1821,Z1821⟩,⟨Z2621,(R Z6926 u70 70),Z2621,Z2621⟩,⟨Z3201,Z7339,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z346,Z3382,(R Z7501 u82 82),Z346⟩,⟨(R Z1253 u72 72),Z5215,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z6082 u70 70),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2776,(R Z7033 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z676,Z3632,(R Z7662 u104 104),Z676⟩,⟨Z1476,Z5432,Z1476,Z1476⟩,⟨Z2351,(R Z6312 u98 98),Z2351,Z2351⟩,⟨Z2877,Z7119,Z2877,Z2877⟩⟩,⟨⟨Z809,Z3823,(R Z7774 u104 104),Z809⟩,⟨Z1630,Z5616,Z1630,Z1630⟩,⟨Z2451,(R Z6614 u104 104),Z2451,Z2451⟩,⟨Z3052,(R Z7227 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z1108,Z5014,Z1108,Z1108⟩,⟨(R u37 Z1880 37),Z5793,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2654,(R Z6944 u70 70),Z2654,Z2654⟩,⟨Z3247,(R Z7372 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z3433,(R (R (R Z7523 u82 82) u98 98) u104 104),(R u8 (R Z374 u4 4) 8)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5324,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u44 Z2226 44),(R Z6114 u82 82),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2804,(R Z7051 u74 74),Z2804,Z2804⟩⟩,⟨⟨Z697,Z3668,Z7686,Z697⟩,⟨Z1514,Z5464,Z1514,Z1514⟩,⟨Z2374,(R (R Z6372 u82 82) u104 104),Z2374,Z2374⟩,⟨(R Z2910 u104 104),(R Z7137 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z884,Z3874,(R Z7812 u104 104),Z884⟩,⟨Z1652,Z5659,Z1652,Z1652⟩,⟨(R u121 Z2516 121),(R Z6889 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u57 Z3123 57),(R (R (R Z7249 u74 74) u98 98) u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z1158,Z5079,Z1158,Z1158⟩,⟨(R u37 Z1910 37),Z5839,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2672,(R (R Z6974 u70 70) u104 104),Z2672,Z2672⟩,⟨Z3273,(R Z7408 u82 82),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u27 Z531 27),Z3493,(R Z7554 u82 82),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z5363,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2242 44),Z6148,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2837,Z7071,Z2837,Z2837⟩⟩,⟨⟨Z749,Z3732,(R Z7709 u104 104),Z749⟩,⟨Z1540,Z5493,Z1540,Z1540⟩,⟨Z2403,Z6469,Z2403,Z2403⟩,⟨(R u121 Z2942 121),Z7165,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z951 27),Z4301,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1737 u2 2),Z5735,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2562,(R (R (R Z6907 u70 70) u74 74) u98 98),Z2562,Z2562⟩,⟨Z3175,(R Z7289 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u85 Z1189 85),Z5119,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1972 37),Z5871,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2692,(R (R Z6992 u70 70) u98 98),Z2692,Z2692⟩,⟨Z3292,Z7440,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),Z3323,(R Z7466 u104 104),(R u68 (R u66 Z183 66) 68)⟩,⟨Z1231,Z5174,Z1231,Z1231⟩,⟨(R u44 Z2119 44),(R Z6059 u70 70),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7015 u70 70) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z647,Z3596,(R Z7646 u98 98),Z647⟩,⟨(R u91 Z1424 91),Z5401,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),Z6248,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2865,(R Z7094 u82 82),Z2865,Z2865⟩⟩,⟨⟨Z777,Z3795,(R (R Z7747 u98 98) u104 104),Z777⟩,⟨(R u91 Z1591 91),Z5591,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2439,(R Z6560 u98 98),Z2439,Z2439⟩,⟨(R u121 Z2980 121),(R (R Z7194 u74 74) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z1035 68),Z4943,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z1829 44),Z5764,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2630,(R Z6930 u70 70),Z2630,Z2630⟩,⟨Z3206,(R Z7343 u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3388,(R Z7507 u82 82),(R (R Z350 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5264,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2172 44),(R Z6090 u70 70),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2780,(R Z7037 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z680,Z3639,(R Z7666 u104 104),Z680⟩,⟨Z1496,Z5437,Z1496,Z1496⟩,⟨Z2355,(R Z6319 u104 104),Z2355,Z2355⟩,⟨Z2887,Z7124,Z2887,Z2887⟩⟩,⟨⟨Z816,Z3835,Z7791,Z816⟩,⟨Z1635,Z5625,Z1635,Z1635⟩,⟨Z2455,(R Z6621 u104 104),Z2455,Z2455⟩,⟨Z3089,(R Z7232 u74 74),Z3089,Z3089⟩⟩,⟨⟨Z1112,Z5026,Z1112,Z1112⟩,⟨(R u101 Z1889 101),Z5801,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2658,(R (R (R Z6949 u70 70) u82 82) u98 98),Z2658,Z2658⟩,⟨Z3259,(R Z7376 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3446,(R (R Z7529 u82 82) u98 98),(R u1 Z411 1)⟩,⟨(R u27 Z1365 27),Z5341,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2230 44),Z6125,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2808,Z7056,Z2808,Z2808⟩⟩,⟨⟨Z713,Z3691,(R Z7692 u98 98),Z713⟩,⟨Z1518,Z5469,Z1518,Z1518⟩,⟨Z2379,(R Z6396 u82 82),Z2379,Z2379⟩,⟨(R u121 Z2930 121),(R Z7146 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z892,Z3879,(R Z7816 u104 104),Z892⟩,⟨Z1656,Z5691,Z1656,Z1656⟩,⟨Z2541,(R (R Z6893 u70 70) u104 104),Z2541,Z2541⟩,⟨(R u121 Z3143 121),(R (R Z7256 u74 74) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 Z1175 85),Z5086,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1914 37),Z5848,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2676,(R Z6979 u70 70),Z2676,Z2676⟩,⟨Z3278,Z7425,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z3512,(R Z7558 u82 82),(R (R Z560 u67 67) u73 73)⟩,⟨(R u91 Z1392 91),Z5370,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2248 44),Z6156,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2845,Z7076,Z2845,Z2845⟩⟩,⟨⟨Z754,Z3746,Z7720,Z754⟩,⟨Z1549,Z5503,Z1549,Z1549⟩,⟨Z2409,Z6482,Z2409,Z2409⟩,⟨Z2946,Z7169,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z980 91),Z4431,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1787,Z5741,Z1787,Z1787⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z6912 u70 70) u74 74),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3182,Z7295,Z3182,Z3182⟩⟩,⟨⟨Z1199,Z5128,Z1199,Z1199⟩,⟨(R u101 Z1996 101),(R Z6030 u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2697,(R (R Z6997 u70 70) u98 98),Z2697,Z2697⟩,⟨Z3299,(R Z7444 u98 98),Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3307,(R Z7450 u98 98),(R u1 Z11 1)⟩,⟨(R u8 Z1211 8),Z5150,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2009 u104 104),(R Z6038 u70 70),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u37 Z2706 37),(R Z7003 u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u68 Z596 68),Z3546,(R Z7633 u98 98),(R u68 Z596 68)⟩,⟨(R u27 Z1397 27),Z5379,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2284 37),Z6165,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2854,Z7081,Z2854,Z2854⟩⟩,⟨⟨Z760,Z3753,Z7732,Z760⟩,⟨(R u27 Z1559 27),Z5533,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2421,(R Z6504 u104 104),Z2421,Z2421⟩,⟨(R u57 Z2952 57),(R Z7176 u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z1000,Z4605,Z1000,Z1000⟩,⟨(R (R Z1813 u67 67) u97 97),Z5750,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2595,(R Z6917 u70 70),Z2595,Z2595⟩,⟨Z3194,(R Z7314 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3347,Z7480,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1240,Z5188,Z1240,Z1240⟩,⟨(R u44 Z2132 44),(R Z6066 u70 70),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2758,(R Z7026 u70 70),Z2758,Z2758⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3614,(R Z7651 u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨(R u91 Z1430 91),Z5409,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2329,(R Z6264 u104 104),Z2329,Z2329⟩,⟨Z2870,Z7112,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z792 8),Z3811,(R Z7762 u98 98),(R u8 Z792 8)⟩,⟨Z1606,Z5604,Z1606,Z1606⟩,⟨Z2444,(R Z6572 u104 104),Z2444,Z2444⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7203 u74 74) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4962,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u68 Z1854 68),Z5772,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2644,(R (R Z6936 u70 70) u98 98),Z2644,Z2644⟩,⟨Z3211,Z7352,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3397,(R (R Z7514 u82 82) u104 104),(R u8 Z361 8)⟩,⟨Z1318,Z5303,Z1318,Z1318⟩,⟨Z2214,(R Z6100 u70 70),Z2214,Z2214⟩,⟨Z2793,(R (R Z7043 u74 74) u98 98),Z2793,Z2793⟩⟩,⟨⟨Z685,Z3647,Z7677,Z685⟩,⟨Z1505,Z5443,Z1505,Z1505⟩,⟨Z2365,(R Z6358 u82 82),Z2365,Z2365⟩,⟨Z2896,(R (R Z7129 u98 98) u104 104),Z2896,Z2896⟩⟩,⟨⟨Z826,Z3858,(R Z7805 u104 104),Z826⟩,⟨Z1644,Z5637,Z1644,Z1644⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6628 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3102 u108 108),(R Z7237 u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u85 Z1125 85),Z5039,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1901 101),Z5812,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2663,(R (R Z6955 u70 70) u82 82),Z2663,Z2663⟩,⟨Z3265,Z7397,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z475,Z3465,(R (R Z7540 u82 82) u104 104),Z475⟩,⟨(R u27 Z1377 27),Z5350,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2235 44),(R Z6132 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2823,Z7063,Z2823,Z2823⟩⟩,⟨⟨Z726,Z3699,Z7700,Z726⟩,⟨Z1526,Z5478,Z1526,Z1526⟩,⟨Z2385,(R Z6454 u98 98),Z2385,Z2385⟩,⟨(R u121 Z2935 121),(R Z7151 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z904 u2 2),Z3890,Z7848,(R Z904 u2 2)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5711,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2553,(R Z6899 u70 70),Z2553,Z2553⟩,⟨Z3166,(R (R Z7269 u74 74) u104 104),Z3166,Z3166⟩⟩,⟨⟨Z1181,Z5096,Z1181,Z1181⟩,⟨(R u37 Z1959 37),Z5854,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2684,(R (R Z6984 u70 70) u104 104),Z2684,Z2684⟩,⟨Z3283,Z7431,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3312,Z7456,(R u1 Z100 1)⟩,⟨(R u8 Z1217 8),Z5158,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2032,(R (R Z6046 u70 70) u82 82),Z2032,Z2032⟩,⟨(R Z2722 u21 21),(R Z7007 u70 70),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z622,Z3572,Z7638,Z622⟩,⟨(R u27 Z1401 27),Z5385,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),(R (R Z6196 u74 74) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2858,(R Z7086 u82 82),Z2858,Z2858⟩⟩,⟨⟨Z768,Z3757,(R Z7738 u98 98),Z768⟩,⟨(R u27 Z1571 27),Z5555,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2431,(R (R Z6538 u98 98) u104 104),Z2431,Z2431⟩,⟨(R u121 Z2973 121),(R Z7182 u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z1014 u4 4),Z4912,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1818,Z5754,Z1818,Z1818⟩,⟨Z2606,(R (R Z6922 u70 70) u98 98),Z2606,Z2606⟩,⟨Z3198,(R Z7335 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3376,Z7484,(R u8 Z305 8)⟩,⟨(R Z1250 u72 72),Z5192,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6072 u70 70) u104 104),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2771,(R Z7030 u70 70),Z2771,Z2771⟩⟩,⟨⟨Z673,Z3618,Z7656,Z673⟩,⟨Z1470,Z5416,Z1470,Z1470⟩,⟨Z2341,(R Z6309 u98 98),Z2341,Z2341⟩,⟨Z2874,Z7116,Z2874,Z2874⟩⟩,⟨⟨Z804,Z3817,(R Z7771 u104 104),Z804⟩,⟨Z1626,Z5612,Z1626,Z1626⟩,⟨(R u44 Z2448 44),(R Z6609 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7211 u74 74) u82 82),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z1095,Z5008,Z1095,Z1095⟩,⟨(R u37 Z1876 37),Z5783,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2649,(R Z6941 u70 70),Z2649,Z2649⟩,⟨Z3240,(R Z7360 u98 98),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3417,(R Z7519 u82 82),(R u8 Z368 8)⟩,⟨Z1331,Z5316,Z1331,Z1331⟩,⟨(R Z2221 u108 108),Z6110,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2801,(R Z7048 u74 74),Z2801,Z2801⟩⟩,⟨⟨Z689,Z3663,Z7681,Z689⟩,⟨Z1511,Z5461,Z1511,Z1511⟩,⟨Z2371,(R (R Z6369 u82 82) u104 104),Z2371,Z2371⟩,⟨(R Z2906 u104 104),(R Z7134 u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z833 1),Z3866,(R Z7809 u104 104),(R u1 Z833 1)⟩,⟨Z1649,Z5649,Z1649,Z1649⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6885 u70 70),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u57 Z3111 57),(R Z7245 u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z1148,Z5076,Z1148,Z1148⟩,⟨(R u37 Z1907 37),Z5820,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2667,(R Z6971 u70 70),Z2667,Z2667⟩,⟨Z3270,(R (R Z7403 u82 82) u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z484 u2 2),Z3488,(R (R Z7544 u82 82) u104 104),(R Z484 u2 2)⟩,⟨(R u91 Z1381 91),Z5360,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2239 44),(R Z6140 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2831,Z7067,Z2831,Z2831⟩⟩,⟨⟨Z738,Z3726,(R Z7706 u104 104),Z738⟩,⟨Z1534,Z5488,Z1534,Z1534⟩,⟨Z2394,(R Z6461 u104 104),Z2394,Z2394⟩,⟨(R u121 Z2939 121),Z7161,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z909 u2 2),Z4263,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R Z1734 u2 2),Z5723,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2559,(R (R (R Z6903 u70 70) u74 74) u82 82),Z2559,Z2559⟩,⟨Z3172,(R Z7281 u74 74),Z3172,Z3172⟩⟩,⟨⟨(R u85 Z1186 85),Z5111,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1969 37),Z5862,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2688,(R Z6989 u70 70),Z2688,Z2688⟩,⟨Z3289,Z7435,Z3289,Z3289⟩⟩⟩⟩,⟨⟨⟨⟨(R Z113 u4 4),Z3316,(R Z7463 u104 104),(R Z113 u4 4)⟩,⟨Z1223,Z5163,Z1223,Z1223⟩,⟨(R u121 Z2102 121),(R Z6056 u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2738 101),(R (R Z7012 u70 70) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z642,Z3589,Z7642,Z642⟩,⟨(R u91 Z1421 91),Z5393,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2307 101),(R Z6224 u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2862,(R Z7091 u82 82),Z2862,Z2862⟩⟩,⟨⟨Z774,Z3786,(R (R Z7744 u98 98) u104 104),Z774⟩,⟨(R u91 Z1585 91),Z5582,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2436 44),(R Z6552 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z2977 121),(R Z7191 u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z1032 68),Z4940,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u44 Z1823 44),Z5758,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2623,(R Z6927 u70 70),Z2623,Z2623⟩,⟨Z3203,Z7340,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z3384,(R (R Z7502 u82 82) u98 98),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z6084 u70 70),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2777,(R Z7034 u70 70),Z2777,Z2777⟩⟩,⟨⟨Z677,Z3633,(R Z7663 u104 104),Z677⟩,⟨(R u85 Z1481 85),Z5433,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2352,Z6316,Z2352,Z2352⟩,⟨Z2878,(R Z7120 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z810,Z3824,(R Z7775 u104 104),Z810⟩,⟨Z1631,Z5618,Z1631,Z1631⟩,⟨(R u44 Z2452 44),(R Z6616 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u44 Z3069 44),(R (R Z7228 u74 74) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z1109,Z5018,Z1109,Z1109⟩,⟨(R u37 Z1881 37),Z5796,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2655,(R Z6945 u70 70),Z2655,Z2655⟩,⟨Z3251,(R Z7373 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u8 (R Z378 u4 4) 8),Z3441,(R (R Z7525 u82 82) u98 98),(R u8 (R Z378 u4 4) 8)⟩,⟨(R (R Z1358 u74 74) u82 82),Z5325,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u44 Z2227 44),Z6121,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2805,(R Z7052 u74 74),Z2805,Z2805⟩⟩,⟨⟨Z700,Z3670,(R Z7688 u98 98),Z700⟩,⟨Z1515,Z5466,Z1515,Z1515⟩,⟨Z2376,(R Z6386 u82 82),Z2376,Z2376⟩,⟨(R Z2911 u104 104),Z7142,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z887,Z3875,(R Z7813 u104 104),Z887⟩,⟨Z1653,Z5670,Z1653,Z1653⟩,⟨(R u121 Z2519 121),(R Z6890 u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u121 Z3132 121),(R (R Z7251 u74 74) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z1169 u21 21),Z5081,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1911 37),Z5841,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2673,(R Z6976 u70 70),Z2673,Z2673⟩,⟨Z3274,(R Z7409 u82 82),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u91 Z544 91),Z3495,(R Z7555 u82 82),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),Z5364,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2243 44),Z6149,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2839,(R Z7072 u98 98),Z2839,Z2839⟩⟩,⟨⟨Z751,Z3742,(R Z7710 u104 104),Z751⟩,⟨Z1546,Z5494,Z1546,Z1546⟩,⟨Z2404,Z6470,Z2404,Z2404⟩,⟨(R u121 Z2943 121),Z7166,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4303,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨Z2568,(R (R Z6908 u70 70) u74 74),Z2568,Z2568⟩,⟨Z3178,(R Z7290 u74 74),Z3178,Z3178⟩⟩,⟨⟨(R u85 Z1190 85),Z5120,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1973 37),Z5872,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2693,(R (R (R Z6993 u70 70) u98 98) u104 104),Z2693,Z2693⟩,⟨Z3294,Z7441,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3326,(R Z7467 u104 104),(R u68 Z187 68)⟩,⟨Z1232,Z5176,Z1232,Z1232⟩,⟨Z2124,(R (R Z6061 u70 70) u98 98),Z2124,Z2124⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7022 u70 70),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z654,Z3602,(R Z7647 u98 98),Z654⟩,⟨(R u91 Z1425 91),Z5402,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),(R Z6254 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2866,Z7107,Z2866,Z2866⟩⟩,⟨⟨Z784,Z3799,(R Z7756 u98 98),Z784⟩,⟨(R u91 Z1592 91),Z5594,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2440 44),(R Z6562 u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z2981 121),(R Z7196 u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z1037 u82 82),Z4953,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1830,Z5765,Z1830,Z1830⟩,⟨Z2632,(R Z6931 u70 70),Z2632,Z2632⟩,⟨Z3207,(R Z7345 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3390,(R Z7508 u82 82),(R (R Z352 u67 67) u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5294,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2175 44),(R Z6092 u70 70),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2781,(R Z7038 u74 74),Z2781,Z2781⟩⟩,⟨⟨Z681,Z3641,Z7673,Z681⟩,⟨Z1500,Z5439,Z1500,Z1500⟩,⟨Z2356,(R Z6320 u104 104),Z2356,Z2356⟩,⟨Z2889,Z7125,Z2889,Z2889⟩⟩,⟨⟨Z819,Z3837,Z7794,Z819⟩,⟨Z1640,Z5628,Z1640,Z1640⟩,⟨Z2464,(R Z6622 u104 104),Z2464,Z2464⟩,⟨Z3096,(R Z7233 u74 74),Z3096,Z3096⟩⟩,⟨⟨Z1113,Z5028,Z1113,Z1113⟩,⟨(R u101 Z1891 101),Z5803,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2659,(R (R Z6950 u70 70) u82 82),Z2659,Z2659⟩,⟨Z3260,Z7383,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3447,(R (R Z7531 u82 82) u104 104),(R u1 Z415 1)⟩,⟨(R u27 Z1367 27),Z5344,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u44 Z2231 44),Z6126,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨Z2811,Z7057,Z2811,Z2811⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3692,(R Z7693 u98 98),(R (R Z718 u70 70) u74 74)⟩,⟨Z1519,Z5472,Z1519,Z1519⟩,⟨Z2380,(R Z6400 u82 82),Z2380,Z2380⟩,⟨(R u121 Z2931 121),(R Z7147 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z894,Z3880,(R Z7817 u104 104),Z894⟩,⟨Z1657,Z5694,Z1657,Z1657⟩,⟨Z2547,(R Z6895 u70 70),Z2547,Z2547⟩,⟨(R u121 Z3144 121),(R (R Z7257 u74 74) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u85 Z1176 85),Z5087,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1915 37),Z5849,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2678,(R Z6980 u70 70),Z2678,Z2678⟩,⟨Z3279,(R Z7426 u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z565,Z3514,(R Z7559 u82 82),Z565⟩,⟨(R u91 Z1393 91),Z5371,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2249 44),Z6158,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2847,Z7077,Z2847,Z2847⟩⟩,⟨⟨Z755,Z3747,Z7726,Z755⟩,⟨Z1550,Z5505,Z1550,Z1550⟩,⟨Z2412,Z6486,Z2412,Z2412⟩,⟨(R u57 Z2947 57),Z7170,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4531,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1788,Z5746,Z1788,Z1788⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z6913 u70 70) u74 74),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3184,(R Z7297 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z1201,Z5139,Z1201,Z1201⟩,⟨(R u101 Z1997 101),(R Z6031 u70 70),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2698,(R (R Z6998 u70 70) u98 98),Z2698,Z2698⟩,⟨Z3301,(R (R Z7445 u98 98) u104 104),Z3301,Z3301⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42250 ok42250)
