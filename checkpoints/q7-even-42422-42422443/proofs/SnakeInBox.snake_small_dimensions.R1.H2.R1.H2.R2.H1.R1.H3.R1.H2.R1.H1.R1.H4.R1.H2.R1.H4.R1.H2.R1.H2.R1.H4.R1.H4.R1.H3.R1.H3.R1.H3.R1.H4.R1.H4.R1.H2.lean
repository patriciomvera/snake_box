import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s35666 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440941) (lf 6051198665889813790732) (lf 90117)) (node (lf 125906229502117) (lf 131948912001029) (lf 8191345243114743496726) (lf 125906229502117)) (node (lf 51132458688525) (lf 9298239971626505338924) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803301) (lf 1135026961321525338) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1384601) (lf 3440987) (lf 7969822179145682452492) (lf 1384601)) (node (lf 103915728511141) (lf 1135032459483644004) (lf 8117360113933724549152) (lf 103915728511141)) (node (lf 14698569875) (lf 1135006070465839156) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 1022438071222370318) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 9060073500) (lf 7674674275065304383502) (lf 10403094675)) (node (lf 103915996881045) (lf 126450682740764) (lf 7969786164642314584102) (lf 103915996881045)) (node (lf 104576584825608357357961242) (lf 1080990361923141686) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549813) (lf 1022420480244023328) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069837) (lf 117656670355502) (lf 8117396136133673811988) (lf 51129237069837)) (node (lf 14161600707) (lf 810742494550982700) (lf 8117504250012521594950) (lf 14161600707)) (node (lf 729121) (lf 119855223881804) (lf 729121) (lf 729121)) (node (lf 1024121) (lf 1022431476971077688) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1597575) (lf 3473717) (lf 7305586270103599759372) (lf 1597575)) (node (lf 1035920284480454790) (lf 125353386082380) (lf 7969741122048971030554) (lf 1035920284480454790)) (node (lf 100949364644900102929465414) (lf 117653516009518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 892971) (lf 1135033558391292006) (lf 892971) (lf 892971))) (node (node (lf 13624369291) (lf 3424615) (lf 7969930265536739541004) (lf 13624369291)) (node (lf 61026184060943) (lf 131950321844336) (lf 8560136014899087638560) (lf 61026184060943)) (node (lf 990910679371776148) (lf 8043744285419708792884) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132506789224625) (lf 1022425976996937748) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147957909) (lf 119855693643804) (lf 8191345238716696985614) (lf 12147957909)) (node (lf 66524279136309) (lf 125351037075484) (lf 7674674293757002055728) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 138546787221562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136356019618006) (lf 1022418281489170468) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 10805797015) (lf 98965106671668) (lf 8560280123490093989908) (lf 10805797015)) (node (lf 98531217821735768226848774) (lf 94566456148012) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598382910851810972958756) (lf 9298122896727891165262) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227913) (lf 972880880249536572) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3473723) (lf 6051252709085342334988) (lf 1613957)) (node (lf 12416524455) (lf 1035941170838618117) (lf 8117459189826991996954) (lf 12416524455)) (node (lf 8781587041621250719886) (lf 1117010363385823278) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859787) (lf 1130494775330652172) (lf 1859787) (lf 1859787))) (node (node (lf 9961593089371192508422) (lf 3359091) (lf 5903633721598635327502) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 963864884028997660) (lf 8560262115688654241824) (lf 132503030833297)) (node (lf 122610110881991) (lf 9298239976024551850036) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 1130506870629826582) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 9060728860) (lf 7674539170375017906196) (lf 2214797333)) (node (lf 11585104749883086422042) (lf 1135024762163740700) (lf 8191345257408394657840) (lf 11585104749883086422042)) (node (lf 6376087631) (lf 1080983764853276730) (lf 6376087631) (lf 6376087631)) (node (lf 1121531563521933496) (lf 1130504672680280102) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237135) (lf 1135006071070359604) (lf 7674566193072293806102) (lf 1237135)) (node (lf 4899528773) (lf 1080958476085723180) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 8412697199984778100822) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 1022431477910601798) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335897) (lf 3391821) (lf 7969732107153134878732) (lf 335897)) (node (lf 11611234443) (lf 1026940568519524357) (lf 8117306070738196004896) (lf 11611234443)) (node (lf 1080978823360086160) (lf 98959939256372) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7315497005) (lf 1022398488803180558) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 3539325) (lf 7674566188674247294990) (lf 10805715087)) (node (lf 33538661720085) (lf 131948911902748) (lf 8117396144929766834212) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 131948912148534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 1022425977399590938) (lf 1859763) (lf 1859763))) (node (node (lf 7969822190145161576596) (lf 1026915281966759980) (lf 6936714443421567451156) (lf 7969822190145161576596)) (node (lf 138551150149804) (lf 126452293746716) (lf 7969885255928744820796) (lf 138551150149804)) (node (lf 778333) (lf 1135043453861691450) (lf 778333) (lf 778333)) (node (lf 139104127525053) (lf 1022420481317765168) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11476983971) (lf 138547525812278) (lf 7674674279463350894614) (lf 11476983971)) (node (lf 15638012101) (lf 963864886713696300) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 1117010363788755030) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244321) (lf 1044959922616074328) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 6936642381429482881036) (lf 155659)) (node (lf 8412526040113556504708) (lf 136348502523962) (lf 6789122479731647971354) (lf 8412526040113556504708)) (node (lf 51132458639373) (lf 1135001672554086444) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 1035953267077333092) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1138699) (lf 3318163) (lf 7674692288364302270476) (lf 1138699)) (node (lf 103915460010125) (lf 1080990363332509798) (lf 7305739403486046912544) (lf 103915460010125)) (node (lf 14832787653) (lf 981883680853688372) (lf 14832787653) (lf 14832787653)) (node (lf 1974385) (lf 1044959917650018318) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 98965106622492) (lf 8191201123528620867598) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8456159260) (lf 7969822193439333613606) (lf 9002857885867424759956)) (node (lf 122610379350227) (lf 1135039055815114806) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 1022425977802244128) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521685) (lf 125353386082350) (lf 7969840197942238478356) (lf 51129505521685)) (node (lf 11953832472922519257092) (lf 7896017206044386557996) (lf 8560262136579375169606) (lf 11953832472922519257092)) (node (lf 843875) (lf 1135032458745249868) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 1130524465097834552) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3424567) (lf 8191029985643268849676) (lf 1335443)) (node (lf 2751782949) (lf 131948912148485) (lf 7674638252865355120666) (lf 2751782949)) (node (lf 114912858300559) (lf 136347495383086) (lf 114912858300559) (lf 114912858300559)) (node (lf 811051) (lf 1135043453995942008) (lf 811051) (lf 811051))) (node (node (lf 42333143965709) (lf 3211625) (lf 8117540246923703418892) (lf 42333143965709)) (node (lf 1450033) (lf 1135043454599921784) (lf 8191237162221244547104) (lf 1450033)) (node (lf 1098999269854576788) (lf 8486484157588052852788) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1085498367919390896) (lf 1130524462681915412) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256632912558071889926) (lf 126450682527749) (lf 6936651393026784149524) (lf 10256632912558071889926)) (node (lf 11511308765289616048152) (lf 8456339484) (lf 7674692308155511570480) (lf 11511308765289616048152)) (node (lf 6241869853) (lf 1117005965339246650) (lf 6241869853) (lf 6241869853)) (node (lf 8121032761) (lf 1022424878559035428) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805764239) (lf 927840488210939956) (lf 6493947550754970746902) (lf 10805764239)) (node (lf 127007486189767) (lf 981879282807029804) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474179749) (lf 9150566958536455831630) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195149) (lf 1022438074309378108) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3547567) (lf 6936696424625011425292) (lf 319495)) (node (lf 15637749925) (lf 1135020364855738446) (lf 8560226083593100328986) (lf 15637749925)) (node (lf 1712209) (lf 1135026961187029038) (lf 1712209) (lf 1712209)) (node (lf 1663147) (lf 1022420478901846028) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 3506547) (lf 7674521152677973508110) (lf 1187857)) (node (lf 1466419) (lf 1080958476085461020) (lf 6789149506826970382372) (lf 1466419)) (node (lf 119311441649815) (lf 1135006070600597556) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 1130517865746268182) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 810742499986800684) (lf 8559982885914686996500) (lf 5972959257)) (node (lf 68723570860085) (lf 1080983764853276700) (lf 8117414170323392626744) (lf 68723570860085)) (node (lf 8523604047) (lf 1035953265466703930) (lf 8523604047) (lf 8523604047)) (node (lf 1121530463204868280) (lf 1022424878693253158) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 999887088542466190) (lf 98965107228724) (lf 8560009908611962896406) (lf 999887088542466190)) (node (lf 5436416069) (lf 7896134299634698403884) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 981902374967394390) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227927) (lf 1022439174492110918) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1106053) (lf 3539277) (lf 6936723446222775697420) (lf 1106053)) (node (lf 26941055082509) (lf 1080983764853276677) (lf 6936723457217891975200) (lf 26941055082509)) (node (lf 1728595) (lf 1035926877187260468) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 1022407284896333838) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 3441023) (lf 8560009904213916385294) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 98959670804508) (lf 7674692301558441803812) (lf 93091568025198314593337364)) (node (lf 12691900403601495359512) (lf 1135020364117164086) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389599349) (lf 1022438072027676698) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404368996933625331722) (lf 1116987274514333740) (lf 6936723450620822208532) (lf 10404368996933625331722)) (node (lf 1515697) (lf 1135043453861691420) (lf 8191291220809935880252) (lf 1515697)) (node (lf 6376071201) (lf 1080977167783411788) (lf 6376071201) (lf 6376071201)) (node (lf 1139548160517701820) (lf 1022431476434206768) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351717) (lf 8926101562) (lf 7305757412386998288406) (lf 1351717)) (node (lf 1663051) (lf 9150566939844758159404) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 9150612001129799385178) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 1044959923018727518) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 8117234002149041668108) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 8456192005) (lf 8117288053041151606810) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 1026919677798285358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063144) (lf 9298276031209849946212) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9597722763) (lf 3375461) (lf 8560136003903971360780) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1135033558995271782) (lf 8191183119025716002848) (lf 6936768500368374268044)) (node (lf 16443482329) (lf 1135006070465986612) (lf 16443482329) (lf 16443482329)) (node (lf 62129454063665) (lf 1022407285298987028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 9060171804) (lf 8117459183229922230286) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 126450682773532) (lf 8191201136722760400934) (lf 31339772796951)) (node (lf 121510733439131) (lf 138546921832502) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800663) (lf 1022438072430329888) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537050976269) (lf 138547391594542) (lf 7305793440084505690132) (lf 33537050976269)) (node (lf 15369576645) (lf 9150395803058917769260) (lf 8191345275000580702288) (lf 15369576645)) (node (lf 1892579) (lf 126452293746764) (lf 1892579) (lf 1892579)) (node (lf 3326211) (lf 882808887701962812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3178809) (lf 6493947545257412608012) (lf 1089541)) (node (lf 3288670245) (lf 138547391594572) (lf 6936804518712649908250) (lf 3288670245)) (node (lf 131406606508239) (lf 138546787221550) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941731) (lf 1022399588180606988) (lf 1941731) (lf 1941731))) (node (node (lf 95117487743115) (lf 3359083) (lf 8560280119092047478796) (lf 95117487743115)) (node (lf 11215841098488869093392) (lf 138547391611004) (lf 8117459193125526880288) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 981883683269722164) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 1130491477466808342) (lf 958563) (lf 958563))) (node (node (lf 14429659287) (lf 131950455947292) (lf 8191029990041315360788) (lf 14429659287)) (node (lf 136901614280857) (lf 1035941170838618140) (lf 8560172052492199690288) (lf 136901614280857)) (node (lf 8389369933) (lf 1026938369496236090) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456473) (lf 1130517866685792292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966595727) (lf 981883683873701940) (lf 8117261029244364079126) (lf 14966595727)) (node (lf 127008023044291) (lf 1116987273641410604) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1026933973194670158) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211535) (lf 1044959920737026108) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3293509) (lf 8117288045344570212364) (lf 1368199)) (node (lf 8560118009301034123428) (lf 1035945571099918422) (lf 8191345245313766752282) (lf 8560118009301034123428)) (node (lf 7583965261) (lf 1117019159478976558) (lf 7583965261) (lf 7583965261)) (node (lf 8389533805) (lf 1022431474018287628) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 3187075) (lf 6125012664882062114830) (lf 5435957263)) (node (lf 12148170915) (lf 98959536537628) (lf 8560036937906308562980) (lf 12148170915)) (node (lf 135804653068487) (lf 125351036928054) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056439) (lf 1022439171270885398) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 94561892663303) (lf 6936696429023057936404) (lf 12416393367)) (node (lf 33538661785629) (lf 1035953265466703900) (lf 8117459206319666413624) (lf 33538661785629)) (node (lf 69825364418639) (lf 125352782102586) (lf 69825364418639) (lf 69825364418639)) (node (lf 1007707) (lf 1022435873809694758) (lf 1007707) (lf 1007707))) (node (node (lf 1297054836503805968) (lf 113258757996598) (lf 8117315072439892623382) (lf 1297054836503805968)) (node (lf 7047094345) (lf 9150512896649229615148) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 1026938371241181270) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162395) (lf 1022438075651555408) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646727) (lf 3457359) (lf 6789194529629104635916) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 119855693938778) (lf 8191102054232423186464) (lf 90673421238059478307651620)) (node (lf 1761491) (lf 98961147248692) (lf 1761491) (lf 1761491)) (node (lf 8523751535) (lf 1022418280012775438) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 3244417) (lf 8191093037137563779086) (lf 14027202705)) (node (lf 101716973740181) (lf 1026919677798285340) (lf 7674728330355460833316) (lf 101716973740181)) (node (lf 136903762043033) (lf 1135024762163740726) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566517) (lf 1022407286104293408) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236565) (lf 94566456066053) (lf 6936768486617095995412) (lf 18143888236565)) (node (lf 12685090977) (lf 94561624244268) (lf 8191345264005464424508) (lf 12685090977)) (node (lf 6241853521) (lf 1117010363385823308) (lf 6241853521) (lf 6241853521)) (node (lf 14093884496544902529118) (lf 1022439173015715888) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 117656804573242) (lf 8191201127926667378710) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 9150611975841031946284) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404901) (lf 9150621008329054142554) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326245) (lf 6789041407241773760524) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 5903633720499123699724) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 119852807847941) (lf 6494001596149522546714) (lf 88859811120685952419553286)) (node (lf 44535523106831) (lf 98964502642734) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052578913616040) (lf 9298240003512342544486) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403045515) (lf 3506533) (lf 7969885229540465754124) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 1135039055815114757) (lf 7674692299359418548256) (lf 8707709974640019669132)) (node (lf 14832672917) (lf 8855364995867386429492) (lf 14832672917) (lf 14832672917)) (node (lf 132507191877809) (lf 846758100450377748) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182728842672787832836) (lf 113258757996572) (lf 8191291195521168441358) (lf 10182728842672787832836)) (node (lf 11437512780695877238806) (lf 8456192028) (lf 8117540261217354580006) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 125351037075514) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986667575) (lf 1044959918857977888) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 98964972421172) (lf 8117504222524730900500) (lf 85837127663781805736280084)) (node (lf 56630687948871) (lf 963864884029079596) (lf 8560289170271767347292) (lf 56630687948871)) (node (lf 57731139018789) (lf 1135043453861691468) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 1130512370738184252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3309881) (lf 7969687071156861091852) (lf 565253)) (node (lf 7046832169) (lf 9060728908) (lf 7969840201240773361690) (lf 7046832169)) (node (lf 122609439662223) (lf 1135020364117164078) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958115) (lf 1022405085738827788) (lf 1958115) (lf 1958115))) (node (node (lf 94567664820356) (lf 3506539) (lf 6936642382528994508814) (lf 94567664820356)) (node (lf 11879686313) (lf 94561624227868) (lf 8191291205416773091360) (lf 11879686313)) (node (lf 103367511432038939215151174) (lf 9150620987438333214772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 1022413882503069718) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 138547525812252) (lf 6493947549655459119124) (lf 1677910037)) (node (lf 11585104750433446281258) (lf 113258154016796) (lf 8117504237917893689392) (lf 11585104750433446281258)) (node (lf 16980353243) (lf 1135024762163740730) (lf 16980353243) (lf 16980353243)) (node (lf 136905641238713) (lf 1044959919126413348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14966546583) (lf 1035926877187244037) (lf 6493974572352735019030) (lf 14966546583)) (node (lf 8486466154191170060422) (lf 963864884029259820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1080977168723214414) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326223) (lf 1022438074846249028) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204805) (lf 3260743) (lf 6936714439023520940044) (lf 204805)) (node (lf 3959808043) (lf 1135024762902249558) (lf 6789140497428692369440) (lf 3959808043)) (node (lf 132505178595529) (lf 131949851967534) (lf 132505178595529) (lf 132505178595529)) (node (lf 7315693645) (lf 1130524462145044492) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 3416479) (lf 8117261024846317568014) (lf 3288604689)) (node (lf 29140480991253) (lf 117653515911196) (lf 8191147092427720228900) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 8456192054) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056419) (lf 846761398985261082) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 981879282806915077) (lf 8191075026037589147668) (lf 14563877013)) (node (lf 12685058221) (lf 125352782102556) (lf 8117540271112959230008) (lf 12685058221)) (node (lf 14967038159) (lf 126452293746746) (lf 14967038159) (lf 14967038159)) (node (lf 2072701) (lf 1130525563401519142) (lf 2072701) (lf 2072701))) (node (node (lf 2617548835) (lf 126452763508790) (lf 7969786155846221561878) (lf 2617548835)) (node (lf 14564270279) (lf 8486466138791496826924) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 9150666042126304673878) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490077) (lf 1022438076188426328) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646725) (lf 3490135) (lf 8117360102938608271372) (lf 1646725)) (node (lf 103915728511147) (lf 1080989263820882020) (lf 7231916398394055458848) (lf 103915728511147)) (node (lf 14698602707) (lf 1026919677798334516) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 1022424877082640398) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 138547525812229) (lf 7969786151448175050766) (lf 1812111379)) (node (lf 103916265447589) (lf 1135006070465789980) (lf 8117540260117842952228) (lf 103916265447589)) (node (lf 1794139) (lf 1035953265466703926) (lf 1794139) (lf 1794139)) (node (lf 2040053) (lf 1022413883174158368) (lf 2040053) (lf 2040053))) (node (node (lf 15944730714125) (lf 98964972404782) (lf 8560081965106489327636) (lf 15944730714125)) (node (lf 4765294659) (lf 981879282806931500) (lf 8560181070686570725444) (lf 4765294659)) (node (lf 6241787937) (lf 1035947767908483148) (lf 6241787937) (lf 6241787937)) (node (lf 8523817073) (lf 1022420481854636088) (lf 8523817073) (lf 8523817073))) (node (node (lf 125905692565667) (lf 125351036928005) (lf 8191291199919214952470) (lf 125905692565667)) (node (lf 14698504331) (lf 9150620983040286703660) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404873) (lf 9298239996915272777818) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260711) (lf 8190993956846249820172) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 6124985642184786214924) (lf 155653)) (node (lf 6641602578041397330052) (lf 131950321729594) (lf 8560280124589605617686) (lf 6641602578041397330052)) (node (lf 51132727140421) (lf 1080958477025542188) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388489) (lf 8855473108646722584676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1646745) (lf 3473755) (lf 8117396131735627300876) (lf 1646745)) (node (lf 97318390243469) (lf 125353252077668) (lf 8191147090228696973344) (lf 97318390243469)) (node (lf 14832836819) (lf 98964502691892) (lf 14832836819) (lf 14832836819)) (node (lf 16175194343) (lf 1130524462279262222) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 98959536390149) (lf 8117396132835138928654) (lf 12013707411)) (node (lf 134702322458773) (lf 131948911968284) (lf 8191147093527231856678) (lf 134702322458773)) (node (lf 104576584825608357357895706) (lf 1117019159478976566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007269) (lf 1130506871300915232) (lf 2007269) (lf 2007269))) (node (node (lf 51131384569883) (lf 117656804573230) (lf 8191183112428646236180) (lf 51131384569883)) (node (lf 8338874188302428700867) (lf 810742494819418156) (lf 8191291226307494019142) (lf 8338874188302428700867)) (node (lf 663585) (lf 1035953265466703948) (lf 663585) (lf 663585)) (node (lf 1024113) (lf 1130517868027969592) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1204363) (lf 3506485) (lf 7674521151578461880332) (lf 1204363)) (node (lf 126455112851590) (lf 126450682920965) (lf 8117315074638915878938) (lf 126455112851590)) (node (lf 100949364644899552838074382) (lf 119852807700526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909411) (lf 9298276037806919712880) (lf 909411) (lf 909411))) (node (node (lf 7453250302387237781643) (lf 3457383) (lf 8117504218126684389388) (lf 7453250302387237781643)) (node (lf 11142328842871013457958) (lf 131949851967495) (lf 7305793446681575456800) (lf 11142328842871013457958)) (node (lf 1098999269854691476) (lf 9298122882434240004148) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1085498367919587536) (lf 1022431474555158548) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 810731505810817156) (lf 125351036682245) (lf 5682272796012252938260) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 126450682920988) (lf 8117396151526836600880) (lf 11511025036863824265240)) (node (lf 1810525) (lf 8456339514) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 846766896543399972) (lf 2039929) (lf 2039929))) (node (node (lf 10805797007) (lf 98961147199493) (lf 8560289130689348747284) (lf 10805797007)) (node (lf 98531217821735768159698950) (lf 94563100737580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076771388835266596) (lf 963883578411368526) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 1022435875286089788) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3506491) (lf 6125039685380314759180) (lf 1105927)) (node (lf 15637749927) (lf 1080977167783411717) (lf 7969930273233320935450) (lf 15637749927)) (node (lf 8781650092566125297806) (lf 1135024762163740718) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859755) (lf 1022413881831981068) (lf 1859755) (lf 1859755))) (node (node (lf 13892722831) (lf 3391859) (lf 6124994650483552600078) (lf 13892722831)) (node (lf 16174686377) (lf 981879282806915100) (lf 8191345248612301635616) (lf 16174686377)) (node (lf 135804653084887) (lf 1080962875072053300) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 1022424877619511318) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 94566925844524) (lf 7969687075554907602964) (lf 3825410069)) (node (lf 1548349) (lf 117656200593436) (lf 8560280138883256778800) (lf 1548349)) (node (lf 8523604059) (lf 1117012562409111610) (lf 8523604059) (lf 8523604059)) (node (lf 1121531563521802424) (lf 846767996055027750) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14966513807) (lf 1135006071204577332) (lf 7969714098252183502870) (lf 14966513807)) (node (lf 5436416071) (lf 1116987273641558060) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 8855419057754612645974) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326229) (lf 1022435875957178438) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598041) (lf 3440973) (lf 8117306059743079727116) (lf 598041)) (node (lf 94569476931722) (lf 1026940570734198874) (lf 8560027928508030550048) (lf 94569476931722)) (node (lf 131955422773392) (lf 98961147215924) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175177957) (lf 1022399588314824718) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 3359103) (lf 7969714093854136991758) (lf 11879456911)) (node (lf 64324987297813) (lf 136347495284764) (lf 8191183121224739258404) (lf 64324987297813)) (node (lf 1777753) (lf 138546787221558) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 1022431474957811738) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1035922479140667397) (lf 7231862348601457147924) (lf 1269787)) (node (lf 1548473) (lf 1117024657037197340) (lf 8191246184813662093372) (lf 1548473)) (node (lf 6376103969) (lf 136347898544186) (lf 6376103969) (lf 6376103969)) (node (lf 1139548161054703836) (lf 1130506872374657072) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013854883) (lf 8926511158) (lf 7969822184643240591382) (lf 12013854883)) (node (lf 14564335817) (lf 8412697176895033917484) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642341) (lf 1135024762298269782) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277089) (lf 1022439175968505948) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3440943) (lf 7231790286609372577804) (lf 286731)) (node (lf 8412526040113757855876) (lf 138546787074053) (lf 6936696432321592819738) (lf 8412526040113757855876)) (node (lf 100344827939109294114947140) (lf 98959670804526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 9150666049822886068324) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3375457) (lf 7969840193544191967244) (lf 1006739467)) (node (lf 130304812884133) (lf 1117019159478976517) (lf 7674674284960909033504) (lf 130304812884133)) (node (lf 14832787605) (lf 1035926877187440692) (lf 14832787605) (lf 14832787605)) (node (lf 62129856913457) (lf 1022401787740766228) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 9060139036) (lf 7305793436785970806798) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 117653516009500) (lf 8560118003799113007142) (lf 9002839869819446395028)) (node (lf 122610379350219) (lf 131949851967542) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523817079) (lf 1022431475360464928) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537319477261) (lf 126452763508782) (lf 8117414150532183326740) (lf 33537319477261)) (node (lf 11953940559313576148996) (lf 8043591158634331406380) (lf 8191345269503022563398) (lf 11953940559313576148996)) (node (lf 811075) (lf 125352782102604) (lf 811075) (lf 811075)) (node (lf 3195139) (lf 1022439173552586808) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3473719) (lf 8559964867118130970636) (lf 1597587)) (node (lf 3288670247) (lf 131950321729612) (lf 7969786158045244817434) (lf 3288670247)) (node (lf 122609573945543) (lf 138546787074094) (lf 122609573945543) (lf 122609573945543)) (node (lf 614443) (lf 138001326563388) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 3228009) (lf 8191327223218675843084) (lf 42334217805837)) (node (lf 26941189365801) (lf 136347898544133) (lf 8560172043696106668064) (lf 26941189365801)) (node (lf 1761367) (lf 8855419039062914973748) (lf 1761367) (lf 1761367)) (node (lf 1085498367650955440) (lf 1022439171136667668) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10256777027746147745798) (lf 126452897726492) (lf 7305586274501646270484) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 963883575726948380) (lf 8117414165925346115632) (lf 12416622761)) (node (lf 68725718605901) (lf 1135020364117164090) (lf 68725718605901) (lf 68725718605901)) (node (lf 8120901689) (lf 1130511269615927332) (lf 8120901689) (lf 8120901689))) (node (node (lf 1319063) (lf 963869285364187188) (lf 6936669408524805292054) (lf 1319063)) (node (lf 127008023060679) (lf 1026915279751823404) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 9298140911126400680014) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 1130524465366270012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3178821) (lf 7305631306099873546252) (lf 581639)) (node (lf 12416589993) (lf 113258758389838) (lf 8117540254620284813338) (lf 12416589993)) (node (lf 5436465229) (lf 119855223881774) (lf 5436465229) (lf 5436465229)) (node (lf 9224444023323630321834) (lf 1130506869958737932) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 3252619) (lf 7969669057857863204878) (lf 1140973581)) (node (lf 3691421747) (lf 1116987273641295900) (lf 6936723459416915230756) (lf 3691421747)) (node (lf 135804250415255) (lf 5100748854) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007267) (lf 1022435872735952918) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 94566925910060) (lf 6125039689778361270292) (lf 5973155865)) (node (lf 33539064438813) (lf 1117012562409111580) (lf 8560136028093227171896) (lf 33539064438813)) (node (lf 52232909938767) (lf 1080989262411497530) (lf 52232909938767) (lf 52232909938767)) (node (lf 2056315) (lf 1022425978204897318) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 8925954102) (lf 6789140491931134230550) (lf 1318945)) (node (lf 5973286981) (lf 8043708252224643252268) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 8486529212276024311894) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277079) (lf 1130525565549002822) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187975) (lf 3359055) (lf 7969741114352389636108) (lf 1187975)) (node (lf 33538393350157) (lf 1080983766262743130) (lf 7674593220167616217120) (lf 33538393350157)) (node (lf 6107619411) (lf 1080962874132054068) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 1022408384407977998) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 3473791) (lf 6125057700878335901710) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 98959939239964) (lf 8117414159328276348964) (lf 93091568025196665124454420)) (node (lf 14564384969) (lf 113258154016822) (lf 14564384969) (lf 14564384969)) (node (lf 8121131109) (lf 1130524463084568602) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111123) (lf 1135001672419213317) (lf 8117315071340380995604) (lf 14698111123)) (node (lf 1515681) (lf 136347898544156) (lf 8560226102284798001212) (lf 1515681)) (node (lf 778321) (lf 1117005965339246668) (lf 778321) (lf 778321)) (node (lf 9335178535360133824700) (lf 1022435874480783408) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894275619) (lf 9060319290) (lf 7674692293861860409366) (lf 55528894275619)) (node (lf 5302231115) (lf 9298140892434703007788) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 9298185953719744233562) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 5903597691702104670220) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 8191020978444014092300) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 8926511162) (lf 8191075029336124031002) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 1080962874132037678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855486620552901755048) (lf 1117018060370149476) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403029131) (lf 3391845) (lf 7969876222341210996748) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 126452293746693) (lf 8560118000500578123808) (lf 8707709976289488486564)) (node (lf 14832836757) (lf 98964502839348) (lf 14832836757) (lf 14832836757)) (node (lf 7583965233) (lf 1022408384810631188) (lf 7583965233) (lf 7583965233))) (node (node (lf 1220629) (lf 5100503045) (lf 8560181040999756775438) (lf 1220629)) (node (lf 31339772698647) (lf 131948912001052) (lf 7969930279830390702118) (lf 31339772698647)) (node (lf 121510733373595) (lf 113254932774970) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800631) (lf 1130524463487221792) (lf 8523800631) (lf 8523800631))) (node (node (lf 51129237020685) (lf 138547525812270) (lf 8191237155624174780436) (lf 51129237020685)) (node (lf 1026930679425286276) (lf 9297969755648862617644) (lf 8560280156475442823248) (lf 1026930679425286276)) (node (lf 1859779) (lf 1117024657037197388) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 1022424880169648188) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3211577) (lf 6789095450437302304780) (lf 106501)) (node (lf 3825541157) (lf 138547525812300) (lf 7969822186842263846938) (lf 3825541157)) (node (lf 122609573945487) (lf 8456339502) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056429) (lf 1022401787203895308) (lf 2056429) (lf 2056429))) (node (node (lf 774698310208405636) (lf 3391851) (lf 8560289126291302236172) (lf 774698310208405636)) (node (lf 91882494582086001678942224) (lf 138547525828732) (lf 8560181050895361425440) (lf 91882494582086001678942224)) (node (lf 52232641470487) (lf 8486529193584326639668) (lf 52232641470487) (lf 52232641470487)) (node (lf 958547) (lf 1022407285433204758) (lf 958547) (lf 958547))) (node (node (lf 14429642899) (lf 136348502523932) (lf 8559964871516177481748) (lf 14429642899)) (node (lf 16711622825) (lf 1080977167783411740) (lf 8191246178216592326704) (lf 16711622825)) (node (lf 6241755165) (lf 1035945568885194810) (lf 6241755165) (lf 6241755165)) (node (lf 136905775456441) (lf 1022435873675477028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1826977) (lf 1026919677798285317) (lf 8559982887014198624278) (lf 1826977)) (node (lf 127008023109831) (lf 1135001672419328044) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 8855473096552094679118) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 1022425980218163268) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3342661) (lf 8191075021639542636556) (lf 1630343)) (node (lf 1400875) (lf 1117010364392734806) (lf 8560280126788628873242) (lf 1400875)) (node (lf 7583965257) (lf 1135033558256893998) (lf 7583965257) (lf 7583965257)) (node (lf 7584194637) (lf 972854491970469900) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 3219847) (lf 6789095451536813932558) (lf 2214731789)) (node (lf 12148170899) (lf 3892690972) (lf 6789194542823244169252) (lf 12148170899)) (node (lf 122609976533143) (lf 126450682773558) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 1044959918186889238) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 94567060160556) (lf 7674566191972782178324) (lf 14563877015)) (node (lf 68723570810925) (lf 1080989262411497500) (lf 7969930289725995352120) (lf 68723570810925)) (node (lf 122610245099727) (lf 1080990361923141690) (lf 122610245099727) (lf 122610245099727)) (node (lf 1007675) (lf 1022438072832983078) (lf 1007675) (lf 1007675))) (node (node (lf 1319065) (lf 119855827861558) (lf 6789194535126662774806) (lf 1319065)) (node (lf 7047159881) (lf 9298086849239174463532) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 9150621006130030886998) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375389) (lf 1022439175163199568) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187973) (lf 3244369) (lf 6936768482219049484300) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 119855828156506) (lf 8560036935707285307424) (lf 90673421238059478307651596)) (node (lf 1794259) (lf 927840484519788596) (lf 1794259) (lf 1794259)) (node (lf 7584211023) (lf 846754801915494414) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252850316) (lf 3277185) (lf 7305658328797149446158) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 1035926877187244060) (lf 8117450188125295378468) (lf 103915996995749)) (node (lf 16711885001) (lf 117656200593462) (lf 16711885001) (lf 16711885001)) (node (lf 7852564533) (lf 1130493677161185312) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236557) (lf 94566926499884) (lf 7674638249566820237332) (lf 18143888236557)) (node (lf 12685025441) (lf 94561892679724) (lf 7674737355146901635140) (lf 12685025441)) (node (lf 761945) (lf 1135024762163740748) (lf 761945) (lf 761945)) (node (lf 8523849849) (lf 1130525564072607792) (lf 8523849849) (lf 8523849849))) (node (node (lf 88255274414891845003001860) (lf 119852807700485) (lf 8117459187627968741398) (lf 88255274414891845003001860)) (node (lf 14698537163) (lf 9298185928430976794668) (lf 14698537163) (lf 14698537163)) (node (lf 136904835916005) (lf 9298194960918998990938) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162407) (lf 6936615359831718608908) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 6051207673089068548108) (lf 1138823)) (node (lf 127004935774371) (lf 119855693643852) (lf 6789149501329412243482) (lf 127004935774371)) (node (lf 52232238784527) (lf 3892756526) (lf 52232238784527) (lf 52232238784527)) (node (lf 909421) (lf 1080990362862747750) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 3539301) (lf 8117459182130410602508) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 1135039056419192944) (lf 7969840204539308245024) (lf 8707709976289488437388)) (node (lf 16443482261) (lf 9150512901047276126260) (lf 16443482261) (lf 16443482261)) (node (lf 132507057856721) (lf 1022420479438716948) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182836929063844724740) (lf 117653515763717) (lf 8560226076996030562318) (lf 10182836929063844724740)) (node (lf 1515577) (lf 113254932774940) (lf 8191327237512327004198) (lf 1515577)) (node (lf 9224371956933029675162) (lf 126450682921018) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130791) (lf 1022408385884373028) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 98965106638900) (lf 8191291198819703324692) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 981879282806997036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 64328208785445) (lf 136347898544204) (lf 64328208785445) (lf 64328208785445)) (node (lf 3383707) (lf 936852083230507068) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3359035) (lf 8117261023746805940236) (lf 1155205)) (node (lf 7046897705) (lf 963883579015348302) (lf 8117414153830718210074) (lf 7046897705)) (node (lf 131405532684431) (lf 113258154016814) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056431) (lf 1130491476795719692) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 3539307) (lf 7969660050658608447502) (lf 1171471)) (node (lf 132503030833321) (lf 94561892663324) (lf 8560226086891635212320) (lf 132503030833321)) (node (lf 122610110882003) (lf 9298194940028278063156) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 1022418280549646358) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 8455946245) (lf 6789095454835348815892) (lf 2214797335)) (node (lf 11585104750433446281242) (lf 981902372551442460) (lf 8191291214212866113584) (lf 11585104750433446281242)) (node (lf 16913244378) (lf 117656200593466) (lf 16913244378) (lf 16913244378)) (node (lf 136905641107641) (lf 1022413883576811558) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269903) (lf 1035926879268028468) (lf 6789122477532624715798) (lf 1269903)) (node (lf 8486466157489772093574) (lf 981879282807177260) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 9298276019115222040654) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178773) (lf 1130524465903140932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3293511) (lf 7231862344203410636812) (lf 204817)) (node (lf 3959775243) (lf 117656670683222) (lf 6936714450018637217824) (lf 3959775243)) (node (lf 132505178595473) (lf 1135043453861691438) (lf 132505178595473) (lf 132505178595473)) (node (lf 7315693613) (lf 1022439170599796748) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 3441021) (lf 6125039686479826386958) (lf 5436088337)) (node (lf 33538930286629) (lf 119852807602204) (lf 8560081973902582349860) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 117653516156982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056403) (lf 1022420479841370138) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 981879285692973100) (lf 8560009907512451268628) (lf 12416458905)) (node (lf 16980091061) (lf 1080990361923141660) (lf 8191327247407931654200) (lf 16980091061)) (node (lf 122610177982670) (lf 1117024657037197370) (lf 122610177982670) (lf 122610177982670)) (node (lf 8389369917) (lf 1044959919260631078) (lf 8389369917) (lf 8389369917))) (node (node (lf 11208532131) (lf 126452897726518) (lf 8117360108436166410262) (lf 11208532131)) (node (lf 15638012103) (lf 8855401020266358947884) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 9298239994716249522262) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522845) (lf 1130524467245318232) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1253521) (lf 3277145) (lf 8191147079233580695564) (lf 1253521)) (node (lf 97318390292621) (lf 1117018059967332359) (lf 7305703374689027883040) (lf 97318390292621)) (node (lf 14430134467) (lf 1035926877187293236) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 1022425976594284558) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 94560953008133) (lf 8117360104038119899150) (lf 1812127763)) (node (lf 103916265447573) (lf 98964502642716) (lf 8560289139485441769508) (lf 103916265447573)) (node (lf 52233044189211) (lf 1117018059967332406) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712114357) (lf 1022418281220735008) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025429) (lf 8925921326) (lf 6936804515414115024916) (lf 33537051025429)) (node (lf 13356277955) (lf 1035922479140683820) (lf 8191291225207982391364) (lf 13356277955)) (node (lf 761889) (lf 1080983764853276748) (lf 761889) (lf 761889)) (node (lf 1040505) (lf 1130506872911527992) (lf 1040505) (lf 1040505))) (node (node (lf 125906229436579) (lf 125353251864634) (lf 8560226081394077073430) (lf 125906229436579)) (node (lf 981897982089117834) (lf 9298194935630231552044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789404841) (lf 1080983765792981082) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 5534689831825006821388) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3506477) (lf 6493920523659648335884) (lf 286725)) (node (lf 8412490009117514285188) (lf 131950455947322) (lf 6125039693076896153626) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 9298276000423524368428) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 9150621013826612281444) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1646761) (lf 3490139) (lf 8191183108030599725068) (lf 1646761)) (node (lf 103915728511117) (lf 125353386295396) (lf 8560081971703559094304) (lf 103915728511117)) (node (lf 14564352197) (lf 927840484519936052) (lf 14564352197) (lf 14564352197)) (node (lf 16175194319) (lf 1022439170734014478) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 98964972404764) (lf 7674692289463813898254) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 136347495350300) (lf 8560081975002093977638) (lf 6936804533563976614036)) (node (lf 104576584816600607743361050) (lf 1135033558256894006) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443547829) (lf 1022424878290599968) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888187405) (lf 119855693643822) (lf 7231970434992514236436) (lf 18143888187405)) (node (lf 1613893) (lf 810742496027377708) (lf 8560226107782356140102) (lf 1613893)) (node (lf 12986931216839938277408) (lf 1080989262411497548) (lf 12986931216839938277408) (lf 12986931216839938277408)) (node (lf 991345) (lf 1022435875017654328) (lf 991345) (lf 991345)))) (node (node (node (lf 1335435) (lf 3522869) (lf 7969669056758351577100) (lf 1335435)) (node (lf 126455045701766) (lf 126452763508812) (lf 6789194537325686030362) (lf 126455045701766)) (node (lf 114912858300615) (lf 125351036928046) (lf 114912858300615) (lf 114912858300615)) (node (lf 909387) (lf 1117024657439916144) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 3506535) (lf 8191291194421656813580) (lf 1155085)) (node (lf 11142328842871013457934) (lf 131950456062064) (lf 7674728328156437577760) (lf 11142328842871013457934)) (node (lf 1098997070428668052) (lf 963869284760207412) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1085498367919587504) (lf 1130517865612050452) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 125353251864604) (lf 5903633724897170210836) (lf 1237015)) (node (lf 94300641405253634983526424) (lf 136347495530524) (lf 8191183127821809025072) (lf 94300641405253634983526424)) (node (lf 6241869901) (lf 1026933971449659450) (lf 6241869901) (lf 6241869901)) (node (lf 8121131065) (lf 1022420480512458788) (lf 8121131065) (lf 8121131065))) (node (node (lf 1319067) (lf 98964972601396) (lf 5903651740395191353366) (lf 1319067)) (node (lf 113812943986883) (lf 927836086473277484) (lf 113812943986883) (lf 113812943986883)) (node (lf 130307766132933) (lf 8412697195586731589710) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293449) (lf 1130522266342981692) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3522875) (lf 6493974566855176880140) (lf 122887)) (node (lf 11879653541) (lf 1135020364117164037) (lf 8117504225823265783834) (lf 11879653541)) (node (lf 8781650092566125265038) (lf 117656200593454) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056395) (lf 1022418279878557708) (lf 2056395) (lf 2056395))) (node (node (lf 13892706443) (lf 3424627) (lf 6936651389728249266190) (lf 13892706443)) (node (lf 16174686353) (lf 1026915279751708700) (lf 8560280130087163756576) (lf 16174686353)) (node (lf 122610110881943) (lf 9298276004821570879540) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 1022425977131155478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 810742494416699397) (lf 8117261028144852451348) (lf 5972893717)) (node (lf 33539064504365) (lf 1026940568519524380) (lf 8560289146082511536176) (lf 33539064504365)) (node (lf 6376054863) (lf 1135026961187029050) (lf 6376054863) (lf 6376054863)) (node (lf 9187586568371679461560) (lf 1022420480646676518) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1826967) (lf 98964502642693) (lf 8117288050842128351254) (lf 1826967)) (node (lf 5973286983) (lf 1135001672419475500) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288167) (lf 9150566962934502342742) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162391) (lf 1022438074980466758) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3457357) (lf 8191093036038052151308) (lf 598057)) (node (lf 1417261) (lf 1026940570868416602) (lf 6494001599448057430048) (lf 1417261)) (node (lf 1080978823360086160) (lf 963869282075590708) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16980517101) (lf 1022405085873045518) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940559) (lf 3383707) (lf 8117288046444081840142) (lf 14026940559)) (node (lf 93089501971846011145191444) (lf 138546786975772) (lf 8560118002699601379364) (lf 93089501971846011145191444)) (node (lf 5973401673) (lf 8456339510) (lf 5973401673) (lf 5973401673)) (node (lf 9224480056518695862450) (lf 1022435873004388378) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029725442059) (lf 1035922481221517356) (lf 7674584206371291693076) (lf 50029725442059)) (node (lf 1548465) (lf 1135039055815114780) (lf 7969930291925018607676) (lf 1548465)) (node (lf 6376071249) (lf 138546921832506) (lf 6376071249) (lf 6376071249)) (node (lf 1139548161054703804) (lf 1022424879364341808) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013887651) (lf 9060728886) (lf 8117396137233185439766) (lf 12013887651)) (node (lf 15638077641) (lf 8486484153190006341676) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 8486529214475047567450) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293473) (lf 1130525567025397852) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 7674512144379207122956) (lf 548875)) (node (lf 1368103) (lf 138547391594554) (lf 7674566195271317061658) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 98959939239982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 9298240002412830916708) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812045835) (lf 3473761) (lf 8117414146134136815628) (lf 1812045835)) (node (lf 130303739076749) (lf 1135033558256893957) (lf 7969822190140798730272) (lf 130303739076749)) (node (lf 14161584277) (lf 1080962874132234292) (lf 14161584277) (lf 14161584277)) (node (lf 7584161873) (lf 1022405086275698708) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 3892543493) (lf 8560172033800502018062) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 119852807700508) (lf 7674692302657953431590) (lf 9002857884217955877012)) (node (lf 122610379350171) (lf 1135043453861691446) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147479) (lf 1022435873407041568) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521677) (lf 131950321729582) (lf 8191201126827155750932) (lf 51129505521677)) (node (lf 11953940561512800755716) (lf 8486313016404165951532) (lf 8117540284307098763344) (lf 11953940561512800755716)) (node (lf 811043) (lf 1080990361923141708) (lf 811043) (lf 811043)) (node (lf 3260675) (lf 1130525564609478712) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3506487) (lf 5903651734897633214476) (lf 1597603)) (node (lf 3825541159) (lf 136348502523980) (lf 8117360110635189665818) (lf 3825541159)) (node (lf 131405666967751) (lf 8456192046) (lf 131405666967751) (lf 131405666967751)) (node (lf 109412288176133264657432618) (lf 1022395190134030348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 3260777) (lf 8560262104693537964044) (lf 80999653353768227677749252)) (node (lf 26941189365777) (lf 136348368355448) (lf 7674737335355692335136) (lf 26941189365777)) (node (lf 52232775721031) (lf 9150566944242804670516) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085497268139327664) (lf 1044959918052671508) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 84023517546404981246148614) (lf 131948911755269) (lf 7969669061156398088212) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 981897974504865820) (lf 8191201142220318539824) (lf 12416622745)) (node (lf 51133398229021) (lf 113258154016826) (lf 51133398229021) (lf 51133398229021)) (node (lf 66527500640313) (lf 1022425978070679588) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966595735) (lf 981883680853491717) (lf 7305604289999667413014) (lf 14966595735)) (node (lf 118211393151171) (lf 1035922479140782124) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 981897976920883278) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 999902478013808700) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171591) (lf 3195205) (lf 7674566187574735667212) (lf 1171591)) (node (lf 15637815465) (lf 981902372551442437) (lf 8191327230915257237530) (lf 15637815465)) (node (lf 62127843434573) (lf 125352782102574) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 1022424876948422668) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 3424633) (lf 8117243010447808053262) (lf 2214731791)) (node (lf 3959857203) (lf 1135001672419213340) (lf 7305658340891777351716) (lf 3959857203)) (node (lf 122609976631495) (lf 117653516009526) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 1022438071759241238) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 94561892663301) (lf 6493974571253223391252) (lf 10268893333)) (node (lf 68723570860077) (lf 1135026961187029020) (lf 8117450199120411656248) (lf 68723570860077)) (node (lf 69825364451415) (lf 1117018059967332410) (lf 69825364451415) (lf 69825364451415)) (node (lf 1024123) (lf 1022431475763118118) (lf 1024123) (lf 1024123))) (node (node (lf 2214830105) (lf 9060171830) (lf 7231862349700968775702) (lf 2214830105)) (node (lf 7047028805) (lf 8486430109994477797420) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 9150611998930776129622) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293463) (lf 1044959921408114758) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253511) (lf 3408207) (lf 8117315066942334484492) (lf 1253511)) (node (lf 33538124849165) (lf 1135026961791287386) (lf 7969741125347505913888) (lf 33538124849165)) (node (lf 6107586627) (lf 1135006070465806388) (lf 6107586627) (lf 6107586627)) (node (lf 16980484269) (lf 1130494775464869902) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879587985) (lf 3506559) (lf 6936714440123032567822) (lf 11879587985)) (node (lf 103916265447603) (lf 98961147199516) (lf 8191201135623248773156) (lf 103916265447603)) (node (lf 16711885015) (lf 1035945568885194806) (lf 16711885015) (lf 16711885015)) (node (lf 8121131061) (lf 1022439171539320858) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111115) (lf 1135001673023848492) (lf 8191102047635353419796) (lf 14698111115)) (node (lf 1450145) (lf 138546921832476) (lf 8191327249606954909756) (lf 1450145)) (node (lf 6376005665) (lf 1135020364117164108) (lf 6376005665) (lf 6376005665)) (node (lf 8523800687) (lf 1022438073504071728) (lf 8523800687) (lf 8523800687))) (node (node (lf 55528894341157) (lf 113258757996602) (lf 7969840199041750106134) (lf 55528894341157)) (node (lf 6107537483) (lf 981879285223211052) (lf 6107537483) (lf 6107537483)) (node (lf 108807751488355205487591464) (lf 1026940570264436826) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 6051171644292049518604) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 8559955859918876213260) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 9060728890) (lf 8560009910810986151962) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1116991671687872558) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 1135032458879664228) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476770955) (lf 3424613) (lf 8117450174931155845132) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 126452763705446) (lf 7231970441589584003104) (lf 8707655931444491223180)) (node (lf 14564237461) (lf 7896134304032744914996) (lf 14564237461) (lf 14564237461)) (node (lf 132507192074449) (lf 1022413882368851988) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139004465171) (lf 8926101532) (lf 7969930266636251168782) (lf 29139004465171)) (node (lf 11437512781245968695334) (lf 136347495383068) (lf 8117504232420335550502) (lf 11437512781245968695334)) (node (lf 122610245066955) (lf 117653516156986) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986798679) (lf 1022439171941974048) (lf 7986798679) (lf 7986798679))) (node (node (lf 51131384569877) (lf 8926511150) (lf 8117459186528457113620) (lf 51131384569877)) (node (lf 1630279) (lf 810742499382820908) (lf 8560289163674697580624) (lf 1630279)) (node (lf 1859747) (lf 1135039055815114828) (lf 1859747) (lf 1859747)) (node (lf 3482023) (lf 891816086956720188) (lf 3482023) (lf 3482023)))) (node (node (node (lf 172037) (lf 3227961) (lf 6936669403027247153164) (lf 172037)) (node (lf 7046766629) (lf 8456339461) (lf 8117396139432208695322) (lf 7046766629)) (node (lf 131405666967695) (lf 981897974504865838) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941707) (lf 1130488178260787212) (lf 1941707) (lf 1941707))) (node (node (lf 79174300680324) (lf 3441003) (lf 5903624714399380570126) (lf 79174300680324)) (node (lf 11216124826914795094032) (lf 94561087356956) (lf 7969930276531855818784) (lf 11216124826914795094032)) (node (lf 47834326425623) (lf 9298185932829023305780) (lf 47834326425623) (lf 47834326425623)) (node (lf 958515) (lf 1022408384944848918) (lf 958515) (lf 958515))) (node (node (lf 963853893275631750) (lf 138546786828293) (lf 5903651739295679725588) (lf 963853893275631750)) (node (lf 16711622809) (lf 1117005965339246620) (lf 8560181059691454447664) (lf 16711622809)) (node (lf 8389369885) (lf 1080981565829988410) (lf 8389369885) (lf 8389369885)) (node (lf 136905775325369) (lf 1130522264732368932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111055) (lf 1026919680013271092) (lf 6051252714582900473878) (lf 10403111055)) (node (lf 7896134315035445444742) (lf 94566456180780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1035941172449427534) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 1022431477776384068) (lf 3260687) (lf 3260687)))) (node (node (node (lf 139271) (lf 3162439) (lf 8560009903114404757516) (lf 139271)) (node (lf 3154485291) (lf 1135024762163740677) (lf 6125057710773940551712) (lf 3154485291)) (node (lf 7583965201) (lf 126452293746734) (lf 7583965201) (lf 7583965201)) (node (lf 7584194605) (lf 1022435872064864268) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 3375485) (lf 6936669404126758780942) (lf 3288473613)) (node (lf 98968060313746) (lf 5100650524) (lf 7674638258362913259556) (lf 98968060313746)) (node (lf 135804116066455) (lf 131948912001078) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023635) (lf 1022405086678351898) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 94567060308012) (lf 7969714097152671875092) (lf 10805780629)) (node (lf 68723570810909) (lf 1117018059967332380) (lf 8117504242315940200504) (lf 68723570810909)) (node (lf 14967070935) (lf 1117019159478976570) (lf 14967070935) (lf 14967070935)) (node (lf 2072827) (lf 1130524463889874982) (lf 2072827) (lf 2072827))) (node (node (lf 1319057) (lf 125353251864630) (lf 7231916392896497319958) (lf 1319057)) (node (lf 13490512069) (lf 927836089694666796) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 9298194958719975735382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440925) (lf 1130525566220091472) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1253509) (lf 3424599) (lf 7674638245168773726220) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1035953267547095140) (lf 6789194540624220913696) (lf 90673421238057828838834188)) (node (lf 1728707) (lf 963869282075623476) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 1022420479036063758) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3309953) (lf 7674593210272011567118) (lf 1204243)) (node (lf 103915996995733) (lf 1080962874132037660) (lf 8117504231320823922724) (lf 103915996995733)) (node (lf 16711884953) (lf 1135026961187029046) (lf 16711884953) (lf 16711884953)) (node (lf 16980582645) (lf 1022408385615937568) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477275) (lf 94566456066055) (lf 8117360107336654782484) (lf 33537319477275)) (node (lf 12416589985) (lf 94563100639276) (lf 7969885260326791331908) (lf 12416589985)) (node (lf 6241853473) (lf 117656200593484) (lf 6241853473) (lf 6241853473)) (node (lf 8523849841) (lf 1044959919931719728) (lf 8523849841) (lf 8523849841))) (node (node (lf 88255274414894044227608580) (lf 119855693643834) (lf 7969930271034297679894) (lf 88255274414894044227608580)) (node (lf 13893197963) (lf 1026915281496997932) (lf 13893197963) (lf 13893197963)) (node (lf 128108608659625) (lf 1035947769519194202) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211559) (lf 7969633027961332547596) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 6493929530858903093260) (lf 1204359)) (node (lf 92370185240710) (lf 119852807847943) (lf 6936723453919357091866) (lf 92370185240710)) (node (lf 43435743043599) (lf 138546787041326) (lf 43435743043599) (lf 43435743043599)) (node (lf 893027) (lf 9298276032309361573990) (lf 893027) (lf 893027))) (node (node (lf 13624270987) (lf 3359079) (lf 8191246158425383026700) (lf 13624270987)) (node (lf 26941189349391) (lf 1135039056553410672) (lf 8117414157129253093408) (lf 26941189349391)) (node (lf 16443285653) (lf 9298086853637220974644) (lf 16443285653) (lf 16443285653)) (node (lf 132507057856689) (lf 1130506870495608852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182836931263069331460) (lf 117656804573212) (lf 8117540248023215046670) (lf 10182836931263069331460)) (node (lf 31339772813353) (lf 117653516156956) (lf 8191345251910836518950) (lf 31339772813353)) (node (lf 9224371956933029609626) (lf 131948912148538) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130775) (lf 747687706351681572) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663780156267462668) (lf 98959939239941) (lf 8560226080294565445652) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 1080958476085542956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280644) (lf 138546921832524) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178761) (lf 1022431477239513148) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3391803) (lf 8191048000041778364428) (lf 1220741)) (node (lf 11342766245) (lf 981897974504865797) (lf 8191201130125690634266) (lf 11342766245)) (node (lf 8781650092566125297862) (lf 981902372551442478) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958091) (lf 1130493675819008012) (lf 1958091) (lf 1958091))) (node (node (lf 43433863553039) (lf 3285391) (lf 8117234003248553295886) (lf 43433863553039)) (node (lf 11879686289) (lf 94563100622876) (lf 8117540257918819696672) (lf 11879686289)) (node (lf 119311441748167) (lf 1035926878798266420) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007667) (lf 846759199962005526) (lf 1007667) (lf 1007667))) (node (node (lf 3825410071) (lf 8926511132) (lf 6936669407425293664276) (lf 3825410071)) (node (lf 11585104750433446215706) (lf 1035945568885194780) (lf 8117540266714912718896) (lf 11585104750433446215706)) (node (lf 1826911) (lf 1026940568519524410) (lf 1826911) (lf 1826911)) (node (lf 136904835801273) (lf 1130500274633703462) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966546575) (lf 1080962874132037637) (lf 6936696430122569564182) (lf 14966546575)) (node (lf 8486466157489704943750) (lf 1026915279751970860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 1117005965742243918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195157) (lf 1022439174357893188) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335889) (lf 3342663) (lf 7305649320498383061004) (lf 335889)) (node (lf 90067113590792198824411146) (lf 117656200593415) (lf 7674584212968361459744) (lf 90067113590792198824411146)) (node (lf 131955422773448) (lf 136347898544174) (lf 131955422773448) (lf 131955422773448)) (node (lf 8389501005) (lf 1130525561656688652) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 3473789) (lf 6493974567954688507918) (lf 5436219409)) (node (lf 33538930286613) (lf 125351036829724) (lf 6936804524210208047140) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 119852807847990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056371) (lf 1130506870898262042) (lf 2056371) (lf 2056371))) (node (node (lf 14563942553) (lf 981879285827190828) (lf 6125057704176870785044) (lf 14563942553)) (node (lf 16980091053) (lf 1117019159478976540) (lf 8191345261806441168952) (lf 16980091053)) (node (lf 6376104025) (lf 1135039055815114810) (lf 6376104025) (lf 6376104025)) (node (lf 114852565098911132447113276) (lf 1022418282294476848) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476967587) (lf 136348502523958) (lf 8191147084731138834454) (lf 11476967587)) (node (lf 14027399365) (lf 9150548925446248644652) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 1080981566769725526) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178785) (lf 1022439175700070488) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384593) (lf 3359067) (lf 8560081960708442816524) (lf 1384593)) (node (lf 103915460059301) (lf 1135032458745249797) (lf 7674638256163890004000) (lf 103915460059301)) (node (lf 14430134419) (lf 1080962874132086836) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 1022431474152505358) (lf 8523735119) (lf 8523735119))) (node (node (lf 5570224147) (lf 94566925828124) (lf 8560081961807954444302) (lf 5570224147)) (node (lf 101716973625493) (lf 3892756508) (lf 6789194543922755797030) (lf 101716973625493)) (node (lf 52232909905995) (lf 1135032458745249846) (lf 52232909905995) (lf 52232909905995)) (node (lf 16980549861) (lf 1130504672277626912) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069845) (lf 8925954094) (lf 7674674278363839266836) (lf 51129237069845)) (node (lf 13624713411) (lf 1116987273641312300) (lf 8560226106682844512324) (lf 13624713411)) (node (lf 729169) (lf 1117012562409111628) (lf 729169) (lf 729169)) (node (lf 1040497) (lf 1022424879901212728) (lf 1040497) (lf 1040497))) (node (node (lf 99517413531813) (lf 125353386082362) (lf 8117540252421261557782) (lf 99517413531813)) (node (lf 51132458688581) (lf 1035922480751755308) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915977) (lf 9298276025712291807322) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309867) (lf 5682263784414951669772) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155655) (lf 3522861) (lf 6789068428839538032652) (lf 155655)) (node (lf 8412526037914533249156) (lf 136348368306234) (lf 6493974574551758274586) (lf 8412526037914533249156)) (node (lf 51132727140365) (lf 1116987274044571692) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899593) (lf 9298194966416557129828) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767374980) (lf 3539291) (lf 7231970430594467725324) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 1080990361923141637) (lf 6936804522011184791584) (lf 130304007577741)) (node (lf 14564352149) (lf 963869282075770932) (lf 14564352149) (lf 14564352149)) (node (lf 16040911055) (lf 1130525561790906382) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 98959536390151) (lf 8117414147233648443406) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 138546787041308) (lf 6936804525309719674918) (lf 9002857885867424759972)) (node (lf 104576584825607806998102042) (lf 126452293746742) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007221) (lf 1130511269347491872) (lf 2007221) (lf 2007221))) (node (node (lf 33537319477269) (lf 125353251864622) (lf 7674692292762348781588) (lf 33537319477269)) (node (lf 55530505183301) (lf 7600869300864496861228) (lf 8117540278809540624454) (lf 55530505183301)) (node (lf 827491) (lf 1117018059967332428) (lf 827491) (lf 827491)) (node (lf 1729451534465302640) (lf 1022438074040942648) (lf 1729451534465302640) (lf 1729451534465302640)))) (node (node (node (lf 1597579) (lf 3408183) (lf 8117243009348296425484) (lf 1597579)) (node (lf 1384489) (lf 126452897726540) (lf 6936768489915630878746) (lf 1384489)) (node (lf 122609573945547) (lf 126450682773550) (lf 122609573945547) (lf 122609573945547)) (node (lf 909355) (lf 1135039055949430896) (lf 909355) (lf 909355))) (node (node (lf 24740957921293) (lf 3539303) (lf 8560226075896518934540) (lf 24740957921293)) (node (lf 11142328842320922066958) (lf 1135043454465704056) (lf 8117450185926272122912) (lf 11142328842320922066958)) (node (lf 1098999269451923604) (lf 8412697181293080428596) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8892402629997261095088) (lf 1022438071625023508) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 47832447000599) (lf 125353386082332) (lf 6789077440436839301140) (lf 47832447000599)) (node (lf 11511308765289750265880) (lf 138546787221532) (lf 8560118009296671146032) (lf 11511308765289750265880)) (node (lf 8389369947) (lf 1080977167783411770) (lf 8389369947) (lf 8389369947)) (node (lf 8121032793) (lf 1130506871569350692) (lf 8121032793) (lf 8121032793))) (node (node (lf 14966595739) (lf 98965106819124) (lf 6125012669280108625942) (lf 14966595739)) (node (lf 118211393167559) (lf 963864884029112364) (lf 118211393167559) (lf 118211393167559)) (node (lf 134705812644005) (lf 8855419053356566134862) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 990895278759051324) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3350935) (lf 6789122472035066576908) (lf 188423)) (node (lf 12416524453) (lf 1135020364721520718) (lf 8191291202118238208026) (lf 12416524453)) (node (lf 8781650092016033906830) (lf 1117012562409111598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056363) (lf 846753702403866636) (lf 2056363) (lf 2056363))) (node (node (lf 927820697673220230) (lf 3473779) (lf 7305586271203111387150) (lf 927820697673220230)) (node (lf 1080961228892078224) (lf 1035922479140667420) (lf 8560289137286418513952) (lf 1080961228892078224)) (node (lf 135804250415303) (lf 1116991672091082804) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023669) (lf 1022431474689376278) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 810742499852582956) (lf 8191048004439824875540) (lf 3825475609)) (node (lf 33539064504349) (lf 1035947767908483100) (lf 7674692312553558081592) (lf 33539064504349)) (node (lf 8523604055) (lf 119855223881786) (lf 8523604055) (lf 8523604055)) (node (lf 1121531562716496056) (lf 1130506871703568422) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1826959) (lf 98964973010996) (lf 8191075027137100775446) (lf 1826959)) (node (lf 7047028807) (lf 94566456328236) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 9298140915524447191126) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 1130524466037358662) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 6494001588452941152268) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 1035947767908483077) (lf 6789149504627947126816) (lf 33538393350181)) (node (lf 131955422724240) (lf 981883680853508148) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175177901) (lf 1130491476929937422) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 3408255) (lf 8191075022739054264334) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 8456093724) (lf 7231970443788607258660) (lf 93091568025198314593337380)) (node (lf 8120901719) (lf 1080977167783411766) (lf 8120901719) (lf 8120901719)) (node (lf 2007157) (lf 1130522264061280282) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 1080958477495304236) (lf 6789149498030877360148) (lf 50031738724379)) (node (lf 1548449) (lf 131949851967516) (lf 8117504244514963456060) (lf 1548449)) (node (lf 778329) (lf 981897974504865868) (lf 778329) (lf 778329)) (node (lf 1139548161054572732) (lf 1022425978875985968) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8338730055520019054755) (lf 5100748805) (lf 8560117995003019984918) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 8855419034664868462636) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642313) (lf 8855464095949909688410) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 1044959922884509788) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3506479) (lf 7969660049559096819724) (lf 286739)) (node (lf 30239724216359) (lf 138547525812282) (lf 7969714100451206758426) (lf 30239724216359)) (node (lf 100344827939109294114947084) (lf 963869282075574318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 1080989263351119972) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1812062219) (lf 3514795) (lf 8191201122429109239820) (lf 1812062219)) (node (lf 130304812884109) (lf 1135033558861054054) (lf 8117396142730743578656) (lf 130304812884109)) (node (lf 14832836805) (lf 1116991671688069172) (lf 14832836805) (lf 14832836805)) (node (lf 7584161841) (lf 1130491477332590612) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161240211) (lf 8925954076) (lf 7969885230639977381902) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 125351036928028) (lf 8117414160427787976742) (lf 9002857885867424645268)) (node (lf 121510733439179) (lf 136347898544182) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523800679) (lf 1130522264463933472) (lf 8523800679) (lf 8523800679))) (node (node (lf 51131384602653) (lf 136348368306222) (lf 8560136008302017871892) (lf 51131384602653)) (node (lf 15369543875) (lf 8855247897879028072492) (lf 8191327260602071187536) (lf 15369543875)) (node (lf 1876195) (lf 1117019159478976588) (lf 1876195) (lf 1876195)) (node (lf 3293443) (lf 1044959920468590648) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 6125012663782550487052) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 138546787221509) (lf 8560081968405024210970) (lf 7046766631)) (node (lf 114912858267791) (lf 119852807847982) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958125) (lf 1022398488668962828) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 8191345237617185357836) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 136348502573176) (lf 7969885240535582031904) (lf 62125695688749)) (node (lf 52232775720983) (lf 9298140896832749518900) (lf 52232775720983) (lf 52232775720983)) (node (lf 974965) (lf 1022405086409916438) (lf 974965) (lf 974965))) (node (node (lf 10256777044238889312262) (lf 131950321729564) (lf 8117243013746342936596) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 1026933971449659420) (lf 7305793455477668479024) (lf 16711622837)) (node (lf 68725718605853) (lf 981902372551442490) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643491687329514818043960) (lf 1022431475628900388) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319055) (lf 981883683739484212) (lf 7674539171474529533974) (lf 1319055)) (node (lf 127007486173379) (lf 1080958476085575724) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 9298185947122674466894) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162383) (lf 1044938474623098940) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3227973) (lf 7969714092754625363980) (lf 1237127)) (node (lf 15637881001) (lf 1026938371845161046) (lf 8560262112390119358490) (lf 15637881001)) (node (lf 7583965263) (lf 1080990361923141678) (lf 7583965263) (lf 7583965263)) (node (lf 7584194661) (lf 1022425976460066828) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 3449251) (lf 5903651735997144842254) (lf 3288473615)) (node (lf 3959873587) (lf 94566456066076) (lf 8191102056431446442020) (lf 3959873587)) (node (lf 118211661586583) (lf 119852807700534) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 1130524462816133142) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 94566925942828) (lf 6789122476433113088020) (lf 10805780631)) (node (lf 68723570860061) (lf 119855223881756) (lf 8191237175415384080440) (lf 68723570860061)) (node (lf 69825364451407) (lf 1135032458745249850) (lf 69825364451407) (lf 69825364451407)) (node (lf 1040507) (lf 1130517866820010022) (lf 1040507) (lf 1040507))) (node (node (lf 2214830097) (lf 8926101558) (lf 7305658333195195957270) (lf 2214830097)) (node (lf 5973352521) (lf 8855364991469339918380) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 9298185951520720978006) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326231) (lf 1022435876628267088) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384583) (lf 3440975) (lf 8191102043237306908684) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 1135026961925505114) (lf 8117315077937450762272) (lf 90671650296583557193433100)) (node (lf 6107586579) (lf 98964502659124) (lf 6107586579) (lf 6107586579)) (node (lf 1957999) (lf 1022413881966198798) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 3539327) (lf 7305649321597894688782) (lf 14027071633)) (node (lf 101716973740197) (lf 927840484519739420) (lf 8560136017098110894116) (lf 101716973740197)) (node (lf 14564384921) (lf 1117010363385823286) (lf 14564384921) (lf 14564384921)) (node (lf 8389566565) (lf 1130525562596212762) (lf 8389566565) (lf 8389566565))) (node (node (lf 119857170497674) (lf 1135001673158066220) (lf 6789194534027151147028) (lf 119857170497674)) (node (lf 12685090993) (lf 810742494416715820) (lf 8560262131081817030716) (lf 12685090993)) (node (lf 778273) (lf 113258154016844) (lf 778273) (lf 778273)) (node (lf 8523800671) (lf 1130524464560963632) (lf 8523800671) (lf 8523800671))) (node (node (lf 88253503491431971867082756) (lf 117653516009477) (lf 8117414151631694954518) (lf 88253503491431971867082756)) (node (lf 6107553867) (lf 8855464070661142249516) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 8855473103149164445786) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 6493893502061884063756) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 5682272791614206427148) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 113258623778892) (lf 6936714446720102334490) (lf 88859811120682653817520134)) (node (lf 52232238784583) (lf 1135006070465789998) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150666052579047833768) (lf 9150666050922397696102) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624254603) (lf 3457381) (lf 8191237151226128269324) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 126452897923174) (lf 7305757417884556427296) (lf 8707709976289488486540)) (node (lf 16443449493) (lf 8043708256622689763380) (lf 16443449493) (lf 16443449493)) (node (lf 132507192074417) (lf 1022418280415428628) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83417800140907063963435012) (lf 9060319260) (lf 8117504219226196017166) (lf 83417800140907063963435012)) (node (lf 11437512781245968695318) (lf 138546787074076) (lf 8191291208715307974694) (lf 11437512781245968695318)) (node (lf 122610245001371) (lf 119852807847994) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798647) (lf 1130525562998865952) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569869) (lf 9060728878) (lf 7969930269934786052116) (lf 51131384569869)) (node (lf 47834058006599) (lf 94561892745260) (lf 8191345279398627213400) (lf 47834058006599)) (node (lf 1876069) (lf 131949851967564) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 1022425979681292348) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3277113) (lf 7674539165976971395084) (lf 303109)) (node (lf 3825606697) (lf 8926511180) (lf 7674692296060883664922) (lf 3825606697)) (node (lf 122609439695047) (lf 1117005965339246638) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941675) (lf 720652912837263372) (lf 1941675) (lf 1941675))) (node (node (lf 94567463469188) (lf 3457387) (lf 6789068429939049660430) (lf 94567463469188)) (node (lf 11216124826914660876304) (lf 810742494416699420) (lf 8117504229121800667168) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 1026919679543509044) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 1130494776001740822) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 138547391594524) (lf 6125012668180596998164) (lf 1253401)) (node (lf 1116994424494424216) (lf 1135020364117164060) (lf 7969930285327948841008) (lf 1116994424494424216)) (node (lf 68725718491165) (lf 1117010363385823290) (lf 68725718491165) (lf 68725718491165)) (node (lf 136905641238745) (lf 1022438072698765348) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269911) (lf 1026919680147488820) (lf 6125039690877872898070) (lf 1269911)) (node (lf 8486430125394151096454) (lf 927836086473424940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 9298239990318203011150) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293455) (lf 1022435875822960708) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204807) (lf 3211591) (lf 6125057699778824273932) (lf 204807)) (node (lf 3959791659) (lf 1135024762768031830) (lf 6493992592248802672672) (lf 3959791659)) (node (lf 101553901283135817486237712) (lf 1135039055815114798) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389501029) (lf 1022438071088152588) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 3391869) (lf 7969687072256372719630) (lf 5435957261)) (node (lf 1482805) (lf 113254932529180) (lf 8117360116132747804708) (lf 1482805)) (node (lf 9076798002144061571270) (lf 138546787074102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023603) (lf 1130491477735243802) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 963864887317676076) (lf 8117288049742616723476) (lf 12416393365)) (node (lf 68723570745373) (lf 1135032458745249820) (lf 8191291218610912624696) (lf 68723570745373)) (node (lf 14967070927) (lf 1135033558256894010) (lf 14967070927) (lf 14967070927)) (node (lf 2056411) (lf 1022439172344627238) (lf 2056411) (lf 2056411))) (node (node (lf 1335331) (lf 125353386082358) (lf 7674638250666331865110) (lf 1335331)) (node (lf 14027399367) (lf 8043744281021662281772) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1035945570495938646) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 1044959922079203408) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1384581) (lf 3473751) (lf 7969786150348663422988) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 1035953267681312868) (lf 6936768493214165762080) (lf 90673421238059478307602444)) (node (lf 1728659) (lf 981883680853540916) (lf 1728659) (lf 1728659)) (node (lf 8523735143) (lf 1130506870092955662) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 8925921287) (lf 7674638246268285353998) (lf 1543675923)) (node (lf 99517816152213) (lf 1116991671687872540) (lf 8191291207615796346916) (lf 99517816152213)) (node (lf 1117012018962432152) (lf 119855223881782) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114405) (lf 1130494776672829472) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521691) (lf 94567060717612) (lf 8191147083631627206676) (lf 51129505521691)) (node (lf 103366442483872) (lf 963864884029014060) (lf 8117459212916736180292) (lf 103366442483872)) (node (lf 761937) (lf 1026940568519524428) (lf 761937) (lf 761937)) (node (lf 1040509) (lf 846777891659677752) (lf 1040509) (lf 1040509))) (node (node (lf 99517413499043) (lf 119855827861562) (lf 8117504223624242528278) (lf 99517413499043)) (node (lf 14698504387) (lf 8855473077860397006892) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803303) (lf 9150666044325327929434) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 8117206980551277395980) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 6936651388628737638412) (lf 1335431)) (node (lf 1035920284480454790) (lf 119855827861580) (lf 7305658335394219212826) (lf 1035920284480454790)) (node (lf 52232104501263) (lf 8456159278) (lf 52232104501263) (lf 52232104501263)) (node (lf 893003) (lf 1117019159881777254) (lf 893003) (lf 893003))) (node (node (lf 11476885643) (lf 3408231) (lf 8560181039900245147660) (lf 11476885643)) (node (lf 26941189316623) (lf 131949851967493) (lf 8191201133424225517600) (lf 26941189316623)) (node (lf 1098999269854691524) (lf 927840487741177908) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507057660081) (lf 1022424877485293588) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925139) (lf 119852807454725) (lf 8191327224318187470862) (lf 12147925139)) (node (lf 31339772813337) (lf 119852807847964) (lf 8560289140584953397286) (lf 31339772813337)) (node (lf 9224362949183415074970) (lf 136347495530554) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 1022413883442593828) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736230924) (lf 98964972453940) (lf 8191345242015231868948) (lf 85837127663781805736230924)) (node (lf 98531217821732469624815622) (lf 1135001672419295276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 8043744299713359953998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 1130517868296405052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3440955) (lf 8559982881516640485388) (lf 1351813)) (node (lf 11879653543) (lf 1026933973664432206) (lf 7969876230037792391194) (lf 11879653543)) (node (lf 8191291231262545068174) (lf 1080981565829988398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958059) (lf 1022408384273760268) (lf 1958059) (lf 1958059))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 8191020979543525720078) (lf 9961448974183116652550)) (node (lf 16174686381) (lf 927836086473162780) (lf 8191327234213792120864) (lf 16174686381)) (node (lf 119311441748119) (lf 9150666023434607001652) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 1022420479572934678) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 8455946247) (lf 7305604288900155785236) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 1117010363385823260) (lf 8191327243009885143088) (lf 94905178115550791936065562)) (node (lf 6376087639) (lf 1035947767908483130) (lf 6376087639) (lf 6376087639)) (node (lf 1121531563521933528) (lf 1022418281623388198) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1826971) (lf 1135006070465789957) (lf 7305631311597431685142) (lf 1826971)) (node (lf 1646665) (lf 1035922479140929580) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1135020364251758670) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277077) (lf 1044959921273897028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3375437) (lf 7674584201973245181964) (lf 598033)) (node (lf 11611234467) (lf 117656804900950) (lf 7969732118148251156512) (lf 11611234467)) (node (lf 114912791167120) (lf 138546921832494) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389500973) (lf 1044959917515800588) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 3506557) (lf 6789122473134578204686) (lf 9731956877)) (node (lf 31339638464533) (lf 126450682675228) (lf 7674674287159932289060) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 126450682921014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 1022424877887946778) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 1026915279751708677) (lf 6789140490831622602772) (lf 14564139161)) (node (lf 139100905971885) (lf 1135033558256893980) (lf 8560289150480558047288) (lf 139100905971885)) (node (lf 6376104017) (lf 131949851967546) (lf 6376104017) (lf 6376104017)) (node (lf 139104664395965) (lf 846773493613166640) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013838499) (lf 138547391594550) (lf 8560081966206000955414) (lf 12013838499)) (node (lf 14564270277) (lf 9298122878036193493036) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 9298276023513268551766) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211553) (lf 1130525566756962392) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646737) (lf 3391835) (lf 6936804511016068513804) (lf 1646737)) (node (lf 95119232770189) (lf 1135032459349426276) (lf 7969786161343779700768) (lf 95119232770189)) (node (lf 14698569923) (lf 1116991671687921716) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 1022435872199081998) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 94567060045852) (lf 7305739393590442262542) (lf 10134659219)) (node (lf 134702591025317) (lf 117653515976732) (lf 7674638259462424887334) (lf 134702591025317)) (node (lf 104576584825608357357961290) (lf 125352782102582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072821) (lf 846764697520144416) (lf 2072821) (lf 2072821))) (node (node (lf 33537051025421) (lf 8926101550) (lf 7969822183543728963604) (lf 33537051025421)) (node (lf 13624729795) (lf 94566456082476) (lf 8560262135479863541828) (lf 13624729795)) (node (lf 5973352481) (lf 1135026961187029068) (lf 5973352481) (lf 5973352481)) (node (lf 8389599345) (lf 1022425979412856888) (lf 8389599345) (lf 8389599345))) (node (node (lf 125905692598437) (lf 126452763508794) (lf 8191327228716233981974) (lf 125905692598437)) (node (lf 42336231399437) (lf 9150666019036560490540) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 1117012562812010586) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375405) (lf 5903624713299868942348) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p35666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dec16f8e9ca8fb1a841bb547b866a1b4436487410e861a840ae8376a8ef0b14a3b4db18d921b443a0860b0c1a1d0c3ab947701de116c3bb8ded1b62150478b947989da156aa3bc777150951d63d488d30f8d51be02387c7025537062a18dc096af1b2436883630e8217dc305860d0e8651bc5ab83430e961ddc6a88e0928ea13d4542845b1b62362c33c865d189a33fc12c82cf0e2e08443ca8338a8eb18ec7775473a752209a439c7a1119621caa38c36f0d491fae3d988cb0fd52a165418a85010d51be368863b0d921804352836f0e813f9607280869dcf057c0434b579a9e1d5c6f58e1506861d2c5ab81671fca148c77388851b9d3b9ea378ee69ddf0d943544ee78eae37ac6a78b5702ce3bbc0d98ed70b0213b47734eef8eae37ac70a85431ddd51be7f285230eae37ac6a78b5702ce38541a1874b0db61b440df81b7110a373ca36c4ed09b52216388854d08d61404442888f108623b419e86270ee13f965ab87571bd6353c0b385291dd638542a181bf1fc951ae2a78da0a8d30b141618086a8cf0cf4a328506895311e41c083b48943128436684a8a8cb21144248886a82f1d5ca0b539d919e21d243fc4732739145e28b887e889b19cc226862d288a1082a31c15f049651860788086a75b1d4c0b3852d2759517e4248844905720aca2ec8bf1145506e316941b1081516e1d985cca8b30b243725457a79a2352a2ac2cf28a71d4c19c545188d614fc27f486b91ca21aaa0fc589283d513e32086df0a3d51361cc85b8a89719943b254498a66198405593c6a8730f84043487f90fe22cca1c47d191a21f42a23c7e30f471e8c0334835919620d2a22c8b311b221b241cc88910711e6e3cd87fea88722dc31648d78cce0fcca2047938f26235a43ec8e510f9502634286a289bf019ca04832888ef11d423b802e89b3137c36a84d8a8831a1432543f587ea0fc401745bd8b1216f2a1fc5910d0e0ecc38f85d4a87b090c11e85aca87716442ca821ea87313fc35f862ca86f103ca0a885f0d7e22c63cd88b10c5950d63ae862d11aa2394458543390ce223c402543186ca1a923cbc797110950be46c887ea85b0fe41fb802ea857508447454298b261654017542788f215542904865917e2192a12c655089a0fac055840ea847163c37e86690b5920462c4862d11661e4c404889f11ce0a9c2de841f0ee11e562c4883d10821e4c3ca8809113e22dc15385bd083a18b23ccc7991021202e4059421919e22829d0d3a10c59507e1cc85bc90ef228c45f8876a81b1dc4a0682a2a83b18b4441941b917e22da9e0c75104b2059c9e08770a83309641678340a82f1bfc29c8762a82b13fc207887d11ca217aa09c6930d1a4d12a08c87d11ca2352a07c8bf1019503640688bf11d5502e1938067281320dc3d1c8bd0f45501e1bd83b6861f00fc11e81db040d0c1618286cf061d5016028823f043902ce01d82850165500e3de88d30fbd500623c851a820b034c0e84103820a040c37253ff87ae10b423053fd8976130c37252afa7fa4abc1e192b4a5274a4c93a823b25094a4e11b823925254ff61e283cf25594fee01e8157010d4f8e2e383db27c517262c885c90c954fe60ed8204a7ef092430a53f58e0e0c229f9c58f0b260e4a952d3f307860f0495253f3a55a0f2495152aba7e64acc1e092aaa7e70f1c1e692a2886f10dc1bf83b4a7e3078413153ef82be0f9c9f453ed8c2a081c39b8308a7d708ac1189254a7c701449f153e980a2090404353e78202048a9f2c10102ae048a9f1c221005a0ee2266c4d1099a1b929f0c05307b6021a9efc3370be6081a9eec68f0d264aea9edc10105fa048a9ecc03b01651fa646987e8a7ab01449ea53d7847a01440ed8220a7ab088400b8086a797014411f822290ab234442a53b38e9a20ec421879b0f2e235444285010a061acc30f875c9c2f1d4c1f681671c2e1e6c41d887d275b0cfc36185049c2f1f4c42f93b3033537be3aa86690dfa1d926d9c333066a021a6c6c74f0e261dc2460c3e5010d187630e875d11aa1e6c41d88c1067218a4362461d8c3a18843628339118a233c41f4d019002218c544d3a70c561042231ce1b1a0237bc3bb877b1c32385c37a84630a722a225fbc8670c5a1e5c45c4a898eae1d8c31a93ac88c72d6c3bb8e190ef6385c37a8757151205b4231853927961d8c6d9866d17ee02dc6c6845d015614cc22590a2a7a702ac85253d18a724f2a9e7c16b02da00ba9e6c8e510754f2e2ab93c98eae11cc28c45178f26239a231c3f30a26145c6c68db30a661524225939108bb117403f8462a78f112c1f5840ea78b1c743a153c3875a00ba680cd011c354e9e33093a6a7834eac19e53a38b0e1bcc32d93a29a032d6c29485430eee1dec70c8e171a02354a9d9c583081d34065ad874f02ce4f04442879710864ecc68093c2a7670d0c9d94d01859e34029e1c74f06754f0628183ed1b194efe3aa866d0dfe0d743b253bd8b1e16aa9ddc7c911961eca9dcc1e9055209c29dbc32f06114ed61ef873ea7671bd43aa834b17ee19b43b253b18eae11e42a983f30a314ebe3ab84790aa60fcc29053ad88e6147a9d5c8e72753236441e53a7815609d29d2c2cd06714e8e0f685a2a7432364459539f859e0cfa471c8e511c54e7629c8518a73715141f583990841184612c825716f9183e30780850c21) (ReplayFast.packedGroup 6 0x3d1c7cc8ec1062610644e84bfb803e1b7436482bf040a0c1c733429d931204dc540860d0b2e275c36886470d921a8414e874317f6397400f832f040e0d8c1498e411ccf399c4a983531341399e1a4834d1291390636d804f0da2014c26e8051009a3e9473b8f471ec63e647208ec09cbb1b443648db30e85390614f84b113051ef646987bc97f7275c4c48a81026e0a740778bfb0af615cc7874bfb93862f4e7ed85811e25270e3ab853a907b2e541a48bb489fb1ea43cf429d8d4217dc30686890e7a0a7407580e508b613b4064806b0eae156c1dd883d1cba3e347b98fcb1d0e022c11b804b06220a7c1118f5886230ad440d88890f6e02fa14ec73d0d4217dc30685d70dde195c2c3874b09da13d4043804f009a01445e989c317f637cc33d8717042216ec7368f411e7a3adc44f88a1053a0c4446c88cf1166230c474862d0d8a11ac27e877114bd37ce3bb8a9697f71ddc4f24bd38eae1ddc53949c38eee265a47ac0f7025520f641e88f38a7e15042a18da2907b1d5c3f2c2a10a2f37242a28dac8543151c2a48d9e826f2a042fb860d0bae26244eb863b026e1aa428b86d10d921d0c3a58757107a1f9415080e509ea021a3f2c58718be312462985430cee1c3c3b888eb117e228c27684f51886021ca26845b18710a8636886c90e861d2c3ab883d04460a843f284f5010e116c479829f28f23dca479c75728f23a1a3f2c6d10d921d0c3ab86450c7614f42768e8f08b6111c04383b902ba054c013802b02de0722150c6d10d921d0c3a58757107a1a243918f411e7a39b411b82a1019e270c3c388f311ea22f444488190fca0adc27a808701d603bc7208ef71b3a051c05581049387161c3ab874b138637cc38785bb1142233c47487710a8e13b46e349c38eae150c7ac84f5010e116ca3c483d8b0e29bc5598a910cee1c3c4c989e10422150c73385ba8a2f2a0439e863b026e1aa42fb860d0bae26242cb89d70c8e0cbc19a8517107a36cc00f820706c60a4a41ec63b0d52191c0758363052d145e2cb820b107a021c0778516907b283c4b78ef31385145e2cb820b0b0e1d2c36d86d1010e116c75883bb17a6145c0928bfb107a33246d88cba97f72fec6d88c0897a71d5c764883d17d630242a78bd2907b3bcc41e4ec98eae3324657854f19393ac636d86d11d62049428b853d09ae3a3a28bc31b0e963b2432d883d1de6332465d870f0a2d3bce1a281ed06c63c9a41ecc8103da3cd42c08ef2904f1c3c38b8d108a2f3bf412b874b0a2e0c5c413882f11b2212441e88ef06720d1466486770ee1145e3ab874b19ea344467186770ee214941f685169dfb0b341678c6c9d932ecc5fd8b9f18121c4c16786770ee20c5c4748829919e20a2758c7570db61b4475884dd0ab63f7c2c08f169d631b6c368853d09b63a3a752c6f31d3b233c46286c48f5f23443d74e8f8eae36bc7008dbf0a96378a6d7cdaf28d6371a6d7c54d0aa236aa09bc1371b5d36c6387867709ba36c426d4e67a8561dc26d8c53d072a1dc4a1585b89b5f1b4436483690e8521dea2e8840826f2a0435085f70c1a175c4c4858713ae1d5c322863b09c604dc7008ab31c42381c6d7853d09da13d46f1855b010e11ac071844118be0e5433d8715097221dc2dc4daf8eae3804322863b1d3a150429f8dbf1bc610f422184f101c64f823d4c8d30f512d5e0718442826f2a04350860d13ae1d5c322863b16ae29bc09b853d0a92151c6d58dc7088613c4071808696af2a042fb85430c7619143a589890b0e175c3508b57026f275c4c4859715021a843068e071d3a04dc2fb87570c8a18ec10f802d1faa156c1dc8dae826f1834703873d0d4217dc3ab87231faa156c6d88439038a0ee4016837b28d204dc0ac86dd06ca4fb475285831dfa399c7588ef71d1e3c1c116804501a20c4c01a83c928153a9636e86c906123e7c7c18ec91e9e3cc475282e1062631b27eac4f128d13a767ea85831e2d381e0ae8deb81da021a6d8c6450c7610f46d7c1c708812d5e2a1804d00a62a4422086770e1e29243b888eb117e228ca2684ed14b12a0631d8a810d49251e1a68349128d2a0636486d106d21d024c4c9d70db21b4431d86c91d3a262430086a50d4616ac3a085ad049603c40208087003e092c19782bf040526264eb863b1b622624125860d0d49275e368863b0d92182c35189b787c61cfa4c4cdb106d236c474e8b570c8e18ec35486a50bee1cf45408989136e03ac14b832f13ae520c63c49d7869251ea4dbc32f136e36cc4fd8349136926de4fe8349136d26267d28daf27aa3d1c6f58a7713ae08444c44deb8db61b246d993fb008212926d7c0ef0b023c0a540c4490eae1d2c3238e151bd6353c53f8a811c0e021c197867701d6116c65a82971b5e36245f9820b0a860fbc292866104ae0d14793943704d23d8aa3bc0ef010d36c674e86c90da21d04306860b1b6251dc53f8a8128d136c65ab8e9d0d921b443a0860d0c1618ec354947f1b62072c1bb547f94fe2a0404380ef06ed51ee65a834f15e13a76a3d86011d3951ee36886c90e7e057c3a04e9d96ae18eca3d86a91d3a0cd436886c90e8605740ac82bf0dba1b24184948128fe0d24a41c353175552063bb8cb6a8ff3c0c2c18f9e9d3b18ec5ab947b0d5201d404086dd0da21b246a783350e8605641848cb5057e2fcc10583451e4e)) (q (ReplayFast.packedGroup 6 0x1d3402082a500d2005c03b8031043a204400c8979136a267c4dd85870cae0964167833904221c5c33d88410f2a22fc40689a8803301a403b8017043e23dc018821d10221d3402082a50e96197c00c898713f629d412a8eb10b12084438b867b10821e5445f8a3f101b2034451868505463b242dd441d8bae1a9200cc21f11ee00c43a5865f05961bc40348077002e0874408874d007a01042c3801912fa262c12b83390e2e20ec41f88e5119e23544628f068033087c47b80310e9607b42c380170026197c378806900ee0874408874d00e6006401f807904aa3c3c758883b11ca22443ff88d51de6168c13a875d0d0a102406383b7144a285c20e8a369e1f07b41328811043e23dc01f89ff04220d84965474b8eee1d2a72ec2110b7523de01d803f068621d44a3899f116f0d4c4a74875857e0a6a018c8751332197c3a68041054a00c439186f11396275447b897b04b20b34758858703da20ec47288910ffe20742cf85a304e20b9c1758239079a0ab40a1940a8f371e6c41d48759e1e26643a68041054a00ec01f86f11cba0afc43a82950bae094c4e589d512f63ac42c386570cfe20ec42088e5117e224446a88b70b3a1d7431683fd139d3c3e4e3874b80820a945418973057e21d454785d70e962a52783c75d0d8a148c23486f9094d3bde2c38891103a167c17385d706361d02408c59110213bce2c388910ffe167c1388ec98bae0aa435248219042200e45f88029d8305e476a4eb7a40e45340bc90449d6309649d24e8fa40a410c0bc914a902317dc38d88109d0f486c8b3817124cd09e613c864a9cef2a3c10682a905452a3e2fb8a7f8d061a92523c6f90e812706235854d0a0121c645f88709313230c82481792415230e0b8818520691d2e32b85870de21d34509874b132a096416683391076239444888d50b3a1d741fe8a368e97284c4ca8259059a0ce433d941a843f230c3a585f7151e01a400b803f00ee264410f89df148e084478d46db807a00fc36d48c393121d2c2fb8a8f0bae01041528a7f0b0e00f40348017007e01dc09b8991043e19ec52389df0e2e084478e85bb113e236446189c1065e0d9c18249c18bee2a3c4ef871700820a9453f8587007a005400b89c10de60b2c36284690df212943988e6d85aa1b92523c74b0bee291c5474e3d8ea6096419c4a8185ce225e44b88bf104126263a585f7151e00f401d8069002e00fc03b8991043e2a044ef821122ba415c4c4925490032254467880095031d2c2fb8a8f1322291e33d85d700820a9453f8587007a00fc54089c10df60cbc182830b13be0d0c1ac82c90e2e08444b68a0d0b7609543a98a4695031d2c2fb8a8f0cf6175c02082a514fe161c01d803f03da25b415f82950536094c1a18a0d0ea60b344ef8717042229b62dd8a4790ee0ce2518c63f0d51275ea078840916b07b4792474b807e1d2c45a8591151e01a400b80771322087c78d821113bd22d63a586390d4a010415288b514fd26260c28936916b1b2c3698741116a0afc4b648b583da0cbc4e048a184523d6a27ec4fd00cd21d601d803f0d4a18fc14a474b8df21d2a20ec2550cb607b420e48118d06173a3a5cab10e96291c34286a510221c2438d871d151e295c4ef86770a8e1dc447588bf101a19dc15482bf132225b4108825505451dc63a78770902301041528a7f0e96291c3428a310cb2161c09b873f09c620442768a57116a2284536852508d61c44352874f09fe220c44088bf119e22dc43a84b9072a173415f8a8f132225b433b82550c5922864508740916b1d041f68a6d114311cc3728015002e0cbc16a48118a8e13b452b474b8a9219f440889df0e260afc3a5481180820a9453f8069002e01dc4b68811151e1c6c341821d0b9d204632d8013082a01a403980c71322005c03b85b5043e20444ef80790032105403485b5076e1c3c12a867d0e9e00ec01f8211083a5034133826920d12046387865b1322095433e874f0686277c108879528aa283220ec70f0cfa1d3c10890eb259a107440842a58b1e0a923a5c03b007e0a6c1a1835913820a543a78253141a1dc416688e727520ce2364c8a1119e21ba152c6f70c0216aa09bc137007600fc540898913ae191c15286a1052a1b2236dc32f06151b262fb85d70b0e1d5c3a586db0da238f432c86c914da2ac45068a8f12da0fb412b870f0cee18b445a88b7119e22fc45088830b720e541f6807308be1494a288a570ab2202627684d68d93196401e803f0082175c36e86db0d92129c25285230e7a0c2c72e86ef0b0e1d2c404835303da1d744e8859e9ccf22fc44b4e3d946e1ddc51842a5826e00f401f8041150217dc2eb89890eae1d2c36e86db0c8a18ec36486a9054a0afc252873d061638f43bb8a369c7b00ec01f8041101239740f68f311e56101471e4e5d8eee25ca404c777138d0a96154858714da2ac45068a8f14621c3c33b82bf0cb20fb44b6899104ae18b445a88b71166233c45f88d9114223ac4048e410ee20a941ca854f017611045234e418cee16e23d0c8cb0f42019a439c87300cd274644a88cf11b50a760a88086826f26245408137053a274431d86a913ae1b4436482c528d236cc6f5c4f50e852fee7038bfb0e851f1646887c497f7056c6f549d18c761aa41b28645009a18ec029844100a2013c306859706d22fec7cf8f7b1cee) (q (ReplayFast.packedGroup 6 0xbc4091545186aa1d72a27c389108e019a303c6690dfa1d8a2d5c6070b55513629c8766a8971e5c36253df8cd24f7aa22c6f909e61d0a9b2c3eb26c9510ea1d873ea87b0d8c3b2543b849e184aa1bc24f0c2d50d6276873ea84f12e49ce8880a82b055c091541183da36c2a06c1030245502e3cf940790360ad2a00c201060d4fe6a08875ca7e708ec11688c8a49f48cc394924ea7db1e2c3d853e7825a4f963e28790a7c71c0c9de53df8dfa4ef29edc8e90ee14f5629283ed115d4e6e292939a9197112c46553c184b20d3c3ae945706794ed637f8766a75b21c444153a5898213da9cfc46b0a564e6e1f684fea6cb1d3412c834f28694c86122820aa59b1bd43a05205849a184a8d2c3ef09fd459e15e82b9010d45761f68502a1d71e7c40d82b6a19f11e428c50578cae1d7278bc259068110fe31e843e9def0dec1dc4eb1a742227a720c79709fd385e0a3940a9b631bcc77b4da18e9e36c23cac6810f2927063a8943691eb14b470b4311819e0c42472c75328cd11361f5844c91b31d44a0a48d3848e4f7a30ec74d0c3923462c78da0919f0fb49d648858ea622122d5c58f0b55233638a944c919719e49cd48c98b123c5a462c7571189231e0c488e49187061c46148bf8ea63ac245ec04711e922ee2c48e4090eb199c43a48b98e9e2702457c75128a122b60ab93da867b1d4c19e459d8b0e167208bc035022d16e62c485b883e300dc0f841f3806e07ca0f7c03703dd0e2601c8388871700e41c540ad806602b2057c033015d04b6023812c8257011c095412f808e04ba094c0470251046e01a811a817f011405f40c1808a030210ac0490429085e024821684270124109411d806a04721c6c039071907d601b81f48433012410c4119806a0462455c753273d0e76025839c873f012c1cf439b80960e6a1d1c04b07450e8602583a08b7716242dd486191b22182449c8d911251e3645e878c8ff322f43fc47ed917a1fb23d6c8bd0f59223e45e88ac903322f440c47b5917a1ed242cc8bd10b1213e46588aa9093232c42747f791961fda3e4c8cb0f9120be424882e904b212441248079092201a3edc8490fb521e6447887890cf223c43347d9911e1f6244ac8bf2885222646788cc903f233c40f4853919e2252423c84710a52176423885c84bb222412e484d911222ba40dc88910351fee44487fa8fdf22243f7478b91a61e2a3fec8d310991e2646887888fe723443f946c591921b123d3c8c70d8918b645d862c8f4b22e4316425d8ffa0972033c7a700cd1e7e3d280668f3b1e7c03347918f3a019a008c79100211e363c680108f1f1e3c008478b8f1600427efc67f2781211642288491fb723bc3b843418ea60d0219dc75306750cfe3a9833e8ebb1d343ae45038ea2140a283c7510a0d13fe3a884fe8a031d4428045058ea214122cfc5870b3d16862c385a08b47161c2d1437f80a60dfa787c0531e1d28fe3338a3e8db71bec36d41378eaa04da254c05309513f563aa944a816703a40594fcb8b1e50f27d2c053280d3e7e3ab94269f331d5ca00443780a610da7c6c23d27f13e0e04f93f09ef700f49f24f7384864f8a7b1c03d27cd0876028821c84430144110422580a208921dcc05307710ef602983bc876f014c1db43b580a60ed21ddc0530775088e0288222840b00fc102451d8eae147228dc7570a3514863ab85208a331d5c28c451f8eae147a43fc75710fd1d9e3aa8766816f00ec05b40b5807602d20f3c59503cd0e0e2c98382824700f409140c7809a031a2eac5910ba904d60278134817300ec05c45ad8b1e16b22d8c58f0b61174e2c885d28ba316442e845cf8b22173a2e6c5910b99080e01f8202841700fc1054207807e081a104c03f04110e4e02083928b5f163c2d745b38b1e16ca3b5c7550ed51da63aa87688ecb1d543b247638eaa1d8a451c03f11450a9633182a49eb31d5ca274f4f80a250ea7a3c04127e53d06a22862c8f131e240084f3da5fe4c8418991d69e6b0ee42c983810dc93cc680c912502f24692795c6e502223c7223ec47b08fa00ba793cf27253215f494d4f278b0616049b24f1d8c86190405194289e2f19dc2dd4f0f884a0dfe1bf83b69e0f1b2c369873e9de71bdc764c6010e7d397632d81ed04e137ae38e86850b2217dca2d47498e92014c26c4da18b2a190c103829494db1be46f54a3f85820ce2512c70f0e22375250bc5490a8e36822d5c6f7276a16aa4ffc71d0df226a62768742931719fc33b8c5292cb4a9c2cc926091ef13b426c47498e3a136426d8381076d1d1e3a386c70e9123960b881852075122637c84890dc9231637c84730dc922ce4598189031a404a459d19f030a42ba451c06f003e081a44ed0cf1fd605e485a483b8df213cc39f43398d0a116c354421f8d0a182c22c86a280630cbc1824019843e0104152803d00d2005c01f807700321bec19786db060a0b2436b86e3043a0d0c1ac87411022175c3a6803d00821d2c32f803104ae0ce441d884111ca22fc46a88a3116622744c348b39166275453a880d8b122032459c74d007a010444ec6ef0eba148c253480d8cf61c5c72e40318cbe1d344fd897d139627fc2c386ef04aa084433d87170b76227444f88e511b2224446a88b3006216723a5c9651296250c4a785890cf61c5c108825914d900c63ae862d07fa27a200cc21f11ee) (ReplayFast.packedGroup 6 0x20769e6881c8623012414f8310abe710bc1db55f18b323c12af7c13b025557b606c90eaabd7012c0238ec4abd302d4af3c0230245579636986df0b22164c26e84db08560edaaf0d5e12bc71c9c3948f84abc33e3c3958fe0abbf163c2c88b5b0bb62d4a061c0c308855726ae295c8abbb0cfc3158504abb7163c2ca8249040d57661248294abaf059caeac53f2ba711ac28055d185821aa2ae7c5831f6957362c18fd6ab9701cc03e80eb01e22342ae4cf0b0afa3c32ae3c5910b2613041dc42b3853e0acaae2c5810b063f3a482c9051212021aae1c3dd0725570615d824f0d4956fe1898eaeab4300f4ad055bd9e723ab416f8f8eab77163c2c895b996aa2d8c2ec8b5c871b019c423838cab6f0f74ad755b5ab6a395c0c28ea6ab6b06240c68e2eab673c842cc8f7cab6356c47888e57030a05cc75395791dd156c6ad88e3902ee062471995791c5d56c60c6818103263b54abc8e8cab5f03ac23355ad9fae1a4c7ba55ab81d6117a4dbc6d30d960f944db55a982da05aca1455a7848e081aad2c6f30b320b9aad1cfc91fba12c476855a18202567e0499428ab3b020c0408612ab371b2c3b15599910e517c19d559787de140aacac3e50d4203c42324d2f8a8e34baac9c1e305a9564618795852b1f19ac9de558d82a6132409a4a7b8e5a166453d558b87e6110aac4c4cf09aa1b92ac3c241044156160ed8202ab0703a49ec55818de21bbc608557f82aa048aabec5d528ce1732abdc5b304924ef282cd21720b205e48b0557982b23d8a976d08f25da09a499655778d3e1a64325557588d6141aa6ccdb3010e18343a354b389da52ca9fcc47129b14e7e9cf852b27f11ab6a3486ab8d5a18bc35548cd8b122332ab9c6f51fa955c623c84d6aadf035415880ad0f522052ab6c5f10d061a8aab5c867113155a6124820aaacb0d6c3b34add87c20e4a56dc87108412b561c2840a8d5f2b9c357877b15c51abeab286af15ba1bcc568877715ca1994ab446af8eee2b9456a86af0d661b9c3348763282e2b6c2a1939b0f2e23b43be8ae1054a123c779871b15be19dc3b855698eee5314572556784ae514aab2c77d15c1558e12b8ab4aac3076c10e555f8dae0c1aaaec2010cd60a4aaadc32f0e8d556623884f6aaaf0a6c14b81f704c200baaaac6d50e8920be4068211114e20bc18c55538c1a0064043555188ba119c0728446aa9f11942fb83ba8e6f1cdc39886e4aa9b04d4085c10b02121b92aa5c39b0f7321743dc554981ee046aaa3c66b0b5955163e28128aa8700cc06b8790887716fc21d83b6aa7f034c019804701ee1e743de953eaa3f093c0af873d2a3d55061f284670d371a6c34a864aaa7f061408c553d81f205c408c55298e7a0f9c30a95290b6554ee1f085a4aa531cf4a9486630c29206e38285b2888b21743e7443f887e1112159c79f10360acaa9cc08109ed54de0788466aa6b01ec27b55338252003c109553187b60eeaa97c6c70daa128aa96c15d09ed374e2ec8dd2aa57021403e8464aa531cf430b5527878e1e82a92c6350c920a4a30cc24f07ce1cf430c552389ee1be438d86e4aa4310bc06345a58b4a0e4aa8fc2d1066d043608686e4aa3b03dc08c551b83be081a181c2490052040c18195198b4e081aa8bc117001202b2a8ac7030d3616caa89d4dd0231544607c81790231543e21584d30769543604980b4aa171fbc3e055098626076410b5507822e539c0955505812a540e07580b4a7870fcc2ab852088fb11f4a7984d702664f0aa72c245040d0fd61fa94e4aa03091c10254ff8f9204aaa1cc041287130f62a18c3ca9fb03ec09452d5845608a496a54fb819e033493e54f9811e0302a7bc0db01a243728b1c035007200dc8b154f59f863d442db8fe08bdf1e7c42685eea9e711f426d4ef787aa3bdaa78c1d903dd53be14182049b8337046e854ed8156067aa75c77716c953a607380b8a9cf1ef43e354e58d0e192aa71c0df0171097612e878ea9c319fc3b854df85be411aa6ec7ad0f7d21ee1f6841089d31e8c43d84e89a4f349c2258d1ca9b707a41c285b2a9b31c1c37254d78cda53561ae8764a9a71a1c38f83b30b9953461f38618a99f07b4379859ea99b18ac1a054cb869222faa64c66d298f1bfc3b254c58e020d6c3b254c38c421d72a60c4710dc952fe0f682e6a9631974a584c99991a112c64c54bd87ea192aa00c705280152ee38f86e4a9731c149de547b8dee51eaa56c6f10cbe52b2a5bc091005d313e33f8c4e910b059c44254b58e361beaa59c71d0df551463789450a7f319749fc46fb8df60cbc3a154b18cbe2f02a57c71704222034415c82b062952b61a9875ca957162438b8e9ca9531e043bb8e24a94f095c1a69454a88f511c0e854a58f421eca9dbc6fb276d528e3248296a9430b3c19d549fa93e33041a38d5ca93f0d541a78c7ca93b0904111549b96ca1e045b1549988e2128aa4bc4b12715525603d846685170a2c32554938f7a1e72a48c201291f19ac2d9548d84ae0b3419f487384ae0cf222bc87308ad522e0fb8292a8f71c6ca3d54898fb2066a43fc87f0c6a505aa43c02505a951ee2f9947aa90b1e5c280547b8b9a174c3178fcb28f5520e239849ea9031bd438d85f30cd237bc96685ad06ba0d6c199947f83be080aa3dc21d03b616b2a3cc37b076951ae238849ea8cf090c10e545b8206)))) (q (q (ReplayFast.packedGroup 6 0x5c362eb82a90d55167e32b86ef0b3d50b637182d3285a1482240c51b0a3a12041fc802eae1711fc1fb8518abf71d4cafd57098cb2161c0f6825506a222c43ff93a69057084441597078bb6203273bce7710215c161ed83b4ac6f009412f9636ae07201c47057018bb22032ab3c2cd068a559ab7fc6f3108220fc733881f0b3e1ca417355538c16554aa91c5912a450fd62c883f488fb156423e4da18b1236824e0c3ed138159961e096649e6b014c79a444d8ca6113246cc3ed11b1234e01f88d29a5f150c697553f827654faa94c24f2a5120be38b882eadfb0f7422f48d18c622342b7dc2cf2acd5bae09f96eaadb3050cb6c414f809e053ab23c1432c8d1cee068873aacab0344b2a5651879a5942b24c13f2c9158a61149628ab3f00ecacf55c18cce5702b7cc78329515bbe0a996eeadc70924b7145a587ca1692b64c3db2d9154661249518ad370574b3b5663848e598ab4cc24f2d35595e1f09656ac97090cb4c562f87e6592aa78c22929e1572e31895caac4318c4b17560982e6588221dc3db0875233633c88ccaadb198cab6550f87ae543aa77c24529dd53ee06894faa9ef0374a7b53f38e1e4fcaa58c6512961232638788c8917b04e445e48bb8e1e22eaafbc23f044150663a99418915b00f44565561819e0ad4afb8812a92308f4ab040df81be5822382c705292151e61ea94789e1f0f5c78741378c6604da7d2c3d51f493e3601f8f8cad8f0b4cb6356f7830a45eab7ac1670a05239623588e4ade7519419f4ee784963b9ab78c393004e4f62b77c4cb0269545607580b8a86f0f94a1b95152cc15bb638185b0893b0f5c21583ba891b123424e86e4add712c407d812c979b2f343418bcea973080ca5c8204add31bdc2d656e78d0a1a9cb72c63508855b8e2d48206adc3052c3d056df8cce1a9ab6ec0e92d615b6e31f8649088d5b6616f811cadaf03aca86554f88561304aa784f6adab1cf41bb56d38c5e18fc14956a1ad420472b68c71d09c1230612688c0ad9f028404f864aad9b03c412686a1058d5b2e0778466ad9316fc21683b6ad8f0b4401756c5805a0812b61c43328ef039422f414f829e51daa39c2cf063251cca2956c18c56189c438945d08421a342dc56bf87d6102ab5ec6cd0daa1d0ab5dc3d7076d54d603f9534ad7317dc3a356b783f2079ab5ac77d16c95ace1a3833aad63024c9ec56af8a3e069c28c50cf8aaa433ab0ec0f72c395ab609c951c821f176c194410d821e0432057c4070326022c06580aead5709fc3255689882e5a22b54c7a30f7e046ab53c03907921e8ab29c3d9010d1cee047965282071cd439d8102ad4b217403356a382f2023406b84fd2d195a863e0883906510a6e1f3969c85230a4431b829aad3f11141cf569d82ba10d2b4dc15f0e7a0cdab26c39f2c9a0e2ab4cc5c704415a5e0bc968aad2b0f6c1dc56938406563c103569181ce02d22d3c7070b4d5a3e3ef87bd2a795a3606b8405015d5a2e04680aead130f0c1cd5687849e021ab1ec4730a3d1f3641c87ccac3b04e4b1e961cad0b022c06580c0ad071804b40c6630d4959fe1ec83b4acfb024406f80b4acf709249f0567988e6146ab3bc3e309ed549e0259526802b005400e8086aceb077c16a56738026006c04342ff85fe0bbc37255178f52545ab38c409015d59be1f180ef08bd0df61be8392acdb0f8c21584c1076959ae00480aeacd3048c37c8102accf1c7438d83b8accb012c1bc944eacc70bbc1035661849e1852b2fc6870b9d54f60a0953cacbb043c239816eacb70bec7bd5659812a025c32556578b520e4ab2ac41b0181561611e9584aca710640605627806a589ab28c3790b6e0e72ae8c6672ba1593e23884e0886b00ec0738086885310a421a864a87130f041bc839b071259363fe8856ac97155c28c5649896204aab23c0f905be045a13bc0810106171c30b426f84de188413b437f87b6171c1bf45a78b4e0c3ab22c79f10720c8ab21c027018d590611481d903e558fe23884ed0df21292b1ed4e7023158ee1ea843928f1230607888c0ac73023c05f48c391863ff40ba9008a9ab19b436594d4ac47588c0c581751c6558de149829901d202d2b1ac4b11da53fa67f085691fd158ce04c9428ab3f583cacf562f8c8658ba74bd61f1e423de41708e96ac63033473e562f8532376414b562d8dbe1b2c1c284a4ac5704e4b0ec0f702515866b0c8fbf07923f5a450d61d11423ce2b14c2e129e1589e3d196258f7e0462b11cedb02e63922b10c0d329cb02340564dd98b1e1654a724dd381ba033c73e4dcd8b1e16446ec8dd31b99587eb0f8e9b05b63a42b0fc2dd05be3c92b0ec235045e3c6ab0dc039006e3ca2b0cc3d1079a3ed2b0bd617030e05d474556179d3605c476d561581a6036c72855178f7a545ab09cb230bb62c82b08c03500723a7ab03d6071c92061474d5607830e581ab07c01b00d602d2b06c2fd2b4d582e02480451cd5582604880c6ac0f062c71742b38d220acaae3c3d92b8d5816b028f0d1e2a15947855605ac0a3f3c2b48fd2ac0b15fc2b68fdcac071f2c09556019e0a05c476f55ff8d4250eaafec689287557ee44a8841067d577e7f181771dd956ee2c785912b75066619d81990fb2210aaddd5bb2bbe57e62ef85e316a157d60a695f4abef1ebc05f55f581fe048a22bc41708ad569e2c785952b4d) (ReplayFast.packedGroup 6 0xfcc9e84d57b09e355a669c52f234931eec278d571ab21df43bd8d531aaa1bd47ea94d7304a0d0c5d68c7b1d923524379871d09da27fc39f831b19a6175c1658a80b0a70d747ea58518e0616b2764c7030e3a13b4764584f8eee3562c26c1e9284551b6238946cb0970094014816eb09308fca99c1e104391f263e487f72a65611e04580beb08b1b94086851102dd610e1409584b0831994c1fc6f50ec560f614296dcb07705547b156a9828a03e4b545839a08e064c8a74d01815619846804eb19d622032c1bc023306b01ec091544b8ea24f54235944ab0670d4454051a588d6152c8d258319082210c43287970fb2066ab17c4732c5d066e299816707da608c281856d0335565e0b385290a82565a43dc52d10f560be1c28113094d60b627e9608a773198cbd085f12771500ea01811cb05703dcb13582987da2252c13d4232b0a173aae0c2bb2b815cee0c2973aaef7198cbbd57e38e225f8aa5dc75729755e5638797949b1319446c454cf8cb6533ac12c6652989598e0ef9662aedf0cacbb7582387da14942074a818cb6533c0f68a80b0430504b13581f8bb6383ac0ecc4318a60e6461c581b868e0d2c5ca48b391664b0c8ac819320a55ef616797bd3015506e12c941b3015173633185f107571c7c34194d30d4a1a8c2e682c50756117ac0cc3e308bd558e12c9562b02f1a3c7af4e9d9102221c74e945f0c520cfac0ac2110f295dbe1248304ada70d14604556583c20892229c453288d1c063809564aabb19a4bb75505857e0d64100955d2da6541443a45af8be216bac09c79b274d604603d845eb01f5c3c05b83f91f3d603622596beb0170b3c71e550781ee541abf2c71f2fc9602612f821cb00f0dec1c94507a75250bc283580587c654d422f580388e64f0ab9ec67d2e7960062278d94aef71a0cbbd4bbb8a4e14c45dd54bd8d0a52f2bffc049008e0c62bfec7210dc95aceb3e8442a99b059cb594507a99a141abadc65d2eb55fe62c386592ff15fee1c984a6aff31d4c33f825911295f2637582cf064207b4ab383452f9220faa6dd4db274d5fde2288c84afeb0f7c253478f8f1e07c2bf7c6672fdd5fcebf98b8f068e2b22bf9c34506962bd2bf7c2bf05225b4cbf757f18dfe3f52a26c6ff28995fbe1499505aa0a557abf6cfa509b95faea2f88ef10861e5c235854d0ee21894283539b8a864e6abf4cbe702ce2b22b98c1670a5a5cc2bf3c665282d5f961d984e08a9f19f42a78770afc719f42a88770afc341fc943817324615f7e31a863d0d495226a448842afbb0d1c60b57db80fa01ec19b42738f3609ca2e8c6830ba15f66a2e880c8bf317e438f868307561732bebc0df03915f560a68134ae2b09641a580ab055e514c3cd9714afa70964be554bb8b2252eabe8d3cd117d5f06be08762af9f0bf41bb57cd8cce1a92be5d45328ae1d72bd0c6832f415f2640f82e6af8f0ec42ea57c580f60b1abe1c3ad070552ee23c94baaf831b3428c57bf86965beaae0c2472da65702bdec211107e20a418a57bb908a0d02a61d3a90f26530ca2957b9a83221dc40657a18cc65e82bdbc3e508bd52a6391877f29515ed634286a8af671d4c12b973d87d65cf2bd8c24304455ebe32d87a4af5b5b3c0b757ab81265a42bd4c2cd05d55e9e0f694cf112f225c175481d859a095c0f6833f103a0baa8b0c1ed06a24582bd2c65b059a0d14ab381ed2dfd1da63328768af474f3444857a18be21a92bcfc68107d622c2bcec63f052d5e6e33193bcaf33199c14a57978cce0a5abcac6770b795e4e327889486bf1c04336835f0ec95e4605b970f012e147abc7d5152e461aa228ec3f30a395e363328762af1707a4173451d8aae14727ccc5551f315e2617986e4af0f238c3ff5785807e00f41865783842216f2bc0c3db09b15dfe36684e0aefb1b2c3b2577b8be21a9a1c0c38107695de69f2812aae935b3cba45777832240b2bbac3b12af951be3c5813928dd5dce33485b2aee30ecc2ea576f808200fc2d9576d83b60a529dcd3b90b59209641288e0aed7596405b57698c821b92a16c2d128595d9eb6386e4aecb18a43609452aec71bdcb8955558d9a5552bb0c17920a15d7e5fa85d917f95d7638d85ccaeb70fac44a575990321f2a9b2c65d0d024d92babc05100a61752baac64905291fe610987f90f955d4e0428220aea30954ba1574f833a0bac40f87d49cdb00ac0168e6cae9b162433c8894ae971414315833ca30b4a540c29184abbb21f49e695dcae9304340b7574782e248d2405c2a3101616ea3c7c7ef0f1d5d1601f803b05213626329864f1b115d0e055866104e55d061f58410ae7f462c846818525395cf6330889483ef07dc14c573b8322064c94e573987de141ab9bce0d0bb63862b9ad235251e05cc8415733830e062c80a573187da1412b97d65901695c960c3818b200d5c8e07480b8ae435c84b9181892e495cb62f9871b0b9d5caeb939276ae53481c0bf9044ae4f41cc0b99226ae4b5c8c0be9206ae4744e40bb914cae434a048ba817124590ec602983b1005d5c7e07596b0ae3b1764710571b8bbe3822b8cd57b0c2e4ef27e5cfcb04415c5e03f807d0c2e080c2d657158caa09cab89c5b32af6080a467c3ed0c5a2254a2f8883119d5c463cb8502ae1f024c05b555f857e199c354548b8d8e557a254c25f291510de25484370a3d)) (q (ReplayFast.packedGroup 6 0x5c7470a577d8c625df2c50ce1503da3022c4dc58f0b22626ac4fc5270a623602c4ec5271be9626e65b85d9197934fe2918d3eb1330b341a482e6b12f090c7a758958da61b7c37086d90d9606ac0d28f2ab12701fc03e8612ad0f0c94b4394f0b0bb16442c9985c8bc716442f1575f8b1e1644baf571b8a7e37b22f1d71b0bc6176470f571b8b1e1644b8d8e128503163c2ca8281311f0914102582d83da300abe3c2cd0de6095c0f68e5d10420b9ab9bcf370b323ee2b96c6df0d965c2e1ef84a2adcb3c147268edf01a60504c16567b8b22163c30786d30d960ddcb29c74307ce4812b19c1072c6552a61f38612a91b0f8c232548987ca61ea9e9d3d30b0616049c645dfa9122d8c3c185df1c3952263c087852e6d4f4e95e857d256d3f966638cb70bb632f263dcb6b16b2176c5b04a098c6e18fc3524a05827243aa4fec0d3028206140e847758ee61dd45b149ed93ee27ae4f594a913d927de3bd89f18efa2d8a4f6c7851c4d27aeb7c8e2893430f8c7f2495387ae021a47bd261250209a482846c98c5e5b922cdc66b0be65ba21f4c8cb0d92233213cc60b0c1a021a034d391224210649c5401f942a007c3bb8a0e803f007c0358071009a014c034843f08ce28543bd8a090cca1bd43b189110a46013400f805300d210fc224806b009e01c44f584670d0a2854223877b07e628244fb86f50a8623dc7ea859b13e101a600f806b003601c44f68069142a1ddc3be877b141e281450486f530a6254c48893d913d6117c22593d280d3152450a401faca6007cb858a04803f199437f876307d21124291948d13da27ac3328685311e14f4028801d003601a400f806f00e214e437f89f7122209e43b2859b13e2130c27697c70c29166e2358c7b2e5909e6488853913ee1bfca4689ed07d2109c224852313d6199434287550a7a59ec27687650d4a27c41b4846b259a31ec369827912a50fa6291948d13da1a14029804d0882120c4889489311e27f4a4689ed13d60134342805308820fcc4fb864107d201b4028801d003601a400f806f00e2166c27b861509865f1a2cdc6ff0cb219942c3875500a22044276873708161d9435489f105920d0c1548715115e512c44186f310ca200c4d0835f12a602ac43d859b04dd623eb3d988f140a0a942478606b11f59ec29e86070a4613b429c89f113ee27ac488846b08a231ec6f7972d86ba254ab85c77d142959ee504877b14295236a469653941e58de3bb8a14a91b2854a46877b1411523620a84ed0ab6505c332877d140952263428635084e1a8a9ffc3d907c610f2240d70b279e1202452c5f72eb921e6235889f114a50bc43c91a50ae612e29f6c03f2cf5370e2a385431b853c5e33581f92c6d3896027805309c1388e9f680c09c1720342054df7ae5a19ac2f994912dd1364ea7093ab1e2d118605a80b90cce5962212c3d727fe1184212864a9ab70c4c10b4cbf80a6594a5b1cb631ab52ffe1a580ab291221ca5b1ce251bee11ccb7c8e230a72505c30393b50c6a19b46c98e0b06860d6c28f8bff16c632fc0b1825703da604ca464e2596c6356c0b38e250a865be4711988f110e517cc49548d86860d741ad8bff291a32fac49cb6302ce21cc5ff835f197e624616694cc90e70d2c439588f96c614a428183ed1b2562367d284d8b11716541128f56b11319ec15157eb8e225faac43c25706961d44b9886610d7e233ac42c65f06ae1d72c41c255274d1536055908e8a0f153423597eb0a0e0d0447398818c4e1dc2b9cc46b2e715c0643b9700af5f219cbd7587f87ae0ee2c3ec66d282d61c62398520afcb0b3437897caaf7b1c54c3857678e0e1d5c32083f92ecd5da63ab97690a415e4e1f597f911d51b0638787708d631c5cbde410b8b221c7c1d986872fca1b942ea810b2b2518762c3979288271afc35886b70d821872206c4130c3e1032c3dc5910b1e1852c3cce67299d237e1a6865f04ae210c46f852f02ce1d7435a833eaf5f161c3a982572f5d275e1f787a48547602c10889d7054561de1248204b0eb596405958738d721dc2c38c679283d61be1fb8382b0db14dc32e9450b0d7024c01758698d861ae44228f16b0cf1c1c01f803d0615145e4798516a8af515c19f5865869e618e29a97cab0c30d34567585f8d0655f2c2ec3db076d16e633d85b8b0b70774131427b84f6560a8c2c6a30d4a03c422f5087a30a421ac2cc5471a71615e342843cb0ab09d406a8270b09f0d2c5cf5797a656441c14f930eaea321943eb56878fda20daa31c5d911994d9629b9364875f0ebcabe4ef3869e2daa6acc3f30a411a7634e864a9aaf19cc33a8c3a8bbf177c2ec8e109aab0afc6a9c6010d5535261ec83b89a7f0e1424f4d33857e5e5a2d5c6630c025a0c77985ab0d46518c3a04d1baaa61d02613c3e52d0d2c462968c7a8817355c588840b282e34fa205cb111aae309c2054c7b8cc202ac46c4c278a462eb637f87629623355c3328b108817102c6aa877b1ab1102e68d840b1623354c3be8d58881731ec69993d50f2e23b429f840b0cde35643888770881731ec69993d5110621941f68d570dea1d946138b111a921804152968328460e14140840b0cc22eb2588cc7b1a6614fc2358d570cb2236458880ab29ae2eb2613cc7b1a664f5444188031aae1bd43b2834308921aa415494d716222eb4ba88c26a7a3) (q (ReplayFast.packedGroup 6 0xa8c60c46eb85461bac79d85e31ef21c9436986df0dc21b2cadf8ebf1eae619c18480ff036e06ac0e081c528523b6cbb48f011cea02240a380cd017e30b462587af02ce572e3ee81d09eaf3d5c60c55bf9eae178c7bc86d30dc2163c2c885950d960c4c7a2822127ae090c1838fb10e823f927abc5910b2a3d5c1128f449eaf178c7bc831f05ae163c2ca83131d7e56fc7ab8081029a081cb0f55bf85ae178c7bc858f0b2216542c980ff2c3e576c1038fb1010a16dc7cb813307713d5e0db81ab03823b6c7808e75019a58e43d787dd03a2048cb0b4725809e01443924f519e7e3324641834f15f53cfe79f8355068e359279fcb6d06922c6241ec83d1aca5b4c6644f3b85461b2c3188f3b1e7e30b41a7834b0eca302279fcf3f16313ad675a8ed30b6e3b1279fcf3b30c21b2c318876516d93ceea6a8c5f185a0d3c5734d1bab7e3bd2375c59118aa0a8e15185910b2a08942f186d30dc218c436595cb1e7e1bac1b2836d0eca3d146b28d1b1ac61d04b3d82bf311e0c1c41e4d1b8e461ca43958f5b31b63d42375c5910b2a08942f195cb1e7e102c2c78d510c62346c1a183671dea3cec6b186eb06425c1c641889f298a0d643c98d6516322ed4c4285371a453cee2c885e30816163c6a886d30c621b2c3a085d7101a227c44987931e763594a6a94c5176a533c6414f3b8dde195c2bd875c9a3728542f186d30c621b2c3b283771aca074c0ea87810f06358c68d8d5e8e4b3afc1898f448547578c167859105460d0c71e884128ba203479d87251c413cee31894d5298a3cea392c591152a163c7048a9704b20b3c2ca85930dde195cbe585230e4a4f3c7ac47258b226272151c6d30d96178c39287410e860f9c12c82cf0b221654112858f0c621d94151837702ba06bc0ea81b31eae08447048e2116c21bbcbe44f578c721904baf8e6b1eae00fc9f682491e96111c043841f14950a8e36586310eca1b4c2f187250e821d0c1f395e304b216442ca82250dc2163c1549205057e623c1838f3b0cf6084415198a11e353cee2c785911c122ff4bd18cbc9de73de47d8872b31aa0f9c7d147258b221c94c78858f042238243758259059e18c43658ef30eca607a779c5910e4a63c42c782111c121bacaf182cf0c620d0c71e8841107e517c733881f11c23bcc5fe97a3197a53147108b61310a14dc6c84ef3868616442c78e090dd61b7c36594d506b2388465e86570eba0c84174859d0a4660ba392d5e30b22165411285e30c72163c3188f5b1e7e183c77987250e560c847a883e731aa61ec3548f3b04923c6cc1694d5304a2e5413495151c7d60b62c88595044a578c12c82cf0b1e5d7c1a18e3d108251744068e09303f2d8471097c98cae6192bafcf1b0bc6190c370858f0c621b2c7a28293060e6282779c5912bc618c43658e1f101a227c9d4980b06861d947798e28abc716442ca82250bc61b4c31c86310d96175c3a0981f0d4a0afcc5295e31e7e1ca41b287651e8a0d3471455e38da61b2c2f185d70e82607c31886390d4a0afcc52988f0d461b842c7859131c60844c788e09152a578cbe483e31fca51a4090830aab97102c1088c2c8bc70da41b195cb0d9618c43b286390d4a178c19789ea8bc7572c2f183631f621b2c31887650c86163cad38f39052662822f1c3632b0e572c31c86430b1e18c42c885e32ebe0da4352981f1c36342c19782112b4e3c6c149982caebf0da42f186312b9618e43528c588bc71a24c7985e3065e626c2ca858f0666081c365863106c61d94c6883690c8618c4149975f31ea0d4c7b058f5855e5d7ac79c58f0b22315462c85d9189963c670f8d0f04223172c77c5811f6d63aec758fc0b1d363a4784581f8bc6163c2c88b63303e386ac76c58f0b26570ac75cfd70b6e3d32c74cef50b6e3c62c73c3cd07a63edaac3c5910b2a561a796cfb30b323cb2c71c9e5152e08444cb58d18b1e1644b8e58b5abe23c62c16ce0f305a330aaffc58f0b220f94aff4f6b9df216047b555cbb1a21cf43218631065e0da41b1836b2bb60a4cc5a98d1065e576c1b583350e7a16442ca824f0442163cc7395c931ca638c1f28211287631344ca95cab1cf163c67f98d10e7a190c318832f06d20d8c1b595db18de0a4cc7181ed174162d62c785911c1232f45fe81ed31c52fee12786d30b1e1644365943b17f662d2c72cf510b023bd2c71cf330b023bc2ae5cc19132e07b4a6c95cb16fd63462c8858f0c1e093ca4486390c626342c70d8df18122b3c1a78bb4b1bf637c6b283571631637e1a6834b16d9637640382749c2f62e470b57a3a99e5e8cab358db87ce6352760cec131b306140b98e8ab1af093ca4458d5849a61eac52c58f0b2262945fa58d38c6218e4351588f8b1e1654c4758d186d21aa2c67c6390c6251c2c50c83d3142332241ec83d319b0d4c1a68c82b197093c1f08614b19338e477c82691de1631e10282f9052d631614f8ef4b187090c1104ec19d823a32c60c3e730f53d3e11f8f4eb17f01fc03e987ab17b3db479b82691cad62ee7ae8f2104d23912c5cc233046e3c7ac5bc5910b2a0b0c11058b58c7218c435458b38da61b2c3a158b186b20ddac57c23701b20adac56cf3f0b6e3dfac55c5910b2613241dc58a99e3616647a458a78c7218c435248b586a622d2c52cc070bb62ff2af8d5f11de1628e2928e00ae3b) (ReplayFast.packedGroup 6 0xdc47c982672c513cee76f80f9102a1ef478296010282045c16b95a71e520b847c98f3b2c230dbc7b255fdab0e3d2279dc0351e0a050406c9601288d254e40a87e9022600d436f86e10b2a164cac38f4900923dfc1b48f6504560dac78281412bfa0a7c73c804d2c22254c01d80911e7600ba4a9d61106d6561c7a483691eca08ac0248953006a3934a8096e4ac230da47b295871e9200d402488150fd23dfc115836b1e0a0504afe829f037639e2afecfb50d26254ca0555e386e23e4aa80c58f0b2a099413495011e51524e1b78f92a83f013412588150f52163c2ca803f2b4e0814a7782f905ae09947268f930322545ca7281391dbe58cc7614f7f9f6a163c2ca80dd01a2035c7b28e791c9a02cca778f7f1f263ca4132962892a70efca494815ab0e3d2440a8ec30272254c01a80490f8e573c3ce8369283e3d92ae7cec30b22164c1df94931de656fc7df83c71f660ee425588bcab7f093c39e94889de70efc36986e10db216443658fb7078a579477954938b1e1644a498fb4902b20541b48f64902b2054a0fc0d92b9d20567a4822b2b7e012440a8035283e578c3ce541f8b1e16441df96d3283e3efaaf1c1412b9f0dac78255bf9e920da47b2829f2ebd524e1e796191f6e1cf4b30541fabfa0ad24a9c22b045e3d947df95ff12a53de625585910b2612bc25b8fb71a923eca5abc049045e1e724a9d5cf04330dd478240059d3e3d3c7a486e10b221b2c18d800505020844794830b05be2bca109c24d01da163c31885910d9661ec902955306e61d92002c22d0092163c2ca9611007a2d5ca0f8f792bc6254c78280ed02aa56fc10c9493064a3b0c41888370f8a1fcc109800503b21e8c794824529de39340658e79009a108c4d080871dbe3edc1eb96eb1f65254ea0f95e31ef22d5c11680490b1e16541938831106e1fcc109800503b21e8c79480d329de393210cd611029a013ca0f95e31ef200f411680ed2b7e524c19288c110623efc3f98213043207642db8f291f6609144a955e3828e52961b68f04a83f2d5cb08803d045a012432086430b1e16541898ec3009e03fca14941f038206dc0518f051cf23b7ca7781472f9258e4b0d94a4a9273ed418d86e10b1e165436595e305ae524c06b80d11c9a39e4a7780b3060d2d5eb08831b0da6163c2c886cb1ef2594c761831316ae3efc3a08cfb0bba340a5abc31b2c22594c76183131ef2018c02f83bf0da618e4320858f0b221b2cc6a92050e861a840ac8fb52bc60f0c16b8fb329266174ae38b56aca70efc01e86d30d96013c0a696d31f7e6354460982d0e85584618d86d30b1e164436582812ca60c4c7619611077e5b4c7df98d5240a1d0c350982db1563ed41e18fb2ac230c6c140965306263b0c1b68f052f923a7c79482df0286584411680490f4620dcc0fcf7906515f26066975f838239e2b83c5db1f7d5b4e1df98e7078e59eec558fb285031b84365828106123762b29ce9f028608b479481d905be084c3f988310645578e1168dd91e52076410987f31062578c78295bf2ca63a7c0a18322aca7376479495e31e0a56fc11681d904261fcc41895f51d8604f47bc8324abc73ed406d81471e520764b0d822d0092084c3f988310f225864a668326ab7f0b5c6ec8f2905b6560e1b98f929ef33de4a66c72331aa0f9c3958fb6a9273ed41168049064a20c441b87f3042600140ec87a31e5258641e1803f048a4f847d9541f862606ac7614f7f8122560a7bcc7291f7d02ce04880b29e6b124cc774ef39e6a3eca75fc0cd01b239ba45ac6390c6262dcc4b86a48dd7090ca4445e38bb617645b142a38b1e164403c82a30c29096e2c7825b19fe178c36986cb1d7e1bac3a085d7116a3bcca6a835b174231bcbd18cd89de7096c75f86eb1a223bcc67286d30d96178c3a089e50c62175c2c88d0713fe29b4679955307d20ce46754ef384b61e0c68548b58da61b2c2f187410e860f9c4f2858f19fe190c37086310b221d941bb8d1102ba3bcc45a86129de718e431886a901de554a375cebf0b1e096c67f85e30c72190c37086310d963bcc3b28d110dd61a943549489116b09241498307174222d46374ef384b6343c77987811a213bce2c7825b19fe53541ad8ba118de5e9466c4ebf84b60d944f189e50bc61b4c370858f0b2a1b2c75f87410e86346c126860b057e0b14043820502b20c1c74b8c6e9d7f1b2c31887651a221644683858f19fe178c37085951a1e176c77986eb057e0b0c5d0820506a60c1c63746eb9a1e1dfc685425b84b60d943754d1b8da6163c2c886cb2ca61d02626cd1b1df51c96c3389c6823b047402583c72925108e01e85950b260264080802e877b194432b8e0e8547163c318859100ee0064309425b85461bac75f835918320b2c5738c2d0e4a317c2c78c4d0cae1bbc2c88c550e2e0d0c2f186d30c821b7c37085930d9614d4c32875d2986189c315825b11aa21b444f93cd299a0cec625816327863e7cbb48c3b077a311429e8399283e23347bf8f67084608b42ec95609eaf095cbe54ebf85462b9c1518b7f0e4a317c2c78c4d0cae1bbc3758343185a0b3c12b97cb0a6e30ca73ac279314d1c96375835b29aa0a8c2f1858f0b2a082473a8f211d7e1c9279dc1c102213afe62681ed16fd39d61518725064253542f186d30b1e31346168b7f18ba5e8c2eb92cc8e4b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c365849e815b001474f84931f7a159c7db400f809a108a003c5910b2661fa002c00f000a07bc726812d1e0a5804b6b8fb5000e15b47de4007801e0014096960103de393478296d7021e3d9406c82191efa02b40a181b91d8603dc003811a825b003c00281a51dbe05ec09641ef801e00140c281911e0a04b61b38f92821f003c002810f1c9a06140c895831e09043e1b6800f000a3c14b008187307a3e4a007c2191efa044c11b82331eca0a047944005821e3ed410c8f7d0286001476180f7001e393405681170f7e001c3f683ce815b08647be858f0b2a0b5c16f82dd1e523e4c1448208801f001476180f7008e043c7da82191efa050c08980350b1e165406b8007022e0b5c16f8f290502576c1048f651f7e5864132869121d5001e07b80471f6a08647be8143006a16442c987bb0f7e1f143d183bf2c320f0c7d983b9095604b418998971e9100160878fb504323df40a18113006a1b842c886cb009e0a8c15888370f7e1eb40038e79008a1e743f480ad1e520c2c16f9647022e3b7c07a800f03de07cc0da8e4d04d23d945798005064a5334b8341b58b2a164c01d986a815b043c7da87ad006a0a8c10c8f7d0286001c73c80450f3a1ea415887bf009e044c31c858f0c6216542c9803f05023d940da82d7022e03d400480f9005e3b7c0498e4d015a0994c3b8f8d1f7e1a9c7a48691053e2b820dac21902260a047b280451efa050c01a858f0b2a0c3caed82091e923efc13282b2800f043c7da87ad05621efc151804f04323df40a180350b1e16540da8f65000e3ca401f96331dbe03e408b82d705ba0c3caed82091f263d247df826505122d5c72687a90bb9001e15887bf036a3d940878fb50f5a0a8c02782191efa050c01a82df2c8e045c76f8007001e58cc3ce803b0fd2393413481ee836b08647be811305023ca4b2381b51dbd1eb606e80db294a3d92158c10f1f6a1fb415883cf81ba3dfc7b28f4f1e910ac601a810f1f6a0a8c10c8f7d02861e8c0248f4904323df42c782b1061e3ca416f89068563044c37085910d964f5c18542a3877e0f3c1e1967b1f6d043e10c810f02261b84365830912a60a8c76f80f904323df408782d702261b84365830b0286045c3de87df05021f02087c2a31dbe03e410c8f7d02860ac408b87bd0fbe043c78287ad0f833d9406c81d08f5b08641518edf01f23df40a182b1022e1f0441c890b303d043e1b688a31e520a8c76f80f904323df40a182b1022e1efc3d68f65021e393413485dc821f54544518f2905463b7c07c82191efa050c15881170f8220e43df87ed1216164413281f529e23d24579810f312e3efa087c2191efa050c08748a385463b7c07c82191efa050c15881170f8220e448595db1f7e1ca419445dd811a035405642b185463b7c10c8f7d1216050c08980350da61b7c37086d90b1e16442ca85930d960b7c16e8f291f2600fc14082072bb6228c104830f05123d940428fbf04ca3d2472680d5009253943d587a12a4e5b4c7d995f31e550a8e10c8f7d02260ac416b82df1e520a04aed82a28563086408986e10d965b5c72685dd1e520c2c1588f932c4209b455b42b18432044c37086cb0bba0c2cb6b82b11e0a0dcc7948e4d0c8618c47b2829504d22ada2eec2b11e0a5b5c726893104323df44858143006a163c2c885951de6576c104830f1f7e09947a4951700921e7457985dd15e13bce10c86e102261b2c18482b112a70d9c782493181aa0db47b242b184323df40a181130562036406980cd1eca393473c8281007660f402681bd2c663a5c7de8ec31ef2541a485c58f0b22089c11d82371f7e3d9435083e50c250ac610c8f7d0286074410c8f7d0286044c01a858f0b221f7c3f087e30f7a20d440c89011e520a047b2823705620b5c08b8329000e1c8c39487a11f7e0efc9fb42b184323df408982811eca08dc0a180350b1e16442ca85932bb6082418782071f7e09947a480852a4e0ac47d9829f076e10bc73c49018fbe1ef4b6c48158b1e1654c3b83592bb50a8e36986390c621b2c7df87410d4a56ea10cc8150f52254c10c8f6506d63c1477980d91e7618c43658901287a0a8a480c8150f52254c10c8f6506d63c1477980d91e763efc7b286390c621a943478931125e56ec4db8db285471644127948907ca0a8c6d995871256242c7a4821112013cee07580e51c9a39e4a80808b0159086679d82191de73bcc4a981852dae393279dcef3102a1ef42c785951e76393401d809329de60f47948f9305c20dd47828141022e03d407b9429009e3b0a79dc8150f524fa479d8e79011602b4132988f29263ca279dd3e91e762054a0f8f2906ea3c140a09517292709b4a4953e981a6086279dc2d72b4e3ca417094929de73cec78288150f523b7c7798e4d02f24fa41ba8f64a7d30354a8094e49e773b7c7798e4d102a1ea40a096092c365404b088f929de73b7c07c95e312a620543de93e91e0a58040a0811705ae569c7948ef31e7608c411a8f652bfe3efa779c9530b22164c1df805f1de656fc7df96d3078e573c7d987cb076e1ed420a842f29f239e2779c0eb00763edcc738ef3078a3efc0a88fb3049e4f82af1c0492bf94fa61ba8f6527d2578cb0dc0f9102a1ef40bd811705ae0b84ad38f28a7d3056c4a980eb007620543f4814502723edc76183e327d2053c7a482471e52) (ReplayFast.packedGroup 6 0x1600284fb01453b0e069953d29ba3a6a753c3c30f453a861e387a29d3f190c2c786310b2a3c7cc6395a681470014c7695c501453a6e0b9968a9b9b024405a4daf81f2589a192c04f0649367e14297229aff1bccbd34d6d81b2034c7214d67829204ec7654bfb809601247a54bc5828e3e12597c0db2c61037e31c864101be071c21e40ed9fc258d47e640a3814600142c7859301da570c6bf4931849e4fea150c3012bb503b600286d30c72163c31885910d9613ec07682a107c23b7c3a1943b06ea1aa2150c4fb126206c427d89310da618e432086df0dc21b2c597843d0352068cbb482a11fa615f47ee4b358d1a56b2597c6d30dbe164477b81a909b52cae026946889f7123c24a84fa92633a2431886390d463c1c73f8e7d0d1a02ee3938b628147001405180bb000a03b44984b27853e55ba498c591082a3e9449881b31d3d2b5e7eb84191f9924263bd89328a570c4cb0e44d79d2e2422203c08b2ac103b6c7680048177164420a8fa50b1e164c784841909ad028e0518005080e02ec2c785931e120f541c940bb800a163c2c995c30176001431c86410b222f143208639017611042c780050a560f8402086d30b22246456b861517f629b400283e10b1e164430989190c7218c4a1c80ed0d512b5e12682431ece3d2c14f8ad68a5702ec31c8641164e11047e686390b1e18c42c8852a964f18e432085911789101e05180bb000a18e4320858f0c6216441ca8407164e63b42208fd70a572cc42958b2e963f04e4c1549538ff61eda23ec58f0b2211f23b9c3c52dc1135eae18f0a88fb1a8490244078146112432083950c7202ec2208407000a0e542c7859315ba1644598858f165e18e43188f1931d217645998f4f0d4d101e2038641072a18e405d844908820344051800508fa135c3b989530ee6190436f96af0ab5254e36986df0956069c0d684dd092a254a3b9c3950da61b7c3b98b2b035613823b9c1ab1d89135e073848f164e02e4a6a8b371e0e096c3b98b3488fb001405184070c820e5431c80bb0892110423e8b1f091e069c36986df09ae068473c8b2a963f1644598858f165e18e4318859307260f842958fe688fb00141ca86410c7202ec22484411232010478e9895072a1b4c36f849501fe137459584991fb212c4766440781460014203847c89f71b7c2c785930d965c2c1c944078c820e5431c80bb08921104002858f0c6216442c98b2f166213ec1c98b1b07c2101c72f852b8bb21a8c59944fb8a4619041ca86390176112422086df01ce5eac28f8b2d163602e429594d5166d11f62c7859307260f7c2b88f0c82371aa430740a3800a190436f8dcd0146046c27d8f110a3e63b478580bb0c7219042c78593072601fc1ea80b908823c24a6a847c89f763b424795c882373b5471c8ec10302126478840a39b9a001427d80a30932046c1b38b1f02f605e47244b1f9c5e05fc74d411b9c66001405184991d16064476140a3817601042c880a31f4a3d1c03883e107ba0f7cb968f1d01fe1b7c36984dd0c62190428f86cb31a61d8c41d8d67163e06040f78e311c9e3954258811a963f1b7c36984dd1f8a2c7c7ec4d678dbe190428f8ee11dc63ba423ec4190ee9028e32086390176028c0d984468147190c32080a300821b4c36f86e10db216442ca86cb00a63bdc78e813308fa125479544fb8176001431c86410b2263b427d8bc59f4a3bdc2ac844289f737340d984fa92a73ba47538ecd29f24eec45e47758eea35b42978d668eeb14b429b8daa89f7190400298ed0c7202ec22089530da61b7c37086cb2ed23a843ba84950932135c5e28d9f09f615942af8fd89b3f3f042b28fc289f73f3c7e884ad09f6367a5e2cee30abe3ba23bac0051d421904c768639017611042c785930eea2f146d74ec386ce3b6a6d7c6cb0dbe128a3bac6e10d961b4c36f9769000a63b407386390b1e18c42c9848f164e135c1c980b929aa20ec351825b0eea36ba750c6e10d961b4c36f976901ce3bb47508eab02fa3f8c05c94d50a753a86c76849509323f8c7e985711fb9254ec768591082a3e947618591082a3e94c76858f0b263a84771839307c20f7c4a98f9d02f6060c75184991fa1254e7eb8fcf0e4e175c7e086d30c721b7c31886cb06e206b41b987451d8e137435489529d43164420a8fa508323a847704edf8c72163c31885910c1e63543544ea181ce163c2c98393017202d404180231d4212640918fc503060d647cb4ea19d4205ec1b38f969b9b06946e64ec59fc63f1425b8ecc8543096c36986df0b223e9427088f305413b0e4988e9f9fa610647e44e79ab4639e425684af1d8939e67e184b71d9537366e6800531da39e424796049cf363b47858f150abe3c420dac04f020e06d26e6c0050b1e164cae18dcc9c9b3a3478881931c7137360d380051aff163c2c995c9178b0f7c1c94b278b1e164c56e4b1f9fce3b34393895389623732498c41b083e3f02485c3d93155228e36986df009e014c26e47c197762f123d6c04d296d108e07f97d4879f0564b3b432581fe50a2159c58f0b22584a0f7c5270a5207ba158c5270a522da20f7c525164d02b63bb96b4800b07bc7dc80051e0a06cc0564005800a3cd474f42a3969a14c458f42198a6614d46bf41ef815a15ec0d98f04825b18c4acd40ad9f7a02b42b08fb882372cec29a8dc6821f)) (q (ReplayFast.packedGroup 6 0x190436f86cb1d9a5abc09681b51d761d0408b8729056214d45a541b5812200447578013036a0dd4a718eb9019e398a08bced30da61b2c75d87410e520ac46fe4055835e398a008c0550026545408b80550022004c01d8005070a1b7c370858f0b2a1b2c0ec832307c60574253832529de0a148b38307003a048a192c01101920c8c0ae805507c6004c01d86390c8618c4192969b071232fc1b3829304921a94233438980aa004436986df09c21564b374325864601542768007064a004402a86390c8206cc223966e864b06bc0084323821e0766a6a801300aa5b5c37086cb0da61b7c29d97690366004208bc0550022004c00283850dbe190c31886cb022e53540ec96d706e214ec1ba93c3052659bcb0684a483b3045c00881b5800a0e1436f86430c621b2c1b8837505265834253411780aa545400940bd8712001202ac01106da06bc6e98e6f01a23da2008c0130122032408b8091064a3b5407d81b501223b54009858f0b2a02cc73280cf011e3be4a77847d1de23d3c191800501223c241bc8f1900aa017401c8ef531d20764008878b10ba1fd4b2880bd04290c960488013064a5b5c7854389870a1b2c7714325812203440dd8e6486470724109c42b1d8906d601180c9016a004a08bcf0b01a2373473240b3807616542c987ac802702cc00980d5019639bc04881af1df1004e0da80130152001c05980cb012200141c2858f0b2211f408b8f4f06ea3abc7328f0d1e3263a478484b11b9657c40dd960d1d822cf208bc1b508fa004c05480070166032c04886d30b221b2c3a28f4f022e0c941098ecb1da63aec75a8322864b1b4c36587451df616447868f1931d20c8e3968d0284273d3c369847d0d961d1405480070b2257846818cef29ea12c473c81b11cf5045e7a7836d189902a636986df022e1372009c0b301aa035c04880131e163da41ba86d30d960c8c1ec80b301ae004c06a8f69019639f47a78f4d009a0244785815d1d8e18e42c786311f020c4c1098fd701521d0435187290bc633ea191c0b30196035c0098e7d009a0244785815d01aa3da41ba832307ce084a191c0b301aa035c7b48f4f31d602a605980d701aa3da47a78f4d1d8e16447c0831319be02a458040138166035406580c907c60c8c0ae83251cde0134776838908ca1c9c73a8013018d1c9e36986df2a5a06c42704389800a0c9405980d5019639bc7768f6706f23ae402f841508663dc425b839b0712215c20480a90f7a3db4b5684931d290c96191815d07c602cc06586d30b1e18c42c886cb08fa1c9c0298eed1cc63a241ba8e711e9e39ac189832506e651a43a087650bbd0c96002858f007e0c944ea472786ea1c9c23e8f4f1d6a1fb43df8e891cf616dc73547ed9e9e1b842c7803f007a619c3f68ee1315a26d41b9961e8fdb1b84c33803d007e3d6cade8f8f06262662393c47d07c61b842c785911e9e0dd439387bf007e00f453a986713b226ecade8005070a1664c5495b306263aca3dfc04d08fa05741f186d30dbe1b2c70387412a5a138459584332a551c9e002858f0b22398c7448e6b1ce20c4c4ed8cf913b2166470382451cd10c962cc8e6886470f8c05980d5019602440648005070a163c2c88e651df20134776847d1e9e3bd4c7483231dce00fcc5a8a7486473c6475786d30b221b2c77d874106261ca468141b58166032c06b80911e1606bc73e410f800a0e14087411787ae579206fd62d000902ce0488e39016638b4067836d1c8502ce04881af1c71024602f80c9000a034c0668d6d01225854716847d1e9e397c71f8eed1c9e0de42db80b31c62037c71980fb022e0e7c22295ee822f3bb472784b70962396c72a84333031037e0028eed1c9e0de400781bd1c5e396c25b969f117902ce04880d3019a070471640919ada036c3938b2f016601347a78f9d1e9a045c06f81c10121037e2ca858f29de3cbcad08ea32c520994b6e409181b61c9c6b680050b2a163ca778f2f064616647eb8b2f009a00ec048942901921b7c3708111049a00ec36986df0b22164c06f81c72d2a4f840ac84da822f036c39385951ada163ca778f2f165e3d3c7a6804d00760244a1480f50166016c3f387ed0f7e045c763954506260da47c041179f3a00ec0da83252c2e3a8c1708116864735b41b4872701b635b45978f4f1e9a02cc7ce85950b1e53bc797805b00ba1b842c886cb1f020c1c16d8cb32c821fa4419832304223042393c5951ada1644afb80cd1d3e213473f8ef31cf600146b6847d1d1216542c794ef1cd2166436985910d9639ac2db87270e7e3812393c47d0e4e3a22426c0cd1d3e3bcc73d80051ada11f474485950b1e53bc7348599007603242c883e3109a398c7a78e6b0b6e29dc7738e71062633e2426c3e3000a033474f8ef31cf60de46b6847d1d1216542c794ef1cd2166401d805f0192013c0a98ee7010e39c411f8e6b0b6e085c428838a842f076402f805d0ff61fbc42682172c820c842f54ebf80b6017c75f4ef39d3e0324762842b1de6033474f83d71d8a10ac74298ab0ad239fa779c1cb2a1a0722776c42f1d893b8e36f84a69dc300141c28f2d0b6e62a2762c5910b265aea23ec3e508f93afe75f812a8ff30de41cd41298ff204a275fc7cb10b20e6a6b6c0d901b63afc6b68f691d3f0244a8144fb844e08e411d82351d3e3d72051c3c72a7d) (q (ReplayFast.packedGroup 6 0x21c773824d0e8101ce00b80f111823b9c3a0403fa516437c20c9288807b198c30096e88077005c027829c80631c1c1b48305061209140ef82048033095c139980a802f0ff400b82c930ce1c1c1b19784802f0c9400b86ef0cae00c401e803b12f60964be5803b00620064192834d0e16252a01dc03d00620c9400b86ef0cae00ec1a68f56807701cc01e8031064a005c377865707fa00ec01f80750eba23543bf93cd3016250c67d898c80eb00c400c8325069e1c2c47e4073807a00c400c8075064a005c3778657131e0964be5834d0e1625a201ec52300ea0ff43838b2e8033006450983fd007e00f4182835906860c9400b86ef0cae2484039407580620ff401f803d065e0c141ac892106861b6c1648325002e1bbc32b80738dc65f2a020c80d10ee602a018c0191425005e1fe870700e600ec00b803f008201dc018897d13f6206c2d887050cc608744e589e9129e0b1c50182af00ea281c2f9890f081602ac108906680eb00c402083fd13f600fc40d866314061dfc192403187fa006403a8073008201dc03c80310e0a2a12018c3fd003201d4039803f008201dc03c803110362a12018c32506462584331896700621dfc4b4403187fa252c167803f00821c1c2d885d7064a1d3401885f30e950c8e191832500322a0c1c48aac864725e41fe8019065e0c8c49e8a830cc628dcb8a8aa092f30c941fe803f0082261c40d86630f062632371c5230dc50c961928019156125ce874829f24e522de37888b692db0d24a65893710821a3cbec48b786925f4a385c03b007e0d8c1b4829087fb0ff4192801915621e0c55045af85be495a29bd703274d0ff61fe801900ea01cc03b807916562a121fec70b0b5e0ff400c8a1304b20c9400c8ab10cae0d0c49e97e5064a00645588537146d16be00c89c687fb00642d789c7064a00ec01f887500320ff45588031116d0ff61928041054a00ec01f8875002e01dc10e881112da277c4bd894b13aa273c4ec874d04aa19ec1fe496d807600fc43a801912e601dc02082a5003201d40398079150a01dc00b821d1022006401f81ed259626541088a948b5f00645568019138e00ec01f8875003225cc192801915620d4c4ca807500e6005c01f807700f208744f1833706424b7498381ed04222a142d78a9492cb25942be858122a525968cb858322a9256e0c28171206124de12c9888925f1bcca5f492583da36c49e695669243096412b894291631c34a254325803224944e38921155a1e1455088b112e628dc49e832500322a0c0f6865b132a0954055835104ea1ffc4028965142621f43ec8867033629c2492c01912422ab4c1287851541248600c89211376271a490c01912ca29c451b8041007a58fc52d93d51106200c37a832515062654a6b893d12e609540f68351274d233e10897bc8e1700644ca45e38ea2233a232c6650d5100662328777141a11943bb8041007a2a9cb1f8a570a8e1c443be8a9b0032199c4b689910cfe1dc447393a913be5efc49b44658efa11942f1870b12424efc4b34921916223f4490877b12d124863bb88b119be19642c3867f0e9e55cc1a1894f04b2233c4b2895a922b0d2c0f698132acd178e3858255064a1ddc37f896508ca19844908a79124a298c7ea80ab068623d42f1446592ca1bfc385867f1456286c48a8665304a3f543b189a508ca0d0c29189e9059a059cc3487be9243196c2c389650dfe1c2c12a867f0e9e01d4039807700f225e44978921304a3f541f68905068622544878841117d25e632d858712ca1c2c12a867f0e9e25e44bf83ed112a220cc43899f304a280a4bfca6b304a26ba4bcc96504aa19fc3a781ed2e120d449d383ed0ffe5f444fa470b864a00f4020898d130e60942c389790de61dec4c7897d059a1c2c4b2963f130a2604a25897e91630afc4584947859e5c52458c35d2e8918b6289816e88031bd4a6b43fd86a619742c381ed08024e8c1fe94ad11ba200c4a3889487fb0ff420498dd0c5910061a9865d1122226c42988b1100e236c13a84012959251e1ff82748e1700f4020870b0e22263cb1f8980914b1a0c45245af8cc616ba018c03d007e0d0c01889468b5f00fc02085ae99f70d6443a4cf98e0e33be197874099bf25b41928960937700f401f89ba963f011c58f4cb3808e4f9a626d5a527453046055825711e92a9e3bd8777154d2cbe03a803d008201e42509559094d2cae01f804114eb1c0c4edc6630b652596239803d00821bfc4b249bb86b600c24dac5871d49266613592d892cb14e4253484da2aa413c0bc920e8dc700f4020870730ce1b8c25347ed8d8e1b5425347bfab3214023d6d1572ec248423a2c96525890e2633183888e4f40248a8817322791c960a3917e86470b2419145e393f60c9450645c98cbe3d5a232c54314350e263bf8aa0864b1bf4aae4323859a1c92158c3d5300d02760638027004a026c04e85c92ea60eda0ecc0e507ae10bcb2183b6836b01f404095e727b1045e24384970dc901563be8b1280271ddc58b401181220044757801300aa004406880cf1d8e11f475c4013812200447578013022e3b1c06880dd1cc63ae4a7194d51da61b4c2c785910d960dd415f87410bbd045e04880111d5e004c36986df0dc21b2c08b96d729d259f4a6a8e630a76033cbb48eb90aae0afc22e411780223b4c0488eaf0da6) (ReplayFast.packedGroup 6 0x1ddc0198039006a20143ec8867081a160ca76893a85cb1ddc4b842858a0a0bac1b08343006600e42ee82850a76168449a8a0b137e0b34172840d0c4211242258a992abe1a1452242e5806600dc01a886310be21a440f886b0fb60b940ce831b02c627fc52a9803119629122d0c65d0b421d743bb86f113891686019803911ba236c7338865103e168c20686210c9e11246aa8a01137a0a6e37887d6850b141417585dd0d6a0d841a182850c9e16842d1892d15310a162828039000a00cc01a86f70cd60a1414d93bd0b5a4f5c144906d1cb2404485885b7132a426cb348ef7074e0eb4b33429b8cd61bdc01b86090faa583c14485b32b6e4bd42c1857d24c20a6c97c42858a0a00cc01b845d0fa61f5414492f50896290c142869325ad1f5601980370072418c2d490948fa719ac37b93bd0b5a3e949eb8289213641b42db90b08d6b0d841a1850500660afc33386b50c9e0a9401e86012d064f5c144868520da42c47d285b721351ad601980390cb2168c44c885310ce236c2068b2f13ea1124bda8a448c9f248c32789f88b47257c32c85a3137d193e53e89b30de261b441287d68bbb28bc3bb8a3485d70d0c0198037006a10041ad82eb308260fc30386350c9a1f4c2ee864f04ae09d440287d910ce06740cf816302ce1ad4b1e8a188d6b00e401989628c9f279c50085a113f10bae37a8755068600e40028033006e00d43b0853905d627cc4f3890d133a25341f68d010cc2207c43d885f10fa22bc4f7871d08e227fc372831b05920b92175c033007200d432782eb135a268c4a281670cc20674ba8887a8c9f00cc01b8039123e244c47d83ed0cc2095c13a943308210bae1668033006e00d4175890312b10bae0198037007200d417587d51a0206740b38a1885d7095c1668033006e00e401a8853103e4e8c17582e50d6a0c6c50c8a6113fe4e9c52687ff100a21ac43388cb0c42103451e89cf0c9d274630086a28b431684ab58621806600e431049cf88921804a0449b9833e258e2c1840c92bf00dc01c8657165524b64e889f4925300cc01b905d20c212c480d490382ce1ad4ba7464f806600e4514892d14d2198443d45a18c9e168244bc81b13fd1f5e01b803506925ea23e9c037006a25144af894d0de60b3444b85a28bbb00d4496890d1206248c2ec82cd139d168601b80390bb21682282c9290a0a14cc511450594462a4c282877b1515141654985dd151a14143eb8963068655cc3be8a868a0b141453385dd151a00cc01c8865081a11443e949639252141453385dd151a00cc01b8035033a058c200896313724e9c40288672892600c52049b984ae102a3e9d7e7150d1886228840c8a0b1414494852d1445141628289288b4700dc01c86f30b451416282840b0bba2a341a5834712c60d7c4dc4505806600d465f86210c3e102c0b3819d0fa621f49e6850519bf1b0c19f46b58d6a1acc019803502ce0674aee87d2997f00cc01c8035166a06743eb886510f6288a613d7870ee12cd60b3840a90430bac4108274965f00cc01c974096571bbc2d145dd8eee2a4a27ec0d5045613f42ee4ab184460894042802d076d005e00b8e749343005c4d04279802e09e2556c0172ecd2a9e00b8cbe8903005c24045ab802e16aa356c0170d592a8600b94bc9537005cbba4a95802e4f3a1d8c01707612a1600b942c829f005c0a74a83802e5b1a540c0171dcd230600b88c094f3005ca6c4a71802e56a2535c0172aad0fd600b83f494c7005ca7948d1802e234252dc0171e55295e00b8f1c946f005c7034a2b802e51a223bc01708ed286e00b93ee9427005c9f0402f802e00ba043c017010d283636b874293d308444f44a0784d643aa501c26b04ce3fb24fdc26b04ce417a4fac6ef20ad27a6bde942b2fc5278e111949d04861d1a4efc01707c651824bec04b12f9245612b8914916f0b3445b477380961dca4ecc3492fc9141e388850693ab1bccc1949cf8cb635fa4e5c3452f8d271e2248b34843314a410c49bb8b22622a40ec34510391fe61e087f888f711ecbe149af8ce2355a4d2c0cb308d0c1e3838306861b1c1c186494f88e2253a4cfc7072a3126560ab81590e8d20ae38b882a93231d34bad498f8e9e5cf24c6c6f315012076379881c930f0f94aa74985807259924c0c01707ce0934703497f8602610a141c2832db925f606d8ea692f704e407b84b70f6a580a4bcc47109da1c124b4c7831565259e31786350881258620292a6929f014c02784ed0e3a13724a5c053009e11e4b6849438ae24ae249ec57b0aee4ae2490d3d5275a232a185c7070615243e0b896469203023c06687bb0f5e1f44a7c854102d123f62fd8a7e9037005c6d94809802e309a082c143030a240408247b58f6a2164060800d07351f361bc83c107151dfe01980cb0f210a1ea8a80b5050e59623a5c4710e3a2022385c07f00fa185a382c6f909451b8e0698e9a8db70f241e89378864f00d40198ffe825f08b418983270f9a04ba2d8c5310a662db21fec71d0df250d2138c65504aa0abc1384389868a095c16681ed0de6196c46e88db11aa399c401881f279a4e8c138985504ea6264175833f079a08dc0bc81431b5d0c96013802b02dd0c8e07295208613033c06a8ff6853b04fc09e935884e704fc09540798dea175c2ec873f0e36102a03bd0df24ce0a7c93a4075802e)))) (q (q (ReplayFast.packedGroup 6 0x337a514c8e7285e23a44148ab7158e2aec55e82cd27aa2b040928ab89447150c473942f15962f0c1f687a517612866342958a94231e5c9cd452d94222fd43bd8bf10a5a1df45f74a1197e61ddc5fa4a0b83a6075413c4a0187ee0fe401749f985a20812296c665307e2eac562852d0a722f8a296cbf50a8614b243cc71904220e6443c97bc8a5b059c5de83ed0a5a140c4f9c797041927be1f687a493cf0fdc55649d78dca127c1c28004939f0d445da49bf8f0a330a4dec67b2f0526e69b4919b05c24bda4d9cb6708a22ca24d6c191208d268e10e824104861d024cec7851bf5258e6018785180d257e9328313237125660419494929b0924127830a928b07a4185493b8f02366a497c7831bf524b61e5838a923f1e046f048ed8be25e6a251d7f5094522be215855a8ce319dc3388c4e905b097cb5b482384d25822407c24b048e0a42402c30705a208723e4c0eb2e5d1e9629496f4889b16241cc844c8edb18d431e96592d2105a607d81688dcf08342a194848cdb14a42a18b350a060fb464541298cd65ba2005c22b0f921ecc05f8009001604a2311c3f30aa65b5cb59431788d626d2092c7130e3a13b44ff847107fa0c6c2eb8317024a3682106c54311da1df43bb820d0c461dc433f8c5711da150c25c877b0efa1ddc1068b630dea1d9c1a1983f0cda181c40287010dce31f458988231a391b9e47685430c4612e4380877b0efa1ddc1068b630dea1d9c1a1983f0cda1dc4313884309f2251419e8529123d188e3bd877d0eee08345b184b910861aec38989590dea1d9c3118cd48d8b1c6c2f986f70e81188e1a1892d067508363d28623041a30aa35bc3d7085e51da311c8af0f4a150c47686c10cfe1dc4389871112c6341218ac4c10ab5083645787a50a8623b4360880f0e9e083433f82590ee21adc38987111a0a33c473b8deb0c9a275c674420d927622bc2fb87a511da150c10687710e2624ba106c67d0c4622bc49d8811041a17dc38d87a50efa20b43a7876d129a307423582cf062a1b1418d86e70e8124ee3d2854311da1b044218d050e261dc4313890316bd24be388895e915f1dec3d287771a1a150c476877b0f4a1ddc4574903859e059c1a047a58cca12e45d6461182ce240a2a7c16710e512e63d289710c22150c47686c10efa148c25c891308c61c6c2c884010dea1d54402854f12761d8468e8b13104617cca4084892779208e5d78d4b03da4e9c3138d8d19a9153e4b886110a8623b4360877d0a4612e448984630e36164420086f50eaa22646f789950a9e1b94241899d0e7d153e4d182c9097218442a188ed0d821df4291891308c6164438d89950dea1d943178def0f4a25c420088230636153c6a5892f18d61c4c3b8867f1825153e2a188ed0d821df4231882d17de2e3c5e08b9d0b0e1bcc38983150a9e512c1068bcf2ee22f6a4d1c4b90c22150c47686c10efa148c48984630b221c6c4ca8def12e2100444c92cd133b175c63e8baf299e352a4cacdef08021bd43aa89948f4b18442a188ed0d821df429184b91226118c38d859108021bd43aa83431bde1e944cac32f0df64b342418493132a1b923d2c6110972150c3be852312261bd41a18765080225c432687a490771c6c2fe883a8f4b2ebc476874f133a19fc12a87710d6e1e941f68d1c933b2b4c1a88c1292e318442a188ed0d821df429184b91226118c200894512e237bc38d84010eaa5fcc19786fb13fe29b4a22848309264b34a918995860a0b44c3b49718a861df429184b90c221004489884309f2240c0b397e92df62c0a4a2c84309f20d0c1ad890302ce247ebf4956715e9240e47688431205244e20088ed0d82210cab9982506862434205891f12070cec3618902921b55cc33289128c2312e42a188ed0efa1dec360884311322d8c3328945304a1bfc7ea98530686248c4b886111a6e173448683aa8c2318440b3833c92e3314420588bf197125ae361833a928b150c47687110ee219fc3bd877d16c612e44219825182a2b8cc488c288973150c476877b09721ddc68688af8e261dc433f8c5a89731df44a288af09721ddc4ac89638bee257e1fe8cf092b31ddc68444b9928a148c2a188ed0efa1c4423587710c4a19fc3bb84b8915f2514291854311da1df438987710a9e1ddc312867f12b211ac25cc8af11024e7437c8c570e3622942fb83950e7e138c25c49598eee253662b8c391bd6310a4a2c54311da1b044a287130ee219fc3bb8c52928b1ddc2a188ed0d82341249dc35b18f924d61ad8af4925b0d0c0b38e3d15c1248e5658af72ace2c5248fc40b02ce2bccab38ac692271c6c2fb8a8f06de4b32486cc7f1762175ca678d4c8d8319dc36049038f7e0cf435d988091f71d5434186650c9521a63c187851bc610046f040c388b6030a429d65927b1209637f84a48fff10f41f295508faf0f9423347d58b8a4f5a3e9c0ab10ca200ca6d840c8d6b4f540b396f28c9f02ac3308ddd1b9234ec2288167059a095cc11833f279a217a310d00f2a2a25922eec1d503a6021a2d6c6610156059cc18833e8b471984401886501562a222d0c75130510bae1c7811f005d0b96091802904050a1623b838284eb14141758343050a0d642ee8033006e00e401a82e5126a282c4b582570cc209d440287d910ce26e2172c2e50cba00cc01b87770b4209d412b8a108b43) (ReplayFast.packedGroup 6 0x1994ab986852862199410f862708b6225c18b98250d660b3c27a899b04f11ace2eb860d0d6613d4482c60d062e55cc1a19825080209e4482894904ae5f9c4ff89b10d6a26aa44bc5d705ce0c5c20097a30d5f13d413c86af12ed1ace17383170802225cbd189550d65225ec1289a70d6713d404346af862e610429184012fce27fc27a827912ae23fc4ae846b0cdf059c37346278cca55cc3428eee8b7b2bb4bd18abc8b4759cc00a816e8723031c0e44105872216649549193269e041484b4391a58e468c9af810521650c6612b956728aa319a173d5730cca6094c2088970c024f7c35783170b460b3c2de8319121a148c13a97e70c4e153ca2f88ef10861e5c41f881f02ce00f40f483430dea3b242478391230a23cc39f87470cde1404384831b0d6611ac3b882e719491abe30086852d060dbc4f745a38b7a0c5c18c890d304a55ccc20852304ea225c30097e70c4e153c1a193df070a00f40f488410b46059c6728ec92fd6336a313c60127be0e1401e81e93082148cab983430c4e319cab388410b463372313c2570c024f7c1c2803d03d26104291957306861a2439182cf28a62104a2e85a3191230bc6c08a1d12a235e22ded7e7062e55cc1a198250802189c3578b8b173616f445f46af862e189c12c8319112e1804c2085232ae60d0c2008167067a210c2de8797174222e41fe8b988c4f5f9c18c8317304a10045b78b7116f262442dec3170802517c47785bd0c4e09645bf871314461dc22dec84128ba503c18b9573121a61042918275068660943448401127e2e545fe897516fe1c5c33d82110d6224dc40682a70b7a0c7418f86ae927f517c477890d080224fc5bd86c114475f9c2a18b78927f20fc4148317059e1c4cbff945f11de210444b9573121a6104291827506861a2420094e1127e288c1b796830d0a15245e64a238c024f7cc2089ef891e1d1a49fc67f0e265174a0782110d6224dc4069473054e5e54483c23b027a1abe06783c721d50c6644b8601062e55cc1a1890d0802558c18c8ab9156a2b3c5638713301619fc10886b1126e2104a2f947306360aa4a07945d11de4b34b4182a72f2a1b0438e8685083e12dc5e44319880255cc18b95630686609418c94532ace0b3c5744319862e1c8cab9890d3082148c13a8343304a1a24420883f28ba20a449f86af15d22b445798907059e1c4c10886b1126e2034bca831927e60ab41e3813d0bdd1abe3918689121a6094ab983433082148c13a8317112e1804420945d127e517c477883f103e00f40f482cd0d5e27bc58086c11d92151c57f46af8d5e2b7c17386c10636151c966871d15b127be41f88290e461a2448698252ae60d0cc20852304ea0c5c44b86011082517449f8713059a5ffca2f88ef10ca4f7ca70895113de0dbc966871d0a8e2cf24f7c3850a46354cb4184490d0a2c8c59886612d7d254610886b1126e2034bca93f3063e0ab44a8493f96122d8449f8ae715f61c5c33d82110d6224dc156880d0b7a0c7418f8951878e17ba44bc89716b2100429683172fce25442a788430fb21e5c4208865112e55cc1a18d8b033702ac330819a92a337b444bc4010a5a0c5c486895113de225cbf38d76912f243418b84010a5a55cc4a889ef04ae0d0cc1286652fce29946f28ca70b1219dcab3884128be200cbd988ef2e86369436082a9043e151c6e08339112d27be2a788430f2e288c6c1854313dd288e2a7945f11de150c360498d84ae19842f1495184ae60945a88af10b1219dcbf39567168a2c8442086610b41244e2cc83cd0bdd11b635586a50d0a606218bc3170c024f7cab99841091e0d8c3a34317921a102c2c4982508da244c18b8cd91aa2320cbf383fd0e2e1bcc6a38d23289634ea18bc46d122655cc486840b0cee1c3c3a798410a460d0cc1284012fce0ff469786c111d623a44738803285e0c5c63b8b0d18462ea469e8d1703da620a18bc9511a3231c418b8d1492a30fb427f846b174e34c463a8b0b2e123082489d8410a46609436197e707fa25444c683ed08de34bc7208912931b332c1658c7092a331dc1658cce91c70d8c4ff446f99b20b2c641446d88da6094200846f17061af61658b9688df11b435e85d7121a102c2c4982508de0b2c6068c790cf6203412a97e70cb6227c9d08c7707da31c2237c90d081660946308afd18365f9c33d8ccf19960fb4237446d8bae55cc486840b0686609420086f511c611b43a1831b12a2288ca578c61131a3342511cc0d131a30924a8cb97295e2dca236c90d0bae55cc2058343304a100438e97e708da34bc36088eb1cce517446489511446533c5cb880d16e5288e606821118c12546668880d1849238e00f860b09ea28ac00f84f504f213b4bf385d7121a102cc1286650802254469786c1067223ac733945d11c62334666880d18412546ab9890d08160d0cc1284012fce11b62c48cd9176a320c6a38d230e2e11b2471cba518e6533c692480182ce33da237c60119a25c2460d446d8bae18046a8898d0de60c6ca2589ff1a750976a678801274d07ae38f859127f20b44abe41658a86239ca1788eb28ba238c2968587304a288cc2086f52ae62434291834304ea28a451789511746102c5c1939b07da4f5433b86c308da11bc2818ba70b4205941fe871d0bae36c45cb81eb101a0972517d3a9285e059c3d285010c56)) (q (ReplayFast.packedGroup 6 0xc5e38e84d9062e1cfc1d9943a92af0da4976895704ce09b483d4957933241924a3cc4b1bf636045f6894719ed1abe49f836b020a1174357894912ad1abe37a8767036e1aba1c3c345070d255e22e92b90afa4afa4a4c5830b024e3a49fc1051bde1d1c37a87430e365674b5e86711ec624fc1f084a4927f04146f787470dea1d0c38d9205034a0dda338c6f50eca18c46f7876708020cbc29c89950dae522c9fa811f09261d1cc3b802502de0cbc37a87670eca18c44ca86d727ea124c3a3871b1bde0414a4582490c260f942009877004a02dc4ff802d2d2a047cbea8f8d0e1214e431a862f0e4624fc4a487ff0d6619c24a4c55b0362259a338c5d70ffe19c49c7938323f24c5c9ab813d096204ba338c949136619c43b888eb28ba254458e8b1b119a2c8a4a8c45108962cca4a4c57d249a4db40bf90aa927f0cbc37a87670eca18c44ca86d727ea124c3a3871b1bde0414a4582490c26100444b837691571df46f3436f8b0e0dba3cdc79b11552436847918d030a4a7a482d81b159d23ce13688e58b3214b244bc07f010a0b1a3f2cd5f190635445da846f163201e44ea46af8a721acc336c71d28d9196e6938451089e344a313c6270d261a3c9244627a4521a349174489940643b41348ff288db1a3c99d436f8696263218bc71d2f021cfa173c039006e00cc82d41df83be4da42b7929883bf15ac2c1929e82cb077c473836f080204149d4956702c909c638d85910eaa181c2f9948109124f7a0efc2e704e20c5c0ef8d2308020b5c343846d0e361bd416683452ace4f343138d8a83bf0c5c69182cd062e364418b81051b2e0b9c18b86690caa0d146c5865b1aea1c740ef46698bb25e8a32dc6690c0e148c59494171b02059c2dec53f08d61efa0efc25b2ace4f341a282d708021bd4a088d8b1bde0d8c30386690dea1d543a192cd0906123c39b976303be16ca18bc27105ce0c5cab393cd068a0b3416b810508021bd42de877d1af6150c36084630e361a1c2368d850c4f196ca08446d8e3611b22dec1050efa559c9e68345059a1bd4a0b887f0c9a19a429e8d850d82504438d846284e309c46b781050efa35a2138c2e7020a0dbc138867d0a921df43b8871319c109c60828d972ace210c3cb93cd068a0b3437a865504e21c74a088d8b0c0e2ca4acb85391b0109c632a95671082200c9e68257068a0b343a986f51aea16f46c8871b282230cc6c582710be661322ded45d28c65d346c583ef0cd2505c6c0446d8be6609a1b7cd23062f04143be8d1c85cf1004082816597821df45e3410588021bd448695730cca60941a1831705ce04140b2846d070e2efc4aa8bc70b7a1b042a48547176e0dbc5dc45bd921a0594200957306860c5c17381050dea1994c12846d070e239c9d488bf16e911b61a18b851916318c64996fb275611b22cbc3630e8511b64d386c10a92151c6428c8706df0dbc9e24165820a0b9c18b95730686609448686f502ca11b41b187470e86175c384871d0b7a189c6348c650cee151c2cb87708c4f0d0cb7d88411086517ca2e879711de6094313880d0d82151c6074627b04a2bcc33697e7195116f612b982518de2bec65282cf0d6a5f9c658459784ae19642c3982511d6239c2d093a92fce0c62236d57306c610040b29825020a2e044868b8d0e2e55cc55b83173082148c1a186f50e861c745ca8b890cee151c3b888e7145e5f9c5c54165aae60d0c18b82e7020a0e1c37982cd0b0e24342008165158e2ae438b97e71586512c4718ac082cb55cc1b1816486df087c1b7833910350596bf381050dea1d0c4ff87090b7a041437a87430e121d1c2eb957306860c5c17383870de619642cb8587121a1004391846d17b22f5c33b854302ca1dc2236c2cd2896151c5f28b9b0d8223ac473945d2752203423645bdaae60d0c18b82e7020a0e1c37982cd0b0e10045f6944b17c10e1e16697a32ace175c420883f0e8e399c40f831b1899041608285d705ce0c5c2de97a32ae60e1c064840106c61aba2dec6652ae60d94c208627070e0324c0c86a90c720414398860b06c61bd43aa8897090613d4a2c8904870f55cc1b38365020a1cc4173859708026094ab4860b121a1994c2083630c4e0c5c3a987230a4609d41a186f50eaa16f43f28257112e5f9c4ff848307762394479884128a60b2416786e50c72001445a8bfb2f1e0e1cc648e17317523965778c97192a14fc0b383ed11c9066e3cb87d9033523ce32d858707d6263cba68cbc912f0b9c3f2865b062e095c3138753304a24346428c8b112e2104ba683ef2fce322244bd8252ae60c5c1a19453059e318a3f2c1050bae10044869573304a0d8c3138b85170e2e344ff83e9171116f6ab9810505ce10042eb890d30820d8c31383170a465e8c3f2889f2fce27fc2de884110861e5c44b865911e62f2c55f8bc90a7e059c8ae48f387d623cc5f29597158d23ce3a988cd2e9a09645bb4897976e2efc4668bb88fcb4ea42ded57306860c5c45f81050bae0b9cbd18401121a60941b186272fce27fc2368ac1158e16f41f48abe88db62445bc4105aae60d94200890d2ae61994c12984105ce0d8c966871d0c4e165c24784930d121aaca8a966f08da01f4072820b04465f9c2ad86b3020a4b64967906521e24b8c11b808b06211ace47987e48c4f609433295730d0a189cb4c94708c4f) (q (ReplayFast.packedGroup 6 0x4064823904102720c4c11682df2d0d238e09e812e91b3150c59d48b9914a102a455c16f30de00ba44dc911069a24e244cc46b284e46922d5c6f70b55201e0ad80ef10111ffe38397888fcb01344d04145828a05240a5914e8883190431c84408b5316a4b6296568f7f014c1ed89308ecf03ac1ee81552a065454b078087004e07fcae1475181d65bf2387c5a92cc6530235fc0812f891ad612e864a8a0f059c28345d982e20cfa281c167067e519445c4099804a0262110c1e3044113fe27a84f31ec65fea251c1670f7d10069098583248d0ece2b5856f24190c6e870926b053e49f218bc583233509c60bb8171233d059616682cf18dd0416041812309450156082870f00a9041643f81bf0dcd01561d9805506b60d0c082840102ca09c418b8bb516fe2b3c5f68be10bb20c6612c86b4862f0c6c1f6820d0a4a1e5c9ea85031582059c5d3427182ca0ecc0828751062e1f940b2805506b60d0c082831928be23bc360877d08c632ac5a48271122a22aa18bc66107da0834292879709fe4f5435f83170efa30fa3a8c165076601541ad810508021d443b38d5f1a762c6422887348ecf0d0c2ec825728a6210442188650f2e066c9ea8b428ea31d446a3470f876601541ad8343020a100429e887f02ca1bd44c7895d0cd2559c420884310ca1c3c3a8c947169d1c3e29f819b16851bd637a85430a8e2f5a37acbed0a7e2f82373c539282e18d4b1e46bd8052048a35dd6bd09491abe389870f0e2233b2345d2430b06483a33bc2cd0d79176635d8343059a0b3c2ec8c0b18de3f7c6334671a142160c827416580aa0d6c0b246699a7614fc6a3416183a6058232dc0e3010d193e2be925e8c231844946857d251518462c1858126a5176649a877d15f51686809908505be41922a7c2570d69145e27684710e3a57d4b34946d09ba1564c2e43b391c60152199c55510fd09760f282630133008c16a407980a2090c04340558dea1d9c29c80551bde01e46f68def00aa01e408288aa80f3145c1d981ed00aa193c04c81050802153c1a889151a820ccc03c862b04b9153e28b83b300aa1bd43b2864d020a2d2458686690d5e1c6c5a3451780aa10040828be70efa2fb218bc3ed0cfe09542d0888311d661cc27f40559bde015418b8d51062e01542a7864f076637bc1a295671082210c432819b16b10c5e02a854f0ea20ecc32786f50eca193418b82cd2ace245428b883f0e121c744da846b16850c5e02a8b190c9e0fb42a783b300aa026408284010666357a02ac54f0c220ecc32780990dea1d943268def020a100402a8d4b161e02ac106845110ce608a02ac3ed0dea1d9432686350c5e1d9c2918def00aa02ac199820d0f2e219c9ea840f1a6a196c27683fd13fe156418b87fe866702ac1a881ed0dea1d9432687670a4601e4a6788991136219c403840f0d2609ba03cc6f50eca18bc6f787670bae01e42ec849308160ccc38d8f8d0b9d18461d9864f0dea1d943268def020a0b341a282572ace21044218865100618442c389152f46145c72e85a10e361a2c33b8b5a8c23066c3be8b528a9f1bd43b385230766193c1f6854f0ce2150c3088401020a1df4564461182ce0d1cb8886108ce3153c20081050efa2eba2a7c401176a04142008c03080237bc29685870c9e19c437a87650c9a153c4828acf0bc609645bf454f880219d45bf43b38c9e19c420083b317162e0c5ca83ed0ce21bd43b38401156e25c42a187970f490ece08286710766193c33886f50eca19343b38523020a1004373877d15f611441f680ab081e217c9e6854f19051b9e63e8af52fe63042327c67102cb04140b28c8d0efa324a199c35103da458490b905902e253a492d40998c9e0ccc04c81630ce21bd43b3852311b2150c10686e70f2e11ac28183ed09da321a46cc3330ce204146618c930c9e0ccc04c8671080211442768b9515f62574652873588d62c42327c3330ce204141d9ccab0efa32c2199c0990ce21bd43b286310ece1d54199810d09060eca199c333037e1bd40b287670132124c200970f0ce21d9431a862f1bde041439a832509e6599caa8843d034a0ddc99089b90c9e2542199c33301320414276898e8fcb1df46a046af859a145e1a2892486671bd40b2876701321004b8781630ce21d9431a86310c5e148c3aa832509e613b424181bf0666145c0dd84472cce11a608683b38dca521c0b7433386660ecc5f68be1176a2e842358905059e1efa1d9c3510a990cce5a18b4f16122b3c58c846b05960d143df4099837e026218dc77d17cd0c5e38e83b3074e510a04cc3170d5e1bd43b2862f1bde19c4200893f0666082c3b38f7b2e1e058c32686350a460264224831b06d606ec22382b1094a11a446c87e5159d2366486864f070e2e1446c8b8a8fcb1b9c561464f921a0e1c83282e120250e1e0c8818b22b10c6e6f78671127e3dec357809908920c5c18d8105070e26344c743878dea1d9c33887650c9a148c6f7810508021f945678b95178e2fb4c4883ed0a7e21045f0886515aa58fa18bc6f50d5e37bc3388401127e0ccc105831b2e1e04144ab81b7062e26543f2895d12ea0d141c381650a7e193c5ac4995836e0c5c4c7c77d1b85026637a87650c6a18bc6f7843d08860ac404c965d09492636b1f82b10e9525de2a18547194125d66f683871a8d2576658853f1949) (ReplayFast.packedGroup 6 0x46725ecc5ff010d271ead689c70d1e3da25ebd22922e605c493e4a41a7ba29020f7c21903dd2f3e2398d58979b06240c7817722792f2e179947e971b2f2c5c69005031645c25e5d277208a06448a64bc984d249725e1d1f726aa4c5488b8b9d827a002a5c6c185030e41ca590cb21171a42340b9923a96f3060c0cb902c964305d40c78b78963b2c848d08185216127e658e89f9031a06248024b33973a2cca5d3cb99178645224adcba712b605cc8024bc3830a40fa568cad1178240340b99140978305c40c2903695a34834826817915a12c7e58f90bc93f341e40c2917485474fd44fc830483df07bc15148ff8a1a14ea44dc89b11fd2efe12f8480977b05ec9084bb982fa48325dbca8327e9002e189800a9047011c4114bad85a20c2a5d5c04b008e46fa5d4c947148a1e82569c153020d2b165628ad325a608d49934ad7918e45140b990109223057c19b48c395ae3a22393c8c30e4e2444bbb9134974f256c89c4ba3a066061489d4b9dae6642440c2918e97370214a9c4b9982e205cc80a4b8f9d8238e4c6c8e2f02e238ca5c6c18d02ee40d25c0cb81022d2e1e335971897030bd45914b7b849a196a5bcc18b20752dde828817f24212dd68138185225d2dce8268193256d2dc6ae3844096df40340c6919896a745cc0bd9228963b4a0458e914c96a3051c26f4b498372070c52b42998c62190c14c4b47a30e05c491b4b458c6a528a59ec62f2f392cee5a28b3b167a3ffc0cb9156968b2d140c58187031e40425a2d73f031206348044b3d832a5cec8284b3ba0925cec8a84b33a542456c0c8905496371a245994a7da4a605c48d049b3936629f24a8c68912a2113c58d4b35a2b641540bc9214966757e4adc4b3187b20eea145c27d05152cbe0b882e0965705e48264b2382b25032590c189031a405258fc18503123fda58ec19320892c3e0c99054961b161c2c48e08961707741044af18e06551a146c28d2d552b8631a9754890b1214576839295871bcc2ce97d11121299e0a09446850b0a140174a5583c60892170d68f13a90b6e16d82e1230e0b7c97445af85be4d5216ed14d0b5e49d216dc2e105ba0b6c8b242e1a5be45f417093469373012c024804521e526c601a80390066402a4bed6932a362b0a2f2ca55136117862f085e5270a0f049be4823809626e22cccaf10b321f7c3f187a90f7a2b845858a67201a208c8b24453936616640e887e308a625f411b8231239525f64d9859912fa11448d6912b1d864082229c9b303a21f7c3de80472d5a114c585c2370462457a53eca7d224a04f48a74b03889e5fda580c2270446251a57fcaff15e12b165698ac495ff04ec0a391d30d22479a52ac0d914a926c652a80dd01aa41324cdc9b1264e4b6c16f91788b3300d401b803320011156344860f252616644cd80d508aa4132526d8b5319214b236dc0050522390c7b08f7511e63c7a2ccd2930b3249f452690448bcf0f649d245e587861b6a2f0c5e50bce17847024af395da0eda578c13b028e4782577c2370456499a576c5931cd92ba64ea87df0f7a5ab4a9e91b295c354f4b5691ae95bf00e401b91cc95b349d48dc92650a564532556c04715592ad630b860f04925dca1dcc43f07e20ee2522c0471569290e06c8a428b3316648a949ef93de290a4d9c1411489266e4cd92ad2382454c4d992ba95ab08c411b925893371a444cd49ef81ba27ba569c239046208dc56092e495a3454c24992b6801b00e43d087ab081259c4006944e95932b2499883c126692b261e683c7265d2b165608abe9337266c1e192b2949b112406b8a4c958716543724ac1844e56444a34abf846608ec96d4599a29a1a448ad438d806e16641e6838c956b012c02491ce955b012402290c29513011c5444a9980a208fc0434a93a9be4102546c045219910168ea840523ad2a2e2c18581266d25262b78948951301148604725828a1c92543c08b2ca929f60a18141027246ea534c3c90715196e026865a94cf45044be913e94cb1a348ef4a61a0fa1a3483a4a5594aa034c06d907494ab411406b927c946b28d486e80cb2089293693e928523720f4458f4a45828e04ec8934a43a9f653dc87b4a41a4fa1a349424a3da2f21a348b94a3581a603347f749b1a50a45e44d8907c945f0f9c27b4a298d5e1dc21f0c3e106f60ac42f983b694471df460343b185a20b4c54183b10705287618996449407050cb5049ef819e43821eac05307aa021a4eac14103a1047601a823901b2050408e49b9808a431a472c26911c926d606780d51fd526ce1e38b1e818303043d795ca93630504a0189fc9357012c7504107820e04d24d3c693214d1116344844493431a4c8ce499ba2b62c7c8e446f78cd61bdc9de49778a8e14fc5a7495d92ee25724ccc4f70956265645e94e72d59263e1ec84c91313054c27b47f987925a8a39dc4190e761ee43fc497ba09e05fc90749758e0e0bdc37249718092011486d495792ae4c8c11892e092af08cc11b92d6928f251c4ab823904564c2a4abc94725fa08bc9934947845a08ec11b9304927f076ca0244458efa27aa1d0c4b12c9211141d048c38e4e062c461493596c611442278d6a924b1c7c26e491182f605fc7ff472793121c9a005c29f0015100620f897a825f04bc80343b38766100218bc56f062d04be0a38ffb025e400a482d0431ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f9e347903e94cb29945f34c75a09a318e45e94752d2d2f263ee87df0f8a1ea45e486e3235e22f48a04bc9a06e408c5b8c0fb2bdd1b7625e8af28d6b1b7435a4ac58efa1e0c6ce48c7a09a2f2493e41178e4a045a018c36500611c963678c848c5b527463141cb8396231a237c1410e4905960b2846e8143028431640c38d0a030a311c623275d1dfe022877e927b158449e42298452542255fc09b27e123ee09c95488edb2dc45624645846e2afa2d4c2490b511826322876c88f7164447d41298c1204a21f8c3f108f501ce1f18072821715640854c29806a5aa254dc71f15352e0697d826921652bc67548af11e25121692c8269208d11563be87831a2110f60bb81731cad00361b1843d09da121421e800d08aa59f4574445588aa125c27684450eaa04b45c04ae98986132c0e4448581ce11141ae80b888ab13b422284eb08e210f430386ff0ec6129c1478393004e02da21ec4ed088a003422a8ae9092a125c27684eb1f321a243aa87630c0e04b4317863517021c7c26184c7156a10f42424ae988aa003434483e32d962f6c22e806b01ca15640e480ff14ae13b45748444965b18ec322844695d3125c2ac81c909961d545c0445586ce1152242cc2916362cb44a8939488ab13b42758471001a1a243d68c750bca111430384850e3e131c265860f1636115457489a098eb003427684eb08e21a2422e84670ab203940e484cb088a12163aa86ff0c0e1c0424284a6985f1dec5654aff8a6614a461745e18efa3252006c1bb00191666363977e801b13b4006855510fe1112006c00d192e1bfc3b1828f2e1d003664b87550dfe181c3b1862f0c6218d42f0800d0ab2111a006cc970eaa1bfc30387630c62178427684ef0d12117400681a1034e593c38f860f0b322bfc3808f6295ff31d4596846c8bc311c426382b11702129a006c9b5192e1bfc3b186310c0e1d5427684eb09de1a2422e80f31942040424a8b810e3e130c26384cb02de183c41196730b3229044d385e1044e2bfc0c68579001a2cb49bd4ca1992e181c37f84eb08e2129c1928392992f13b42224c958f06317a646c5c7156104363aa810c99171d541ad8468958b190431c8442821b04340b74ac195822b12644c559087d30d680c8269236915062a085490a8630d22a0cc4b0a8230ea596cc891672150c5964c898a8215245a74c23a50a45348dc80f7250649ec61184b7136a3afcadb837924f105a60478168990f44341e3910a947b28f43134c858dba1b845c049698efa25a2236d41308da4e5263cc7830efa2db263ac9a10326269a639c0cd01b243ea56acad524ae08cc93a40a3a2ee4d1483d933301464772484c909128131c66e085472e3517d615885f51ded2bc60c481711dd507fe0ff8af098cf14d42948c489827319c6098177031a40f2609d2130302414a5e6c0f31825236646c8977168523664bb88d8977b2ef45e69213031e49425e6c17503064b0a5ded29f247a05dc9b8419598e206545de915702ea45125decbcd030644d20cacc71032a061c5de4c7198e245445e6918a98e3065494e8171247531ae0a3813b23c909c66358271242605f48ac427184e206248a34c6ba4a2467c0b892c298d3577c78a4c67a15e49440b992c284d7099c135904098cb31940ba818f1dd531967d581771db9318ea48822505a20c1a630d6dd167531460a0918094032804b1e496192c241423d6c7ad118e31448168193226931460c0817d1ffd2dcea7c968520592dbe5b78b7322a52dbe5b781850312428a627c3cd078e4642094c1ff0251305660a927c989b0a8c1054c3f820205ba614c599134e06043134c0f981e4e02612c32f06ed306ec38853a963b059c1d94a7d94fa4b12587c1f90b6528d658e92c5161e456a19ec33d08151fae95591c92566456c20090e885c3189c34885e514820b844d041f58fd607d24add2a518351a364d98b2b0d1a1a4c4ad49b5936a28d2611cc1b078e49ea610d0471fd64064005904298374a0c93d90dd229a10048dc4c0f883e445a346cbc10d1a303a5e0c69322991a36349926524ea4114346927897472e8c0b98171200d2cae595914117824832595cb2b178205cc8064b2b9656454a60ad22905c245ca609d5d9010d30466088a4097cf2f9c8eb4c11934e06144d0410da9aa04320cac195179a05f49054bd792b63ada348ca410c4e2f5c0b88690981f1a4c9034c0d8d961b8436f8a5a9817631473248c7918e1eb40bb818d1ff926d606c89b497eb05e40be817b2119290e12f829493df290c4f74bf3b012524414a4bc3a6722f0c067911697d74324880831321e928ce01c803725e11496519852514dd2f8e2928bea95af2b5c5f14b7796422ddc94e4bf195da0ed25e1cbc326712fbe0138d4894cb1a4c5324a6194c240fc0c6925294c305cc0bb90b0934f298434789a697cf1a3c8fd4ad980e201b427b40e381c61a4c56c4a3daa7a268651e868f13412f963c1878516d12ee6378939e8b5f1c1c17d87408b3316bc2cc4ad795ae2ee48a945af8d2616ba5edc3e308cd2b5e5ed8be28ff343dc347911a8d1b08b43fc45af8d1a4d0a2ccd3390d1e4e4a295d2f50b5e4662229c1d108a61662071d1c122a64a2c295926a80eb038c03a4691947a1a444d047ad95ae1eb25f1d245233205c495b4bdb831205dc8a04bd78c4e29045eb81710d1e) (ReplayFast.packedGroup 6 0x35847088cc5103a30121a9c357170507ee0fd8cca86070d341a98aea83f70c0c23997910ed232e40df963d278607ec2d88ac10a6a2dda0fdc47303f61c122d8c56316ee16c42b1853315a31dec6cc456395a22da2181c4730cce0afc2b181bf2c7a199c3ab863d07ee54945a284610f9201ecb6f96572906128436387070606048a2d8c5b11b39158e3ab85190ac618f46664cdb95ca5f74615494395ba570c35345638ac6250a66ad1c5256212c495e4ccfb1261f5a665cccb27a532e665c8cbe98d71be4a414bbf8eae0fcc2ab8bbf194d0a76635829d2389250e4a18ccf0ad215b49c64943a57a4b0c2b292b68ac7158c4a142e5810660420fdc3f707f21be4a4195c307ba00f422f807d00f60b940fd82ea99a308e42f74cbf997e159c2b792bc922708d44894ccfa72215fc9cb4ccd8f922d12665c5770af615cc95a4cb98ac232e24a1cccb12864afa46bc75711ad158e2ae85630abe4ad2665c5750af24e3a65fd3970b024b0a65cc5730af64afa4f9c9f327a932ae5b1877b16cd32a60729818994f199ca2040a38e0e11e40514c958a5214d44804c15a9c602dca8a80970885073e2bd81cd039e3052645ceeb19133c4c0b98e58990f45dc0c2907a96eb2dd48e24c85a2324cec9ab9317001647e263acb2d0926304a58fcb1f21c91b8e3bd86e298c741b48b5818524dd308e29a85291bf130567c48f6f1eaa3a0c0058ece8dc71e043714c118e3e617a596cb2d22b2414c0bc92128e774d3488192350e764d42071c56f01c52f9e29485331af52f266cb844b1b712f063428464975742948cd8179248d101689890bf080a460a5c3cc5d0cf6387a5c2c18502e2405c471902e965b2cb48a3817320252cb60c2817120792c6ebd18b1495d30b7c1348b8495832b043c08ad18ef62db2560cb690eee2daa55ac0050812100c7284a9d8c7218c476f86a294cb321c1e683c12225290e158977b1f49132e16a84cb148528f6570829504c20a12511c3c7079a4dda4cdd21125624394953873b256d263e1f383e30d4d25ce342844692a3254494080d520a1254606c80d320f124066fe877b1c011ffe1f196c28ff30f9c1f186aa8f5300141e683c11f9917ee2fd94d28dc735946648c5f1a22388419086b08d2319045388f9e80eb01d43f286a88d1b3f442c18f108b831ddc49c42c1a9d62d9a15dc2bb0582021a2dfc6350c7a1aa2260c3850549114e31e83f915c2540c3544451818618d419c4405801645b2200d3ab29c10ec62e497cb0713195c296431791ba0e24c3c425d954a1ddc54e4075809a01d20f5c451089e35ba006c3650019038e2b592b6801b00343be825a801b0d9c00640a3876252ea006c0a307ce0034276848f09221a240718ab50889038e006847101c613b438f8445092214e464540e3801a13b4071844508e21244b3e8ae90eaa0d741ad810d8dca042e04c80b681c7028c1f3800d09da124c34481eb0922123c08684450a721d8455a8c8508e21d5438f86e50d120d741ad80e30c32547cb8940e388e2042c38f86e513622bb404c825d07f6192c2df85c117561a34071410d86c613b40f5810d001a124c4d981c7136a0c5c4d984c1091e12442918689088a1a4c3aa835d06b64ff464286e315a251fc2294317891e1a242558bd703a232143ee83170f8a1014200410d801a124c344877d190a1e140868b6a83d7028c27683e7001a124c0a9848f0d1212444c784c5097e013c0e0869103d603cc04386e38922148c222877d0d261d841ae835b15a255ec5678b6b15f62c64bd28b588d2307044da8491131e131425f84930d122f5c0f5843f12a230520f5cbdb08ba1c2c596810b0d0e07aa2f2c0e517b5154e1bc83c1073d132e3ff967488db430414f91b687674f941d94405917a04ac07d91388803101480e43b3917a04ac07d9134862f179418b81d10fbe1ea45e48693192a46a4371901c862f179418b91c1241a31d48a943178d262f048dc920718c64112170c855073d0886471926a821b0ecc0b8831681471a2408683e32d9611c4006849109da04341f184930d1256bc5ed845d00fa0394a69855908da11143aa853906ba0d6c105877d0146132c37297db19160884170840120aa4a14931897304d22dfa200c68f17ae2c6a170cbe71636154c4cd40a38d120034276810d08da111422e835b17b601f41ae820b0ec214e43aa8559082a0394064848f09220f8c24995af190a0b841b18ac10146308c34787eb258d028e051855323be4d14564917921fa100499a45538f0a15bc5c08a2281471a3c2b780a288db1174247847109220f8c9ef93e32dda1a4429d862f0c6618d43ff855308d91a4622e94d317b601f423883e327c65bb45c3862f0c6618d4a3f93fd0dca11b6263955085c3131c2169748821b13b40068493021a13144c781ab08da0b84b3e8c89036e268452086270d2228f407c890112a21fe2170c1b705c10436006849309de13ac24884ed134229944cc8c11021a1824bd594e906ba32867cf853a821b003434880932e1e32842618555021a23fa650ca410ade11b2608c00d0926268427784eb1332269c6088179034a189a64bc1790c4d1ed645e87b50f95325609d81d10fba32543e288bd200932563ee87df0f8a1ea4b35812a990b2f6c22e80e50ab207225f3cbd7190a2f9c3478b98990b06140b9868f2291)) (q (ReplayFast.packedGroup 6 0x88c14786d7105a2a541c788ab291e563c1d2828b0e6e17742168948851f1be4c229675291e123c2cb421b84b61c6cc0183a90d0e5d5c462816b0aae59d416a81e30436173c2ee828f03be1ce4b6b8290851f0ea438d86872eae600c0b5825b118a0b5410d85dd03c6173c2eb875707e6097c3258df72c5e148c7328d892cea059437c81630aae0994391828f06c606dc3a18783158a17842498d651992385412c86751586161cafd83ff0b4215bc482496d942a2acc55289c9132e27944b68a969ccb389c1de8e639abe389c66188b718b121a64348ddc925f24bc7004e5d989637d41088cf69c8714d42948e009c8302dcc1b80b89c6338c4720818d02ee40c2720d22d02e641e2718d207250206048224e07ae6a381c0c681772065381e70392089c5b38b4718818902ee44ea718d747230138b6904928f02fa453a70bce1723024a3c0c290829c2f60e40c4818d200d381e0c090469c0b5ca40ba818b206137ae838922502e649d26f3d07f2dee4a1a60ac685182937960558d808e331c5438c8d069ba752b4c368bc697130d541ab8b889b9b21b43c9986c859719fc16594ab27b5372eb6687469b8733241a88c089b4b328c1a88bde99fb0d1c67e4d3f859a2fa4296846b1a7e1bcc6c64cfd8e1a370a5c9c70d1ade36046e18c9286df366c6038e1306de37fa2ffc34706962e4a1d4c687075217f4bae421b8e3617fc10d965e93af059c6f18d9d19921c3423589d71e7e36823cdc2570f365d0a2f1c2590cf619742f14cd38dde5f2a2a8c5510e22538447393a911d60facbb297b30802602cbfc8c6d173e541467e4ba3852a0d82328c087145623f2297c3990e2a1624328874d0a5e152c6698da52d82220a2f9d36326c212bc8f44507995e3bf4283459b8be62e8ca3d42018402166a6e1c46b02ce152c6d08d3e9b83331462d8db3868e100263bc355069e31da6d8c4af095a47ca6d7c65d2f9525ae4b5974a9b4b0fbca0e91a49b430b343768d8d8ea63a7269fc1672e71275e235973091230484515459d9122235432b86ef13ea1674291838518d5224e36989d68ebb1bbc44987930b3a34fc3ae4d85879a0e2a309d8930c26284c1f2843e9b0720ec40d4ba3a8f21bda486cba3121935fe341872097972f2cbfe45e782b2179a51fd2b7248a05cc85142bb947e1a14333960f0576554cbe64d7bab62045a45fd6171e01100620088be9af33c5475581851cb50aeeb0782bb2e4522be4578493070d352e0c2909c98d31b7c3698d4a921b453c823817924110e1e1c3890c977b2ef41388c69022d35b622f85be9347078c4d14387870e414c0c390129ad3189c5208173134d356624996789aaf41c40c2916e9a9b543405a809730e1352e3708a712ed126ee7c58e851ee23b444dd8b9d819e2e72003c639000e111a6a0c6350c7a1a8a69ec6b326e134d636b8a469a631c1c9fa86d70e8134be0b6816b0902123c4554d258d9a1b543a0451f9a4a147a64bd07f22f605e491849a19342325c4d34d27a88a01e45234d258eae18d431e972e9a3b160c88a4cdd857e5f3221bc3d7086d09de1ed827700f13136947915705be49824ebc6cb0dc21b7c4eb4a07846e08e49a549499292281a5e9c58117a525264a48cdc940f252495f856b2569246e1248c4c8e0b1c146048781180d1c163bd87771809181611b8a068c071814301808688eb128438284752aaa54ec300894287730ee448d96e687731a1422196e70bee0ee268bcb3d0522199cbe685a7061e076cbd08fca9a2b2cf4b418d149a071a14b4095c29a034cb4884829f26211f5e1e683c127111ce607886a10fad1cce39c87330dc933b631b863f0d4d09b6826929904da497266ec57d0ace4ae261fc57d23812f4e2be920c9777160c99b4b138b06490a004c10f00112c3e21181c8950b2a149fa4959812630fa48dc3db087d22be9b8929f031a423a3dbc5f10e411dce8248181241519ae3358b0e80134ed40044287827e0a1a218d4070f6d0a1e0a591ba83f733b493f90e3251a470c5ce926c8183051c09d91e2801332e40e28cb9018207ec2ad80091a06332c5e9843101e21dcc1438b768ee7332c1b4855b15822bac4ac8d00801332e466581fb038e156c20a8d03115e030466e8b770ee6002494e8ac115d60cbc5894009977600223b9c29d0012484495e928f21ca4a0466a92b1046e033ca7c891b0ee61eca66ec0eb018207ec2ad84311a0602d40118bd308c22564160819519ba048a060c1fb03dd002663981d10fba1ebc3e28d17018253e4004924b248259248d84d198eee1dec6ef4d17a1b24474866911101f659225f1cd2f0cd12eee0a4813b23f91f065dd8be30f81337e8218cdf20a9345615f866710ea0a5c407825f040d2b362399790868b2c5c57c8345159907ee0fd8cca999b047c50041fb9a0607ec68a963c858331e41604b1396261df43c18ccc98fb5fcc5d7835118f934561f9845c9a273cfc641834f19912c4ea4f8af516ca0d245894d03837e32e2680c8c10e8d2f260f58bc899f74204812831320d533b667680d9019a43e2676d27f019e438a670c32f13d9337e2db904a959304f48e14a6595920a7c5324cdd984a27b244bc8972a6d0796c2d826303ca0c1a666cf3f19912e0e1668d9296d31bec36b93b68713197c1c44aeb88b2116c40d947d0e8d2076ac986e48b63) (q (ReplayFast.packedGroup 6 0x54c0af9019152612cc10587d30f4d1676855856f06ce413a129cd2304a6351a2a6c21f1bf60b5629482d487ff37fc29483fe8a6f1404137877b17d214a45d882cb868e2212137c26f17da301c5da8529059514069e8841188ca104423acd19123e378a232c5370eee1dec66244118e0a0d44208854f1c860ffc3c084751c011046382835113da155c60a836108221ddc3bd85470a9a3662208c9ed3006058c2ab8c150e0a0d4419e84e70f0210446ce856f0ad602ac82490892d36422a19ec3511ac6095c19e442d86a235d469d8dc9059a095c2d64353869e0d4a208c55707e627b49b68685051630545cd93ff0bba22ba1ffcdff1ac610b460343198a6614a46c042e387fe0b545da80ab1a450b5623582d485b30dccb4d846485ab0b340b382d48523366c6638dff1ac6301c208826fb036273a0cfc46b0a520d449ea80ab1622220c44384490b06200c3ed86a9033e0aa4ba1826f0c520b64171944a84a714fc23585290dda139c386835127aa02ac58888831102221c2248583100622243ed86a90d46067c15485d704de0b7c39740c380420c6406186ff30a5030e2a7853704a6030c3c082911bc1094e2a7825b0d0a33742eb980311ae094c280454f8eee1dec6ef8d610e22151c6e0450182c6344c29b833d0a021e046f1453799921e04663450182c60cf427386ed0f023594166833f107e2224280870d0e5d14061908d10867b366c7148d6330da0b34a2b433982ce3682148cd9b0522358a18cc021277e27b2165c46b0a7e059c3868da10a010a4616683471bfe0c6462e421f9abe1e146b140c39aca38a44eb8e0080430084148821f00aa0ce4061868503de0b2c19e877718850cf619e87771ae50cf633f85430e9e0fb43bb8bdf04aa198405589c108920cf465197091b9d0cf633189d08673015433380c3057e2a3c35782cb0a861ddc6518d3918860d1c7ef42cb8eee371a10fc05500420a4406182cb043e1ddc65784c10671087e2a38711095a1ddc10f83398eee151c38889f31a423f7c61842cb80420a4406182cb0eee141c64042cb8d0a0afcb418667151e151c3888339068e0d546a2846b05950ce633382bf151e1a14b4181ef0a8e1c443bb821f08d62214165c74f1856102c6a786f30596335a10fcc491b663512061c055067a600c061833917123692061c3f30aae0a2c53880c30d0a199caaf82bf11ae337410f8a8f04a6175c505881b28fa0d0c0dd8973072a1ddc6ea8cf11a7222ec43b9454867b0154c01833d06721ddc260c4ad0bfe3202256c351068e0d545d9433d87e6155c1458a7102c6151c38880c30d0a199caaf82bf11ae337410f8a8f04a6175c505881b28fa0d0c0dd8973072a1ddc4c5877111d6239ca2e93a911760cf2148c05505211046166854e881f37e44428d5c852300841d2829100421df43bb8df913e636521d2c77d06771ddc6ed429180aa008414887770efa3302148c02105220cec3be8dda86771ddc0104291b006058c38885470eee1df46ae8b8318ad0086010829100aa0cec1d48e43074a378c6528dc917c235d46e9865f07da02ac46e8e6710ca200c207841108920e14152859d1ba10e961d48e43098212b429f83a508ea52b437888d5273e21f4aeb8d22895b351c7008bed1b02095c6e984ad0a6d13061d4895d199232c45ca8c930cc202ac9ea939f11061bbc4328cb7098221ea2cec1ed299e5c3413744ad83d207b401e8dec8677008402a829106760154721892f0b3a320c66484ad1729167602a892f0752390c23a87831abe300c256c8df02ce1e5caea44759aca3024216c2cd04ae059c19f94652ba90ffe6f28bec8753370cc66835517290e966048bb9178d0a460108055107a0ce4148433b9bc61e0c6ee433980aa0d84342855707e6600c19c845927fe28640d18f268673600c1f985570516030c40d81a503be0ddc57584f514550a460b280552c5e148c1488e272962398a148c783158a17846b297151811066625684b723d9008602a84151a26066414886850cce0afc19c821f2d062a3c58680211a76378c6e48c451aea178c6eb402199ba183412d813708c20cec33382bf151e09945f983a50d8e1b54398860d2d0614ec3448e4308ea127cafa8ef70726008401683251416081c4a88e31197e33544ab82b7038e1604409911d21521ebcb4243a584b604dc230860d0a76390c68986f914da1d0cba4955300ea59a43d6899706ce5e5a19dc2bf06c63452148c8691a26066414842d59b1a5752148ce431a26059414887831abe37ec62c8d0b3016059c29f93b28523390c6b28e0102ce35942de8e00851f441c8f7934904374cac5ce930e8333066469d8de3194a311429a8d750cba22da0ccc55707e6086c0cc828b809a014c4b941998cce0afc547871902ca600c0b1825b11ae097c3428cdd3186175cb41821f04a6155c1f980c3177e206caa985230a2213d40dd81b712e605841ca81130516359462f8e211a22066410885810ade4c6a145c28b185a56046d78c3285171be4145833b10824f34a2e859d0b723822145cd510816195c3ae889f0b71086eb17821b12da600c0b6816b0aae1d5c12d85230a221be4147812905163c5c16a8a95071e22acac783a50e661cdc2ee83772a6e2522147ce650f06178422a8d651c423854b80980a85171be4288816d02d6155c1f987570252) (ReplayFast.packedGroup 6 0x232c6fa42e98cca531c1a1877b1726348a165d7e70185082e34186650be255b437e918507ba4ef20f6c44b162107ae06180550042082c01081eb018607b43bd870d08d614a427c8d2d07fe0d1c19c41ed8dfe14a402a8dbd1a520b341a3850304ae535c5e841eb8186015401081eb0a6607b20f5c0c30dfe008417494d703d65f9c3bd8dac83d7030c010830f0a7211ccbc8877b08ba35bc6dc8bd503d60b2a187cdad0ef2369a174c0551b5235acbf3987d0a7211cc22e893517a25e44165c0ab2145082e64f877b193507b66b7877b1ad5030e06181ed19461ddc65241ed8042030c0f68cc919223204232877d198204dc1058cb50596141a105cc81193a0a94105947918da51ec66d89e919750b2e64e8c81192233242a3871108e61674210979329c1082e33e8551182d07b601080c308ca1ddc0f6874d19260fac32e87831986082c15f866719063064547868104b232f42c48f411195082e29a8b950752512442f886510d6237446589f5197a32dc2fb820a83db1ddc64f40c383da11d40f6854f0185082e331870311da6144a3c95850ba1030e06181ed004236fc1058d9d0a6638a43948d65059a344c4f5854509ce1bb422582cb0e0a095ca24886310be219440f93cd111a0ba419f81710b090b2e2eb8d65059a344c376866719ba1a0c71088cb0bb621bc70a881f2f166142105c20b0a663672105c9eb041638a427389eb1aca0b346ce8d651a2636fc2a283e91c4217c470a85870cb2317c1f5844b0ea61a0412c979f2bf6217c44593c702e61612105cd131c52139c6df8d9d08960fa4710868319ba0d849b5980526dd030e3bb802103da082c165878118ba1e046cd80c330da175c18b88da8187366cc3680c311ba387c432868319ba0c3a18bd4210f02358c12c83550de214d44668e1f0d060c5c2f88e130cae276218bcd6319ba0d847d793651b350c3e60394491b350b2e3c08dbc84175be40f6c02103da082c1658a171a720d1c69c8c4308021c4c67842cb8eee07b2105c1ed00421c442a38777061e156c1658317072a36cc1c0867d0a8e1c44624981d18ce082a1cac67d0a8e1c446a2852904160e541cc88b8862f0b2c2a3841085ab1bcc16a42cb9a5636ac3ba82ca861f00840f68777062e1134251830f0a8e1c446d98777186210862a3842118a5128e010877d0a8e1c442268db318ad11363be8d5d061e102c69085470843232c43888eb0d810c3e3ab830e862f00840f687770a8e1c446958db318710c3e239859c83db00840f68de31b4634ec689830f1bae16243788d7526ca3112187c53514be297438d87831bba1a0c2fb85ab19ba374418b8be083db344c01081ed0d66390c1878d651c020b341f7c46b09450c3e01081ed1c861acc68986f1061e113421083ef0816351c38a83990cf2082a210cd130de2113428087831bf6108423145019abe102c6a386730a5d11366968dad1b6a108638a82d4861f156c359830f0703229409b883b070216721ffcd2d2bae36b2187cbc907fd07b66898021084236fc22681ed1c423674465886f284234444678c5e83db1a245598d650e4616d438d8683102217dc45285ab061e3374a3c8e1506c230240f692e725de1e1c1e688f1109e17b411d82391395113601084211b7e359471385011b3a38842a287530a66232c1f48653089a21b42eb971d04ae2184604980d070a1bda280c021084236fc713844f0ce635943a98d131b3a117429983eb0ca614041b08c091f36095c5fb94248a0335946898c5f1b7e0fac33982cd0ea609642cd8e150c3a210471e44218eae344c01085010a6e11cc2ce85ad07df0b3437885350842374c46e886510e20fbc2e48bc688430b342a286f10a6a1534c36945113ea364430d861f1b160e646aa84490842530c436454d91ba219416686f10b72030c2a68c328b7314d46c88c550cba60349b28385054a2c322d6c40b0186348a2cec6f90e36229441d8bf08a9b23549e68e3c8a6f1e0c6cb865d0a6a398a280c0211a5a35bcc3688d5279a532c61d4317862e27d2259c529234910b61cc820a88230ffc225980087ff117429d81ef27210fbe465944917f9082e1f791a51132220c2be8ada8187373446540218042030c105825308220ffc3bd93d1084f32b46478c7f06330d2c18c43ff84a6320cc0d85011962324c18cc2570156198447a425397221dec5ca420b8042030c105825306a2140416c877b1b8a34dc166825702ce0cfc420884310ca066c6b842d9885a094e5ee877b17c1082e01080c30822140429b820b0ef61c442a3877d16c61a14332819f0a8e1c441a882cd04ae36cc62385290a05067e68f819f1a85082e01080c30822140429b835107fe1c343c286ed0a9a1994342825b0eaa0c64bc782e304a60b546c086610dfe531cbc684b3084e2e6c16c8483091e082c4ed88ed1795082e12b82cd0dda0d446f6820b03da208482096ff0bb1109e37684e70e1a0d9c729835105aa360412b82cd0ea60c6412d8671209e1124213842b0c9642642ce87d310821e9c19f84b502e24094afa86208b3b37b458581ed20c112ce280853706a210441ff870d0f0a1bb42a684e706321994342978f05c61bfcbc694c704a60b546c08257059a1d4c2ce8b9b05b2124c24784b318ea612c101971320ca07b46f644b397360d442b7856b1c6e3ffc826845909ee)))) (q (q (ReplayFast.packedGroup 6 0x126c00181c7038a00842ac837709560b94054842c85cb184411085830b0216b468e858507a902a61ae875f09320f94332875505ca117c054812300fa1c7c01497130c2912b624d86650042156435286ab0d0612b411184d1810a01f422f43b393623cc495583b2895b000c0e381c509a210b65eb890d08de1c2c2c0842d095a2e74896470b9e622e7444e44d1838a071c2ce8aad09361994352868316021aac1bb835d0ebe1d5400189b50042156434484ab01520b9424c84d102464f8c01480f504120b9c2a8858107aa16ac38587d7212605cc91f470b8f46502c3e5829f0256432a381cb7f174208445fe4551955a4aac5d487a3102e1f2c09591b908da0ad2274c58109d20f141e592a28007071c0e2802106ee12ac001849b0cca0d74a8a86a90d561a0cbd88965044214062c1858102e2490a110c61103f615f43958221187d126e010830f8aaa14ea001c37700060d747204003838a00842ac83770d120d842dc84710932126c144955f0d5618ec34197b100060c3c26e400386ee0d8413281c7038a008425584d10c22167400192af0aa2140437ecbbb1a3a4c4c2c2cb9d23e9000e55680030b0616045198bbb0b0a57b2001caad13de07ec56a857d000649f219cc47106711bde26e82b1093d1bce01c803725e51b460f0976c8cfb5d6415b4675a2424d049008673973a4c72338c4c31645194e9d895f51ec655e417284d90a6e290ca4146298c52051c6284629a51e050c8ab46218a6e526230fd5f5020255e423884d90a6e136c24f86d10da61c7c7d286850562198cbd6416189de058230ec8f70e8a14b230dd5f50cd914be29792348c0f4d2491a817f210517fe8e2902702e646c22fecc7712010fbe6f3972507dd00fe944914f2376437c01f92a50f69178e2fe85e3208d02a617280a9281917f60ba818b206507e60fc86148be344a48b490b9173a45c219fc33f23050fbe1f792868bc705fc90445d9891e290c26c45d18b9e14dc25245cf891e62322dec231046e08ac96445b9aa06025c650438d85ce26d455687a1071a205cb9382b7056a122414f906902e648722d6d075245205cc93e45aba45605cc83b4003856e43ac40b800329fe2b7a2cec287039a07ea210c2370841166e8349169030a49a22c2c22b046e4c222a8c57f07920f0c9ba454f93de4a94875895a8a9b425c0c29192897b57d4393446f88de3a3a16dc325097a0b6c1db45378d8e1b3426d42cba11a0b2c91d452fa36243649168b9d2445141e5bb8b2116f21dca20bc417181d0626283818902ee44fa283d19502e2490220dd0e524de47149478b9d2501105e20b841b2221140e8e39283252249c45ce90e6862f012c0228317221e43bc8858a7b222513e68158185226509de13b85c70e151306256900f02e6450a256c18502e240e2237c46f200605cc89b446f830a05c4817442184563a1a0c3c1870841113e7f890b7030a437a0a2c46f028a140a1ead22102e641aa1d4c2250446009403e80c686a713042568352850f05241434347a5360ea491c42db8b2211a216ac12917562d4c16d89fb089d04a61a382d481630dec158960f02523c5c1ea80b1005d024e04984f88a074a340a1814722a910b67fa842d21c514061e283cb26e50e061c0929a89f3612c531813302dd12ce827819122a9128e02380452189113e5ca8543171511362fe8bd8885b061485d4421968e4a62208cedd1e0605cc72543ffac463c021aad34723d64ca41aa910487df26b48a743e980de01b419b43a982e6422a1a8d1ab21aa2e7490e4347868e0d4463e844f17490e560bf904c871b49dc9f5929524b60e349504381a31206148454355973a4c320c3c35502ea061c8a04355a41a05ec8a9421ba20e086c8f7433fa52206148424339abea124c26d43178096011487f430f87b62bca174c4d90e92136c1ed955485c70b3c1f742d9a6da12c48f842d596063262165c17923150a460aa940c84df45c48398179244d082e2db8e0283db0f5cb6541eb8ab634f20cfcc371b6634a2061d4652b2d00860cf80210186015437f97e730a607ac6e28d3703da35c20f5d7e70dfe614c02a81eb0ef632920f5c77b05b1067e0618055033e2d8c01081ea83db0c645ee419f8042067a0f5c77d1bc1067e3bd87851bb9008606181eb0a8a0154010819f041609bc656846b00aa1bfcc298c8f03da2e42137c0c32fce082e0cf8021018601545b1877d198d067e0cf80c30dfe614c02a80212fce1dec1298c8319620c64649419f804204163bd89be8043067c061805503d61bfc01094d7020a2d8c3be8290820b01543bd821f19fa2672010c19f08e6030c29c987d00425e4422e86ff00aa1b9c43f860702d6069c0828ccb09ee2e6cabc94d102be2dbc51a8e170e5224d20cfc0c303d60084165866500aa151437f94c730a60d0c137868304160b8c148867d0e220b54174819f17610ba6225854505d211ac0b38b111a7d0ba61f58be91bd25ebca2442d59afa347c16a8d8685c71bfcc29826f0b2219943aa86832ed65e3429194c70686156c02a854509ce1c3437682e90ef6112c17190ab300a4292137c6ff2f1a148cc2980550a8a09bc1488711061e112c19c8921062e36cc6a143399be21cd45fc43179242311a187c7110cfa15146be842d1b1d09be37f985300aa0ba43bd826f2892217c43e886b0966) (ReplayFast.packedGroup 6 0x2f341d993ed13621194371839113ba153c18e803e87f3325429d83f1963e2dd470b8c63173a27e21d4c56f190e153420289851a950ce623885d10c410ba60df81a500423d8cabc8083010201b403d88d105d2194c24c894908be235c1f8825f15290ba629d861e8513000c0d2837706c206ec0db81bf00420a2419c89b3075201fc03e806b00f6032422880eb0d5a574434182e90c2a29d41d9c5bf004217648678c950722106a174c71d09da0ba21d4d50d00050e462b7858319090ce60df89591ec601ec6a6400380060e4415f94e3004206bc1b281c70382141c393833909261c7c26c81d983b225221c8c00306da000c15f972306ca008428387272bea07242aa97f10a750d466be8de91a862fa448a8cac8263339466c831919ed000e001827102610c2633286ab0d4a1a14c0c845f07ba209215bc77b17422dfc5fe8321105509c61b397f084df34443c08d0e839f10b410e41798c6e28c2098c1310042000c0ea810d0d1212ac0d781ab06ce073c10c860702f2345ca48835312ae4cac91d91ef25d64234184813d01f604ac134867c82f304c40e7800306ce00840ea810d0432181c0d581af0366074c0bc821b06a621d43428b4519ba4fb44b941d78d0a1b2435441cf80060d9c0d781b3026200840ea810d03a653a4bf780b50cce524404b81790d0a25cc9f686a482f30d9c0d581af036600843368c950a5e05e468985fd0ef61ddc0b38d6082f34dc4bcb8540805f05e40178c5a82f31dec3c08c5e8263000c01081d5021a14ea097c26f0be20d440bc901f1fe62e74834410d9f3e4ebc04ec5bf2f6e5f7a017c77718b9000e01783fb004200bc001837706c2199c04e8051025e062407581cb026232e43fc8651044a009405a409d86ee0d843338021005e3e6404e810d0ff2073c02781312bea1eb414480eb010e094434a95530f5a325405e8af12e5d073e086837706c20994010802f1f32000c34484ab03961eb47038159024603d410c8e31046e25442ff82b7027a53fc40b41cbacfa0722086c02f000632e204ec37706c200840178f990006557c3428cb909da325404e97d72bea038c138409d81c6304a017c00306ee008401788b5021a072c3aa86650ebe0d74088809d026612fcb77881c813b072455f80e508520e441d4809d004a3042086c02f00060ddc010810d2bea072c332835d0222545414e411182221aa20e5c361025e16e40c4c667093504beaaf81118d561a0cbd8410d83ae062204cc4c70db900be1bb802f06ba1d7c02a81cf09261fe400186890042026409984bf2dde070408697e718ea2f5c486846f136a08dc08884150ade22745b9829f086104460e5854081330ddc017835d0ebe19943aa81cf0926000c01081c929c62e3c486846f165a026465480c5287e10a4c2d848f13b60084255856f1e62238c189877b19b233fc6728703122a31ba04cc56b165500be1bb8361039e124c001802113fe00bc24784ef08e2199c3fc84ab0392013404c80e50fca16e4328822717ae076427086d7022204bc124829504be28f2097c46f009224344d9812f07663cc406a88e30e5241520e7c377039e0d74001802103ae57d414e8315aa2a252214ecb2d0ade159c42641d78392136435b84d90392199435486ab17821a0c21d84711f4a009c0158825306a0e420e7c02113fe0084001837706c20624afa802f838204cc027853b0cce099434480211f3e0fdc1fc84530b7e5f7c0178249051259d41f281d7105a26d45eb890d08de2cb430a8237056e16d440b87f7042a072e2b7829f113906260e484d908e2136c38f81d9013316fc650400386ee00842aa8559038a071c001809909860c542768823039e22d4a4883fb0d120d8464a826512ae0a740e68c7308ca160c2569721031214ac15b881703962bc43a880eb22c61184a93869514f912b608b84951ede3eec7e386f3078257b214ecf1308ca045c62641cf80060fec0108377013213b42618003038e07142aa8c950836073c14e8d7b0f590a760e38021013213b42aa8c950006071420d8583178615643fc95aa8133000c0e280210ab20264256829d2d72278a256c6652f1a1b1c36684dd191a29fc558429d8132524400181c7038a00842ac855506ee1a242558361192a09943338ccb053a1d4424dc6d117e610b647e8224853b255c14e86f3085a160499e924b26b247f4c57975916e110b69408a89238a4af495390e5242203ec13983cb019e4f9204cc02113fe000c0e381c50042155404c83fb8dfe5e32054c1732151026664a841b0b024cf49ac91fd223a2e7498c4003804215642aa837713fe000c26183150976026445a830f0eaa1d7c37281e330be089204cc02113fe000c25d84c309261fe40e381c50ab215541bb80a909361d54332875f06ba2bb40868bd7121a2e3c23786e50e160264216869507f61ad2216c583165504363aa9515153a0432054c02113fe000c24981c7038a0ddc34484ab0d5602a41ae951517ae2434237870b025f04bc5c28171030a1ca481f412f885a1ca4471812f02e6448a216cb99229102a64a38021098615542ac83150ba6071c0e28823092626cc1bb834309560d842dc848f04ca26d45eb890d08de26c41d990eb0dc6238c5c28c4f09f1000e01085590aaa126c3aa8665095a000c45a94672f6200b401281e10d060fec3254003895a)) (q (ReplayFast.packedGroup 6 0x27fc00a80032bea55e47b1808100f604bc29b89ed29ae0b1a097c1bf0217008400a8003021627fc4f686ff29ae5c8c094c3650e4d042e01089ff002a000c085836513da1bfc9da94d70926225c4a4410b802a0d9408541118efa1e141b7821e8217005401089ff000627b437f94d72e4606243aa855908ba1554a638def0c624c8435f940d0e121c7c4f68def1e4e078c0fc812904d9020e0b58dfa802b044404183671bde06cc0d581af034a015400a81d503a6000c01086e70dfe531ca6b862f0c6a53a40b7810509d62f6c22189a1123601e416a812f192d041623884d90562209200ac0210006020c0e9812302221bfc4ff94d70216077c3aa81050046075405a983b005257d40d783671bde4ed40cf82090c1e124c12884d9002a07b41d389a70c4e07640bf835483b324d43bd8bc8821706cc04141058b221c7c148409f89822132041c10b013e020c1bb811106ba0154001802103be00340ec829d036e14dc3108761020907660108003022201541bb835d013e07640efc87f02dd0766006894882df2d8c3bd8c031bf6357c0b5c3191b2d042e04f8377021604420b0cc0b1df1042e010800300aa0d7418a800d16c65c3c3bd980f1bf6357ca8a8b1c820b13641eb847110fe129426d984b064a119c1c9871f2e2d027e041837702220d7402a8755000600842ac81bf02c2027c0068b63020a1dec716825b0ebe042c9fe416197ae2434082869308ba2caa04fc0210ab2000c22e809f037e071c0e28083022201540018021095625942808160813f06fc0e381c50042020c088805500062594280847102d5020e1bb811106ba01543aa8003004257d42388e4103be07647b181012af221fc37f8083010201ec0b784d909b6612c192809f0da61c7c101861728460e4c24f8761084a25220ecd5f50392008423881d91ab200342498c7517ce179407141d989b2136c38f81d883bf04441bb835d1c82000c0108559037e11740c481df03c7160c2c090a102e62c4a0efc1df004204440c480030ab211740e395f500aa12ac0b0c22104ee05820efc02102220624001855908ba06fc0e3837706ba390423895f509562494172819f8446089404086bc83131d5424b8493025a19c20b5c4ab124a0884bd881618c222904082cb63020a1dec1908d0a82632e9c59a4111804227fc00189ec8133014c0ea81d3142617741eb86aa807f19d49ae40038042000c0df81b7007e06240d2809902220afc1b28c6127965014c24847b0a26612a088c8b50cca0ddc08881cf0052612c0f081e302625e34be093b10b320dfcbef41318cca1d543af80a12976192c111868509a1026601f866501320d94a63411586961e6a04cc03f000606941bb835d004206fc0db818900aa19943aa81bb08e25f9c37f816130960c94b87876303be1fe424797130412026426382db08d250fc4dd825b0ede07e42b798c88133008400181a5037e06dc0dd803f03120ddc1ae970f00aa199437f876302c25f9c19281df091e612cb8982092c9e1c2460887f9136a26cc0fc809908a2168c113816b0a0604543bd854306a1045608a813082d715bc1d48c87015642148378ff9173a40a208ac9b5136605ac08a8c351842121418980ab15d2495208ac2dd208a02ac6494099804200fc02a8003034a0ddc1ae97e730961bfc3328763036e06fc0c48161064a077c24797131822593c384868903765c3c10481f901321fe44da89b308be01f430a8947022a1dec21383510a8612e4281819f10ce51241d44115928e26c44da89b3022a15bc1d48c87170202ac2d08fe4822b251c4d980210956140c0b585510fd604547f241f98a5a094c33b82b717622df460383510a8636ca04cc003007e5f9cc2581a506ee0d7437f86650ec600840db81bf0312058419281df091e5c4c10487f92e1e1d540dd86890b7e2f040bc847b013226c44da89b30722140c4ad81f90ad6231a0efc47109b2209426d805305621c7c19c8bc108a2180c68141898cca1d547b181012af211c4bf3808309b2136c192816f0da61c7cb678685076d00fe00181b7037e008401f818900a24f2ca02871f0bf2612c515847909de136a0c4c03f057e0d4c00196dd06ca06dc0df81a5004212ac0c483ef0b360e1c0ef856f28fa4a848de872911c5062601f82bf00060d940db81bf034a058c01095790c3611c426d871f0e0a044c15f83531e4e11943718cb928fa1a7c24c833d27c61ddc2d8403f800606941bb8361031200fa0fcc9b3155a2bbc2a741898cce0444b6b818882d745348a7914b216a2e74892403f800606941bb836105120ba433381bb036e06fc010847113fe0fe43ab816b03f200fc2c8871f09b6132ca5d8491116615841f841f98eae06ec0df868514320fcc228897305160eb466e8691152a097caa0403f8042000c0d281b703760a241bb836105d227fc1fc81bf06721fe401f807d00d60c7486784812fbe07e4570431d807e01ac03e8021000606fc0db81a506ee0d8414482e913fe0ce43fc81bb07f21d5c23882650d12173c24880991a5e19ac30a8947136226cc4da8aad004212ac232831d0ade321c2a684052bda06141e083cd213d0c764a389b3155a1544955811521d6453201fc021000606fc0db81a506ee0d0c1b0828905d227fc0b083390ff206ec4d989b5155a199c1328689095660643558179052a) (q (ReplayFast.packedGroup 6 0x1aac2d4826d137227bc0e283630406259456a92af185207ea19ac2f300060d6c47f42f386ca0c2404f94e300060d6cb8780b72a2a025c4f68ad700060d6c355963d0432000c0e28363067a160c20d41319736087204fc00305e60cd4005800306b607140e381bf06c60d9429d890d17ae08dc4da89b300060b5c3ab850b0aaa155c1a3869b300a04c4085809f07a60ca42c0883715120c9c3d1434797ae24343558b2b067a160c385846e867b52445d694668017002c19cc00305e70d6c4f6400b8c8e18dc31f800b30ea0c24a8a817880170d9400541e3a1a6437c0b98ff0839f073c350822d0466078c92a41cf847608b411992d08133155c29d400b8016191c001835b0e0e0b5c0e281c7037e0d8c4da809905ea0c0424584930dca073c25584cd0e3e1264411956505ce1674017814503da160403b8ad50e5613a20e7c9ed136a073c24c8aad0b3a0b9c0178475028a07b42c084e509ce2b5426f807683db07ec67d82f303d90c3e2ce8aad136a0aac19488370f4613940fd8cfb05e70f540b9829f21ad09be39587810ef633ec0558d9c828b09bc3bb877b1a1902660e38363037e0714005800306b60c24187800306b627b40bc8a0907ca073c34486490c7e191c31b8707028a2b645cd8483091e026436b82d105e6098c2d980270c2a59b42ea40998c8e1c1c1858a5b03ba1edcc3b400b86ca06fc7188003066a0bec70382f50c8e0d6c38381c5038e26d44f681cf02f20cdc15b80990bfe14bc20d817320da002c7fb4337a7fa0f3a19ac1bf0f590c8e0b9906c8643616c5d68262839f18dc0f081ce856f051c15b429d898a0a7218ec83710320ad218ac7811ac50c261ac800285d3121ca9a851e85cb18f43e485be85bb14ec3ab850b2aed0b6e36b872485ab3814b9542c78bc65f8215bc13d0296470a14ec98f1311042e395810a85231ddc6dd4289ac0e38e478081911d190a1eada8e4c84ef56c4449426d97a61a2a0c3c0250036008c1308aa08043061c793820312ca15f401040bb8d1e02ea12ec19f1e4e078c5e9857d0729090e15f97228127024c92580a9257905164da8b8f17ae24343258237028a027c3958581064e2274022825d053e11bc121953284bb502c2728c4084a70f041e58fc284432b446ce42038a0225920f6c5ab03f5030614380c115924a320efd72b136a0b9c251940b21d6122414f838d015641a20ecc07d010257a20cfc34712f6062c0ba903882530db4094412fb1b6037a088c1732101042e394924f215a05cc96040b19e1a3b940b98e54813315cc049c09320720634907409382ee0604827402182f6483a00ac7f901321362001c01506d6000a00ac0150042024c09780028127008400a80031ef60d8c2834021804202c400140158126124c0018363000600540498021016201541b4815f1bde5fc45c68619066e2ccc407868f03bd02c602a97db0dfe535c05c40218162008427680928163000c1b4810b0382044408581b7016104460858003036e57d40f682028217000c049815f0442042c4f681112d320cdc12381330376067a085c11103b20054085800284430444049849303b306ec0ec41f98ade321a0ecc003002a0d8c0e587268223000c049815f002a07247bd8363066e5f6c0ec811116750766001809302be005419b8241155a091c11396992fb60d8c0e48f7b091e458ca8689b5171a203c599802f088a0d4c843859b079a0a7c24490b9140a4312088c1112d6105aeb1f83e10e9504ce5049798825f0d8c59d4093802a000c0978f7b01260d8c1c385670ade12cc1c0412f8126000c0ec80930162008400a80032bea505426c802306462522058c015000607241b184bc812759f4049970f012600840b580030406603c05880550a7502c609780028127024c00a8003004205ac05881b70cd902c619a81c906c604ccb1f80b10e95024e0108003002a05acbed83e903f23534a97809304070d8c0ca41f9a77e07b600a80032fb606266a6853a82d7005400195f502173dec0e54105a4fe15f493e4015837e05ac01084ed031205ac082801500421564001805506c21c9c0d681d502150626010816b0e3a041400a80032bea50540ab8471003a0ff426e824f0a2e0f6c3aa836106a61774208416b8366000c0b58105031207661b187268313041400a80210312124c0cfc3610a0d05ae0d9810502d61c9c1b1800282df11c4bdb830882d7000c0108157020a00542ac8337010a01f4127824b08be35a43558c7d06c63c9a082c1b302d60154082416b80060054097d7db017104160978015004215541b08104825f390400ac1bf004215640018015035a07540b5812f0217253c6c1810a825f005400183712992000c097801482d7000c01081d5035a11c40b5871d09da0ff43df84dc82d7000c9df812f86e2056c19b8111ab8227b200ad3bf038a0052085c71d08e258fc27697ec802b00842aa800306d20d8c00a81050042042c27689ec8217000ca0a80290056008423881570ab227b438e83fd09ba145c1ed83b70c66191c4698292802b000c1b180210aaa570400a81058a76065200ac157066e0ff409b85168007000c1b6801480f725a412e4003825e01ec085802113fe00540018105004227b427595370dfe535c43f83650376077ca638def0d9226bc088410593fe27b41b281b71bde041203dc10b0042) (ReplayFast.packedGroup 6 0x1b84088832f060e4edc07783e30da618e432086df0c86163c31885950d9609bc3a08a0b0c1a01d423e987727da013c4a78297092606ccb5780b313750bfe088800f0da618e4370858f0b2a1b2c17f837500061d0468d83072abe61da17fc6310c721aa4001832f04df044417286d30dc2163c2c886cb062e1d02088c367001f0b9417f833706360c2436986cb001e11f4677400f85ca0bfc0078337184a0c6a007c2e505fe0c241f186390c821b7c2c8859309da352424983470222003c1aa826f0a32001caa886b3308208647f1435585fe0b941a3831b05f6042c2c8859309da3524af58011000a0c24249835507820c0416b87230da6163c2d7847d199e1a241a88ad512ae62e40c68e4486ab3c24727818d1f890d4600280390f3e20e41948f5d317643aa1a3c30901d6543417f82e509da124c2c885931a921b4c36c8f59068e2ef4059c6390c821acc2238003023e02ca1a3c2ff05ca056418483e309da124c7ac83430c7218c4c1f855b04b60d1c15d978e868f1df43bb83a51846103a19cc47d0e810bfe19b82ff1af22e3c2c8859305ca13b46a483090c72190419c86b30376111a19cc25b05ca13b432086cb18d2151c2a4804d000e28ea17fc2ff066f0b9418483e32a2a56bcad594d509ea0aea19ac33531d50c2600183090da61b2c67743358b0663a2184c2e50c8218c419a830909264f24c1f81ef0d190cd61728309066e0cd424981bf02210cde172873d13fd0cd600182e506121904249811f0166567c3b6963d0ab50c6e24995b0862f0c1c187c24929510c26172873d0c721b842c786310b22000c4a6830b29520a0435442ff837e2e3a179c249060d0bae7788f011c7223cc78c426d84da3c32174c0eb2c1e2022172c6d30df6000a16ec5470a9228ea16ac14b02923bea15bd8b91eb90a765158d1a851b0be414a427f9e1a04fc757426d9caa062c7d1426b8d961b4c2cb417b917e585c76a817b1d19099e118822b1e35060eb1183ff1c7205fc76a4111822238e478881811da905d6038806b08cd029e0e28021837e002c01087550eae14ec0c140218042090c053402184d6002c0018707004215547ea853a804309ac00581bf014e000c3838fd50a76142c28487071faa59f41bb827f2a2a02dc05c86ab004a54d41368f2728ce05d401082fd005e0414382831b04ce193a13fd7ef05fe35fc146426b814e090c0018707014e06fc1358559053a59f42aa800b1faa325413f80b70172009403e821d199612ac005819500061c1c2f3849527fa266c1788bc30a5e1cec0ba821a84ff000c05381bf04d6002c3838559053a583c23881950cce0adca358a4309ba249436b827f2f9e0a4a13fc6670952025413f8ced05d6632c18342b78006002c254811f0e0e179c24a93fd05ee5494149809505090a760758751303251aa135c00b032a583c00482e92a6a156c3428460830731947898ed703063c0a0efc7f909ed073e09387810eee2aba093cab30ef62aa2053c127053a002c00187071faa06fc28380a703be0b0c15f869f2d9a1264a5c81dd05b9029e00580030e0e3f5414e8127037e141c1b482c705860afc34482d7060e20141688493033e0adc0e380990e562ab412e87050b02073caca82dd09320ca413182e7106e006c448888f077e0f5c3d180a720aa337c2f64127824e002c0df8507053a077e249825c824f0bcc0018707001606fc283829d06ee0bc47ea848b0a761d5c37285550016000c1bb82fd10ea141c249819f09321c1c7ea86890e42002c16a802f038e1c140a284750b020b9461a82ab024e139413585cb03bd0bce0058003053a0ddc17e887505e206fc2838493033e12643838fd509160b54a1b853b0eae52ec37285c305cb1c1423a8581186a12c41359296853b002c0df872680170d9c0054287823e295a137c04f050e03fc5a442038c7218c414e40b18c7218c405886a483db01c4037987a822310f4774818d1c65042e0858efb027a3aba085c13b028e3aea005c00b067102c6c6b86a88017002c318863906ca1a94354948907ca02c403e855908bd02c600586310c720d9435286a92912071403e83e508be002c31c863100060d641b2978f116a1aa421986a529120204517836306b6001401c859106860b5c0df80991c62381c058802f08ea042c382830f0289002e1b3800a8217139c3c0872b188633c469c86b11ba902a66038d9b1ac60c646ff400b837e000c1ad8309001618cc31d87570a7608647898eeb02e627b4bc78e5880170d94005409f8d2e1a72005c1bf0006027c18082f505f6002c1ad830900061c1c16b81c5038e02a4245853b0926142c3728555093227b439089db02161aac2e2802f022215f42c0831a822318440fd85830df9042ea8a869b0e421c140a2802f08ea042c6f584850b020444919410b85ce26d415b810b0c8a0ca441b82030b962ab40f684e50f45080e18b87a309ca1f5c9ba83c726fd02a6101821913da000c38380a9199605643fc93fd09ed02a600187072a2a0cdc38288f70b0202a492542038aaa155c4f680030e0e58f428a86e50e4218d416b85bf2fbe0b9419b84371c62381c3828145005e11d42e2826f12520c3a04fc36500060d6c4f682f3066a027c184951529c6000c1ad87070a7602e405b85090aaa155c03f8027004a54d41da84a50726198cbbd8fcb05ae))))) (q (q (q (ReplayFast.packedGroup 6 0xa6417582e90b023f8472a88f31e6501ce039836d017601cc0b780b10406124c00385912bc22d747a78ae331ca084458240bb80e602ec370858f0b2a000c101830729de06fc0c1420386d201ca0b7c0bb0c621b2c3b280730176001c370816f02eb4fd4140826682df01cc0b780df01ab03c406a416f80e602ec08580b10223001c31c86310d4656ecae68f1882171b842c7859500060a24a77830c81ab0f8c54040bb86ca01ca058c07306da01cc003847d31b65722039c073017618c436580b10eca001c31c863100161a94add80d506ce3c6206ac0070c6218e435295bb092616047f040b1817601ccbbe94d50b1e001c2c8860f0c7218c435484932a2a0d9c12d80d5000e16442c7860f0162044431c86310d52084c12986eb17f653542ca987704fe002c0028039185e511cc644073836601ca056c40b158e0d345af4073821602ec24986390c86163c318816f0d4a02b41bb960d05265724a8a82eb0db601cc17f416f800e163c2c8860f01620dda085c0bb0216001c00586390c6202b435482a1291206fc0b7951506c2071c143416f8c8618c41ac81d90529042e003800b048d02ee31886cb0176042c1b38764821702ec31886cb0eca02ec00394d501be1b4c31c86d90c62042c4c782030d4a2a74c3d951500fa2e6c0b78433037e3032085c00700165354ae380050072163c31885910b2a183cadd87a91d5a3dd478c8fcd0122012ca6282091e7208c453340bb8176037c08580070c7218c40bd898f2a5a09ac3538559034e56ac0ba426b800e1b842c7859130f659844a6824904cf3a5c23242478b1e164430780ac82f7001c4f6410b821602ec0adc0ad037e05ea085c0bb01be001c2c7859107ce59841bb40bb80ea001c00580ad800e18e43188be50d4a526a03ac00701be0f9cc3d82490dc225345cd8edf06c218e43218631052a14ec31195aa80e7001c2c8858f0c1e09b40c580bb1cbd007629285270a62287a007c34d0b91001e003800f00aa005e0568938800f01d400e815b02ba042c07786d30c821b2c0398017036606bca4689ff000d056ec59810b803a01d4077810b07c6206a085c01d02b601d407788091e0d02b63bb825a80eb099c00e86d30d96091c08580750c7218c435480ac80eb099c00e86d30d96091c03a810b93021d0203ac07504ce0154123800f0c721b84318810b0d520c1c2498e9718f22bd2133c6d30d961d0c123c36b003901d61358075003a05740778373002e09ba03ac6d30d96091c03a874082eb1b4c36c8174848f09ac00e86390c62260418440ad8c6260fc00780ac8417190c2c78631052a62f42964175836206b460640b39eda3d4c14f8e8080eb0dc400ec0750166163c2ca81750dc2007418394ef0c86346c0b0cd33311d00760b0806d003a048c0598dd902ea058403a800f09ad05860b084f501661b4c36581750e8205841f3829c82eb0da4059410b8da618e42c786310b221b2c354830f0e8102ce03a81610da618e4321858f0c621b2c0ba80b30d4a1d04b0682930416042c1f195af05d61b6c17f857b000a163c7f38f3711e6395a105c175092605820bac0bd0166058436986cb0e82042c1f195870c6218e435280750eca003c00283850c82190c2c8859308ba1794ad7960b052e0b94b1f8d49000e1ea447f81748217058427685910b2605846a480b30da61b2c1338740816701d4b6a816080eb01d40b086d30d960adc1f1847d01e2119cc67874080eb082c18b86d30c621b2cc1f831b05760a840b081590e7a0c5c318983f04160adc1f185910b2613b46a480050da618e4321858f0d96333c19a86890c1a01d414a80b3048e0f0408587c10af66322085c31704160cd406a827f02c21c8c32086df0b1e164c3658f590a3213fc0dc82d702160d42123c57b1e11082e18b8f6d0b22164c0b084ed1a923f147888005070a1b4c31c858f0c621b2c19c86a51fce1d043479587048e3d4cb9b820a867300142c885931a923f141e0804b0122003c01c873d1f0e051c11b9446866b583c02a833486371d0405e965b06350cde1808208866b568418dcf5903dd0c5e0b0849305771b4c3658363056e0ce436986cb06c61d0440a836300aa1b841858161056e09bc1f186430c6213d45d19515057656aa15bc3630da61b2c3a0816106c60f9c18b8d1b04b6015415b8160862f18e431883098d5209ba16ac993152224dc4f042b7801e13d42e08a2a84df003c02a80ad815a096a0bac8a1000a0e1431c86430b1e18c406a82950d4a29340ba85e514ae03d4c108e2f1d223a2c74a8e931cc202341348b2684cf058439e86390c621a8c0078591138e2d6cac3833482c362cc06f815702c20cbc7b1416181be055cae489b72b0e6394024960d0da61b2c39f847d1ed6099c00782d506c60adc2c7859128761a2406a86310eca0a64002803911360cbc00b8aeb2bea0394762826f04a6511c0b0940a856f001401c8fa31db60adc7248f251ec23d141e58269009213f2175c299000a163c1754247800a0e1436986df0db2163c365824705f225f217fc0050b1e392479288e51f610ba62c08fa281ab024477c80d51c710b9600283850c62165412394b885ab3c1c0ab82e884a7094c00242b79e0205247d1427f856e62e41188f2084df359c13f411185aa2f1478640b38096011473d400f85ca003c0ae82ff0006) (ReplayFast.packedGroup 6 0x4c5a088c35302210a063a9941a84ff11e44f38f9e84ef09fc13b8d7284ff01546b8877b1ae909de3bb8d7484df002c0a3426d8e3a1be4238815684d72b9c3bb877b15ca0154571425d9ac21dec6b2414783660972087c147021d099e1a7834b12dd084e197821284bb029c001832f037e0ddc10997230252141c249824704b9096e4a989a484a71c1c38e832f0df61d042788278822304441a24017969e2ce45b08b430732005a123cdcb06ed08be9dc8b60833317cc0cc82d884270afcc58420b8a9a4aa20c3c58904b23ac2002c005030d0826002869a813f001404f4021800a0082053c005014d081e00289748407001446b41f5800a329a08bc005022d07b6002954c83b30014387419b800a18220cbc00510a506560028460831f0014c224189800a5b3a0c1c0050919040e002810282f70014abb4175800a56220b7c0050e6d058600288c482b700143254157800a1b920a3c34f06ae2ec2097c38f040904b619787470df60cbc5b486d706b2046e2d4830a82230c0c55d8349156d043e6b0834b1809042e3778cb681db1dec71040e382ce25aa06fc00502ae516c39940bd8d9e283205dca6d1a4d02e668186aa80eb0d2c03a40b38ac2038a058c54510f1024601b891280eb219c0cd407398c2065200dc3c50741005e2a5889880231be435d40078a5219ba002c007002201cc36f86d315b238940d980048023001400880170c821b7c09696af03dd004600b80111fce01cc00286390c6204b400d86a30d4a0f8c1618a368037001c2c785910bbd004600b8073000a0574003816f31b60f9c03c812d000a005c003802f035e02ca002c017000e00141c2858f0b22165403a806f00a2014c0f680111e2263a478c8a772be20814a6a8a910a6a24aa008c075000e005c36c889315b212ac008809100d6014c028801b000a164406f80b50a66102471f8e4f0b6e24aa048c075000e1b6400b889315b212ac00880b10a7a07b4035801b000a02d472f810b0812245a008c00703da014c3d4804f002201440218017000a00e47668f531f8a3f9c09d822f06f216dc170879080eb005c0488075017a001c00283850c821b7c36c858f017202ec0878e39081203b42948277032e3c0400583010a3257c46bb410f8af60242085c007031e0634724800b1cb502e603a809100e6001c05c8ab501da042c7858e390abe065c78a800b1e01042e2bc818d1ca102e600b80bd0bae001c31c86310d9656847ac81ef29aa1dac05c97232a6a1a9c0068be72b7501d604880750af63c6205dc0172b4254547ac810e80eb001c0398017017a01d41e7809102de5edc09693b103dd01d6039809101763c64039810b0492163c003859107ce598400280911e16100cc6d80170c861b8436c863100ea632414a8abd04ee157c183800b1e2902ee05d85791fad01d60b780070b22163c30780750172043ea6a81ee8123005c03980bd02b2043c7f38f1102220f8c08d812f0121046e1f18a2b2a6d024600b8e570222001403980bd02b2043c7f383cd1e22024401c858f0b2a3db427d811b2c1a3e1c0a3815b00fa08f45ed8f530d120124875860504ca0cdc7d4415b802e02f42c786310b2a164c1038205023e0c04535412f8122005c002838501d65b5cad5967d2a2a021c77484151d02099411381d903fa53e416b973703ea3cda08dc017000a0e14b9b820a8223005c346410f802e3c4404880070b1e1644c6d860f02de0f9c0858f6d0d12598403c822704923e1c7a98147021e005c00283c107923f147e88eed12163a045ce8ecc821f005c7a980491eda001401c90eb28160994c5e94e30165042e00398c081db0acc0038b2481bf001c2c78591145a289c2ed8a208177001c31c858f0c621644c6d811a80eb005c7ac86390dbe5e44a8680e902de5b7a039c10f002f001c36986df00e601c400b80752a5a06cc712407580ea01cc31880df298a000a03ac007039e01ca00bc07300da01ac00d8071000e02c400b94d501da13dc9ec80bb0ab2606403a40ed80e6001c00b80b10c621b2c3b2800b01bd005e03980170163001c0f6805300a2013c36986df0b1e16447128ad91cf2294c5278a510bb63fa4c744017802e01cc00d80b12a0602ea00bc01700e502ee039806d00d601bc0388007001602ec0c140df9146001c0f68053009e163c2c8891d1266249c49585db01d901d602680530882001c0f6858f0b2224cc493892b00ea246205dc50d0b4502c6003807303da044400595c90926042c0ad40758bb6230a039c0bb06da037c03980750176190c31886cb0eca080c0c480b102c205ea06fc365017701cc00386390c621a9405d4075892601d2039c07304b6175ca6a8631298a082203ac0730c621b2c03a876480e701cc3658c690a7501d61b386310d96091c3b28213048e01d4144812f000e1b8408880df01aa05d2123c36500e9080e31c86310405084e03a972300ea04bc31c863129aa0624101c6a302f504be003812e831303ac0c4416f800e62fa03ac6390c621b2c0b780750eca084c003858f0b22183cc6b947c80eb18c431c80750d4a096c003824729aa531400195bb0405091e318863904271a940bd4075800e05bca4486e1129a175c12d807529aa082600182038ef6001c2c78b5515962c6c57b418980e606220b7c6390c621aa400380bb93ee096a058c0050b1e)) (q (ReplayFast.packedGroup 6 0x54c18b806d1532089c1228faf1e86016c791403b849600ea09ad6571e4503d60c2817100c7391cb6b8ed880a73e6c0d58eff00a615fc7d0405383563bfc1b48f771f36015c2c6858b02a60f7c0318faf049a2dec0298e7301d201147238033011605045698135084603d474c872706a105062c584ab098a13247d68f95150e1ee4b44406382a6036c02b858d0b1608ec1e881411e460914021865b01d239cc72380450066550c04580630f1203d409a4141847600dc0318ad308463b6474c813b2a16243a02dc0370b12161c02d8063042e216a09fc4951d3100ee1ee80f1007504ee2c6858705be07ca09cc58b0b0e24b2081c5890b0e1cb411d83d30bd5018e2648f950096015c02d83c72d49018606d80d91f363d7c11f827880b7162c2c484ab09923e541e3839e80b3054c2c58587071629a43e683bf079a3e6c7ca8faf01de5b2c26481272a59015e02b8eff02763af40a08e9901fe05247d080630b1616242c384232b1a12ac24a8f952c9a3e4202bc06300c2162c2c3805703423af409c813d1d323ddc1c387f1108e0e3a02bc05b00c6162c76c80571eee052c0a1813d1f423a6475e81ad08463eb40d484ab099239cc7ca841f05c1015e76c80571d3204e40d58ebc80af018c715858b0b120e4442b80571d7a108cafa84ab0e0e0bc41cf81751f29015e02c805700c216342c5813f01f63e84081838d0fce1e24047808d1ce659f47234103872222a403180611c5616242c394152d32040c7d789110bd2092cc0b439180c601842c585870fd21ff41c695f51d7a0e3e09f838b1f4212547c8438d8b1a161c16b82fd07090e1e2c68587307622b416b838583e63c8a1c0c5f707f90dfe38d85f7148d0dd625084a508e614ea1b9cb0913ea23549e6980b04d50dc658c89f511aa4f34a538b0886df2d0c1aec35d0eee2d021aec0550ef62cfa1aacdbd0f0236fa1a9c0551ac50d463c6962485ef0bdc43f425f8f0a2daa0fbc25f03ed0d1e00188d8868b1a1420e4193832620da19cc2c5024d0c5e0a9827881bf1c741fe84710df227fc06f8978803b007418b430f803a0c3a149c01d052509fe00e827e84a700741294337803a2a1206ac01d01a90cd600e880685bb007466642d5803a1132155c01d0bb9028e00e80a2801300740044295803a2802147c01d176d0a1600e8284851700745054279803a277a133c01d2d39080e00e8808839f00744984127803a09e2043c01d13cd01ee00e8a8280e30074540406f803a10d2036c01d118101ae00e8a7880a70074a1c4051803a0fd2027c01d1455013600e8476808700740434021803a206a00fc3cf0fd9007600f801d00aa0d145b1877b1549007e03d801d803a0d9c0218759039e00740d283350086007c1a79636803f007c19a801d00da0db4001832f129e010c29a805300a20134027806f0332049c52f898300420b74680401f866a01ac00e806d06da000c19780430a6a01c400f834f00de049c0108d6d30e1049e02187590a7501be028804d009e0a3a036c1b300390086029804d0d0a0fcc223401d824e010c51c865d066a14d400e806d142a0d3c010841300de144c1458a4b07d6265c340828113c901be010801d00da285419a80431472197429a816300de2abc37493c1132d01be19a8043069e014c452894b152e279452f94a1108221c4b1788cb149500860368a39066a010c29a801d00d6014c02780710a1a00842aa8557114a297c525845f066e2a5a036c06b00da01bc00e80710b45061e0df93c8824f1ddc021401d80860cd4029804d009e072401088a51be60cd40218759009e01340e48021030e253c00e8147068614f409387770405061e19a804d009e07240a380210006010c03580710aae117c1b283591aa61aac1c485d70eee010c4f28a4b132e061c50a4203866a285453982e314bd049e19a89cd13ca001c4e94043866a014c093872300aa229447c8a0f13262a4412c804312de099c1a982d713c20ce441382d515665efc1a39473055a0aac420813d0652517441b89bd13562322021c12700aa283c02988a5066a01ac02682bf0086058c0b38a6f0006084c0d9810d052a5b6c1014043857e099409380551326014c4528a91141e23e4344833500a2010c026804f00060cbc10981a513c20ce4bdc921f234e434490c89072435049e1a8812686a7000c19a4351866a0d26c128002868f283c3588a9085d704f417543398672264a1a2c77d0f0a01ec02a8aae86732a4410889e0830f096433c874d0e2e08440c3879507d6602c1a68954866f0e642259380866b0cd449c805512110cd63bb894086371c5c4de4069882e01a218bc157061e0b441d7430f8e0e2a0c0ab429d8a7e0a72186cb312a621cfa184c2cf0e26364a181c00315ed02a63c2877d01510bfe23886f685ef002ca26418385ee060a175c22d062632ca174d5b70d0a56aa172cd4130ad0b86aa594f885b30c4c09d94fc85770b5c00142b787ca01e20c9c23b135502be0c99513015d0ace2159478832f065c33196f0800b540ca8a95af2b56199c002400782ce001c10686b90d861e5c3d2862b0c4a5eea150c713041a1e5c3d2862b0c4a2114481429d82ce14a4ae942898e2e0a2214ccb0716da2d0459b89e916bd0a5652c89931566292454889e913c10a4e1f3976f010d0a2633d821110150a1e8fc93570626) (q (ReplayFast.packedGroup 6 0x162c2c680011d7a016476c80fb0076391c0198047011a1e2c3fa8f9b01ae01147c880491f420f7c02b807d044e1e7402e83d11f5d00ee0248fa1008a3e4409f80451f2201247d0848f1f4e0f7c13380e700023af402c8ed901f6011c02b858d0b1600d40be811906a21eec044805b095600ec7d684b71f2a0ac49ec85f503fd016e0008ebd02fa265202cc0592f56391a02cc0491f4201147c8848f1f4e000475e84951d3203dc7cd8057015e068c739404980b63bfc7cd80451f22012474c84991f3615c47d3404b81a201147c880011d7a011c02b858d0b161e2c02987c7082a10640958f95095651e2024c0451f22000475e8047006a03dc2b28fad009612ac25880491f2a39cca3c80d1082a014c04781a71db1014e2c6858b1c45012e2b28fad00023af407b8035008e16342c588bd0f8e1e2c04496911c8e022c0468e73037a3b62024c0451f22000475e84ab096258ec7ca40458b16161c0228049125a3e82024c0450b16161c1c580531f360f8c02c8eff02ba03bc021822700923a641e683c100963ebc7ca87f5066a4fb43f48f7702763c8a02cc0491d32014c7cd80f507c600e40008ebd008e015c2c380591eee057c06a89991ebe1c8c39e80d91f5e1a3c1e68cd080b3012474c80531f3603d402280011d7a162c2c3838b0f9a58744ca83cd1f2a0c4c2558faf1ee63d0a029c0450b16161c5344049808a162c2c380491b0a3eba024c0450b16161c1c583e702b216342c3806507920f047cd8f9500da3d7c0248eff009603bc3fa804327da1fa479181f303e20b5c1328269036a391a024c15900a639cc07289870091014e0ac806d1ebe0f9c0008ebd00a6073c03c8f77173a3d0a029c58d0b1203ac72380531e860a7c12d821480a732342158048808b214442587fd0ff61ebc3ef80451dfe014c1df806500be0f2c1e483cd07823e847cd8faf1f2a01647af81411d32017407280eb1ce6391c4d29685053e10546468f4280bb000475e858d0b1205640e780791eee356c7a1405980a60f347d783c91f360f2c7d080451dfe211c3e180011d7a015c0368159017e3a62029c0451dfe212c3e288510fde000475e80591f4201c474c815900a6032406c80db00c201747af8f9b1e863b6406a82d91eed014e0388e990072211c02c8fa100023af4023805700ce014c7af8237045608e41188f771e863ebc791873d14360bf4bed405380023af40238057108e00e4033822700b23e840388e9902b21ff413c8f9b00a639cc32d83e71f5e2d5c11a8f4329223c8a029c0591f4201c474c8159008a3bfc42487ab1096215401c80811f2a014c0748e4701165a34249818d1f4d02062c5858901b901c601c8847008a3bfc02c8fa10ffa1f7c425885500023af402380570b1a162c2c480f70f1202240668067010201347398f5f0116391c07480d31eee03540388f9b07b23e5406ec4190739034e119822d1e4624fc7a140cd808a3bfc42387c300023af402b80db1f3602fe07a951c810306ec76c817113a901367158237045608e41188f771e863ebc791969903b6169c3ea82ef009a055a02ec58d0b0e017406c80d31ebe391cb58828304ca07c4791405b8afe3e6a02cc0450b023bfa029c84710a2000475e804700ae16242c383d9154e089c03380d101ba39cc7af8b7b153201c41228faf1e863ddc10b8f228097000475e858907960f241e683c11f423e6c7d78f9502ba03bc15b833527da3d0c7bb82291e45011601c8045034a3b62022c84b00023af4023858d0b1603ec3c4808f035e39ca01dc0011d7a011c2c6858b034e06c476c8e7301f6016a000ce2b0b1a162c2c380011f2200ec0258fad008a3a6407f842300a63e54ac684d5099e3e841e5838b10a21fbc2b28f9b07ae55fc0a782d7040e089c1c24053808a3a6421184ab00023e442c485870aa6215c3fe87cc808b00ec0d08ed900023e4401c858d0b1603e40d48e73008a023c3c4884b027201647d0404b835a00ee0008f91007216342c58eff00963a6401d8fad038606e47398ed9008a033404780f902e21e243ee89d4809700047c8858b0b12161c21184ab00763eb426284d31f423e541e5964c807715bc77f400183563bfc0008f9b0ada07147d6400180a600ec7af80d900023e840a9804b0846041c74c8b2f1db1012e0008fa1098a01262b78fac80030f740248001006a00cc74c8e47029a03ac021400180023ebc1e9803b1ebe08e40d58eff009602fa000c1ab1dfe00ec7af8e2b020600047a180811f2a04d4025823704623ddc791815103b6267c3ea81d903d904d67158589006a00dc28281351d323c8c2e2802d03065b8a025c04b01b2015c2c585890f461e443f18855073e12ac2118e99028303d44ea4135806e04d2040c37b2d921694040400184560002081c1ab02063bfa040d64b0b8e0784787815a809300ec7af81ab1dfe01f4040822700923ebc15b8f430002040e1e280bf9f2a0deca8785691f59012611380d900ae16342c383d300023d0c120823d1eee3c8c08188a9109e1fa43f081f305760742000c0d900ae00040e08e72800301242c68589053e08543f987f70f221ecc00080be80b7023c3c4403b8076014e0d58efe8077014c01d8f7700b6108c74c80f50b023e8418b8ad3044e091476c8f232c8e542c09d405b80a600ec7bb83dd00b616047d0405b81e2) (ReplayFast.packedGroup 6 0x15bc7ed40af99c62c1c6788b9f0a8e309c9d3406380120cbc1b380130d561c1c3a394b30e821c6c58087f91a4a34d41ac82d700aa1c8c031830b2922029403e9515303202bc253962f072607bc1929157251e1eb450140af8a4614ec2ab980302c606dc0dd85030a8e1ddc1ae8d3917be2ffc13b40a5a92213d438d8b010e4600843f282050192116c075897100ee00b401483bb064e570cb7792ab1366137a031c74709ea1c1c3a0871b0ff234d4bef8a090d5601841808493092a047c031822300421f940f3845b08360eec0f7828502da58f2031c07d04a2089401293d908be58bc0f7861c80831ddc66b4013a9660d0c02a806300e2175c2fb804106de0154009867f3016517c47785471451010658c8b0900822d82031c32f0bee18042eb94b306b20d0c09b805500c602946838cff19b2344467986570dde096429a89f50e2a5f2c46e80af0592399c36a96bd0b3e045c4a2406380aa52cc1a180bf0eee17dc357867f0bae032c40680631baa602c2a38844819719fc44f9421275223a4c059859145102fe2fb867f2966015405f942111d228a43bb854719e102fe33f94b306b21ddc05f800700aa17dc51285d71a0a33c45cf8cf50a8e23343b88ce911ce4ea4c01816310e502fe02a8cd6815f18042eb8055014a33646888d0719fe33cc29a838913ea19ec37788dd11aa517443e93cd01c64f042dd88cd1cba058c9e18cea814b18042eb80a5113e20340318e091c42096416786570dde618a052d3a90f26602c6b28d510a6a27d2009c0131631026623f838280c7175c2fb8e0a8013018c15f805506c20022031c2c5058600841b4874706721c1c02a8121025a0dd201cc03900c5023e36789a2800f150c003408d8a860a82040d59d0c2500260048055011a02641b682c505860da415f8055011e0084040408fb032091a046c36906da0b1416182bf0042091c4a4408b811615ec2bb929881174a742c1936680130b141618009004313cc27a804280130db401083650011008616289ff0042182c1fe408182223c9a038cb090eee2c1a037c003158101b61aa877b0521019e12e8777062901960018049809232aa031cafd160e0d3455c403980720d3cc274039972e0d5c66b401f803e1df401c406193fe108a02fc0a916c5016e37a834b17c501663be87831c41015e0768e1c80a71e0c3c2877d06a63592024c77d04bd00e6c6f8bb5069e302200fc01f069e0d2c600401f975e0d5c6ae400dacfa06bc0069211038e15bc928400d835e141c1b181c7035e32e40d78e07009212540e0805301f604f402c800d0d6e017c1bc83c1003e12ac09587cb10b20e6c20a8ca8803f06bc0248507092a322408b80e5090e1b1c16d801f02de2f6c3ff979b1826146c1a38c71060215bc3a2400d8092121c0d78c890a0e045c16d8159001a017c26383d92a460eec21c80b3182500360d780490382014c703800d096e071c609400d947e141c24a8059079200e409e80fb008e322408b806120a2258406b827705d60034261805b1826015c22b4061879200e409e80fb008e141c06d8b7105d61f2c02d80572d4d017e9588173213501762b792aa80af08cc11b805712fe38c202dc32324dd016695381732129015e930817320c5014e81381732389013638e89a88097409c0bf91ee80931eb4024836705962fd40bf90108093451481d8113014a064416583670f59011611e8227048a092490191d123b61a3c0d781a5219a46c4047831080773b3c7c48e831ede2e747aa40378a06160498d911f23fe4cfc5ce935a806b077413e9876806700b4097401b87ba03ac17481972b6d00062c5858d00023af401b8e9901ee00cc02380491f4200d413987c70f1600ec2c48045082a006c7ca842f1ce6014c0478062808b162c2c680011d7a00dc74c80f70066011c3c580451f2200ec1ee87511c8e022ca3b8e72809300ec0258049195239ca025c03b009239cc02c8f9500023af401b8e990b16162420a84331f5a12dc1d1885d0f9e22f2024c58b0b1a000475e80371d3203dc01980470092391c045878b0f8e1ec43c480591f2a00ec02b804b117a58ac4d283970efe089c1078f43043a52440128f23009a08cc7af80d51eed012e0008ebd006e3a6407b8033008e01240258e4680b3012472380011d7a00dc74c80f7006601147c880470b1a162c1bd80532cfe12ac02c8e73011651ba02cc0451f220124723803b00a60394b7e405380023af401b8e9901ee00cc01d8047082a10bc739804b8196022c0294049808a3e4401d83dd1c5603acad782e9032900de0228f91092a3e840228f9109323e9c01b85751dfd00de0228f9109323e9c01b8e4700923b640d3855d1f59012601a803300023af4023858d0b1603ec046878b0f8e09ca01bc0451f2212647d3803300760f740008ebd008e16342c585872dae3b6407d85751dfe05543b3806f2a0653a47918227011209943c74035895600ec0228f910002012475e4033807601147c88035006e00cc74c8f231c8e1d9c77f84951f4212642ba8fa6809312bc2588fad05663e5201dc04900763e9a024c0491f4201142478f90807700ec77f85791f3500ee0228f9100923e841ef8f9b00023af402380570b1a162c0ae80591db203ec01d8e47006602343c487bb009639cc070804300b6544474c404b80023af407d804a80b7)))) (q (q (ReplayFast.packedGroup 6 0x1b1470783bd0dde02e2027c7770f06342c3ac80bf01a60b5cb7c80b10bae33e438e804f053a0b02069c7770f061d646858259110e517c48182c081a31ddc3c18681019a342c167825916ce0d3c71e8413108226446cb40cd8eb214d416040bf8eb202fa058c2cf0f02096433d882f295e5ee41448211101a04f411b832901f6227c453883127521e643d787c50fa2602c153812b069e033ca7c80b102d1031641482cd0cf6096410887170d6224dca55880d063651cc15397ff046e0c7c07e80cf096a0f1cbbc40bf80060b0205cd865058102bec328b6a8027004c5b640ada8325194aba405f815a017c22240ad8ef2004c22240a98ef6389a021c3e501de010a052c5592ae20eb423c93af02da0c3a041c71d04fd01e631f862f051a0a5a037c32f00cb01244f6405582be1cf4517404980be1dec009c01300aa1a24024405580ca004c03c805f00aa1bfc03786652fe2614cbf38b19002e2b3c1a18b4f0dda0b34330825707da020c052836f0b9a2d842c4826b0cf60a0458440a58cc24f5445888830b12200c117408396320b343768b590b0e22c41b797a30bae0eac63d406f80262d9a032d8250026012602a804880270d240098065277e300a009c0130a72099402a806e80f32ca41a48d9700cb1e1402fc05500be0194bf3804880cb1bfca6b805500be2c545928b6b16960fb42a1806506b61df45b18923041a2104a2f879700f223bc9ea8b550d820dbc2e68b5c80f35fe41354065afe227c202fc05505ee015437f94d70006609402f401586da075400a8065066627b40d2810c802b0054032c0552966000c160828b07f900561b38015009227b4032835f015a01be0418962802b00541b3836d03a60754138806f0c5a17e402180790bf6117c355401586ce02a4052800306be27b40d9801503fa5fba054c367015a029405480030e0e1c147ea8962815b27dc3bd87772fe22b040a28067011a37f2054c367014a02b4041c21f0152020a056c367014a000cc1298e1192a6094017982506ce0db40d7853b2f2d029602497f1158100560d5836d002a0aaa04ec5330a6a0882042c09d0a4101f6042807d129a010c0e782f281430cb41958042808301042a38c3c813f093c1794073824e1aaa031c0c504c5017659e97cd066a557a02dd201263a0c4c9ae404f86763772022d89f31463672019c365057e5c8c02282c306da0afc019807302b209e402783e71a820b1455384870ed2002402e80a70a320b940f786b326e24b0c0c590ae808b0db400480a700660db465c40338066016c29d40338486011409483650065017627784eb009d00ce1b48757000605b42898707008a0afc16181e5060a0a8c147809f00665e6a02dc3652fe101160019825092601141b68009014e0afc02d951506ca0da4163819f0e56043c2c08567253d016e1b68009014e0db44a44045808a1d544e1404586d2124c080836d0012029c4a4869f0d32062415f8365008a07940014045929232e4050817a803752cc2aa87570c36006c7cf93af0c6a05ac136866d131a61440849674803711e42aa801a8083312c29f8c448073011c546401795f61ddc3bd801715f1006e276871d036e136a00bc0550605004e3808002800f001c197800906ee06ac0d2870700aa0a2c0ea81b3035e5f7c3a387411a62349412985210ff21c6ca458493055618b40fe801303de5e5c022805b26ba4d04339912080270dbc4bb8d01007202b410881ef2639001e197800900261d1cbef94b306b20d0c02a8007002e0c04249803d0196006c72180411a2235946f18e010a7e0b8a020c389008234ec6a886691a8e1bbc9cf8d22808301043778ded19fe374463882e280830964c3293c1059e200200dc05516322db45ac989f06e5005e0038009065e0d9c00986ab0e0e1d0438d8b011a4a34d41ac834305ae0154391830b2922005c152951500361a14352864d00822c645b68b0916522d6412c82cf0a62334a020c4a70a76155cc0181b7037626cc0208063065220cc3de856f00ba23ec8a6914b173a42d202ec46d2371010655689b5136626c4105833f0a060ca45a88835079a1f848d189fd2165006e00b83590012004c355872300aa0b5c383832f068652cc3a387410e360d9c0038d3506160a94a8a89b129222c0438487f907766064654801b0fda01f406489b9040a029401481cd2dde017402088ff121a11bc5328b5080bb26d44d8805d00c715bc03b405d865220dc02e87a2808326d452289b104160cfc2818b51079a299498f4017800e0d9c00994b306b20d0c00b401b96322db45848acf16c22ce43a982593016197cc0a4017826e0024355801b065e1c1c3a0871b0e121d1cbef8055002e1a1405c9683091e58bc0f783250f5a2db4567837116b1005e271848f019607bc2ad86b31166005a003c009065e0d9c00986ab0e0e1d1c3a0871b2fbe52cc1ac82d7026e015400382a52d06125477b801b0d0a123c06581ef0ab61acc9cc934127164b0c8cf88b30239001e004832f06ce004c383874729661d0438d87091a6a5f7c1ac834300aa018c05784930eee032c00380bf1a723514106846b14223482003c041160e001c67a40cb830e58f205fc67f017d02be38486ab061607a4a4895150eee02bc2058cd7162e34845d98d39042202ac2a3846f037e41ba057c67f04b202bc05fd80b28be) (ReplayFast.packedGroup 6 0x3f4157825501ce025c01983430032004c05580d280bb071c079401f80ba007a073c68901cd03de137801e812b025400f406f8d1201ba042c085003d01ce039801e81eb0dfc00f4007800e007a078c213003d03be0a3801e81db082400f40a7814e007a074c1d7003d038e099801e81c3305400f402b8056007a040c689010103761dc801e81b716fc00f40d99286007a06bc98f003d03563fc801e81a30a2c00f40cd9aa6007a021c043003d0316bef801e807b00f400f40bf824e007a05cc8a5003d02d6bcd801e8167461400f40b1aa0a007a054d78f003d01ae035801e813304dc00f408f8c02007a046c5f7003d022e342801e81071a0c00f407d8cce007a038c60d003d0196305801e80b7116c00f405988b2007a025c6ab003d012657f826a80870024504403b87ee026200ec6870039007e00f804b007500ce004837680630024612401f81c6007c06280db019a0234068402180fa010a00fc0e30042007c00180db01a21dec38980cd01522d8c04181631b260352010c01f0eae03442a480d701c6000c0248b6309da023a00fc0db01ba0334068804916c602e42a389f3018a038c00f80d73006058c18480d4803f02e400197e307d623ac43288712892232c05880bf04020364bfc80d48013007c01980090235007e059836506d20db41548021016a1afc01d807104b2039c01880b500ca1c1c15484930232007c045893701e2016c02c4031807602d412c807100ca0084059836506d20aa40188d310d8a0382073c0650e8e52d4070c5d701c1008605983690552019401d80210e8e52d403885d700b20a2412c80b480430ae403282bd004102ee38394b502b2016a059c0bb01650386144805980b2118a061c0f50ef603da05dc0030176002408740bb81660024007c02f001e019a05ac0b500a6357a05ac77d0eee0332059c003023101c607e8d0b0eee01c200bc0b3002d00060008280812f004c034c0692a5a0db43fc806480e303f406d406983aa000c011836b02ba0d9c1498d3080a3307c3bb80e08037030c4814017927a4b0c2c193908027014400b80690025005e3bb81190236004c0768713001201441358007002e006c1b785470802538408688eb0cce517454780e702220d14406401b802603b438982cf003603bc2a194e111d20e04414812501cd01a6007826a80b71c6c16a874080a32c643bb80e8808f08b4023402b80125a0a014c02923fa36c4900402980524e5c25b9386805336c4a4b402383aa0d9c1b58023036606bc0d284870926146c46c802304d606ac1b68155023601c408c828b000e5f7c091837f005600a41128d491a02016c4b9875b0221008e1b6802280971ddc3c1800f1abd00ee07f80d50eee3162011c1ab009602d401184932f56009414a80f902aa048c04b802729d20984b3e836b036602ec01d8051303259fc359811f178601a402d8ce70d264d02028c05103ea2f6a025c367090e000c0d781a5036606ac249836b0a3603e430380bb043614bc025817f20f241b45ce8ff6817752441b3948b060e0b4405d8130823f01cc0ef4051887e1b240288d488153033416780da8093012405440598092016202bc04900ad007e024801e823b01241ba40678092019a08dc049158101c6024807082330124160406d809201b208ac049183504460248298821f01242b1410d80920442085c049044104260248900805f0124017410780920512081c04908e90406024870481ff01242f040fd8092115207dc04903dd03e6024821881ef012470a40f580923842077c049169903b60248b0681d3012458b40e780922d7a071c04916c903860248c1c81bb01246ed40db8092342206cc0491c19035e0248db681ab012462b40d380923672068c0491c4d033e0248c08819b01246ae40c5809237e205fc0491c3102e60248d948163012460040af809214ea04ec049013902560bc809504f502960528ed7030238ea052c177031a38d2023c047027a2872008c33109ea0484048874702360042048c2ed0179021e2878086811f1c740524037806e15bc2b381fa809f0c74194404582a607b2007c7810eee1d6402281451556003c70f8b8716d61c5c108878104b20d3c001980b0d6224dca3982d7108208dc09e80b1281e5174048400f801e01143c087771b36013c70997a100662daa027c0450f021d640a2865d059e1ddc12c86ef015d0116007877704b2001c0048165009e02e434188110bee1c6c54797a119ba023c32680450762276408540458eb2058402240b9801e001c3bb804f01721bc400181650e9a38f4420883f281e517440f829b017e031458440bf8eee003c003800316c102e63c0877704b231bc4e28cbd301619ec108871701621ac449b884128e608e4a07945d027a0246153831b0652033c0c9404f800e1d647a8400f8f061ddc0278dfb01a236e405f80cd0eb2338468582cf15465be43c082590aae02e41a183591c7a300c5b38841001e219440186ef1c1e2f3c36281631b2e118cbdc811517fe02ac9d382ad0b060734048840c81731e0c3bb80bf019a1d6467082d71a160b3c5518a9f2df21e0412c80b91c7a2104a2f940f28ba23844fa8e0f0d8a118c33d82110e2e02c449b86b1063651cc15385d7140e0f1c09e80cf0bdd02e63ac834f0581013e3bb8783017e1d646708d0b059e5be412c804f1c36)) (q (ReplayFast.packedGroup 6 0x1c1c025801703761444074801b000205bc398808d00f60c34247803a803b000c00c801102da1d5c0068053002a002c00780090e0e0bb40258017031e0154247871f02090046057800d00220034001984b00a62b4c0008015001e0024001832f000e03d40dd8049044a010401f401189da0002006c00d003200540578cb8801b014c00c80150016039c00780030eae00447c18cb91292144c0064015837e000a008c00303760064005800900060d8c0db8036801b03b4aad80008017006400e4005809e385a001c019003e000c005800f29660cbc002806900410016001800b001e001401187ad00120054008800d01b601cc02e8114801b003c005800500461eb4057809900061c1c006802500ca03b4047808706fa1cc408e4025800a000c005832f00462434007800917ae1eb400382d70e4603143a381150ffe07144da89b3009d008e00a83670012000c007800b000e008c00182d70016538c002832f004a545456b4025800a5c84a7b8723000a003c716804f0aee18a2011c00305ae003c00594e30e46005400285232a2a0d9c0048007065e52cc06680db13de012c0468071067a09d405b80af022a009c01280890aae0714b828add040a26cc5568047001e03e40288beb2ac23cf2005c00b002b00740018005002a01a45b48000803b000c0188000801b0014007801d004600a400687268053014c011800f001a1c1c16b8023003a0004391863f0c8e001400780092966001c197804300562f5c486803506161b5c1688091008a26cc02780c9136a026c03180c68047007400fc02300010076000800f01a2010a006d515012900160018005065e0002002c00f001a124c00e801f000a000c00684930242000400789490e8e039405f401f800a000c58794b300010016001870705ae0034007848b0366029c3918009065e00c4003830105ea026403081c702ae1c6c090849301821d1c4f1801f00ca02fc00280c9005201446f5895f0b02476418993008053000c16b800f0b7a013c15a88130f5e078c4d296392065007e30880ff13de013a00ec021000100360068019802a01a400c400d801e007401484230392003400f802d0ab603bc6cf800f0116039c05c80a92a2a02dc4b38bef199500b6006800f01de039c5664029801a538c00e8423003e008e00780f10005007e00780a703950076000800f0132037a00dc0030e0e01340004019801e00041b58020801b002400d80030a0e0c0400c800f001a03ec28e96792c7a03dc31a863d007a007c06b80d301650036006801b136a38c4001850705f6381c18082d70002008ca59806101262c3c01c801c8047052c16b800f00021cac003804e803b003c01e87231c6208dc00c8507092a034c08b82e70e36033c071849d0c3a29845118b5080370054000800d0052008c0aa836d003600740078367005a037402d805900d500b635981eb215e05fc928402980061c1c00780f7035a03bc180803d00521c7427682fe8053000c17d800f0046008606887468037000c007801a803f0b74b1e8c6b005a18d431e80d8803b000c00780fb00373e64b3c836d004603dc07782dd2c7a31ac180802d0c6a18f401e80d8801b003407d81c72cf1003e007805e80330294645400f8006003c0738018801f006c1b5800f00c205541b68003002a07540d281af0366006401180bb13c602f43a396bd2802008404f808101e601bc359401b80660cbc029400f800652cc001800f012e2da2007c03100050006017800100be041c033800f01ee01d400d8109015e007400b80150205006e02f810700120004017800f01ee019c02585d701b6014cc388163034a05b4bdc80291292005c02b832d01aa123c05184f68003007c014805f014e041c1b1802f013a01fc075805b00ce01b403a800f04b20fac00d8681021201e4080834b0cc2000203cc053065a017c004807d016207dc03c8b4501660214b30808309ed02760298029065a017c05380090e0e0284101805907c60f7406280b5010b00bc083806700da01d40078cb90ea60b3c12c83eb0d02030c08a85870cb2058c44a8841068100a60058032803f0d9c00a80970206019c0ea81ab00be002402981b300ea14cc04280a1066a0f5c062819900520d2c08a81012dae007a042c075002a040c03381d500be00240838053034a00bc007801d02120cdcb3c98030916021200ec1670a7e0fb4056400b81ce002c1a1836306ce007203ac10b0eee24ea00ec05f020201d40db801c80eb00bc083800f00ce602c4208865013a04245e78074813b019c18c810a803b00bc0b1800f003a044c04e810700ce602c42187d902020674055810a803b04040178255020e003c033980b1082210c4328803003a01d6036944902150076033816300a61c1c070810b00ea14cc05593a717fe04240f4856f0eae05b4239830b067e03f436b801d14a904366ab927480ef113c8238077080d041617c9528808f011c210804f2ac2502c1e190fe808f11242c192a524ea499402391b881fb40a4189906e81e703cc981932523ba0c4c07e40838e0e020c38f94bb04fe0b4c0b68a9a8173023405c842b009503fe545810481f34b542de92fe809f08dc02740f381fa1a4c14340e786b2014a069c731022d033e6b4804a80df14840cd8b4480a7000c009401980be1e0c3be806f019e52cc32a80ff00a6) (q (ReplayFast.packedGroup 2 0x32a002c00f13f226cc00240158016039c00180172e3e0064008816d0eae00340298015001e002416b851309260004391832f000e06dc0dd832101da33e469a871b06162c04a4889b51366003c028801b009e07e44af401b801e043419f856f00ed005e00e8003003200440b68757001a014c00a800f0012) (ReplayFast.packedGroup 1 0x130016039c00c80530006003400880172e3e00540008757001e002416b80030e460cbc00381b7037626d400280d3018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35666 : (runProg 6 (evenMask 217) (s35666,get4 s35666 0) p35666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h79 h95 h96 h102 h106
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35666 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,Z6734,(R u1 Z4 1)⟩,⟨Z908,(R Z4405 u93 93),Z7287,Z908⟩,⟨Z1933,Z5188,Z1933,Z1933⟩,⟨Z2703,(R Z5837 u127 127),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z171 68),Z3737,Z6834,(R u68 Z171 68)⟩,⟨Z1113,Z4688,Z7430,Z1113⟩,⟨(R u121 Z2128 121),(R Z5338 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),Z6086,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3984 u78 78) u87 87),Z6986,(R u65 Z418 65)⟩,⟨Z1331,(R (R Z4808 u78 78) u91 91),Z7573,Z1331⟩,⟨Z2318,(R Z5499 u91 91),Z2318,Z2318⟩,⟨(R u121 Z2979 121),Z6310,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z661,(R Z4218 u87 87),Z7124,Z661⟩,⟨(R u65 Z1700 65),(R Z5073 u91 91),Z7819,(R u65 Z1700 65)⟩,⟨(R u64 (R u48 Z2473 48) 64),(R (R Z5686 u102 102) u127 127),(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,⟨(R u64 (R u48 Z3276 48) 64),Z6510,(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3568,Z6757,(R u65 Z27 65)⟩,⟨(R Z967 u91 91),(R Z4492 u102 102),Z7327,(R Z967 u91 91)⟩,⟨Z1998,(R (R Z5226 u87 87) u93 93),Z1998,Z1998⟩,⟨(R u53 Z2725 53),(R Z5868 u127 127),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3787,Z6869,(R u65 Z219 65)⟩,⟨Z1139,(R Z4718 u127 127),Z7451,Z1139⟩,⟨(R u106 Z2184 106),Z5382,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2904,Z6142,Z2904,Z2904⟩⟩,⟨⟨(R u106 Z482 106),(R Z4018 u78 78),Z7031,(R u106 Z482 106)⟩,⟨Z1398,(R (R Z4843 u78 78) u102 102),Z7637,Z1398⟩,⟨Z2347,(R (R Z5530 u93 93) u102 102),Z2347,Z2347⟩,⟨(R (R Z3050 u91 91) u127 127),Z6358,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4260 u93 93),Z7168,(R u79 Z732 79)⟩,⟨Z1790,(R (R Z5101 u91 91) u127 127),Z1790,Z1790⟩,⟨Z2583,Z5723,Z2583,Z2583⟩,⟨Z3353,Z6549,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,Z6779,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4533,Z7379,(R u68 Z1004 68)⟩,⟨Z2026,(R Z5282 u87 87),Z2026,Z2026⟩,⟨(R u117 Z2747 117),Z5980,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3833,Z6902,(R Z303 u15 15)⟩,⟨Z1224,(R Z4759 u78 78),Z7481,Z1224⟩,⟨Z2220,Z5413,Z2220,Z2220⟩,⟨(R u57 Z2927 57),Z6196,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4048 u78 78) u127 127),Z7062,(R u4 Z557 4)⟩,⟨(R Z1473 u31 31),(R Z4874 u78 78),Z7682,(R Z1473 u31 31)⟩,⟨(R u48 Z2403 48),(R Z5562 u93 93),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3100 u128 128),Z6408,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),Z4306,Z7196,(R u95 (R u79 Z748 79) 95)⟩,⟨(R u4 Z1822 4),(R Z5134 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,Z5790,Z2646,Z2646⟩,⟨Z3418,Z6630,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3672,Z6801,(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),Z4625,Z7407,(R u117 Z1059 117)⟩,⟨(R Z2079 u102 102),(R (R Z5313 u91 91) u93 93),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u53 Z2763 53),Z6030,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3879,Z6940,(R u68 Z365 68)⟩,⟨Z1305,(R (R Z4780 u78 78) u87 87),Z7518,Z1305⟩,⟨Z2241,(R (R Z5450 u91 91) u102 102),Z2241,Z2241⟩,⟨(R u121 Z2943 121),Z6266,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z595,Z4166,Z7085,Z595⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R Z4897 u78 78) u127 127),Z7749,(R (R Z1551 u78 78) u93 93)⟩,⟨(R u64 (R u48 Z2457 48) 64),(R Z5584 u93 93),(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,⟨Z3204,Z6454,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z849 65),(R Z4364 u91 91),Z7242,(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R Z5164 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,(R Z5815 u127 127),Z2672,Z2672⟩,⟨Z3471,Z6682,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,Z6738,(R u1 Z12 1)⟩,⟨Z915,(R Z4412 u93 93),Z7296,Z915⟩,⟨Z1942,(R Z5192 u127 127),Z1942,Z1942⟩,⟨Z2707,(R Z5856 u127 127),Z2707,Z2707⟩⟩,⟨⟨Z175,Z3756,Z6842,Z175⟩,⟨Z1119,Z4694,Z7437,Z1119⟩,⟨(R u106 Z2167 106),(R Z5355 u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2859,Z6094,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R Z3988 u78 78),Z6998,(R u65 Z427 65)⟩,⟨Z1337,(R (R (R Z4812 u78 78) u91 91) u127 127),Z7583,Z1337⟩,⟨Z2322,(R Z5504 u91 91),Z2322,Z2322⟩,⟨Z2999,Z6322,Z2999,Z2999⟩⟩,⟨⟨Z665,(R Z4232 u87 87),Z7132,Z665⟩,⟨(R Z1734 u42 42),Z5079,Z7825,(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5696 u102 102),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,Z6520,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z6761,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z4497 u102 102),Z7337,(R u4 Z973 4)⟩,⟨Z2007,(R (R Z5232 u87 87) u93 93),Z2007,Z2007⟩,⟨(R u53 Z2732 53),(R Z5872 u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z243,Z3794,Z6874,Z243⟩,⟨Z1182,Z4724,Z7465,Z1182⟩,⟨(R u106 Z2188 106),Z5392,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2909 u128 128),Z6156,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4029 u78 78),Z7043,(R Z514 u15 15)⟩,⟨(R Z1420 u32 32),(R (R (R Z4848 u78 78) u102 102) u127 127),Z7646,(R Z1420 u32 32)⟩,⟨(R u48 Z2352 48),(R Z5539 u93 93),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u64 Z3070 64),Z6370,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4270,Z7176,(R u79 Z736 79)⟩,⟨Z1797,(R Z5107 u93 93),Z1797,Z1797⟩,⟨Z2602,Z5729,Z2602,Z2602⟩,⟨Z3373,Z6554,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z6783,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4548,Z7386,(R u68 Z1012 68)⟩,⟨Z2030,(R Z5290 u87 87),Z2030,Z2030⟩,⟨(R u117 Z2751 117),Z5990,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,Z3840,Z6911,Z334⟩,⟨Z1235,(R Z4764 u78 78),Z7490,Z1235⟩,⟨Z2224,(R Z5417 u127 127),Z2224,Z2224⟩,⟨(R u121 Z2931 121),Z6212,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4128,Z7066,(R u4 Z564 4)⟩,⟨Z1507,(R Z4879 u78 78),Z7693,Z1507⟩,⟨(R u48 Z2409 48),(R Z5572 u93 93),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3104 u128 128),Z6418,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4312 u127 127),Z7200,(R u79 Z753 79)⟩,⟨(R u4 Z1831 4),Z5139,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R Z5795 u127 127),Z2658,Z2658⟩,⟨Z3425,Z6642,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3679,Z6808,(R u68 Z159 68)⟩,⟨Z1088,Z4633,Z7413,Z1088⟩,⟨Z2083,(R Z5322 u91 91),Z2083,Z2083⟩,⟨(R u117 Z2784 117),Z6046,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,Z6944,(R u68 Z372 68)⟩,⟨Z1311,(R (R Z4784 u78 78) u91 91),Z7525,Z1311⟩,⟨(R Z2266 u42 42),(R Z5462 u91 91),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2947 57),Z6278,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4178,Z7097,(R Z621 u15 15)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4901 u78 78),Z7756,(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u48 Z2461 48),(R Z5659 u102 102),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R Z3208 u128 128),Z6470,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z864,(R (R Z4374 u93 93) u102 102),Z7250,Z864⟩,⟨Z1871,Z5169,Z1871,Z1871⟩,⟨Z2689,Z5825,Z2689,Z2689⟩,⟨Z3489,Z6702,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,Z6744,(R u1 Z18 1)⟩,⟨Z935,(R (R Z4417 u93 93) u127 127),Z7303,Z935⟩,⟨Z1949,(R Z5202 u87 87),Z1949,Z1949⟩,⟨Z2714,Z5860,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z202 65),Z3775,Z6846,(R u65 Z202 65)⟩,⟨Z1123,Z4704,Z7441,Z1123⟩,⟨(R u106 Z2174 106),(R Z5361 u102 102),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2878,Z6114,Z2878,Z2878⟩⟩,⟨⟨Z436,(R (R Z3996 u78 78) u93 93),Z7018,Z436⟩,⟨Z1344,(R (R Z4821 u78 78) u93 93),Z7594,Z1344⟩,⟨Z2328,(R (R Z5508 u91 91) u127 127),Z2328,Z2328⟩,⟨(R u57 Z3011 57),Z6334,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z669,(R Z4246 u87 87),Z7145,Z669⟩,⟨(R u106 Z1752 106),Z5085,Z7837,(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5701 u102 102) u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3327,Z6537,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3581,Z6767,Z35⟩,⟨(R u4 Z982 4),(R Z4506 u102 102),Z7343,(R u4 Z982 4)⟩,⟨Z2011,(R (R Z5256 u87 87) u102 102),Z2011,Z2011⟩,⟨(R u117 Z2738 117),Z5962,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z257,Z3801,Z6879,Z257⟩,⟨(R Z1203 u32 32),(R Z4730 u127 127),Z7470,(R Z1203 u32 32)⟩,⟨Z2198,(R Z5396 u127 127),Z2198,Z2198⟩,⟨(R u57 Z2916 57),Z6176,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4036 u78 78),Z7050,(R u79 Z526 79)⟩,⟨Z1436,(R Z4854 u78 78),Z7665,Z1436⟩,⟨(R u48 Z2362 48),(R Z5553 u93 93),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3086,Z6380,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z740 79),Z4284,Z7184,(R u79 Z740 79)⟩,⟨Z1805,(R Z5112 u93 93),Z1805,Z1805⟩,⟨Z2610,(R Z5742 u127 127),Z2610,Z2610⟩,⟨Z3384,Z6562,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3639,Z6789,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,Z4604,Z7392,Z1018⟩,⟨(R u48 Z2044 48),(R Z5304 u87 87),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2755 53),Z6006,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3866,Z6919,(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R (R Z4768 u78 78) u87 87),Z7499,(R u121 Z1270 121)⟩,⟨Z2232,(R (R Z5425 u91 91) u93 93),Z2232,Z2232⟩,⟨(R u121 Z2935 121),Z6222,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4135 u93 93),Z7072,(R u68 Z580 68)⟩,⟨Z1517,(R Z4889 u78 78),Z7714,Z1517⟩,⟨Z2418,(R (R Z5576 u93 93) u127 127),Z2418,Z2418⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6430,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4328 u91 91),Z7223,(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1837 4),Z5145,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,(R Z5806 u127 127),Z2662,Z2662⟩,⟨Z3441,Z6658,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,Z6818,(R u68 Z163 68)⟩,⟨Z1098,(R Z4646 u127 127),Z7420,Z1098⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5328 u93 93) u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2808 53),Z6058,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3889,Z6956,(R u68 Z379 68)⟩,⟨Z1317,(R Z4793 u78 78),Z7540,Z1317⟩,⟨Z2278,(R Z5479 u91 91),Z2278,Z2278⟩,⟨(R u57 Z2953 57),Z6294,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z653,(R Z4185 u127 127),Z7108,Z653⟩,⟨(R u96 Z1644 96),(R (R Z5058 u87 87) u91 91),Z7763,(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R Z5677 u102 102),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R Z3237 u31 31),Z6482,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z887,(R Z4388 u93 93),Z7254,Z887⟩,⟨(R u117 Z1909 117),Z5180,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2693,Z5829,Z2693,Z2693⟩,⟨Z3496,Z6720,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,Z6749,(R u65 Z23 65)⟩,⟨Z942,(R Z4481 u102 102),Z7320,Z942⟩,⟨Z1984,(R (R Z5207 u87 87) u127 127),Z1984,Z1984⟩,⟨Z2718,Z5864,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z212 65),Z3782,Z6864,(R u65 Z212 65)⟩,⟨Z1127,Z4713,Z7447,Z1127⟩,⟨(R u106 Z2180 106),Z5369,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2895,Z6129,Z2895,Z2895⟩⟩,⟨⟨(R Z462 u42 42),(R Z4008 u78 78),Z7024,(R Z462 u42 42)⟩,⟨(R Z1367 u31 31),(R (R (R Z4825 u78 78) u93 93) u127 127),Z7623,(R Z1367 u31 31)⟩,⟨Z2342,(R (R Z5526 u93 93) u102 102),Z2342,Z2342⟩,⟨(R u57 Z3015 57),Z6342,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z675,(R Z4254 u91 91),Z7159,Z675⟩,⟨Z1782,(R Z5093 u91 91),Z7849,Z1782⟩,⟨Z2576,(R Z5705 u102 102),Z2576,Z2576⟩,⟨Z3339,Z6544,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,Z6774,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4512 u102 102) u127 127),Z7357,(R u4 Z989 4)⟩,⟨Z2021,(R Z5266 u87 87),Z2021,Z2021⟩,⟨(R u117 Z2742 117),Z5970,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3808,Z6891,(R (R Z280 u78 78) u102 102)⟩,⟨(R u96 Z1219 96),(R (R Z4753 u78 78) u91 91),Z7476,(R u96 Z1219 96)⟩,⟨Z2210,Z5409,Z2210,Z2210⟩,⟨(R u57 Z2921 57),Z6186,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4044 u78 78),Z7056,(R u4 Z548 4)⟩,⟨(R Z1469 u31 31),(R (R Z4858 u78 78) u127 127),Z7674,(R Z1469 u31 31)⟩,⟨(R u106 Z2380 106),(R Z5557 u93 93),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3093,Z6394,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z744 79),Z4293,Z7190,(R u79 Z744 79)⟩,⟨Z1815,(R Z5129 u102 102),Z1815,Z1815⟩,⟨Z2634,(R Z5749 u127 127),Z2634,Z2634⟩,⟨Z3390,Z6614,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3647,Z6796,(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),Z4616,Z7400,(R u53 Z1038 53)⟩,⟨Z2062,(R (R Z5309 u87 87) u127 127),Z2062,Z2062⟩,⟨(R u53 Z2759 53),Z6016,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,Z6928,(R u4 Z351 4)⟩,⟨Z1296,(R (R Z4775 u78 78) u87 87),Z7509,Z1296⟩,⟨Z2237,(R (R (R Z5430 u91 91) u93 93) u127 127),Z2237,Z2237⟩,⟨(R u121 Z2939 121),Z6253,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4157,Z7079,(R u68 Z587 68)⟩,⟨(R u96 Z1537 96),(R (R Z4893 u78 78) u127 127),Z7723,(R u96 Z1537 96)⟩,⟨(R u79 Z2445 79),(R (R Z5580 u93 93) u127 127),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3158,Z6440,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z814 1),(R Z4350 u91 91),Z7233,(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z5160,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,Z5811,Z2667,Z2667⟩,⟨Z3456,Z6674,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3722,Z6825,(R u68 Z167 68)⟩,⟨Z1104,Z4678,Z7426,Z1104⟩,⟨(R u121 Z2121 121),(R Z5334 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),Z6070,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3966,Z6977,(R u1 Z392 1)⟩,⟨Z1325,(R Z4797 u78 78),Z7557,Z1325⟩,⟨Z2295,(R Z5494 u91 91),Z2295,Z2295⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6302,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z657,(R Z4190 u87 87),Z7116,Z657⟩,⟨(R u1 Z1663 1),(R Z5065 u87 87),Z7801,(R u1 Z1663 1)⟩,⟨(R u48 Z2469 48),(R Z5682 u102 102),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u64 Z3269 64),Z6494,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z897,(R Z4397 u93 93),Z7280,Z897⟩,⟨(R u117 Z1917 117),Z5184,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2698,Z5833,Z2698,Z2698⟩,⟨Z3503,Z6728,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z6735,(R u1 Z5 1)⟩,⟨Z911,(R Z4406 u93 93),Z7288,Z911⟩,⟨Z1935,(R Z5189 u127 127),Z1935,Z1935⟩,⟨Z2704,Z5853,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z172 68),Z3738,Z6835,(R u68 Z172 68)⟩,⟨Z1114,(R Z4690 u127 127),Z7431,Z1114⟩,⟨(R u106 Z2163 106),(R (R Z5339 u93 93) u127 127),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 Z2833 117),Z6088,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3985 u78 78),Z6988,(R u65 Z421 65)⟩,⟨Z1334,(R (R Z4809 u78 78) u91 91),Z7575,Z1334⟩,⟨Z2319,(R Z5500 u91 91),Z2319,Z2319⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6312,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z662,(R Z4220 u87 87),Z7125,Z662⟩,⟨Z1706,(R Z5074 u93 93),Z7820,Z1706⟩,⟨(R u64 (R u48 Z2474 48) 64),(R Z5693 u102 102),(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z6512,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,Z6758,(R u65 Z28 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4493 u102 102),Z7328,(R (R Z968 u87 87) u91 91)⟩,⟨Z2003,(R (R Z5227 u87 87) u93 93),Z2003,Z2003⟩,⟨(R u53 Z2726 53),Z5869,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z225,Z3789,Z6870,Z225⟩,⟨(R Z1151 u31 31),(R Z4719 u127 127),Z7461,(R Z1151 u31 31)⟩,⟨(R u106 Z2185 106),Z5388,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2906 u128 128),Z6146,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4025 u78 78),Z7037,(R Z487 u78 78)⟩,⟨(R Z1415 u32 32),(R (R Z4844 u78 78) u102 102),Z7639,(R Z1415 u32 32)⟩,⟨Z2348,(R (R (R Z5531 u93 93) u102 102) u127 127),Z2348,Z2348⟩,⟨Z3052,Z6361,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z733 79),(R Z4265 u102 102),Z7170,(R u79 Z733 79)⟩,⟨Z1791,(R (R Z5103 u93 93) u102 102),Z1791,Z1791⟩,⟨Z2585,(R Z5724 u127 127),Z2585,Z2585⟩,⟨Z3355,Z6550,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z6780,Z88⟩,⟨(R u68 Z1006 68),Z4537,Z7383,(R u68 Z1006 68)⟩,⟨Z2027,(R Z5283 u87 87),Z2027,Z2027⟩,⟨(R u117 Z2748 117),Z5982,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3835,Z6904,(R u79 Z316 79)⟩,⟨(R u96 Z1226 96),(R Z4760 u78 78),Z7483,(R u96 Z1226 96)⟩,⟨Z2221,(R Z5414 u127 127),Z2221,Z2221⟩,⟨(R u57 Z2928 57),Z6202,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4122 u87 87),Z7063,(R u4 Z560 4)⟩,⟨Z1500,(R (R Z4875 u78 78) u127 127),Z7683,Z1500⟩,⟨(R u48 Z2404 48),(R Z5563 u93 93),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3101 u128 128),Z6409,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z749 79),Z4308,Z7197,(R u79 Z749 79)⟩,⟨(R u4 Z1825 4),(R Z5135 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,Z5792,Z2647,Z2647⟩,⟨Z3420,Z6634,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3674,Z6802,(R u4 Z156 4)⟩,⟨(R (R Z1070 u87 87) u93 93),Z4626,Z7409,(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5315 u91 91) u102 102),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u117 Z2780 117),Z6034,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3880,Z6941,(R u68 Z366 68)⟩,⟨Z1308,(R (R Z4781 u78 78) u87 87),Z7519,Z1308⟩,⟨Z2242,(R (R Z5452 u91 91) u102 102),Z2242,Z2242⟩,⟨(R u121 Z2944 121),Z6270,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,Z4169,Z7087,Z599⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4898 u78 78),Z7751,(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u48 Z2458 48),(R (R Z5585 u93 93) u127 127),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R Z3205 u128 128),Z6456,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4366 u91 91) u127 127),Z7243,(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),Z5166,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2677,(R Z5816 u127 127),Z2677,Z2677⟩,⟨Z3472,Z6690,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3539,Z6740,(R u1 Z13 1)⟩,⟨Z916,(R Z4413 u93 93),Z7297,Z916⟩,⟨Z1945,(R (R Z5193 u87 87) u91 91),Z1945,Z1945⟩,⟨Z2709,Z5857,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z176 1),Z3758,Z6843,(R u1 Z176 1)⟩,⟨Z1120,Z4697,Z7438,Z1120⟩,⟨(R u106 Z2169 106),(R Z5358 u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2866,Z6106,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3992 u78 78) u91 91),Z7009,(R u65 Z428 65)⟩,⟨Z1338,(R (R Z4817 u78 78) u93 93),Z7586,Z1338⟩,⟨Z2323,(R (R Z5505 u91 91) u127 127),Z2323,Z2323⟩,⟨(R u57 Z3000 57),Z6326,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z666,(R Z4234 u87 87),Z7133,Z666⟩,⟨(R Z1736 u42 42),Z5080,Z7827,(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5697 u102 102) u127 127),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3319,Z6522,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,Z6762,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z4498 u102 102),Z7338,(R u4 Z976 4)⟩,⟨Z2008,(R (R Z5233 u87 87) u93 93),Z2008,Z2008⟩,⟨(R u53 Z2735 53),Z5914,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z3795,Z6875,Z248⟩,⟨Z1183,(R Z4725 u127 127),Z7466,Z1183⟩,⟨Z2189,Z5393,Z2189,Z2189⟩,⟨(R Z2910 u128 128),Z6158,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4032 u78 78),Z7046,(R Z515 u15 15)⟩,⟨(R u96 Z1431 96),(R Z4850 u78 78),Z7648,(R u96 Z1431 96)⟩,⟨Z2356,(R Z5540 u93 93),Z2356,Z2356⟩,⟨(R u64 Z3071 64),Z6372,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),Z4280,Z7178,(R u95 (R u79 Z737 79) 95)⟩,⟨Z1799,(R Z5109 u93 93),Z1799,Z1799⟩,⟨Z2607,Z5730,Z2607,Z2607⟩,⟨Z3375,Z6556,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,Z6786,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4552 u127 127),Z7388,(R u68 Z1013 68)⟩,⟨(R u48 Z2032 48),(R (R Z5291 u87 87) u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2752 117),Z5992,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3854,Z6912,(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R Z4765 u78 78),Z7491,(R u57 Z1239 57)⟩,⟨Z2225,(R (R (R Z5419 u91 91) u93 93) u102 102),Z2225,Z2225⟩,⟨(R u121 Z2932 121),Z6214,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4130 u91 91),Z7069,(R u4 Z566 4)⟩,⟨Z1508,(R Z4880 u78 78),Z7695,Z1508⟩,⟨Z2412,(R Z5573 u93 93),Z2412,Z2412⟩,⟨Z3105,Z6422,Z3105,Z3105⟩⟩,⟨⟨Z758,(R (R Z4314 u91 91) u93 93),Z7204,Z758⟩,⟨(R u4 Z1833 4),Z5140,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z5802,Z2659,Z2659⟩,⟨Z3427,Z6644,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3680,Z6813,(R u68 Z160 68)⟩,⟨Z1090,Z4634,Z7417,Z1090⟩,⟨(R u57 Z2095 57),(R Z5323 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2786 117),Z6050,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,Z6946,(R u68 Z373 68)⟩,⟨Z1313,(R (R Z4785 u78 78) u93 93),Z7527,Z1313⟩,⟨(R u106 Z2270 106),(R (R Z5463 u91 91) u127 127),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2948 57),Z6280,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4181,Z7103,(R u79 Z638 79)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4902 u78 78) u127 127),Z7757,(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u64 (R u48 Z2462 48) 64),(R Z5660 u102 102),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3209,Z6474,Z3209,Z3209⟩⟩,⟨⟨Z873,(R (R Z4376 u93 93) u102 102),Z7251,Z873⟩,⟨(R u53 Z1874 53),Z5170,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2690,Z5826,Z2690,Z2690⟩,⟨Z3491,Z6716,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z6745,(R u65 Z20 65)⟩,⟨Z938,(R (R Z4418 u93 93) u127 127),Z7304,Z938⟩,⟨Z1950,(R Z5204 u87 87),Z1950,Z1950⟩,⟨Z2715,(R Z5861 u127 127),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z206 65),Z3776,Z6858,(R u65 Z206 65)⟩,⟨Z1124,(R Z4705 u127 127),Z7442,Z1124⟩,⟨(R u106 Z2175 106),(R (R Z5362 u102 102) u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u64 Z2879 64),Z6118,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z440,(R (R Z4001 u78 78) u102 102),Z7020,Z440⟩,⟨Z1349,(R (R Z4822 u78 78) u93 93),Z7618,Z1349⟩,⟨Z2330,(R (R Z5521 u93 93) u102 102),Z2330,Z2330⟩,⟨(R u57 Z3012 57),Z6336,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z670,(R Z4248 u87 87),Z7149,Z670⟩,⟨(R Z1761 u102 102),Z5086,Z7838,(R Z1761 u102 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5702 u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,Z6538,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3582,Z6768,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4508 u102 102),Z7348,(R u4 Z984 4)⟩,⟨Z2012,(R (R (R Z5257 u87 87) u102 102) u127 127),Z2012,Z2012⟩,⟨(R u117 Z2739 117),Z5966,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3803,Z6881,(R Z275 u78 78)⟩,⟨Z1205,(R Z4732 u127 127),Z7472,Z1205⟩,⟨Z2202,Z5403,Z2202,Z2202⟩,⟨(R u57 Z2917 57),Z6178,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4040 u78 78),Z7051,(R u79 Z532 79)⟩,⟨(R u96 Z1438 96),(R Z4855 u78 78),Z7670,(R u96 Z1438 96)⟩,⟨(R u48 Z2363 48),(R Z5554 u93 93),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3087,Z6382,Z3087,Z3087⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),Z4289,Z7186,(R u95 (R u79 Z741 79) 95)⟩,⟨Z1808,(R Z5113 u93 93),Z1808,Z1808⟩,⟨Z2611,Z5743,Z2611,Z2611⟩,⟨Z3385,Z6602,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,Z6790,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4612,Z7393,Z1023⟩,⟨(R u48 Z2047 48),(R Z5305 u87 87),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u53 Z2756 53),Z6009,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,Z6921,(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z4770 u78 78) u87 87) u93 93),Z7501,(R u121 Z1271 121)⟩,⟨Z2233,(R (R Z5426 u91 91) u93 93),Z2233,Z2233⟩,⟨(R u121 Z2936 121),Z6226,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4136 u93 93),Z7076,(R u68 Z581 68)⟩,⟨Z1518,(R Z4890 u78 78),Z7718,Z1518⟩,⟨Z2438,(R Z5577 u93 93),Z2438,Z2438⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6434,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4340 u91 91),Z7227,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1838 4),Z5146,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,Z5808,Z2663,Z2663⟩,⟨Z3451,Z6662,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,Z6819,(R u68 Z164 68)⟩,⟨Z1100,(R Z4648 u127 127),Z7421,Z1100⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5329 u93 93),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2809 53),Z6061,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z384,Z3890,Z6964,Z384⟩,⟨Z1319,(R Z4794 u78 78),Z7542,Z1319⟩,⟨(R u106 Z2282 106),(R (R Z5480 u91 91) u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z2955 57),Z6296,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,(R Z4186 u127 127),Z7112,Z654⟩,⟨(R u96 Z1646 96),(R (R Z5059 u87 87) u93 93),Z7797,(R u96 Z1646 96)⟩,⟨(R u64 (R u48 Z2466 48) 64),(R Z5678 u102 102),(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,⟨(R u64 Z3265 64),Z6484,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z888,(R Z4389 u93 93),Z7274,Z888⟩,⟨(R u117 Z1911 117),Z5181,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2694,Z5830,Z2694,Z2694⟩,⟨Z3498,Z6721,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,Z6750,(R u65 Z24 65)⟩,⟨Z947,(R Z4482 u102 102),Z7321,Z947⟩,⟨Z1986,(R (R (R Z5208 u87 87) u91 91) u93 93),Z1986,Z1986⟩,⟨(R u53 Z2721 53),(R Z5865 u127 127),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3783,Z6865,(R u65 Z213 65)⟩,⟨Z1128,Z4714,Z7448,Z1128⟩,⟨(R u106 Z2181 106),Z5370,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2897,Z6130,Z2897,Z2897⟩⟩,⟨⟨(R Z464 u42 42),(R Z4013 u78 78),Z7025,(R Z464 u42 42)⟩,⟨Z1394,(R (R Z4838 u78 78) u102 102),Z7624,Z1394⟩,⟨Z2344,(R (R Z5527 u93 93) u102 102),Z2344,Z2344⟩,⟨(R u121 Z3027 121),Z6350,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z676,(R Z4256 u91 91),Z7160,Z676⟩,⟨Z1787,(R Z5094 u91 91),Z1787,Z1787⟩,⟨Z2580,(R (R Z5706 u102 102) u127 127),Z2580,Z2580⟩,⟨Z3341,Z6545,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,Z6775,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z4520,Z7358,(R u4 Z990 4)⟩,⟨Z2022,(R (R Z5267 u87 87) u127 127),Z2022,Z2022⟩,⟨(R u117 Z2743 117),Z5972,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3809,Z6896,Z281⟩,⟨Z1221,(R (R Z4754 u78 78) u93 93),Z7477,Z1221⟩,⟨Z2216,Z5410,Z2216,Z2216⟩,⟨(R u57 Z2922 57),Z6190,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4045 u78 78) u127 127),Z7057,(R u4 Z551 4)⟩,⟨(R Z1470 u31 31),(R Z4868 u78 78),Z7675,(R Z1470 u31 31)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R Z5558 u93 93) u127 127),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3094,Z6402,Z3094,Z3094⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z4294,Z7191,(R u95 (R u79 Z745 79) 95)⟩,⟨Z1816,(R Z5130 u102 102),Z1816,Z1816⟩,⟨Z2635,Z5750,Z2635,Z2635⟩,⟨Z3412,Z6616,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3649,Z6798,(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R Z4618 u127 127),Z7401,(R u53 Z1043 53)⟩,⟨Z2066,(R Z5310 u87 87),Z2066,Z2066⟩,⟨(R u53 Z2760 53),Z6018,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3876,Z6933,(R u4 Z352 4)⟩,⟨Z1299,(R (R Z4776 u78 78) u87 87),Z7510,Z1299⟩,⟨Z2238,(R (R Z5445 u91 91) u102 102),Z2238,Z2238⟩,⟨(R u121 Z2940 121),Z6254,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4158,Z7080,(R u68 Z589 68)⟩,⟨(R u96 Z1539 96),(R Z4894 u78 78),Z7724,(R u96 Z1539 96)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z5581 u93 93),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨(R u64 Z3174 64),Z6442,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4352 u91 91),Z7234,(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),Z5161,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,Z5812,Z2668,Z2668⟩,⟨Z3458,Z6676,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,Z6826,(R u68 Z168 68)⟩,⟨Z1105,Z4683,Z7427,Z1105⟩,⟨(R u121 Z2123 121),(R Z5335 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),Z6074,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3977 u78 78),Z6978,(R u1 Z398 1)⟩,⟨Z1326,(R (R Z4798 u78 78) u127 127),Z7564,Z1326⟩,⟨Z2299,(R Z5496 u91 91),Z2299,Z2299⟩,⟨(R u121 Z2976 121),Z6306,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z658,(R (R Z4194 u87 87) u91 91),Z7118,Z658⟩,⟨(R u65 Z1689 65),(R Z5068 u87 87),Z7805,(R u65 Z1689 65)⟩,⟨(R u64 (R u48 Z2470 48) 64),(R Z5683 u102 102),(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,⟨(R u64 (R u48 Z3270 48) 64),Z6496,(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩,⟨⟨Z899,(R Z4398 u93 93),Z7281,Z899⟩,⟨(R Z1919 u102 102),Z5185,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2699,(R Z5834 u127 127),Z2699,Z2699⟩,⟨Z3505,Z6731,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3533,Z6736,(R u1 Z6 1)⟩,⟨Z913,(R Z4408 u93 93),Z7294,Z913⟩,⟨Z1937,Z5190,Z1937,Z1937⟩,⟨Z2705,Z5854,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z173 68),Z3739,Z6836,(R u68 Z173 68)⟩,⟨Z1116,(R Z4692 u127 127),Z7432,Z1116⟩,⟨(R u106 Z2164 106),(R Z5352 u102 102),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2835 117),Z6090,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3986 u78 78),Z6995,(R u65 Z422 65)⟩,⟨Z1335,(R (R Z4810 u78 78) u91 91),Z7576,Z1335⟩,⟨Z2320,(R Z5501 u91 91),Z2320,Z2320⟩,⟨(R u121 Z2981 121),Z6318,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z663,(R Z4222 u87 87),Z7129,Z663⟩,⟨Z1712,(R Z5076 u102 102),Z7821,Z1712⟩,⟨(R u48 Z2476 48),(R Z5694 u102 102),(R u48 Z2476 48),(R u48 Z2476 48)⟩,⟨(R u64 (R u48 Z3281 48) 64),Z6514,(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,Z6759,(R u65 Z29 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4494 u102 102),Z7332,(R (R Z969 u87 87) u91 91)⟩,⟨Z2004,(R (R Z5229 u87 87) u93 93),Z2004,Z2004⟩,⟨(R u53 Z2728 53),(R Z5870 u127 127),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,Z3791,Z6871,Z228⟩,⟨(R Z1153 u31 31),(R Z4720 u127 127),Z7462,(R Z1153 u31 31)⟩,⟨(R u106 Z2186 106),(R Z5389 u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2907 u128 128),Z6148,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z493,(R Z4026 u78 78),Z7038,Z493⟩,⟨Z1418,(R (R Z4846 u78 78) u102 102),Z7640,Z1418⟩,⟨(R u48 Z2350 48),(R Z5536 u93 93),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u64 Z3065 64),Z6362,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4266 u102 102),Z7173,(R u95 (R u79 Z734 79) 95)⟩,⟨Z1792,(R Z5104 u93 93),Z1792,Z1792⟩,⟨Z2598,Z5726,Z2598,Z2598⟩,⟨Z3357,Z6552,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z6781,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z4545,Z7384,(R u68 Z1008 68)⟩,⟨Z2028,(R (R Z5284 u87 87) u127 127),Z2028,Z2028⟩,⟨(R u117 Z2749 117),Z5986,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3837,Z6907,(R u79 Z322 79)⟩,⟨(R u96 Z1228 96),(R Z4762 u78 78),Z7484,(R u96 Z1228 96)⟩,⟨Z2222,Z5415,Z2222,Z2222⟩,⟨(R u57 Z2929 57),Z6206,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4125,Z7064,(R u4 Z561 4)⟩,⟨Z1505,(R Z4877 u78 78),Z7685,Z1505⟩,⟨(R u48 Z2406 48),(R Z5564 u93 93),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3102,Z6410,Z3102,Z3102⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z4309 u127 127),Z7198,(R u95 (R u79 Z750 79) 95)⟩,⟨(R u4 Z1827 4),(R Z5136 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,Z5793,Z2648,Z2648⟩,⟨Z3422,Z6638,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,Z6803,(R u4 Z157 4)⟩,⟨Z1076,Z4628,Z7411,Z1076⟩,⟨(R Z2081 u112 112),(R Z5318 u91 91),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u117 Z2781 117),Z6042,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3881,Z6942,(R u68 Z367 68)⟩,⟨Z1309,(R (R Z4782 u78 78) u87 87),Z7520,Z1309⟩,⟨(R u48 Z2247 48),(R (R (R Z5453 u91 91) u102 102) u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 Z2945 121),Z6274,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z608,Z4170,Z7089,Z608⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z4899 u78 78),Z7754,(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u48 Z2459 48),(R (R Z5586 u93 93) u127 127),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R Z3206 u128 128),Z6462,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4368 u91 91) u127 127),Z7244,(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),Z5167,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,Z5823,Z2678,Z2678⟩,⟨Z3473,Z6692,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,Z6742,(R u1 Z14 1)⟩,⟨Z917,(R Z4414 u93 93),Z7301,Z917⟩,⟨Z1946,(R (R Z5194 u87 87) u93 93),Z1946,Z1946⟩,⟨Z2710,Z5858,Z2710,Z2710⟩⟩,⟨⟨(R u1 Z180 1),Z3761,Z6844,(R u1 Z180 1)⟩,⟨Z1121,Z4701,Z7439,Z1121⟩,⟨(R u106 Z2171 106),(R Z5359 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u64 Z2876 64),Z6110,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3993 u78 78) u93 93),Z7014,(R u65 Z430 65)⟩,⟨Z1339,(R (R Z4818 u78 78) u93 93),Z7591,Z1339⟩,⟨Z2325,(R Z5506 u91 91),Z2325,Z2325⟩,⟨(R u57 Z3002 57),Z6330,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z667,(R Z4238 u87 87),Z7134,Z667⟩,⟨(R Z1738 u42 42),Z5083,Z7833,(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5698 u102 102),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3323,Z6524,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3578,Z6764,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z4504 u102 102),Z7339,(R u4 Z978 4)⟩,⟨Z2009,(R (R (R Z5234 u87 87) u93 93) u127 127),Z2009,Z2009⟩,⟨(R u53 Z2736 53),Z5954,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z3797,Z6876,Z249⟩,⟨Z1185,(R Z4726 u127 127),Z7468,Z1185⟩,⟨Z2194,Z5394,Z2194,Z2194⟩,⟨(R Z2911 u128 128),Z6162,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z517,(R Z4033 u78 78),Z7048,Z517⟩,⟨(R u96 Z1432 96),(R Z4851 u78 78),Z7649,(R u96 Z1432 96)⟩,⟨Z2357,(R (R Z5541 u93 93) u127 127),Z2357,Z2357⟩,⟨Z3072,Z6374,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z738 79),Z4281,Z7181,(R u79 Z738 79)⟩,⟨Z1802,(R Z5110 u93 93),Z1802,Z1802⟩,⟨Z2608,(R Z5731 u127 127),Z2608,Z2608⟩,⟨Z3376,Z6557,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,Z6787,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z4589,Z7389,(R u68 Z1015 68)⟩,⟨Z2033,(R (R Z5302 u87 87) u127 127),Z2033,Z2033⟩,⟨Z2753,Z5998,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),Z3860,Z6913,(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R Z4766 u78 78),Z7494,(R u57 Z1242 57)⟩,⟨Z2226,(R (R Z5422 u91 91) u93 93),Z2226,Z2226⟩,⟨(R u121 Z2933 121),Z6218,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4133 u93 93),Z7070,(R u68 Z574 68)⟩,⟨Z1509,(R Z4881 u78 78),Z7708,Z1509⟩,⟨Z2413,(R Z5574 u93 93),Z2413,Z2413⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6426,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z4316 u91 91) u93 93),Z7207,(R u48 Z771 48)⟩,⟨(R u4 Z1834 4),Z5143,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z5804,Z2660,Z2660⟩,⟨Z3428,Z6646,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3682,Z6814,(R u68 Z161 68)⟩,⟨Z1093,Z4642,Z7418,Z1093⟩,⟨(R u57 Z2100 57),(R Z5325 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2788 117),Z6052,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,Z6949,(R u68 Z377 68)⟩,⟨Z1315,(R (R Z4787 u78 78) u102 102),Z7528,Z1315⟩,⟨(R u106 Z2271 106),(R Z5476 u91 91),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2950 57),Z6282,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4182,Z7104,(R u79 Z640 79)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z4903 u78 78) u127 127),Z7760,(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u48 Z2463 48),(R Z5661 u102 102),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R u64 Z3216 64),Z6478,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z882,(R Z4380 u93 93),Z7252,Z882⟩,⟨(R u53 Z1879 53),(R Z5171 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2691,(R Z5827 u127 127),Z2691,Z2691⟩,⟨Z3493,Z6717,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z6746,(R u65 Z21 65)⟩,⟨Z940,(R (R Z4420 u93 93) u127 127),Z7305,Z940⟩,⟨Z1977,(R Z5205 u87 87),Z1977,Z1977⟩,⟨Z2716,(R Z5862 u127 127),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z207 65),Z3778,Z6859,(R u65 Z207 65)⟩,⟨Z1125,(R Z4706 u127 127),Z7445,Z1125⟩,⟨(R u106 Z2177 106),Z5364,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2891,Z6122,Z2891,Z2891⟩⟩,⟨⟨Z446,(R (R Z4002 u78 78) u102 102),Z7022,Z446⟩,⟨(R Z1363 u31 31),(R (R Z4823 u78 78) u93 93),Z7619,(R Z1363 u31 31)⟩,⟨Z2332,(R (R Z5523 u93 93) u102 102),Z2332,Z2332⟩,⟨(R u57 Z3013 57),Z6338,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z671,(R (R Z4250 u87 87) u127 127),Z7154,Z671⟩,⟨Z1765,(R Z5087 u127 127),Z7840,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5703 u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3335,Z6541,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3583,Z6769,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4509 u102 102) u127 127),Z7349,(R u4 Z986 4)⟩,⟨Z2013,(R Z5260 u87 87),Z2013,Z2013⟩,⟨(R u117 Z2740 117),Z5968,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3805,Z6886,(R (R Z276 u78 78) u102 102)⟩,⟨(R Z1207 u32 32),(R (R Z4751 u78 78) u87 87),Z7474,(R Z1207 u32 32)⟩,⟨Z2204,Z5406,Z2204,Z2204⟩,⟨(R u57 Z2918 57),Z6182,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4041 u78 78),Z7053,(R Z543 u91 91)⟩,⟨(R u96 Z1439 96),(R Z4856 u78 78),Z7671,(R u96 Z1439 96)⟩,⟨(R u48 Z2364 48),(R Z5555 u93 93),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3088,Z6384,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z742 79),Z4290,Z7188,(R u79 Z742 79)⟩,⟨Z1813,(R (R Z5114 u93 93) u127 127),Z1813,Z1813⟩,⟨Z2613,(R Z5746 u127 127),Z2613,Z2613⟩,⟨Z3386,Z6606,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3642,Z6791,(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),Z4613,Z7398,(R u53 Z1027 53)⟩,⟨(R u48 Z2050 48),(R (R Z5306 u87 87) u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u53 Z2757 53),Z6010,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,Z6922,(R u4 Z346 4)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R (R Z4772 u78 78) u87 87) u102 102),Z7506,(R (R Z1282 u91 91) u93 93)⟩,⟨Z2235,(R (R Z5427 u91 91) u93 93),Z2235,Z2235⟩,⟨(R u121 Z2937 121),Z6234,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4144 u102 102),Z7077,(R u68 Z583 68)⟩,⟨Z1519,(R Z4891 u78 78),Z7719,Z1519⟩,⟨(R u79 Z2440 79),(R Z5578 u93 93),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6436,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4346 u91 91),Z7230,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1848 68),(R Z5147 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,Z5809,Z2665,Z2665⟩,⟨Z3454,Z6664,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,Z6823,(R u68 Z165 68)⟩,⟨Z1101,Z4674,Z7423,Z1101⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5331 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2810 53),Z6062,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,Z3891,Z6965,Z387⟩,⟨Z1320,(R Z4795 u78 78),Z7553,Z1320⟩,⟨(R u106 Z2284 106),(R Z5486 u91 91),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2973 121),Z6298,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z655,(R Z4187 u127 127),Z7114,Z655⟩,⟨(R u96 Z1649 96),(R (R Z5061 u87 87) u102 102),Z7798,(R u96 Z1649 96)⟩,⟨(R u48 Z2467 48),(R (R Z5679 u102 102) u127 127),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u64 Z3266 64),Z6486,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z890,(R Z4390 u93 93),Z7278,Z890⟩,⟨(R u117 Z1913 117),(R Z5182 u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2696,(R Z5831 u127 127),Z2696,Z2696⟩,⟨Z3500,Z6726,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,Z6752,(R u65 Z25 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4483 u102 102),Z7322,(R (R Z964 u87 87) u91 91)⟩,⟨Z1990,(R (R Z5220 u87 87) u91 91),Z1990,Z1990⟩,⟨(R u53 Z2722 53),Z5866,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3784,Z6866,(R u65 Z214 65)⟩,⟨Z1132,Z4716,Z7449,Z1132⟩,⟨(R u106 Z2182 106),Z5371,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2898,Z6132,Z2898,Z2898⟩⟩,⟨⟨(R Z466 u42 42),(R Z4016 u78 78),Z7027,(R Z466 u42 42)⟩,⟨Z1396,(R (R Z4840 u78 78) u102 102),Z7627,Z1396⟩,⟨Z2345,(R (R Z5528 u93 93) u102 102),Z2345,Z2345⟩,⟨(R u121 Z3028 121),Z6351,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z677,(R Z4257 u93 93),Z7161,Z677⟩,⟨Z1788,(R Z5098 u91 91),Z1788,Z1788⟩,⟨Z2581,(R (R Z5707 u102 102) u127 127),Z2581,Z2581⟩,⟨Z3351,Z6546,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,Z6776,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z4521,Z7359,(R u68 Z999 68)⟩,⟨Z2024,(R Z5277 u87 87),Z2024,Z2024⟩,⟨(R u117 Z2744 117),Z5976,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z291,Z3823,Z6897,Z291⟩,⟨(R u96 Z1222 96),(R (R Z4756 u78 78) u102 102),Z7479,(R u96 Z1222 96)⟩,⟨Z2217,(R Z5411 u127 127),Z2217,Z2217⟩,⟨(R u57 Z2925 57),Z6193,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4046 u78 78) u127 127),Z7058,(R u4 Z554 4)⟩,⟨(R Z1471 u31 31),(R Z4871 u78 78),Z7678,(R Z1471 u31 31)⟩,⟨Z2401,(R Z5560 u93 93),Z2401,Z2401⟩,⟨Z3098,Z6404,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z746 79),Z4297,Z7192,(R u79 Z746 79)⟩,⟨Z1817,(R Z5132 u102 102),Z1817,Z1817⟩,⟨Z2639,(R Z5751 u127 127),Z2639,Z2639⟩,⟨Z3413,Z6618,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,Z6799,(R u4 Z153 4)⟩,⟨Z1044,(R Z4619 u127 127),Z7405,Z1044⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z5311 u87 87) u127 127),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u53 Z2761 53),Z6020,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3877,Z6934,(R u4 Z353 4)⟩,⟨Z1300,(R (R Z4778 u78 78) u87 87),Z7512,Z1300⟩,⟨Z2239,(R (R Z5446 u91 91) u102 102),Z2239,Z2239⟩,⟨(R u121 Z2941 121),Z6256,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4160,Z7082,(R u68 Z590 68)⟩,⟨(R u96 Z1541 96),(R Z4895 u78 78),Z7727,(R u96 Z1541 96)⟩,⟨(R u48 Z2455 48),(R Z5582 u93 93),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3183,Z6450,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z843 65),(R Z4360 u91 91),Z7235,(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z5162,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2669,(R Z5813 u127 127),Z2669,Z2669⟩,⟨Z3469,Z6678,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3733,Z6827,(R u68 Z169 68)⟩,⟨Z1107,Z4685,Z7428,Z1107⟩,⟨(R u121 Z2125 121),(R Z5336 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),Z6078,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3978 u78 78),Z6980,(R u1 Z402 1)⟩,⟨Z1328,(R (R (R Z4799 u78 78) u91 91) u93 93),Z7567,Z1328⟩,⟨Z2306,(R Z5497 u91 91),Z2306,Z2306⟩,⟨(R u121 Z2977 121),Z6308,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z659,(R (R Z4198 u87 87) u93 93),Z7122,Z659⟩,⟨(R u65 Z1692 65),(R Z5070 u87 87),Z7806,(R u65 Z1692 65)⟩,⟨(R u64 (R u48 Z2471 48) 64),(R Z5684 u102 102),(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z6502,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨Z901,(R Z4400 u93 93),Z7283,Z901⟩,⟨Z1929,(R Z5186 u127 127),Z1929,Z1929⟩,⟨Z2700,Z5835,Z2700,Z2700⟩,⟨Z3524,Z6732,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3534,Z6737,(R u1 Z9 1)⟩,⟨Z914,(R Z4410 u93 93),Z7295,Z914⟩,⟨Z1939,(R Z5191 u127 127),Z1939,Z1939⟩,⟨Z2706,Z5855,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z174 68),Z3741,Z6840,(R u68 Z174 68)⟩,⟨Z1118,Z4693,Z7434,Z1118⟩,⟨(R u106 Z2166 106),(R Z5354 u102 102),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u117 Z2844 117),Z6092,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3987 u78 78),Z6997,(R u65 Z424 65)⟩,⟨Z1336,(R (R Z4811 u78 78) u91 91),Z7578,Z1336⟩,⟨Z2321,(R (R Z5502 u91 91) u127 127),Z2321,Z2321⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6320,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z664,(R Z4230 u87 87),Z7131,Z664⟩,⟨Z1724,Z5077,Z7823,Z1724⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5695 u102 102),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u64 (R Z3286 u32 32) 64),Z6518,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,Z6760,(R u65 Z30 65)⟩,⟨Z970,(R Z4496 u102 102),Z7333,Z970⟩,⟨Z2005,(R (R Z5230 u87 87) u93 93),Z2005,Z2005⟩,⟨(R u53 Z2729 53),(R Z5871 u127 127),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z242,Z3792,Z6872,Z242⟩,⟨(R Z1155 u31 31),Z4722,Z7464,(R Z1155 u31 31)⟩,⟨(R u106 Z2187 106),Z5391,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2908,Z6154,Z2908,Z2908⟩⟩,⟨⟨Z503,(R Z4028 u78 78),Z7042,Z503⟩,⟨(R Z1419 u32 32),(R (R Z4847 u78 78) u102 102),Z7641,(R Z1419 u32 32)⟩,⟨(R u48 Z2351 48),(R Z5538 u93 93),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u64 Z3069 64),Z6364,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4268 u102 102),Z7175,(R u79 Z735 79)⟩,⟨Z1796,(R Z5106 u93 93),Z1796,Z1796⟩,⟨Z2601,Z5728,Z2601,Z2601⟩,⟨Z3359,Z6553,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,Z6782,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4546,Z7385,(R u68 Z1010 68)⟩,⟨Z2029,(R Z5289 u87 87),Z2029,Z2029⟩,⟨(R u117 Z2750 117),Z5989,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3839,Z6910,(R Z330 u87 87)⟩,⟨(R Z1231 u87 87),(R Z4763 u78 78),Z7486,(R Z1231 u87 87)⟩,⟨Z2223,(R Z5416 u127 127),Z2223,Z2223⟩,⟨(R u121 Z2930 121),Z6210,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4126,Z7065,(R u4 Z563 4)⟩,⟨Z1506,(R Z4878 u78 78),Z7691,Z1506⟩,⟨(R u48 Z2407 48),(R (R Z5565 u93 93) u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3103 u128 128),Z6412,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z4310 u127 127),Z7199,(R u95 (R u79 Z751 79) 95)⟩,⟨(R u4 Z1828 4),(R (R Z5137 u102 102) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z5794,Z2649,Z2649⟩,⟨Z3424,Z6640,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,Z6806,(R u4 Z158 4)⟩,⟨Z1087,Z4629,Z7412,Z1087⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5319 u91 91),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u117 Z2783 117),Z6044,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3882,Z6943,(R u68 Z371 68)⟩,⟨Z1310,(R (R (R Z4783 u78 78) u87 87) u127 127),Z7523,Z1310⟩,⟨(R u48 Z2248 48),(R Z5460 u91 91),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2946,Z6276,Z2946,Z2946⟩⟩,⟨⟨Z609,Z4174,Z7096,Z609⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4900 u78 78) u127 127),Z7755,(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u64 (R u48 Z2460 48) 64),(R Z5655 u102 102),(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨(R Z3207 u128 128),Z6466,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z859,(R (R Z4373 u93 93) u102 102),Z7246,Z859⟩,⟨(R u68 Z1864 68),Z5168,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2683,Z5824,Z2683,Z2683⟩,⟨Z3488,Z6694,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3542,Z6743,(R u1 Z15 1)⟩,⟨Z922,(R Z4416 u93 93),Z7302,Z922⟩,⟨Z1948,(R Z5199 u87 87),Z1948,Z1948⟩,⟨Z2713,(R Z5859 u127 127),Z2713,Z2713⟩⟩,⟨⟨(R u1 Z186 1),Z3763,Z6845,(R u1 Z186 1)⟩,⟨Z1122,Z4702,Z7440,Z1122⟩,⟨(R u106 Z2173 106),(R Z5360 u102 102),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u64 Z2877 64),Z6112,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3994 u78 78) u93 93),Z7017,(R u65 Z431 65)⟩,⟨Z1340,(R (R Z4820 u78 78) u93 93),Z7593,Z1340⟩,⟨Z2326,(R (R Z5507 u91 91) u127 127),Z2326,Z2326⟩,⟨(R u57 Z3010 57),Z6332,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z668,(R Z4242 u87 87),Z7135,Z668⟩,⟨(R u106 Z1746 106),Z5084,Z7834,(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5699 u102 102),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3325,Z6526,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,Z6766,(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z4505 u102 102),Z7341,(R u4 Z980 4)⟩,⟨Z2010,(R (R Z5250 u87 87) u102 102),Z2010,Z2010⟩,⟨(R u117 Z2737 117),Z5958,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z3799,Z6878,Z250⟩,⟨Z1186,(R Z4728 u127 127),Z7469,Z1186⟩,⟨Z2196,Z5395,Z2196,Z2196⟩,⟨(R u57 Z2914 57),Z6174,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4034 u78 78),Z7049,(R Z518 u15 15)⟩,⟨(R u96 Z1433 96),(R Z4853 u78 78),Z7660,(R u96 Z1433 96)⟩,⟨Z2358,(R Z5551 u93 93),Z2358,Z2358⟩,⟨Z3076,Z6378,Z3076,Z3076⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z4282,Z7182,(R u95 (R u79 Z739 79) 95)⟩,⟨Z1803,(R Z5111 u93 93),Z1803,Z1803⟩,⟨Z2609,Z5741,Z2609,Z2609⟩,⟨Z3382,Z6561,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,Z6788,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z4600,Z7390,(R u68 Z1016 68)⟩,⟨(R u48 Z2038 48),(R Z5303 u87 87),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2754 53),Z6002,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3861,Z6917,(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R (R Z4767 u78 78) u127 127),Z7498,(R u57 Z1248 57)⟩,⟨Z2230,(R (R Z5423 u91 91) u93 93),Z2230,Z2230⟩,⟨(R u121 Z2934 121),Z6220,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4134 u93 93),Z7071,(R u68 Z577 68)⟩,⟨Z1510,(R (R Z4882 u78 78) u127 127),Z7709,Z1510⟩,⟨Z2415,(R Z5575 u93 93),Z2415,Z2415⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6428,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u48 Z773 48),(R (R Z4322 u91 91) u102 102),Z7220,(R u48 Z773 48)⟩,⟨(R u4 Z1836 4),Z5144,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z5805,Z2661,Z2661⟩,⟨Z3430,Z6654,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,Z6815,(R u68 Z162 68)⟩,⟨Z1097,Z4644,Z7419,Z1097⟩,⟨(R u57 Z2102 57),(R (R Z5326 u91 91) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2806,Z6054,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),Z3886,Z6952,(R u68 Z378 68)⟩,⟨Z1316,(R Z4788 u78 78),Z7529,Z1316⟩,⟨(R u106 Z2272 106),(R Z5478 u91 91),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2951 57),Z6284,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4184,Z7107,(R (R Z650 u78 78) u93 93)⟩,⟨(R u96 Z1643 96),(R Z5057 u87 87),Z7761,(R u96 Z1643 96)⟩,⟨(R u64 (R u48 Z2464 48) 64),(R (R Z5662 u102 102) u127 127),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨(R u64 Z3217 64),Z6480,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z885,(R Z4385 u93 93),Z7253,Z885⟩,⟨(R u53 Z1885 53),Z5179,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2692,Z5828,Z2692,Z2692⟩,⟨Z3495,Z6719,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z6748,(R u65 Z22 65)⟩,⟨Z941,(R Z4470 u102 102),Z7310,Z941⟩,⟨Z1982,(R Z5206 u87 87),Z1982,Z1982⟩,⟨Z2717,Z5863,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z208 65),Z3780,Z6860,(R u65 Z208 65)⟩,⟨Z1126,(R Z4708 u127 127),Z7446,Z1126⟩,⟨(R u106 Z2178 106),Z5365,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2892,Z6126,Z2892,Z2892⟩⟩,⟨⟨Z461,(R (R Z4004 u78 78) u102 102),Z7023,Z461⟩,⟨(R Z1364 u31 31),(R (R Z4824 u78 78) u93 93),Z7620,(R Z1364 u31 31)⟩,⟨Z2336,(R (R Z5524 u93 93) u102 102),Z2336,Z2336⟩,⟨(R u57 Z3014 57),Z6340,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z672,(R (R Z4252 u87 87) u127 127),Z7158,Z672⟩,⟨Z1770,(R (R Z5088 u91 91) u93 93),Z7843,Z1770⟩,⟨Z2560,(R (R Z5704 u102 102) u127 127),Z2560,Z2560⟩,⟨Z3337,Z6542,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,Z6773,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4510 u102 102) u127 127),Z7356,(R u4 Z987 4)⟩,⟨Z2014,(R Z5265 u87 87),Z2014,Z2014⟩,⟨(R u117 Z2741 117),Z5969,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3806,Z6890,(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1208 u32 32),(R Z4752 u78 78),Z7475,(R Z1208 u32 32)⟩,⟨Z2207,(R Z5407 u127 127),Z2207,Z2207⟩,⟨(R u57 Z2920 57),Z6184,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4042 u78 78),Z7055,Z546⟩,⟨(R Z1444 u91 91),(R Z4857 u78 78),Z7673,(R Z1444 u91 91)⟩,⟨Z2368,(R Z5556 u93 93),Z2368,Z2368⟩,⟨Z3092,Z6386,Z3092,Z3092⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),Z4292,Z7189,(R u95 (R u79 Z743 79) 95)⟩,⟨Z1814,(R Z5127 u102 102),Z1814,Z1814⟩,⟨Z2623,Z5748,Z2623,Z2623⟩,⟨Z3388,Z6610,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3644,Z6793,(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),Z4614,Z7399,(R u53 Z1032 53)⟩,⟨Z2053,(R Z5308 u87 87),Z2053,Z2053⟩,⟨(R u53 Z2758 53),Z6014,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3874,Z6927,(R u4 Z347 4)⟩,⟨Z1288,(R (R Z4773 u78 78) u87 87),Z7508,Z1288⟩,⟨Z2236,(R (R Z5429 u91 91) u93 93),Z2236,Z2236⟩,⟨(R u121 Z2938 121),Z6236,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4156,Z7078,(R u68 Z586 68)⟩,⟨Z1520,(R Z4892 u78 78),Z7720,Z1520⟩,⟨(R u79 Z2442 79),(R Z5579 u93 93),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6438,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z811,(R Z4348 u91 91),Z7232,Z811⟩,⟨(R u68 Z1851 68),Z5157,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,(R Z5810 u127 127),Z2666,Z2666⟩,⟨Z3455,Z6666,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,Z6824,(R u68 Z166 68)⟩,⟨Z1102,Z4676,Z7424,Z1102⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5332 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2817 53),Z6064,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3915 u91 91),Z6976,(R u1 Z389 1)⟩,⟨Z1322,(R Z4796 u78 78),Z7554,Z1322⟩,⟨(R Z2293 u112 112),(R (R Z5487 u91 91) u127 127),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 Z2974 121),Z6300,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z656,(R Z4188 u127 127),Z7115,Z656⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5064 u87 87),Z7799,(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 (R u48 Z2468 48) 64),(R Z5681 u102 102),(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z6493,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨Z895,(R Z4392 u93 93),Z7279,Z895⟩,⟨(R u117 Z1914 117),Z5183,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2697,Z5832,Z2697,Z2697⟩,⟨Z3501,Z6727,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z6754,(R u65 Z26 65)⟩,⟨(R Z966 u87 87),(R Z4484 u102 102),Z7325,(R Z966 u87 87)⟩,⟨Z1995,(R (R (R Z5221 u87 87) u91 91) u127 127),Z1995,Z1995⟩,⟨(R u53 Z2724 53),(R Z5867 u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3786,Z6867,(R u65 Z218 65)⟩,⟨Z1135,(R Z4717 u127 127),Z7450,Z1135⟩,⟨(R u106 Z2183 106),(R Z5372 u127 127),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2901,Z6138,Z2901,Z2901⟩⟩,⟨⟨(R u106 Z476 106),(R Z4017 u78 78),Z7028,(R u106 Z476 106)⟩,⟨Z1397,(R (R Z4841 u78 78) u102 102),Z7630,Z1397⟩,⟨Z2346,(R (R Z5529 u93 93) u102 102),Z2346,Z2346⟩,⟨(R u121 Z3039 121),Z6354,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z678,(R Z4258 u93 93),Z7167,Z678⟩,⟨Z1789,(R Z5100 u91 91),Z1789,Z1789⟩,⟨Z2582,Z5717,Z2582,Z2582⟩,⟨Z3352,Z6548,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,Z6777,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4530,Z7372,(R u68 Z1002 68)⟩,⟨Z2025,(R Z5281 u87 87),Z2025,Z2025⟩,⟨(R u117 Z2745 117),Z5978,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3830,Z6898,(R Z302 u15 15)⟩,⟨(R u96 Z1223 96),(R Z4757 u78 78),Z7480,(R u96 Z1223 96)⟩,⟨Z2219,Z5412,Z2219,Z2219⟩,⟨(R u57 Z2926 57),Z6194,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4047 u78 78) u127 127),Z7061,(R u4 Z555 4)⟩,⟨Z1472,(R Z4873 u78 78),Z7679,Z1472⟩,⟨(R u48 Z2402 48),(R Z5561 u93 93),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3099 u128 128),Z6406,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z4305,Z7195,(R u95 (R u79 Z747 79) 95)⟩,⟨Z1818,(R Z5133 u102 102),Z1818,Z1818⟩,⟨Z2645,(R Z5752 u127 127),Z2645,Z2645⟩,⟨Z3417,Z6622,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3671,Z6800,(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R Z4620 u127 127),Z7406,(R u117 Z1056 117)⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5312 u87 87) u127 127),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u53 Z2762 53),Z6022,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3878,Z6935,(R u68 Z361 68)⟩,⟨Z1302,(R (R Z4779 u78 78) u87 87),Z7516,Z1302⟩,⟨Z2240,(R (R Z5449 u91 91) u102 102),Z2240,Z2240⟩,⟨(R u121 Z2942 121),Z6262,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4165,Z7084,(R u68 Z592 68)⟩,⟨Z1544,(R Z4896 u78 78),Z7730,Z1544⟩,⟨(R u48 Z2456 48),(R (R Z5583 u93 93) u127 127),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3203,Z6453,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z845 65),(R Z4362 u91 91),Z7236,(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z5163,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z5814,Z2671,Z2671⟩,⟨Z3470,Z6680,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3735,Z6829,(R u68 Z170 68)⟩,⟨Z1108,Z4686,Z7429,Z1108⟩,⟨(R u121 Z2126 121),(R Z5337 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),Z6082,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3980 u78 78),Z6985,(R u65 Z415 65)⟩,⟨Z1329,(R (R Z4804 u78 78) u91 91),Z7572,Z1329⟩,⟨Z2316,(R (R Z5498 u91 91) u127 127),Z2316,Z2316⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6309,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z660,(R (R Z4206 u87 87) u102 102),Z7123,Z660⟩,⟨(R u65 Z1698 65),(R (R Z5072 u87 87) u127 127),Z7810,(R u65 Z1698 65)⟩,⟨(R u48 Z2472 48),(R Z5685 u102 102),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R u64 Z3275 64),Z6506,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z903,(R Z4402 u93 93),Z7284,Z903⟩,⟨Z1931,Z5187,Z1931,Z1931⟩,⟨Z2701,(R Z5836 u127 127),Z2701,Z2701⟩,⟨Z3527,Z6733,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35666 ok35666)
