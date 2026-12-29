import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33584 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207147) (lf 8175028430464036) (lf 3589)) (node (lf 5299825684777029154) (lf 15421668114516) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31325522569) (lf 14179586563100) (lf 31325522569) (lf 31325522569)) (node (lf 64869095) (lf 8954177916565600) (lf 64869095) (lf 64869095))) (node (node (lf 4757210232804084740) (lf 207763) (lf 8386822664648746) (lf 4757210232804084740)) (node (lf 14911036943) (lf 11976529959952) (lf 14911036943) (lf 14911036943)) (node (lf 10892384785) (lf 15414394376222) (lf 10892384785) (lf 10892384785)) (node (lf 32409243343) (lf 7329775102217224) (lf 32409243343) (lf 32409243343))) (node (node (lf 7259957204161670) (lf 51138584) (lf 8601373730987116) (lf 7259957204161670)) (node (lf 16655124874386) (lf 26862434328) (lf 16655124874386) (lf 16655124874386)) (node (lf 108231) (lf 32267872296) (lf 108231) (lf 108231)) (node (lf 125673) (lf 8385306809617420) (lf 125673) (lf 125673))) (node (node (lf 41758355) (lf 51144744) (lf 41758355) (lf 41758355)) (node (lf 17062194719) (lf 14043757704216) (lf 17062194719) (lf 17062194719)) (node (lf 114383) (lf 34154282036) (lf 114383) (lf 114383)) (node (lf 67500769) (lf 9018489146722324) (lf 67500769) (lf 67500769)))) (node (node (node (lf 83591) (lf 213303) (lf 9020278000614436) (lf 83591)) (node (lf 14105727525) (lf 12801165242384) (lf 14105727525) (lf 14105727525)) (node (lf 105037) (lf 24979729436) (lf 105037) (lf 105037)) (node (lf 32407670473) (lf 15349719791654) (lf 32407670473) (lf 32407670473))) (node (node (lf 7085579) (lf 203117) (lf 8386823469955120) (lf 7085579)) (node (lf 32124526247) (lf 14587878467600) (lf 32124526247) (lf 32124526247)) (node (lf 32405562063) (lf 16517680362526) (lf 32405562063) (lf 32405562063)) (node (lf 8953285932850350) (lf 6909074462504968) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 10876099081) (lf 62998040) (lf 10876099081) (lf 10876099081)) (node (lf 7395364375) (lf 14589757504536) (lf 7395364375) (lf 7395364375)) (node (lf 59093717) (lf 32257895470) (lf 59093717) (lf 59093717)) (node (lf 66975467) (lf 8386818638116876) (lf 66975467) (lf 66975467))) (node (node (lf 12803069781130) (lf 14044991363118) (lf 12803069781130) (lf 12803069781130)) (node (lf 97969) (lf 15420568410136) (lf 97969) (lf 97969)) (node (lf 54887) (lf 17345794844726) (lf 54887) (lf 54887)) (node (lf 209815) (lf 6626776460582932) (lf 209815) (lf 209815)))) (node (node (node (lf 18098693) (lf 198981) (lf 8385997494050854) (lf 18098693)) (node (lf 62218923) (lf 14038120544272) (lf 62218923) (lf 62218923)) (node (lf 29717011085) (lf 17479744648220) (lf 29717011085) (lf 29717011085)) (node (lf 62248619) (lf 16797532219452) (lf 62248619) (lf 62248619))) (node (node (lf 9434636550935556) (lf 201607) (lf 8175854943239218) (lf 9434636550935556)) (node (lf 8385998717799566) (lf 7471888054907920) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8459670569719952) (lf 8952244912832542) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 9023792653377712) (lf 5217064030575628) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 28097979021) (lf 25007256604) (lf 28097979021) (lf 28097979021)) (node (lf 25416263323) (lf 34124353560) (lf 25416263323) (lf 25416263323)) (node (lf 128735) (lf 8880641365023790) (lf 128735) (lf 128735)) (node (lf 9024618900871356) (lf 8596275873204238) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 15281266961550) (lf 27431573558) (lf 15281266961550) (lf 15281266961550)) (node (lf 30789702341) (lf 33885845528) (lf 30789702341) (lf 30789702341)) (node (lf 124579) (lf 16522787995706) (lf 124579) (lf 124579)) (node (lf 206095) (lf 8386819711858708) (lf 206095) (lf 206095)))) (node (node (node (lf 18632199) (lf 203089) (lf 8316590822030374) (lf 18632199)) (node (lf 12942928595084) (lf 7892176377756688) (lf 12942928595084) (lf 12942928595084)) (node (lf 6020685853485730830) (lf 32266296348) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34020383437) (lf 8172550771186696) (lf 34020383437) (lf 34020383437))) (node (node (lf 10615537167) (lf 21915252752) (lf 8388199470112828) (lf 10615537167)) (node (lf 123569) (lf 8951006083193872) (lf 123569) (lf 123569)) (node (lf 8600134121530564) (lf 15418152481832) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66448101) (lf 5851894561392652) (lf 66448101) (lf 66448101))) (node (node (lf 7121154581) (lf 13423693290526) (lf 7121154581) (lf 7121154581)) (node (lf 21723557160988) (lf 27669325848) (lf 21723557160988) (lf 21723557160988)) (node (lf 24422941) (lf 15418152481844) (lf 24422941) (lf 24422941)) (node (lf 9024756340350174) (lf 8175712672446478) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 22051) (lf 17342315427898) (lf 22051) (lf 22051)) (node (lf 9816541705) (lf 23365963804) (lf 9816541705) (lf 9816541705)) (node (lf 61196965) (lf 7895895282591820) (lf 61196965) (lf 61196965)) (node (lf 198949) (lf 6696460157996068) (lf 198949) (lf 198949))))) (node (node (node (node (lf 5639) (lf 203057) (lf 6697971986495524) (lf 5639)) (node (lf 23397745798) (lf 17347415701600) (lf 23397745798) (lf 23397745798)) (node (lf 31329718921) (lf 17340694551580) (lf 31329718921) (lf 31329718921)) (node (lf 62770887) (lf 14527762571272) (lf 62770887) (lf 62770887))) (node (node (lf 27015844487) (lf 217441) (lf 6626917657633840) (lf 27015844487)) (node (lf 8468059663) (lf 7189588442373136) (lf 8468059663) (lf 8468059663)) (node (lf 13040392777) (lf 11978409008158) (lf 13040392777) (lf 13040392777)) (node (lf 32409231023) (lf 6696731277808648) (lf 32409231023) (lf 32409231023))) (node (node (lf 74257) (lf 51144728) (lf 74257) (lf 74257)) (node (lf 15719492147) (lf 30089951256) (lf 15719492147) (lf 15719492147)) (node (lf 126687) (lf 17484844941352) (lf 126687) (lf 126687)) (node (lf 119513) (lf 6274931663331340) (lf 119513) (lf 119513))) (node (node (lf 6564361) (lf 30107549736) (lf 6564361) (lf 6564361)) (node (lf 11197297448213534) (lf 32261043224) (lf 11197297448213534) (lf 11197297448213534)) (node (lf 33866329) (lf 17342305170486) (lf 33866329) (lf 33866329)) (node (lf 67500769) (lf 6696458010512404) (lf 67500769) (lf 67500769)))) (node (node (node (lf 99979) (lf 212283) (lf 9023439096567844) (lf 99979)) (node (lf 10488934797427722) (lf 14587878453264) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 14649952781) (lf 28476206108) (lf 14649952781) (lf 14649952781)) (node (lf 61197001) (lf 14525357653042) (lf 61197001) (lf 61197001))) (node (node (lf 37558923) (lf 201071) (lf 8386960908909616) (lf 37558923)) (node (lf 25681548967) (lf 17474107500560) (lf 25681548967) (lf 25681548967)) (node (lf 32401365705) (lf 8880226900676638) (lf 32401365705) (lf 32401365705)) (node (lf 32409246385) (lf 8386818101245960) (lf 32409246385) (lf 32409246385))) (node (node (lf 12853769) (lf 34134096920) (lf 12853769) (lf 12853769)) (node (lf 10915272581735446) (lf 17475986537496) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 115417) (lf 7190417102631982) (lf 115417) (lf 115417)) (node (lf 129661) (lf 8390117173024780) (lf 129661) (lf 129661))) (node (node (lf 16005645) (lf 32263461934) (lf 16005645) (lf 16005645)) (node (lf 131761) (lf 14596199980056) (lf 131761) (lf 131761)) (node (lf 6381115388755739682) (lf 33885845558) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 201993) (lf 8315626333429780) (lf 201993) (lf 201993)))) (node (node (node (lf 43324037) (lf 209221) (lf 6697285060158502) (lf 43324037)) (node (lf 49632909) (lf 32250017808) (lf 49632909) (lf 49632909)) (node (lf 31863442061) (lf 15420031537180) (lf 31863442061) (lf 31863442061)) (node (lf 65918635) (lf 17622165946428) (lf 65918635) (lf 65918635))) (node (node (lf 38083211) (lf 215421) (lf 8175856285416508) (lf 38083211)) (node (lf 20897309675536) (lf 8949631693648912) (lf 20897309675536) (lf 20897309675536)) (node (lf 109267) (lf 12805191785512) (lf 109267) (lf 109267)) (node (lf 64349875) (lf 6272595201104908) (lf 64349875) (lf 64349875))) (node (node (lf 7330463521249416) (lf 27700010012) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 33738815147) (lf 13767268129816) (lf 33738815147) (lf 33738815147)) (node (lf 108187) (lf 8951422426589230) (lf 108187) (lf 108187)) (node (lf 130687) (lf 8174200843947022) (lf 130687) (lf 130687))) (node (node (lf 25443869) (lf 30107549750) (lf 25443869) (lf 25443869)) (node (lf 7473132551373956) (lf 11978407427100) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30724709) (lf 17487008169018) (lf 30724709) (lf 30724709)) (node (lf 205077) (lf 8175850916707348) (lf 205077) (lf 205077)))) (node (node (node (lf 52236935) (lf 217429) (lf 8390120662685734) (lf 52236935)) (node (lf 16243074091148) (lf 11976528384016) (lf 16243074091148) (lf 16243074091148)) (node (lf 28105870991) (lf 32267872284) (lf 28105870991) (lf 28105870991)) (node (lf 66443981) (lf 7328538151626760) (lf 66443981) (lf 66443981))) (node (node (lf 21378702987) (lf 21915258896) (lf 8600954971672636) (lf 21378702987)) (node (lf 7933291059) (lf 16522776985616) (lf 7933291059) (lf 7933291059)) (node (lf 45639) (lf 15420031537192) (lf 45639) (lf 45639)) (node (lf 126583) (lf 6696319497816076) (lf 126583) (lf 126583))) (node (node (lf 4974933053048890372) (lf 26213903390) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 96955) (lf 33855399960) (lf 96955) (lf 96955)) (node (lf 59095765) (lf 17344184225844) (lf 59095765) (lf 59095765)) (node (lf 8989227831901374) (lf 9020137608869902) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 91811) (lf 14183106911304) (lf 91811) (lf 91811)) (node (lf 14112033289) (lf 26862440476) (lf 14112033289) (lf 14112033289)) (node (lf 64342725) (lf 17487012887628) (lf 64342725) (lf 64342725)) (node (lf 207141) (lf 8385310030842916) (lf 207141) (lf 207141))))) (node (node (node (node (lf 4650039322884967428) (lf 197939) (lf 8316453114640420) (lf 4650039322884967428)) (node (lf 15828877395078) (lf 34154317438) (lf 15828877395078) (lf 15828877395078)) (node (lf 8177644761352328) (lf 26862446620) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8671741968485542) (lf 14521860114452) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 13763258682500) (lf 202083) (lf 8315767530480688) (lf 13763258682500)) (node (lf 14914706983) (lf 16516066073616) (lf 14914706983) (lf 14914706983)) (node (lf 11827525788405776) (lf 15414394382366) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 34288291503) (lf 6697143594672136) (lf 34288291503) (lf 34288291503))) (node (node (lf 10876100109) (lf 26221245464) (lf 10876100109) (lf 10876100109)) (node (lf 8201194005) (lf 21216902168) (lf 8201194005) (lf 8201194005)) (node (lf 8670640303869078) (lf 23368067118) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32831091) (lf 8385994004389900) (lf 32831091) (lf 32831091))) (node (node (lf 8141339) (lf 63014440) (lf 8141339) (lf 8141339)) (node (lf 50159263) (lf 14183076237336) (lf 50159263) (lf 50159263)) (node (lf 15491736383696) (lf 15420568410166) (lf 15491736383696) (lf 15491736383696)) (node (lf 67494625) (lf 8314939138657300) (lf 67494625) (lf 67494625)))) (node (node (node (lf 68101) (lf 198973) (lf 8596691411293222) (lf 68101)) (node (lf 5372024291182003210) (lf 17474107486224) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5984586550283113484) (lf 34124360732) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29153899) (lf 15350799304764) (lf 29153899) (lf 29153899))) (node (node (lf 44899979) (lf 209263) (lf 8390122004863024) (lf 44899979)) (node (lf 32128196267) (lf 14175560035344) (lf 32128196267) (lf 32128196267)) (node (lf 32401365649) (lf 16520364727326) (lf 32401365649) (lf 32401365649)) (node (lf 32408720081) (lf 7331424369671176) (lf 32408720081) (lf 32408720081))) (node (node (lf 19499129481) (lf 51138588) (lf 19499129481) (lf 19499129481)) (node (lf 8471737899) (lf 24979722264) (lf 8471737899) (lf 8471737899)) (node (lf 63051) (lf 8879266975478830) (lf 63051) (lf 63051)) (node (lf 17346910781) (lf 6695220254615566) (lf 17346910781) (lf 17346910781))) (node (node (lf 8138255) (lf 51145780) (lf 8138255) (lf 8138255)) (node (lf 102083) (lf 17482429013016) (lf 102083) (lf 102083)) (node (lf 117443) (lf 7895343110854714) (lf 117443) (lf 117443)) (node (lf 199949) (lf 6697282644239380) (lf 199949) (lf 199949)))) (node (node (node (lf 51714693) (lf 216393) (lf 6697972254930982) (lf 51714693)) (node (lf 46484109) (lf 6132957760207888) (lf 46484109) (lf 46484109)) (node (lf 8318658068976780) (lf 14183613110300) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 25030561158244) (lf 6624300948789256) (lf 25030561158244) (lf 25030561158244))) (node (node (lf 53811845) (lf 211867) (lf 7331843665856572) (lf 53811845)) (node (lf 20897309675536) (lf 7895062595801104) (lf 20897309675536) (lf 20897309675536)) (node (lf 109141) (lf 15416541862952) (lf 109141) (lf 109141)) (node (lf 125557) (lf 5850795049756684) (lf 125557) (lf 125557))) (node (node (lf 75283) (lf 30115938332) (lf 75283) (lf 75283)) (node (lf 8809175004832922) (lf 15416541862936) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 8811378329097370) (lf 17349566068782) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6886012574028577854) (lf 6274931931766798) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 7614993) (lf 33874049078) (lf 7614993) (lf 7614993)) (node (lf 20746823) (lf 13765120637980) (lf 20746823) (lf 20746823)) (node (lf 28625477) (lf 8950876160432200) (lf 28625477) (lf 28625477)) (node (lf 220441) (lf 9020688169994260) (lf 220441) (lf 220441)))) (node (node (node (lf 43855495) (lf 213335) (lf 6626779413372970) (lf 43855495)) (node (lf 8468586027) (lf 13763241594896) (lf 8468586027) (lf 8468586027)) (node (lf 8389164252632262) (lf 17347405463580) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12886153764588590) (lf 6625950216243208) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 23529857679) (lf 15419373043728) (lf 9023442317793340) (lf 23529857679)) (node (lf 5516420955310679586) (lf 17486997158928) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 60999) (lf 14183613110312) (lf 60999) (lf 60999)) (node (lf 126695) (lf 8596275604768780) (lf 126695) (lf 126695))) (node (node (lf 28493292676) (lf 14594742986782) (lf 28493292676) (lf 28493292676)) (node (lf 97855) (lf 27400367128) (lf 97855) (lf 97855)) (node (lf 66435797) (lf 32266296372) (lf 66435797) (lf 66435797)) (node (lf 67501821) (lf 6203739358644244) (lf 67501821) (lf 67501821))) (node (node (lf 10280713976038404) (lf 14183643782220) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 5912387943877872648) (lf 62935068) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29151847) (lf 16522794811476) (lf 29151847) (lf 29151847)) (node (lf 202023) (lf 6697147352768548) (lf 202023) (lf 202023))))) (node (node (node (node (lf 83589) (lf 214325) (lf 8175853064191012) (lf 83589)) (node (lf 6587436553) (lf 19337850896) (lf 6587436553) (lf 6587436553)) (node (lf 20223499) (lf 30089963548) (lf 20223499) (lf 20223499)) (node (lf 12673603213496360) (lf 15349719267364) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 71179) (lf 207209) (lf 6909079831214128) (lf 71179)) (node (lf 23802500751) (lf 12801165256720) (lf 23802500751) (lf 23802500751)) (node (lf 28105874065) (lf 15414394383390) (lf 28105874065) (lf 28105874065)) (node (lf 8953355324476590) (lf 6626912288924680) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 12853775) (lf 28496930840) (lf 12853775) (lf 12853775)) (node (lf 10840916898629652) (lf 12803044293656) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 23374361) (lf 32257894446) (lf 23374361) (lf 23374361)) (node (lf 66451187) (lf 6909074999375884) (lf 66451187) (lf 66451187))) (node (node (lf 41760395) (lf 23396641838) (lf 41760395) (lf 41760395)) (node (lf 34275686063) (lf 17344184225816) (lf 34275686063) (lf 34275686063)) (node (lf 52837) (lf 15420836846646) (lf 52837) (lf 52837)) (node (lf 203659) (lf 6274520420209684) (lf 203659) (lf 203659)))) (node (node (node (lf 5511685) (lf 205119) (lf 6697147621204006) (lf 5511685)) (node (lf 8245948290253962) (lf 19340998672) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 27567950477) (lf 14593515615260) (lf 27567950477) (lf 27567950477)) (node (lf 28087851) (lf 16247776401468) (lf 28087851) (lf 28087851))) (node (node (lf 72205) (lf 207221) (lf 8386823738390578) (lf 72205)) (node (lf 32123997839) (lf 17336668023824) (lf 32123997839) (lf 32123997839)) (node (lf 32405562001) (lf 16521170036766) (lf 32405562001) (lf 32405562001)) (node (lf 32408707761) (lf 8317823746088968) (lf 32408707761) (lf 32408707761))) (node (node (lf 28089589385) (lf 17590300) (lf 28089589385) (lf 28089589385)) (node (lf 5660817894048289818) (lf 28476198936) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113363) (lf 16520100485166) (lf 113363) (lf 113363)) (node (lf 6849983639568037948) (lf 6625951021549582) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 25677344399) (lf 30107549748) (lf 25677344399) (lf 25677344399)) (node (lf 5840188786643076100) (lf 17483234322456) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118467) (lf 16520372067386) (lf 118467) (lf 118467)) (node (lf 208141) (lf 6697969839011860) (lf 208141) (lf 208141)))) (node (node (node (lf 69127) (lf 210255) (lf 8316453383075878) (lf 69127)) (node (lf 62218893) (lf 7047751441333264) (lf 62218893) (lf 62218893)) (node (lf 14919441935) (lf 17344721098780) (lf 14919441935) (lf 14919441935)) (node (lf 63298283) (lf 5850382196022280) (lf 63298283) (lf 63298283))) (node (node (lf 10607664647) (lf 219519) (lf 8598481070491708) (lf 10607664647)) (node (lf 63267503) (lf 16520092620816) (lf 63267503) (lf 63267503)) (node (lf 6128983214411523092) (lf 14182440) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6705727163172169780) (lf 6695219986180108) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 47000211) (lf 33874049052) (lf 47000211) (lf 47000211)) (node (lf 8202775069) (lf 14182424) (lf 8202775069) (lf 8202775069)) (node (lf 32817757) (lf 28476206132) (lf 32817757) (lf 32817757)) (node (lf 34560931567) (lf 8315762967077902) (lf 34560931567) (lf 34560931567))) (node (node (lf 19795243184144) (lf 14594750326842) (lf 19795243184144) (lf 19795243184144)) (node (lf 54365831) (lf 15414394371100) (lf 54365831) (lf 54365831)) (node (lf 26511909) (lf 8881881805275208) (lf 26511909) (lf 26511909)) (node (lf 215327) (lf 9023574388038676) (lf 215327) (lf 215327)))) (node (node (node (lf 5509489161) (lf 212315) (lf 6697972791801898) (lf 5509489161)) (node (lf 6589009423) (lf 15412515328016) (lf 6589009423) (lf 6589009423)) (node (lf 8389164117101710) (lf 17488603052060) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288819947) (lf 5992768952880136) (lf 34288819947) (lf 34288819947))) (node (node (lf 23529856647) (lf 51132440) (lf 8388199738548286) (lf 23529856647)) (node (lf 32664020627) (lf 23365957656) (lf 32664020627) (lf 32664020627)) (node (lf 111315) (lf 17482160576552) (lf 111315) (lf 111315)) (node (lf 126709) (lf 6626088192068620) (lf 126709) (lf 126709))) (node (node (lf 8139287) (lf 17339227109406) (lf 8139287) (lf 8139287)) (node (lf 8471207455) (lf 62942232) (lf 8471207455) (lf 8471207455)) (node (lf 48719) (lf 32271024180) (lf 48719) (lf 48719)) (node (lf 34560926433) (lf 7329639273875476) (lf 34560926433) (lf 34560926433))) (node (node (lf 30644978820) (lf 14596229081166) (lf 30644978820) (lf 30644978820)) (node (lf 31327621829) (lf 23368064028) (lf 31327621829) (lf 31327621829)) (node (lf 29150759) (lf 17487014984788) (lf 29150759) (lf 29150759)) (node (lf 197931) (lf 9019315927932964) (lf 197931) (lf 197931)))))) (node (node (node (node (node (lf 5637) (lf 208171) (lf 8315765919867940) (lf 5637)) (node (lf 5299825134215644166) (lf 17345813477460) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31329723081) (lf 14591904996380) (lf 31329723081) (lf 31329723081)) (node (lf 61198023) (lf 17488632937596) (lf 61198023) (lf 61198023))) (node (node (lf 4758337232222555140) (lf 211297) (lf 8597928898754602) (lf 4758337232222555140)) (node (lf 8468059687) (lf 11976530484240) (lf 8468059687) (lf 8468059687)) (node (lf 13040393801) (lf 32253693982) (lf 13040393801) (lf 13040393801)) (node (lf 32409243311) (lf 8174200038640648) (lf 32409243311) (lf 32409243311))) (node (node (lf 7259959083474570) (lf 23396637720) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 16655124874386) (lf 27400353816) (lf 16655124874386) (lf 16655124874386)) (node (lf 126675) (lf 17345794844712) (lf 126675) (lf 126675)) (node (lf 125657) (lf 8596413043723276) (lf 125657) (lf 125657))) (node (node (lf 41758343) (lf 26221245480) (lf 41758343) (lf 41758343)) (node (lf 17062190623) (lf 14181197181976) (lf 17062190623) (lf 17062190623)) (node (lf 130783) (lf 17488603052084) (lf 130783) (lf 130783)) (node (lf 131837) (lf 6203876797598740) (lf 131837) (lf 131837)))) (node (node (node (lf 99975) (lf 214327) (lf 8387371615160356) (lf 99975)) (node (lf 14103628297) (lf 13763241586704) (lf 14103628297) (lf 14103628297)) (node (lf 14651005509) (lf 26862447644) (lf 14651005509) (lf 14651005509)) (node (lf 61198025) (lf 14525088692272) (lf 61198025) (lf 61198025))) (node (node (lf 11279883) (lf 207213) (lf 8597929704060976) (lf 11279883)) (node (lf 25682075279) (lf 15412515334160) (lf 25682075279) (lf 25682075279)) (node (lf 30253883025) (lf 8879264827995166) (lf 30253883025) (lf 30253883025)) (node (lf 32409246441) (lf 7331286930716680) (lf 32409246441) (lf 32409246441))) (node (node (lf 12853773) (lf 63014424) (lf 12853773) (lf 12853773)) (node (lf 8470154775) (lf 15414394371096) (lf 8470154775) (lf 8470154775)) (node (lf 56994505) (lf 17340694555694) (lf 56994505) (lf 56994505)) (node (lf 66975419) (lf 8597924872222732) (lf 66975419) (lf 66975419))) (node (node (lf 3899402765) (lf 14594747181102) (lf 3899402765) (lf 3899402765)) (node (lf 131775) (lf 32265771032) (lf 131775) (lf 131775)) (node (lf 58983) (lf 32271024182) (lf 58983) (lf 58983)) (node (lf 222127) (lf 6697145205284884) (lf 222127) (lf 222127)))) (node (node (node (lf 18106885) (lf 200005) (lf 8597103728156710) (lf 18106885)) (node (lf 49632933) (lf 14175560022032) (lf 49632933) (lf 49632933)) (node (lf 31864494733) (lf 14045636759580) (lf 31864494733) (lf 31864494733)) (node (lf 65920747) (lf 17617452574268) (lf 65920747) (lf 65920747))) (node (node (lf 9434638162336266) (lf 211325) (lf 9020279879662642) (lf 9434638162336266)) (node (lf 8386960926004366) (lf 7894100523119632) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8459670569717904) (lf 17349561874462) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 9023792384942256) (lf 5780013988191244) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 28097979017) (lf 26221245468) (lf 28097979017) (lf 28097979017)) (node (lf 25684698795) (lf 23367539736) (lf 25684698795) (lf 25684698795)) (node (lf 114331) (lf 7895891256059950) (lf 114331) (lf 114331)) (node (lf 9024618900863164) (lf 6203875992292366) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 7824008685366414) (lf 27700010038) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 30791799493) (lf 34154282008) (lf 30791799493) (lf 30791799493)) (node (lf 8530729332999330) (lf 8881879926227002) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 208143) (lf 8597925945964564) (lf 208143) (lf 208143)))) (node (node (node (lf 37556871) (lf 211285) (lf 8386959566732326) (lf 37556871)) (node (lf 16243075667108) (lf 16513918581776) (lf 16243075667108) (lf 16243075667108)) (node (lf 32132931275) (lf 17344989535260) (lf 32132931275) (lf 32132931275)) (node (lf 66446061) (lf 5850794512885768) (lf 66446061) (lf 66446061))) (node (node (lf 4865508142411944966) (lf 26210220048) (lf 9021518172430396) (lf 4865508142411944966)) (node (lf 63267473) (lf 7895887229528080) (lf 63267473) (lf 63267473)) (node (lf 7755433910044820) (lf 32261043240) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66448085) (lf 6203738284902412) (lf 66448085) (lf 66448085))) (node (node (lf 11416121877) (lf 21918935070) (lf 11416121877) (lf 11416121877)) (node (lf 21732013667380) (lf 28476205080) (lf 21732013667380) (lf 21732013667380)) (node (lf 32815693) (lf 32261043252) (lf 32815693) (lf 32815693)) (node (lf 9024756340341950) (lf 8316450161850382) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 84643) (lf 17343529416762) (lf 84643) (lf 84643)) (node (lf 14114132549) (lf 13651996) (lf 14114132549) (lf 14114132549)) (node (lf 64346853) (lf 16521182095436) (lf 64346853) (lf 64346853)) (node (lf 199973) (lf 6907566392101924) (lf 199973) (lf 199973))))) (node (node (node (node (lf 9735) (lf 204081) (lf 6909078220601380) (lf 9735)) (node (lf 30915776162) (lf 17347424090208) (lf 30915776162) (lf 30915776162)) (node (lf 8177645701663940) (lf 17478134029340) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62770855) (lf 15352396292104) (lf 62770855) (lf 62770855))) (node (node (lf 27015844485) (lf 218465) (lf 6697286402335792) (lf 27015844485)) (node (lf 14914706987) (lf 7259957187075088) (lf 14914706987) (lf 14914706987)) (node (lf 10891858449) (lf 7893277768440862) (lf 10891858449) (lf 10891858449)) (node (lf 34288293583) (lf 7330049980126216) (lf 34288293583) (lf 34288293583))) (node (node (lf 2285640201) (lf 42757144) (lf 2285640201) (lf 2285640201)) (node (lf 7126927893) (lf 62928920) (lf 7126927893) (lf 7126927893)) (node (lf 126663) (lf 33885845544) (lf 126663) (lf 126663)) (node (lf 17625267687640) (lf 6626775386841100) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 23343637) (lf 30115938344) (lf 23343637) (lf 23343637)) (node (lf 50165423) (lf 17342305170456) (lf 50165423) (lf 50165423)) (node (lf 33866321) (lf 15420031537206) (lf 33866321) (lf 33866321)) (node (lf 67494625) (lf 6907564244618260) (lf 67494625) (lf 67494625)))) (node (node (node (lf 83603) (lf 215355) (lf 9023988852385828) (lf 83603)) (node (lf 10492234943714850) (lf 15412515319824) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 14654151181) (lf 30089964572) (lf 14654151181) (lf 14654151181)) (node (lf 63296201) (lf 14525360274492) (lf 63296201) (lf 63296201))) (node (node (lf 44898955) (lf 203119) (lf 9020279611227184) (lf 44898955)) (node (lf 23533014671) (lf 12801165257744) (lf 23533014671) (lf 23533014671)) (node (lf 28105347729) (lf 8950595645378590) (lf 28105347729) (lf 28105347729)) (node (lf 32409244369) (lf 8597924335351816) (lf 32409244369) (lf 32409244369))) (node (node (lf 21242377) (lf 34142485528) (lf 21242377) (lf 21242377)) (node (lf 10915272581729302) (lf 23365963800) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 111305) (lf 7471892081439790) (lf 111305) (lf 111305)) (node (lf 17346917997) (lf 8601223407130636) (lf 17346917997) (lf 17346917997))) (node (node (lf 8194894349) (lf 17340704815150) (lf 8194894349) (lf 8194894349)) (node (lf 34409642160) (lf 15420836846616) (lf 34409642160) (lf 34409642160)) (node (lf 118501) (lf 34154282038) (lf 118501) (lf 118501)) (node (lf 206089) (lf 8385995078131732) (lf 206089) (lf 206089)))) (node (node (node (lf 51712645) (lf 211273) (lf 8315766188303398) (lf 51712645)) (node (lf 62225067) (lf 17336668010512) (lf 62225067) (lf 62225067)) (node (lf 8318658068976836) (lf 32264720412) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 61707947) (lf 5005819820644360) (lf 61707947) (lf 61707947))) (node (node (lf 38083205) (lf 219517) (lf 8316593774820412) (lf 38083205)) (node (lf 40815057960) (lf 7191375148781584) (lf 40815057960) (lf 40815057960)) (node (lf 108227) (lf 13767268129832) (lf 108227) (lf 108227)) (node (lf 64874163) (lf 6624438924614668) (lf 64874163) (lf 64874163))) (node (node (lf 14317311564940) (lf 28496930844) (lf 14317311564940) (lf 14317311564940)) (node (lf 25145726619) (lf 14042147085336) (lf 25145726619) (lf 25145726619)) (node (lf 128715) (lf 16522784849966) (lf 128715) (lf 128715)) (node (lf 17347440239) (lf 8314938333350926) (lf 17347440239) (lf 17347440239))) (node (node (lf 8139281) (lf 30115938358) (lf 8139281) (lf 8139281)) (node (lf 8036082504795268) (lf 21220047900) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 27576901) (lf 7895344989902920) (lf 27576901) (lf 27576901)) (node (lf 206101) (lf 8316588406111252) (lf 206101) (lf 206101)))) (node (node (node (lf 39657095) (lf 218453) (lf 8601226896791590) (lf 39657095)) (node (lf 16243075664012) (lf 19341004816) (lf 16243075664012) (lf 16243075664012)) (node (lf 32132931215) (lf 17345794844700) (lf 32132931215) (lf 32132931215)) (node (lf 8882986311862476) (lf 5851894024521736) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 27821153931) (lf 13423689620496) (lf 9023167439884348) (lf 27821153931)) (node (lf 7932765715) (lf 8881874289082384) (lf 7932765715) (lf 7932765715)) (node (lf 61017) (lf 32264720424) (lf 61017) (lf 61017)) (node (lf 33353271) (lf 8174063136557068) (lf 33353271) (lf 33353271))) (node (node (lf 39134340) (lf 13425303909406) (lf 39134340) (lf 39134340)) (node (lf 66419387) (lf 34124359704) (lf 66419387) (lf 66419387)) (node (lf 59095757) (lf 32265771060) (lf 59095757) (lf 59095757)) (node (lf 131713) (lf 7331425174977550) (lf 131713) (lf 131713))) (node (node (lf 13569905189) (lf 14595423774792) (lf 13569905189) (lf 13569905189)) (node (lf 14114132489) (lf 27400359964) (lf 14114132489) (lf 14114132489)) (node (lf 64342693) (lf 16521182619726) (lf 64342693) (lf 64342693)) (node (lf 208165) (lf 6626366291203108) (lf 208165) (lf 208165))))) (node (node (node (node (lf 69253) (lf 199987) (lf 8386821859342372) (lf 69253)) (node (lf 6587436581) (lf 17488621141116) (lf 6587436581) (lf 6587436581)) (node (lf 8177645701663880) (lf 27400366108) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 119401) (lf 14525081352212) (lf 119401) (lf 119401))) (node (node (lf 26879528068) (lf 199017) (lf 8386136275182640) (lf 26879528068)) (node (lf 14910508559) (lf 8878438315219984) (lf 14910508559) (lf 14910508559)) (node (lf 28105874121) (lf 32253700126) (lf 28105874121) (lf 28105874121)) (node (lf 32138698415) (lf 7330462296989704) (lf 32138698415) (lf 32138698415))) (node (node (lf 4464137) (lf 26894700568) (lf 4464137) (lf 4464137)) (node (lf 15719492133) (lf 11978407427096) (lf 15719492133) (lf 15719492133)) (node (lf 111193) (lf 12805191788590) (lf 111193) (lf 111193)) (node (lf 32831035) (lf 9019312706707468) (lf 32831035) (lf 32831035))) (node (node (lf 15481371) (lf 33865660456) (lf 15481371) (lf 15481371)) (node (lf 66944687) (lf 14595394670616) (lf 66944687) (lf 66944687)) (node (lf 17622443342040) (lf 32265771062) (lf 17622443342040) (lf 17622443342040)) (node (lf 199555) (lf 8385307883359252) (lf 199555) (lf 199555)))) (node (node (node (lf 3412485) (lf 203069) (lf 9018903879504934) (lf 3412485)) (node (lf 49110699) (lf 10877012555792) (lf 49110699) (lf 49110699)) (node (lf 28105348805) (lf 13768878748700) (lf 28105348805) (lf 28105348805)) (node (lf 32299627) (lf 15971287879740) (lf 32299627) (lf 32299627))) (node (node (lf 53288587) (lf 218023) (lf 8601365677923376) (lf 53288587)) (node (lf 32123999887) (lf 14587878468624) (lf 32123999887) (lf 32123999887)) (node (lf 32405562057) (lf 8880639217540126) (lf 32405562057) (lf 32405562057)) (node (lf 32408720049) (lf 9020274242518024) (lf 32408720049) (lf 32408720049))) (node (node (lf 23794622093) (lf 23396637724) (lf 23794622093) (lf 23794622093)) (node (lf 8202774059) (lf 26862440472) (lf 8202774059) (lf 8202774059)) (node (lf 63003) (lf 16519563612206) (lf 63003) (lf 63003)) (node (lf 16807942717) (lf 5851894829828110) (lf 16807942717) (lf 16807942717))) (node (node (lf 16530959) (lf 26221245492) (lf 16530959) (lf 16530959)) (node (lf 104131) (lf 15421642156056) (lf 104131) (lf 104131)) (node (lf 117411) (lf 16520103630906) (lf 117411) (lf 117411)) (node (lf 203021) (lf 8315763772384276) (lf 203021) (lf 203021)))) (node (node (node (lf 43330181) (lf 211277) (lf 6909078489036838) (lf 43330181)) (node (lf 62218917) (lf 10877018323984) (lf 62218917) (lf 62218917)) (node (lf 8318657665534092) (lf 14595931543580) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 25028547102796) (lf 6905775927597064) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 14038137640068) (lf 213375) (lf 8176268602279996) (lf 14038137640068)) (node (lf 40815054864) (lf 16519555747856) (lf 40815054864) (lf 40815054864)) (node (lf 15725791765) (lf 32257891368) (lf 15725791765) (lf 15725791765)) (node (lf 16807930421) (lf 6202638773266444) (lf 16807930421) (lf 16807930421))) (node (node (lf 13380115) (lf 62998044) (lf 13380115) (lf 13380115)) (node (lf 8809175004828826) (lf 32257891352) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 113245) (lf 17487005023278) (lf 113245) (lf 113245)) (node (lf 6886012574026480702) (lf 6626775655276558) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 25442841) (lf 34142485558) (lf 25442841) (lf 25442841)) (node (lf 54366919) (lf 14039999593500) (lf 54366919) (lf 54366919)) (node (lf 28625445) (lf 16520375737416) (lf 28625445) (lf 28625445)) (node (lf 211229) (lf 9023162071175188) (lf 211229) (lf 211229)))) (node (node (node (lf 52252295) (lf 214359) (lf 6697148158074922) (lf 52252295)) (node (lf 6589011471) (lf 14038120550416) (lf 6589011471) (lf 6589011471)) (node (lf 7825252091006094) (lf 17484844941340) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12885122300288046) (lf 7329637663262728) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 27824824975) (lf 32263446544) (lf 9023579756747836) (lf 27824824975)) (node (lf 5516420680164066322) (lf 8954167179147280) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 36375) (lf 15420568410152) (lf 36375) (lf 36375)) (node (lf 66973427) (lf 9018488072980492) (lf 66973427) (lf 66973427))) (node (node (lf 28493292676) (lf 15415081746462) (lf 28493292676) (lf 28493292676)) (node (lf 8471211567) (lf 27669326872) (lf 8471211567) (lf 8471211567)) (node (lf 66435789) (lf 17344989535284) (lf 66435789) (lf 66435789)) (node (lf 67501809) (lf 6274108103346196) (lf 67501809) (lf 67501809))) (node (node (lf 5263726380768838660) (lf 32265832012) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 31325523653) (lf 33855393820) (lf 31325523653) (lf 31325523653)) (node (lf 27577895) (lf 8881883415887956) (lf 27577895) (lf 27577895)) (node (lf 204071) (lf 8174890991509540) (lf 204071) (lf 204071))))) (node (node (node (node (lf 99973) (lf 219445) (lf 8316590553594916) (lf 99973)) (node (lf 14105727527) (lf 11976528375824) (lf 14105727527) (lf 14105727527)) (node (lf 54368971) (lf 62941212) (lf 54368971) (lf 54368971)) (node (lf 24753131261992) (lf 12254368785446) (lf 24753131261992) (lf 24753131261992))) (node (node (lf 3938827) (lf 209257) (lf 7331292299425840) (lf 3938827)) (node (lf 32124526251) (lf 13763241601040) (lf 32124526251) (lf 32124526251)) (node (lf 30253883081) (lf 7190414955148318) (lf 30253883081) (lf 30253883081)) (node (lf 8460704723606702) (lf 6697281033626632) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 10884489743) (lf 28505319448) (lf 10884489743) (lf 10884489743)) (node (lf 10844766129644564) (lf 13765120637976) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 25473609) (lf 12805191789614) (lf 25473609) (lf 25473609)) (node (lf 66451179) (lf 7331287467587596) (lf 66451179) (lf 66451179))) (node (node (lf 49102491) (lf 26218097710) (lf 49102491) (lf 49102491)) (node (lf 34275686047) (lf 17481623703576) (lf 34275686047) (lf 34275686047)) (node (lf 54885) (lf 32266296374) (lf 54885) (lf 54885)) (node (lf 205711) (lf 6626364143719444) (lf 205711) (lf 205711)))) (node (node (node (lf 9705989) (lf 208191) (lf 6908253855309862) (lf 9705989)) (node (lf 46487205) (lf 19341522960) (lf 46487205) (lf 46487205)) (node (lf 29717011141) (lf 15418152481820) (lf 29717011141) (lf 29717011141)) (node (lf 62773995) (lf 16383604743228) (lf 62773995) (lf 62773995))) (node (node (lf 10342375949) (lf 203659) (lf 8597929972496434) (lf 10342375949)) (node (lf 32128196239) (lf 17474107501584) (lf 32128196239) (lf 32128196239)) (node (lf 8459670569720008) (lf 8881051534403614) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 32407659185) (lf 8388192490790920) (lf 32407659185) (lf 32407659185))) (node (node (lf 28097979023) (lf 51144732) (lf 28097979023) (lf 28097979023)) (node (lf 5660817756472759322) (lf 30089957400) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 113355) (lf 8880503926069294) (lf 113355) (lf 113355)) (node (lf 6849877879488034876) (lf 6696319766251534) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 15277104901262) (lf 30115938356) (lf 15277104901262) (lf 15277104901262)) (node (lf 5840189336398889988) (lf 32271024152) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124651) (lf 7895892866672698) (lf 124651) (lf 124651)) (node (lf 197903) (lf 6909076073117716) (lf 197903) (lf 197903)))) (node (node (node (lf 3936775) (lf 213327) (lf 8386822127777830) (lf 3936775)) (node (lf 49629837) (lf 7188488930737168) (lf 49629837) (lf 49629837)) (node (lf 6020685853485732934) (lf 17482160576540) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 66444011) (lf 6202225919532040) (lf 66444011) (lf 66444011))) (node (node (lf 6316368399) (lf 221567) (lf 9020693538703420) (lf 6316368399)) (node (lf 46489233) (lf 8880499899537424) (lf 46489233) (lf 46489233)) (node (lf 6128983214008076308) (lf 30089963560) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 66448115) (lf 8313701114325004) (lf 66448115) (lf 66448115))) (node (node (lf 47001235) (lf 34134096924) (lf 47001235) (lf 47001235)) (node (lf 16793237045) (lf 24979728408) (lf 16793237045) (lf 16793237045)) (node (lf 25475613) (lf 30089964596) (lf 25475613) (lf 25475613)) (node (lf 34560931519) (lf 6697969033705486) (lf 34560931519) (lf 34560931519))) (node (node (lf 19804102080528) (lf 15418170064954) (lf 19804102080528) (lf 19804102080528)) (node (lf 60657287) (lf 32253688860) (lf 60657287) (lf 60657287)) (node (lf 62247653) (lf 17487011839048) (lf 62247653) (lf 62247653)) (node (lf 217375) (lf 9023986704902164) (lf 217375) (lf 217375)))) (node (node (node (lf 9804456457) (lf 215387) (lf 6909079025907754) (lf 9804456457)) (node (lf 14911036967) (lf 32250023952) (lf 14911036967) (lf 14911036967)) (node (lf 107089) (lf 11978407432222) (lf 107089) (lf 107089)) (node (lf 32409245391) (lf 6203875186985992) (lf 32409245391) (lf 32409245391))) (node (node (lf 27829026447) (lf 21918923800) (lf 9023167708319806) (lf 27829026447)) (node (lf 25011504274) (lf 13645848) (lf 25011504274) (lf 25011504274)) (node (lf 111303) (lf 15420836846632) (lf 111303) (lf 111303)) (node (lf 126697) (lf 6696456936770572) (lf 126697) (lf 126697))) (node (node (lf 14430743) (lf 17343522076702) (lf 14430743) (lf 14430743)) (node (lf 17062196783) (lf 33855400984) (lf 17062196783) (lf 17062196783)) (node (lf 65119) (lf 17347405463604) (lf 65119) (lf 65119)) (node (lf 67501809) (lf 8314801699702804) (lf 67501809) (lf 67501809))) (node (node (lf 85543) (lf 15420862808142) (lf 85543) (lf 85543)) (node (lf 28104297097) (lf 12805191785500) (lf 28104297097) (lf 28104297097)) (node (lf 31247911) (lf 8954176305952852) (lf 31247911) (lf 31247911)) (node (lf 199979) (lf 6626916047021092) (lf 199979) (lf 199979)))))) (node (node (node (node (node (lf 9733) (lf 198961) (lf 8597240898675748) (lf 9733)) (node (lf 5299825683971458054) (lf 17483252431956) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 29180138121) (lf 15416541862940) (lf 29180138121) (lf 29180138121)) (node (lf 61197991) (lf 12937537026056) (lf 61197991) (lf 61197991))) (node (node (lf 4758337233298133510) (lf 213345) (lf 9020141366966314) (lf 4758337233298133510)) (node (lf 6319525391) (lf 6556269740055568) (lf 6319525391) (lf 6319525391)) (node (lf 10892382737) (lf 17338547064862) (lf 10892382737) (lf 10892382737)) (node (lf 34288819919) (lf 6204150064894984) (lf 34288819919) (lf 34288819919))) (node (node (lf 7259959083474566) (lf 26218093592) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8201201189) (lf 27669313560) (lf 8201201189) (lf 8201201189)) (node (lf 108183) (lf 32271024168) (lf 108183) (lf 108183)) (node (lf 131817) (lf 9018625511934988) (lf 131817) (lf 131817))) (node (node (lf 21246059654) (lf 26886311976) (lf 21246059654) (lf 21246059654)) (node (lf 11192967450090526) (lf 14593515615256) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 114335) (lf 15418152481846) (lf 114335) (lf 114335)) (node (lf 34560402145) (lf 6274245542300692) (lf 34560402145) (lf 34560402145)))) (node (node (node (lf 75403) (lf 220471) (lf 8388196248887332) (lf 75403)) (node (lf 14105727497) (lf 14038120542224) (lf 14105727497) (lf 14105727497)) (node (lf 10891856397) (lf 27400367132) (lf 10891856397) (lf 10891856397)) (node (lf 63296229) (lf 15349722413104) (lf 63296229) (lf 63296229))) (node (node (lf 19668491) (lf 209261) (lf 9020142172272688) (lf 19668491)) (node (lf 32128197295) (lf 32250030096) (lf 32128197295) (lf 32128197295)) (node (lf 32401366673) (lf 8949633572697118) (lf 32401366673) (lf 32401366673)) (node (lf 34557255405) (lf 8175711867140104) (lf 34557255405) (lf 34557255405))) (node (node (lf 21242381) (lf 33865660440) (lf 21242381) (lf 21242381)) (node (lf 10911423350197270) (lf 32253688856) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 111317) (lf 17478134033454) (lf 111317) (lf 111317)) (node (lf 65922747) (lf 9020137340434444) (lf 65922747) (lf 65922747))) (node (node (lf 7612941) (lf 15416559452206) (lf 7612941) (lf 7612941)) (node (lf 96945) (lf 17344721098776) (lf 96945) (lf 96945)) (node (lf 52803) (lf 17347405463606) (lf 52803) (lf 52803)) (node (lf 198921) (lf 6908251439390740) (lf 198921) (lf 198921)))) (node (node (node (lf 37032581) (lf 202053) (lf 9019316196368422) (lf 37032581)) (node (lf 44911245) (lf 14587878455312) (lf 44911245) (lf 44911245)) (node (lf 31867640517) (lf 14183076237340) (lf 31867640517) (lf 31867640517)) (node (lf 62772939) (lf 17620555333692) (lf 62772939) (lf 62772939))) (node (node (lf 9434638161548292) (lf 212349) (lf 8390122273298482) (lf 9434638161548292)) (node (lf 8386960926002318) (lf 16517676692496) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8459670569193616) (lf 17487000828958) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 124531) (lf 5850382732893196) (lf 124531) (lf 124531))) (node (node (lf 12114126772360) (lf 26894700572) (lf 12114126772360) (lf 12114126772360)) (node (lf 25684698779) (lf 23368064024) (lf 25684698779) (lf 25684698779)) (node (lf 108235) (lf 16521174231086) (lf 108235) (lf 108235)) (node (lf 9024618898766012) (lf 6274244736994318) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 8141337) (lf 28496930870) (lf 8141337) (lf 8141337)) (node (lf 30791801541) (lf 17488603052056) (lf 30791801541) (lf 30791801541)) (node (lf 117349) (lf 8952248670928954) (lf 117349) (lf 117349)) (node (lf 198933) (lf 9020138414176276) (lf 198933) (lf 198933)))) (node (node (node (lf 39654023) (lf 212309) (lf 8598065800838182) (lf 39654023)) (node (lf 16241463478412) (lf 8877338803584016) (lf 16241463478412) (lf 16241463478412)) (node (lf 28105873039) (lf 17482429013020) (lf 28105873039) (lf 28105873039)) (node (lf 63298253) (lf 6202638236395528) (lf 63298253) (lf 63298253))) (node (node (lf 4866634042318787590) (lf 11222518873104) (lf 8319479992864828) (lf 4866634042318787590)) (node (lf 63267473) (lf 8881049655355408) (lf 63267473) (lf 63267473)) (node (lf 8600134121530516) (lf 14045636759592) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64342741) (lf 6274107029604364) (lf 64342741) (lf 64342741))) (node (node (lf 11422413333) (lf 26213902366) (lf 11422413333) (lf 11422413333)) (node (lf 11126790997698588) (lf 30089963544) (lf 11126790997698588) (lf 11126790997698588)) (node (lf 24418845) (lf 17342305170484) (lf 24418845) (lf 24418845)) (node (lf 9024756338244798) (lf 8386818906552334) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 85667) (lf 17480968371258) (lf 85667) (lf 85667)) (node (lf 10890807817) (lf 14176284) (lf 10890807817) (lf 10890807817)) (node (lf 62245573) (lf 8881882342146124) (lf 62245573) (lf 62245573)) (node (lf 202021) (lf 8174203796737060) (lf 202021) (lf 202021))))) (node (node (node (node (lf 9739) (lf 207153) (lf 7331290688813092) (lf 9739)) (node (lf 15828877395078) (lf 17484863044704) (lf 15828877395078) (lf 15828877395078)) (node (lf 7614145052117128) (lf 14182428) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64868007) (lf 14525079255052) (lf 64868007) (lf 64868007))) (node (node (lf 19363335300) (lf 220075) (lf 6908392636441648) (lf 19363335300)) (node (lf 14910510607) (lf 7471063421180944) (lf 14910510607) (lf 14910510607)) (node (lf 13040392721) (lf 8878440194268190) (lf 13040392721) (lf 13040392721)) (node (lf 34288293551) (lf 6274931126460424) (lf 34288293551) (lf 34288293551))) (node (node (lf 4464141) (lf 51145752) (lf 4464141) (lf 4464141)) (node (lf 15717393957) (lf 33855387672) (lf 15717393957) (lf 15717393957)) (node (lf 102039) (lf 34154282024) (lf 102039) (lf 102039)) (node (lf 128635) (lf 6697144131543052) (lf 128635) (lf 128635))) (node (node (lf 9857674860046344) (lf 62998056) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50165407) (lf 17479744648216) (lf 50165407) (lf 50165407)) (node (lf 6345578553394901072) (lf 32264720438) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 131825) (lf 7329776712829972) (lf 131825) (lf 131825)))) (node (node (node (lf 99987) (lf 219451) (lf 6274522836128806) (lf 99987)) (node (lf 10492233332311050) (lf 32250015760) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5984586550283113540) (lf 62942236) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16524007557320) (lf 15349993995324) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 53287563) (lf 204143) (lf 8177091625394224) (lf 53287563)) (node (lf 32123999911) (lf 13763241602064) (lf 32123999911) (lf 32123999911)) (node (lf 32405562061) (lf 16520096290846) (lf 32405562061) (lf 32405562061)) (node (lf 32409244337) (lf 9020136803563528) (lf 32409244337) (lf 32409244337))) (node (node (lf 10884489737) (lf 21918923804) (lf 10884489737) (lf 10884489737)) (node (lf 95803) (lf 13651992) (lf 95803) (lf 95803)) (node (lf 63069) (lf 7894104549651502) (lf 63069) (lf 63069)) (node (lf 17346914925) (lf 5780426573490190) (lf 17346914925) (lf 17346914925))) (node (node (lf 5119330265992800268) (lf 17343526271022) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 35395) (lf 32266296344) (lf 35395) (lf 35395)) (node (lf 120549) (lf 7895068232945722) (lf 120549) (lf 120549)) (node (lf 208137) (lf 9019313780449300) (lf 208137) (lf 208137)))) (node (node (node (lf 39131781) (lf 213321) (lf 8386134933005350) (lf 39131781)) (node (lf 62215821) (lf 17474107488272) (lf 62215821) (lf 62215821)) (node (lf 7754883078391948) (lf 17344184225820) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 121453) (lf 5216926054750216) (lf 121453) (lf 121453))) (node (node (lf 27552717445) (lf 221565) (lf 8386962519522364) (lf 27552717445)) (node (lf 20897309675536) (lf 7261743893483536) (lf 20897309675536) (lf 20897309675536)) (node (lf 124627) (lf 14042147085352) (lf 124627) (lf 124627)) (node (lf 65922739) (lf 6694807669316620) (lf 65922739) (lf 65922739))) (node (node (lf 14317311564936) (lf 28505319452) (lf 14317311564936) (lf 14317311564936)) (node (lf 6697975103968410) (lf 14179586563096) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 104091) (lf 8881878315614254) (lf 104091) (lf 104091)) (node (lf 17347436095) (lf 9018625780370446) (lf 17347436095) (lf 17347436095))) (node (node (lf 25443865) (lf 63014454) (lf 25443865) (lf 25443865)) (node (lf 8036632260609156) (lf 21220572188) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27576869) (lf 16520107300936) (lf 27576869) (lf 27576869)) (node (lf 211225) (lf 8598063384919060) (lf 211225) (lf 211225)))) (node (node (node (lf 43851399) (lf 221525) (lf 9023439365003302) (lf 43851399)) (node (lf 89647) (lf 19341529104) (lf 89647) (lf 89647)) (node (lf 32132404879) (lf 17483234322460) (lf 32132404879) (lf 32132404879)) (node (lf 122479) (lf 6203737748031496) (lf 122479) (lf 122479))) (node (node (lf 21378702983) (lf 13770105589776) (lf 8390123615475772) (lf 21378702983)) (node (lf 15450533427) (lf 8952243033784336) (lf 15450533427) (lf 15450533427)) (node (lf 42567) (lf 17344184225832) (lf 42567) (lf 42567)) (node (lf 126707) (lf 8314800625960972) (lf 126707) (lf 126707))) (node (node (lf 28493292676) (lf 13770109259806) (lf 28493292676) (lf 28493292676)) (node (lf 66419387) (lf 24979729432) (lf 66419387) (lf 66419387)) (node (lf 66437853) (lf 17344721098804) (lf 66437853) (lf 66437853)) (node (lf 17347443297) (lf 8388193296097294) (lf 17347443297) (lf 17347443297))) (node (node (lf 10277415441155076) (lf 32264783432) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 5912387943877872708) (lf 27669319708) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60132005) (lf 8881057976854606) (lf 60132005) (lf 60132005)) (node (lf 197927) (lf 6274934884556836) (lf 197927) (lf 197927))))) (node (node (node (node (lf 71301) (lf 202035) (lf 8597928093448228) (lf 71301)) (node (lf 5513169417) (lf 19334705168) (lf 5513169417) (lf 5513169417)) (node (lf 8177645701662856) (lf 27669325852) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 24753131276360) (lf 15349715073044) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 26881364614) (lf 201065) (lf 9019454977500208) (lf 26881364614)) (node (lf 23802500775) (lf 8948807059921936) (lf 23802500775) (lf 23802500775)) (node (lf 30253883085) (lf 17338547071006) (lf 30253883085) (lf 30253883085)) (node (lf 34288279215) (lf 8174887233413128) (lf 34288279215) (lf 34288279215))) (node (node (lf 6581132809) (lf 27431573528) (lf 6581132809) (lf 6581132809)) (node (lf 15719492117) (lf 21220047896) (lf 15719492117) (lf 15719492117)) (node (lf 25473621) (lf 14591904999470) (lf 25473621) (lf 25473621)) (node (lf 33355323) (lf 6697281570497548) (lf 33355323) (lf 33355323))) (node (node (lf 15482395) (lf 33874049064) (lf 15482395) (lf 15482395)) (node (lf 66944671) (lf 15420031537176) (lf 66944671) (lf 66944671)) (node (lf 17622443342032) (lf 17344721098806) (lf 17622443342032) (lf 17622443342032)) (node (lf 199939) (lf 8596414117465108) (lf 199939) (lf 199939)))) (node (node (node (lf 9703941) (lf 205117) (lf 6274935152992294) (lf 9703941)) (node (lf 49108619) (lf 19337852944) (lf 49108619) (lf 49108619)) (node (lf 28105348749) (lf 14043757704220) (lf 28105348749) (lf 28105348749)) (node (lf 28628523) (lf 15972898492476) (lf 28628523) (lf 28628523))) (node (node (lf 44906123) (lf 202101) (lf 9023578146135088) (lf 44906123)) (node (lf 25681546895) (lf 15412515335184) (lf 25681546895) (lf 25681546895)) (node (lf 30253879953) (lf 8951007962242078) (lf 30253879953) (lf 30253879953)) (node (lf 34557254353) (lf 7331836686534664) (lf 34557254353) (lf 34557254353))) (node (node (lf 28089589389) (lf 26218093596) (lf 28089589389) (lf 28089589389)) (node (lf 8471209515) (lf 27400359960) (lf 8471209515) (lf 8471209515)) (node (lf 6237280849675981850) (lf 8880229048160302) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6849983639570143324) (lf 6203738553337870) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 5155429569463331854) (lf 27700010036) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 100933) (lf 32267872280) (lf 100933) (lf 100933)) (node (lf 120551) (lf 8880505536682042) (lf 120551) (lf 120551)) (node (lf 204045) (lf 8597238751192084) (lf 204045) (lf 204045)))) (node (node (node (lf 51718789) (lf 212301) (lf 7331290957248550) (lf 51718789)) (node (lf 49635981) (lf 10877018848272) (lf 49635981) (lf 49635981)) (node (lf 8318658068973708) (lf 15420568410140) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 12815647313021004) (lf 7327988395808776) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 73231) (lf 215423) (lf 8317006091683900) (lf 73231)) (node (lf 90799) (lf 8880225021628432) (lf 90799) (lf 90799)) (node (lf 6128983214411523140) (lf 17340694551592) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13097123365570612) (lf 6273007517968396) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 39660179) (lf 63014428) (lf 39660179) (lf 39660179)) (node (lf 8809037429298330) (lf 17340694551576) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 25475669) (lf 8954171205679150) (lf 25475669) (lf 25475669)) (node (lf 6886012573489609790) (lf 6697144399978510) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 25442833) (lf 13770116599866) (lf 25442833) (lf 25442833)) (node (lf 60658375) (lf 14177439071260) (lf 60658375) (lf 60658375)) (node (lf 30722629) (lf 16521181046856) (lf 30722629) (lf 30722629)) (node (lf 212253) (lf 8390118246766612) (lf 212253) (lf 212253)))) (node (node (node (lf 70153) (lf 217431) (lf 6626916852327466) (lf 70153)) (node (lf 14911036971) (lf 14175560028176) (lf 14911036971) (lf 14911036971)) (node (lf 8389164252632206) (lf 33885845532) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 12886153764576302) (lf 8174062599686152) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 27829019279) (lf 17480957361168) (lf 9023992073611324) (lf 27829019279)) (node (lf 5516420955041973266) (lf 21214279704) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 60951) (lf 32265771048) (lf 60951) (lf 60951)) (node (lf 66973415) (lf 6203875723856908) (lf 66973415) (lf 66973415))) (node (node (lf 55650948) (lf 15419376713758) (lf 55650948) (lf 55650948)) (node (lf 8471211551) (lf 28476206104) (lf 8471211551) (lf 8471211551)) (node (lf 17347430951116) (lf 15421642156084) (lf 17347430951116) (lf 17347430951116)) (node (lf 67501793) (lf 6625951826855956) (lf 67501793) (lf 67501793))) (node (node (lf 10280715586651140) (lf 17344739735628) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 31327621831) (lf 34124353564) (lf 31327621831) (lf 31327621831)) (node (lf 31252071) (lf 8952252160589908) (lf 31252071) (lf 31252071)) (node (lf 207143) (lf 8315628480913444) (lf 207143) (lf 207143))))) (node (node (node (node (lf 71303) (lf 220469) (lf 8386959298296868) (lf 71303)) (node (lf 14103629321) (lf 19340996624) (lf 14103629321) (lf 14103629321)) (node (lf 54367883) (lf 33855399964) (lf 54367883) (lf 54367883)) (node (lf 24753130737704) (lf 12254371931174) (lf 24753130737704) (lf 24753130737704))) (node (node (lf 7084555) (lf 199021) (lf 8175717235849264) (lf 7084555)) (node (lf 25682075303) (lf 14038120556560) (lf 25682075303) (lf 25682075303)) (node (lf 32401366729) (lf 7471889933956126) (lf 32401366729) (lf 32401366729)) (node (lf 8953355324464302) (lf 7330599735944200) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 4463113) (lf 30107549720) (lf 4463113) (lf 4463113)) (node (lf 10844766129637396) (lf 14039999593496) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 25473561) (lf 14591905000494) (lf 25473561) (lf 25473561)) (node (lf 66451131) (lf 8175712404011020) (lf 66451131) (lf 66451131))) (node (node (lf 49100435) (lf 13425308103726) (lf 49100435) (lf 49100435)) (node (lf 17480431525022) (lf 14183613110296) (lf 17480431525022) (lf 17480431525022)) (node (lf 58981) (lf 15421642156086) (lf 58981) (lf 58981)) (node (lf 206083) (lf 8596688995374100) (lf 206083) (lf 206083)))) (node (node (node (lf 18094597) (lf 209815) (lf 8174891259944998) (lf 18094597)) (node (lf 49636011) (lf 12801165244432) (lf 49636011) (lf 49636011)) (node (lf 31864494789) (lf 32261043228) (lf 31864494789) (lf 31864494789)) (node (lf 65919723) (lf 16385215355964) (lf 65919723) (lf 65919723))) (node (node (lf 9431338016052228) (lf 215971) (lf 9020142440708146) (lf 9431338016052228)) (node (lf 6697148857535630) (lf 7049675586696208) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 7895689420968080) (lf 16522780655646) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 9023792654438576) (lf 8599298724896776) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 23794621065) (lf 42757148) (lf 23794621065) (lf 23794621065)) (node (lf 25685227187) (lf 62935064) (lf 25685227187) (lf 25685227187)) (node (lf 128733) (lf 8950872670771246) (lf 128733) (lf 128733)) (node (lf 34021432029) (lf 8174063404992526) (lf 34021432029) (lf 34021432029))) (node (node (lf 15281266963606) (lf 63014452) (lf 15281266963606) (lf 15281266963606)) (node (lf 5840189336935760900) (lf 17347405463576) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120515) (lf 16521177376826) (lf 120515) (lf 120515)) (node (lf 203023) (lf 8175713477752852) (lf 203023) (lf 203023)))) (node (node (node (lf 10228231) (lf 215375) (lf 8597928361883686) (lf 10228231)) (node (lf 62225061) (lf 7258857675439120) (lf 62225061) (lf 62225061)) (node (lf 6020121941324106766) (lf 14596199980060) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32408718029) (lf 6624438387743752) (lf 32408718029) (lf 32408718029))) (node (node (lf 10611335695) (lf 21915250704) (lf 8177093236006972) (lf 10611335695)) (node (lf 63267503) (lf 16520361057296) (lf 63267503) (lf 63267503)) (node (lf 32940337813) (lf 62941224) (lf 32940337813) (lf 32940337813)) (node (lf 64349909) (lf 8384069859026956) (lf 64349909) (lf 64349909))) (node (node (lf 47003283) (lf 34142485532) (lf 47003283) (lf 47003283)) (node (lf 16793237021) (lf 26862446616) (lf 16793237021) (lf 16793237021)) (node (lf 24422989) (lf 33855401012) (lf 24422989) (lf 24422989)) (node (lf 34560925375) (lf 6909075267811342) (lf 34560925375) (lf 34560925375))) (node (node (lf 18979) (lf 15419384053818) (lf 18979) (lf 18979)) (node (lf 8106588688450694) (lf 17338547059740) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64344805) (lf 8954174695340104) (lf 64344805) (lf 64344805)) (node (lf 218399) (lf 6203878945082404) (lf 218399) (lf 218399)))) (node (node (node (lf 9808650761) (lf 218459) (lf 7331291494119466) (lf 9808650761)) (node (lf 8468585999) (lf 17336668016656) (lf 8468585999) (lf 8468585999)) (node (lf 10892384841) (lf 21220053022) (lf 10892384841) (lf 10892384841)) (node (lf 32409245359) (lf 6626087655197704) (lf 32409245359) (lf 32409245359))) (node (node (lf 6132957785691270) (lf 26213891096) (lf 8390123883911230) (lf 6132957785691270)) (node (lf 32529540770) (lf 14170136) (lf 32529540770) (lf 32529540770)) (node (lf 126681) (lf 32266296360) (lf 126681) (lf 126681)) (node (lf 131829) (lf 8174200575511564) (lf 131829) (lf 131829))) (node (node (lf 14429715) (lf 17480961031198) (lf 14429715) (lf 14429715)) (node (lf 17062196767) (lf 34124360728) (lf 17062196767) (lf 17062196767)) (node (lf 48671) (lf 17484844941364) (lf 48671) (lf 48671)) (node (lf 67501793) (lf 8385170444404756) (lf 67501793) (lf 67501793))) (node (node (lf 7394316839) (lf 17345008171086) (lf 7394316839) (lf 7394316839)) (node (lf 31329718981) (lf 13767268129820) (lf 31329718981) (lf 31329718981)) (node (lf 27037223) (lf 17349579176032) (lf 27037223) (lf 27037223)) (node (lf 203051) (lf 6697284791723044) (lf 203051) (lf 203051)))))) (node (node (node (node (node (lf 34309) (lf 201009) (lf 9019453366887460) (lf 34309)) (node (lf 5299825684776764422) (lf 32271058528) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 31327621769) (lf 32257891356) (lf 31327621769) (lf 31327621769)) (node (lf 64872167) (lf 15349711927304) (lf 64872167) (lf 64872167))) (node (node (lf 4758337233298133508) (lf 215393) (lf 9020278805920810) (lf 4758337233298133508)) (node (lf 14910510631) (lf 7048850952969232) (lf 14910510631) (lf 14910510631)) (node (lf 13040393745) (lf 17475986542622) (lf 13040393745) (lf 13040393745)) (node (lf 34288819887) (lf 6626362533106696) (lf 34288819887) (lf 34288819887))) (node (node (lf 7259959083209862) (lf 42756120) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8201201173) (lf 28476192792) (lf 8201201173) (lf 8201201173)) (node (lf 114375) (lf 17347405463592) (lf 114375) (lf 114375)) (node (lf 131801) (lf 6626363069977612) (lf 131801) (lf 131801))) (node (node (lf 6565397) (lf 27700010024) (lf 6565397) (lf 6565397)) (node (lf 11197297449262110) (lf 15418152481816) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 115297) (lf 32261043254) (lf 115297) (lf 115297)) (node (lf 67500785) (lf 6626089265810452) (lf 67500785) (lf 67500785)))) (node (node (node (lf 83595) (lf 210235) (lf 8390120394250276) (lf 83595)) (node (lf 87595) (lf 14175560019984) (lf 87595) (lf 87595)) (node (lf 14651005453) (lf 27669326876) (lf 14651005453) (lf 14651005453)) (node (lf 32407669449) (lf 13080613125170) (lf 32407669449) (lf 32407669449))) (node (node (lf 11286027) (lf 197999) (lf 8316592164207664) (lf 11286027)) (node (lf 32124526223) (lf 17336668022800) (lf 32124526223) (lf 32124526223)) (node (lf 30253882057) (lf 16519559417886) (lf 30253882057) (lf 30253882057)) (node (lf 32409246417) (lf 8316449356544008) (lf 32409246417) (lf 32409246417))) (node (node (lf 10884489741) (lf 33874049048) (lf 10884489741) (lf 10884489741)) (node (lf 10915272581735462) (lf 17338547059736) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 59093705) (lf 7049679613228078) (lf 59093705) (lf 59093705)) (node (lf 65918651) (lf 8386956077071372) (lf 65918651) (lf 65918651))) (node (node (lf 16005653) (lf 15419380908078) (lf 16005653) (lf 16005653)) (node (lf 131773) (lf 17482160576536) (lf 131773) (lf 131773)) (node (lf 58987) (lf 17484844941366) (lf 58987) (lf 58987)) (node (lf 200969) (lf 8174888844025876) (lf 200969) (lf 200969)))) (node (node (node (lf 39129733) (lf 206149) (lf 6626916315456550) (lf 39129733)) (node (lf 62215845) (lf 15412515321872) (lf 62215845) (lf 62215845)) (node (lf 29715958413) (lf 14595394670620) (lf 29715958413) (lf 29715958413)) (node (lf 62772907) (lf 17617452580412) (lf 62772907) (lf 62772907))) (node (node (lf 9434638162336260) (lf 213919) (lf 9023990731434034) (lf 9434638162336260)) (node (lf 6589010449) (lf 8879262948946960) (lf 6589010449) (lf 6589010449)) (node (lf 43603) (lf 8954169058195486) (lf 43603) (lf 43603)) (node (lf 30729779) (lf 6202226456402956) (lf 30729779) (lf 30729779))) (node (node (lf 14313150027912) (lf 27431573532) (lf 14313150027912) (lf 14313150027912)) (node (lf 25684694683) (lf 12805191785496) (lf 25684694683) (lf 25684694683)) (node (lf 128723) (lf 8881053681887278) (lf 128723) (lf 128723)) (node (lf 9024618093459644) (lf 6626088460504078) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 8141329) (lf 28505319478) (lf 8141329) (lf 8141329)) (node (lf 8036632798268098) (lf 21216902172) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 28627557) (lf 17349569214522) (lf 28627557) (lf 28627557)) (node (lf 202005) (lf 6909213512072212) (lf 202005) (lf 202005)))) (node (node (node (lf 43848327) (lf 214357) (lf 9020278269049894) (lf 43848327)) (node (lf 16243075667084) (lf 8947707548285968) (lf 16243075667084) (lf 16243075667084)) (node (lf 32132931271) (lf 15421642156060) (lf 32132931271) (lf 32132931271)) (node (lf 66444005) (lf 6624850704607240) (lf 66444005) (lf 66444005))) (node (node (lf 4866635141830415366) (lf 13421542128656) (lf 8389848737566780) (lf 4866635141830415366)) (node (lf 91699) (lf 8951418400057360) (lf 91699) (lf 91699)) (node (lf 8599858840176788) (lf 14595394670632) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17350255036628) (lf 6625950753114124) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 11422415381) (lf 21918936094) (lf 11422415381) (lf 11422415381)) (node (lf 21732013664284) (lf 62941208) (lf 21732013664284) (lf 21732013664284)) (node (lf 32815645) (lf 32264720436) (lf 32815645) (lf 32815645)) (node (lf 9024755801373886) (lf 8597925140658190) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 87715) (lf 14045667956808) (lf 87715) (lf 87715)) (node (lf 11964549641) (lf 24979722268) (lf 11964549641) (lf 11964549641)) (node (lf 62245541) (lf 17349573933132) (lf 62245541) (lf 62245541)) (node (lf 204069) (lf 8314941286140964) (lf 204069) (lf 204069))))) (node (node (node (node (lf 34323) (lf 208177) (lf 8175715625236516) (lf 34323)) (node (lf 30913938566) (lf 33885881980) (lf 30913938566) (lf 30913938566)) (node (lf 8177095005538440) (lf 24979728412) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 60657319) (lf 14525079779342) (lf 60657319) (lf 60657319))) (node (node (lf 13763258682500) (lf 197987) (lf 8175030041076784) (lf 13763258682500)) (node (lf 8468057615) (lf 7893275889392656) (lf 8468057615) (lf 8468057615)) (node (lf 13040390673) (lf 12803044304926) (lf 13040390673) (lf 13040390673)) (node (lf 34288291535) (lf 6626774849970184) (lf 34288291535) (lf 34288291535))) (node (node (lf 6581132813) (lf 25007256600) (lf 6581132813) (lf 6581132813)) (node (lf 15717393941) (lf 34124347416) (lf 15717393941) (lf 15717393941)) (node (lf 126615) (lf 17488603052072) (lf 126615) (lf 126615)) (node (lf 33356411) (lf 8315625259687948) (lf 33356411) (lf 33356411))) (node (node (lf 79387) (lf 62948904) (lf 79387) (lf 79387)) (node (lf 66944699) (lf 14045636759576) (lf 66944699) (lf 66944699)) (node (lf 9022690991124688) (lf 17344184225846) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 131809) (lf 8174201649253396) (lf 131809) (lf 131809)))) (node (node (node (lf 6836920372497540) (lf 220475) (lf 6626366559638566) (lf 6836920372497540)) (node (lf 10492234942923786) (lf 17336668008464) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5984022775292528652) (lf 33855400988) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 120427) (lf 14526165583932) (lf 120427) (lf 120427))) (node (node (lf 40705675) (lf 205711) (lf 8389847126954032) (lf 40705675)) (node (lf 25681548943) (lf 14038120557584) (lf 25681548943) (lf 25681548943)) (node (lf 30253882001) (lf 8950870523287582) (lf 30253882001) (lf 30253882001)) (node (lf 32409232049) (lf 6909211901459464) (lf 32409232049) (lf 32409232049))) (node (node (lf 21258769) (lf 26213891100) (lf 21258769) (lf 21258769)) (node (lf 8471737907) (lf 14176280) (lf 8471737907) (lf 8471737907)) (node (lf 63059) (lf 16517684556846) (lf 63059) (lf 63059)) (node (lf 17346914877) (lf 6202639041701902) (lf 17346914877) (lf 17346914877))) (node (node (lf 81439) (lf 17478143769646) (lf 81439) (lf 81439)) (node (lf 101059) (lf 17344989535256) (lf 101059) (lf 101059)) (node (lf 124645) (lf 16519566757946) (lf 124645) (lf 124645)) (node (lf 198925) (lf 6626913899537428) (lf 198925) (lf 198925)))) (node (node (node (lf 43326085) (lf 214345) (lf 9019453635322918) (lf 43326085)) (node (lf 49636005) (lf 10877015178256) (lf 49636005) (lf 49636005)) (node (lf 8317833031813260) (lf 17481623703580) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 12815647313021004) (lf 6202088480577544) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 53813901) (lf 210303) (lf 9020281221839932) (lf 53813901)) (node (lf 40815057936) (lf 7472850127589392) (lf 40815057936) (lf 40815057936)) (node (lf 108179) (lf 14179586563112) (lf 108179) (lf 108179)) (node (lf 8813030826419378) (lf 5780426305054732) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14317311563912) (lf 30107549724) (lf 14317311563912) (lf 14317311563912)) (node (lf 8809175004832938) (lf 14591904996376) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128667) (lf 8952247060316206) (lf 128667) (lf 128667)) (node (lf 6886012574028586078) (lf 6626363338413070) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 25443857) (lf 33865660470) (lf 25443857) (lf 25443857)) (node (lf 8036632797480068) (lf 12803044293660) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30726757) (lf 8880507415730248) (lf 30726757) (lf 30726757)) (node (lf 213273) (lf 8598475701782548) (lf 213273) (lf 213273)))) (node (node (node (lf 52240007) (lf 210263) (lf 6274935689863210) (lf 52240007)) (node (lf 6589011495) (lf 12801165250576) (lf 6589011495) (lf 6589011495)) (node (lf 32132402831) (lf 32271024156) (lf 32132402831) (lf 32132402831)) (node (lf 17074789935) (lf 6274106492733448) (lf 17074789935) (lf 17074789935))) (node (node (lf 27821153927) (lf 14044983498768) (lf 8601229849581628) (lf 27821153927)) (node (lf 5514450355327091730) (lf 17349558204432) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 42519) (lf 17481623703592) (lf 42519) (lf 42519)) (node (lf 130807) (lf 8385169370662924) (lf 130807) (lf 130807))) (node (node (lf 55650962) (lf 14044987168798) (lf 55650962) (lf 55650962)) (node (lf 129725) (lf 26862447640) (lf 129725) (lf 129725)) (node (lf 58043085) (lf 15420836846644) (lf 58043085) (lf 58043085)) (node (lf 67501821) (lf 5851895635134484) (lf 67501821) (lf 67501821))) (node (node (lf 10280715587439138) (lf 17344202864712) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 5911824443228325896) (lf 30089957404) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 118375) (lf 8881882610581582) (lf 118375) (lf 118375)) (node (lf 200999) (lf 6626778608066596) (lf 200999) (lf 200999))))) (node (node (node (node (lf 75397) (lf 205107) (lf 9020140561659940) (lf 75397)) (node (lf 14103629349) (lf 10877012553744) (lf 14103629349) (lf 14103629349)) (node (lf 20748875) (lf 28476205084) (lf 20748875) (lf 20748875)) (node (lf 24753131276328) (lf 14525085546532) (lf 24753131276328) (lf 24753131276328))) (node (node (lf 26881364612) (lf 202089) (lf 6697973597108272) (lf 26881364612)) (node (lf 25682075307) (lf 19341535248) (lf 25682075307) (lf 25682075307)) (node (lf 32401366733) (lf 17475986548766) (lf 32401366733) (lf 32401366733)) (node (lf 8953355324476622) (lf 8597099701624840) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 10876100105) (lf 27700010008) (lf 10876100105) (lf 10876100105)) (node (lf 15717386773) (lf 21220572184) (lf 15717386773) (lf 15717386773)) (node (lf 23374409) (lf 15416541866030) (lf 23374409) (lf 23374409)) (node (lf 66976507) (lf 8315762698642444) (lf 66976507) (lf 66976507))) (node (node (lf 41760403) (lf 34134096936) (lf 41760403) (lf 41760403)) (node (lf 25684696735) (lf 32264720408) (lf 25684696735) (lf 25684696735)) (node (lf 17622443339984) (lf 17482160576566) (lf 17622443339984) (lf 17622443339984)) (node (lf 201987) (lf 9018626585676820) (lf 201987) (lf 201987)))) (node (node (node (lf 18092549) (lf 197951) (lf 6626778876502054) (lf 18092549)) (node (lf 61699755) (lf 11976528377872) (lf 61699755) (lf 61699755)) (node (lf 31863445189) (lf 14181197181980) (lf 31863445189) (lf 31863445189)) (node (lf 29152811) (lf 16246165788732) (lf 29152811) (lf 29152811))) (node (node (lf 53302923) (lf 205173) (lf 6697973865543730) (lf 53302923)) (node (lf 32128196263) (lf 32250031120) (lf 32128196263) (lf 32128196263)) (node (lf 32401363601) (lf 7895889108576286) (lf 32401363601) (lf 32401363601)) (node (lf 34557254321) (lf 8177086256685064) (lf 34557254321) (lf 34557254321))) (node (node (lf 23794622089) (lf 42756124) (lf 23794622089) (lf 23794622089)) (node (lf 5660817894048293914) (lf 27669319704) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114397) (lf 7895341500241966) (lf 114397) (lf 114397)) (node (lf 6849983639570135100) (lf 6274107298039822) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 25677346447) (lf 28505319476) (lf 25677346447) (lf 25677346447)) (node (lf 11428729413) (lf 17345794844696) (lf 11428729413) (lf 11428729413)) (node (lf 124647) (lf 7895480549809210) (lf 124647) (lf 124647)) (node (lf 206093) (lf 9019451219403796) (lf 206093) (lf 206093)))) (node (node (node (lf 51726981) (lf 216397) (lf 8175715893671974) (lf 51726981)) (node (lf 62225073) (lf 6555170228419600) (lf 62225073) (lf 62225073)) (node (lf 106063) (lf 32265771036) (lf 106063) (lf 106063)) (node (lf 25030561155148) (lf 8594625800443912) (lf 25030561155148) (lf 25030561155148))) (node (node (lf 10607664651) (lf 217471) (lf 8387374836385852) (lf 10607664651)) (node (lf 46489233) (lf 7262018771392528) (lf 46489233) (lf 46489233)) (node (lf 6128138514200037396) (lf 17478134029352) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13096641922902068) (lf 6624851241478156) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 40708755) (lf 33865660444) (lf 40708755) (lf 40708755)) (node (lf 96829) (lf 17478134029336) (lf 96829) (lf 96829)) (node (lf 25475661) (lf 24979729460) (lf 25475661) (lf 25475661)) (node (lf 6885977045520137278) (lf 6626913094231054) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 25440785) (lf 14044994508858) (lf 25440785) (lf 25440785)) (node (lf 60661447) (lf 14589757504540) (lf 60661447) (lf 60661447)) (node (lf 30722597) (lf 8881057171548232) (lf 30722597) (lf 30722597)) (node (lf 220445) (lf 8601224480872468) (lf 220445) (lf 220445)))) (node (node (node (lf 3359904263) (lf 210267) (lf 6697285597029418) (lf 3359904263)) (node (lf 8468586023) (lf 14587878461456) (lf 8468586023) (lf 8468586023)) (node (lf 8389164252630158) (lf 34154282012) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 12886153763527726) (lf 8385168833792008) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 23529856651) (lf 42743832) (lf 8387375104821310) (lf 23529856651)) (node (lf 5516420955310408722) (lf 10500120) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 6165082517612825622) (lf 17344721098792) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64875241) (lf 6274244468558860) (lf 64875241) (lf 64875241))) (node (node (lf 77335) (lf 32263453726) (lf 77335) (lf 77335)) (node (lf 17062196791) (lf 30089964568) (lf 17062196791) (lf 17062196791)) (node (lf 49759) (lf 17345794844724) (lf 49759) (lf 49759)) (node (lf 131839) (lf 6696320571557908) (lf 131839) (lf 131839))) (node (node (lf 60115589) (lf 17482178690124) (lf 60115589) (lf 60115589)) (node (lf 31325523593) (lf 23367539740) (lf 31325523593) (lf 31325523593)) (node (lf 29150791) (lf 17349576030292) (lf 29150791) (lf 29150791)) (node (lf 208167) (lf 8385997225615396) (lf 208167) (lf 208167))))) (node (node (node (node (lf 75399) (lf 210231) (lf 8598065532402724) (lf 75399)) (node (lf 6587435529) (lf 19341520912) (lf 6587435529) (lf 6587435529)) (node (lf 8247326714725514) (lf 34124359708) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 63296231) (lf 14525086070822) (lf 63296231) (lf 63296231))) (node (node (lf 11278859) (lf 200045) (lf 8316454725253168) (lf 11278859)) (node (lf 23802498703) (lf 14175560034320) (lf 23802498703) (lf 23802498703)) (node (lf 28105872017) (lf 7894102402167838) (lf 28105872017) (lf 28105872017)) (node (lf 8953355323415726) (lf 6697968228399112) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 6581131785) (lf 30115938328) (lf 6581131785) (lf 6581131785)) (node (lf 8470160935) (lf 14177439071256) (lf 8470160935) (lf 8470160935)) (node (lf 23368217) (lf 15416541867054) (lf 23368217) (lf 23368217)) (node (lf 66975475) (lf 8316449893414924) (lf 66975475) (lf 66975475))) (node (node (lf 49100427) (lf 13770113454126) (lf 49100427) (lf 49100427)) (node (lf 97981) (lf 14595931543576) (lf 97981) (lf 97981)) (node (lf 51779) (lf 32267872310) (lf 51779) (lf 51779)) (node (lf 207763) (lf 6274932737073172) (lf 207763) (lf 207763)))) (node (node (node (lf 9710085) (lf 222127) (lf 8315628749348902) (lf 9710085)) (node (lf 46487181) (lf 13763241588752) (lf 46487181) (lf 46487181)) (node (lf 28105345677) (lf 17342305170460) (lf 28105345677) (lf 28105345677)) (node (lf 62248651) (lf 16795921606716) (lf 62248651) (lf 62248651))) (node (node (lf 4830534739116168196) (lf 199555) (lf 7331430006815794) (lf 4830534739116168196)) (node (lf 8386960926004390) (lf 7260781820802064) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 8458639374389392) (lf 8881876168130590) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 9023792654426288) (lf 9021511193108488) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 28089588361) (lf 51145756) (lf 28089588361) (lf 28089588361)) (node (lf 25416263339) (lf 33855393816) (lf 25416263339) (lf 25416263339)) (node (lf 113307) (lf 16520368921646) (lf 113307) (lf 113307)) (node (lf 9024618900871388) (lf 8385169639098382) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 15281266963598) (lf 33865660468) (lf 15281266963598) (lf 15281266963598)) (node (lf 28642218693) (lf 17484844941336) (lf 28642218693) (lf 28642218693)) (node (lf 124611) (lf 8881055292500026) (lf 124611) (lf 124611)) (node (lf 204047) (lf 8316450967156756) (lf 204047) (lf 204047)))) (node (node (node (lf 10231303) (lf 216399) (lf 9020140830095398) (lf 10231303)) (node (lf 62212749) (lf 7469963909544976) (lf 62212749) (lf 62212749)) (node (lf 6020685853485732878) (lf 15420836846620) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 63298277) (lf 7328125834763272) (lf 63298277) (lf 63298277))) (node (node (lf 10615529999) (lf 26210218000) (lf 8317830725410876) (lf 10615529999)) (node (lf 90769) (lf 8880637338491920) (lf 90769) (lf 90769)) (node (lf 32939281045) (lf 30089964584) (lf 32939281045) (lf 32939281045)) (node (lf 34021435093) (lf 9017388561344524) (lf 34021435093) (lf 34021435093))) (node (node (lf 11422411283) (lf 11979107884062) (lf 11422411283) (lf 11422411283)) (node (lf 16793233949) (lf 27400366104) (lf 16793233949) (lf 16793233949)) (node (lf 32815701) (lf 14043757704244) (lf 32815701) (lf 32815701)) (node (lf 34291441343) (lf 7331287736023054) (lf 34291441343) (lf 34291441343))) (node (node (lf 20003) (lf 32263468090) (lf 20003) (lf 20003)) (node (lf 102985) (lf 17475986537500) (lf 102985) (lf 102985)) (node (lf 61196997) (lf 16520376785996) (lf 61196997) (lf 61196997)) (node (lf 205089) (lf 6626091413294116) (lf 205089) (lf 205089)))) (node (node (node (lf 9808654857) (lf 221531) (lf 8175716430542890) (lf 9808654857)) (node (lf 14914708015) (lf 17474107494416) (lf 14914708015) (lf 14914708015)) (node (lf 13040393805) (lf 21220577310) (lf 13040393805) (lf 13040393805)) (node (lf 34288819943) (lf 6696456399899656) (lf 34288819943) (lf 34288819943))) (node (node (lf 7258857692533894) (lf 42749976) (lf 9023580025183294) (lf 7258857692533894)) (node (lf 32527697042) (lf 24979716120) (lf 32527697042) (lf 32527697042)) (node (lf 111255) (lf 15421642156072) (lf 111255) (lf 111255)) (node (lf 64344793) (lf 8314938064915468) (lf 64344793) (lf 64344793))) (node (node (lf 14433815) (lf 23396637736) (lf 14433815) (lf 14433815)) (node (lf 17062194735) (lf 13768878748696) (lf 17062194735) (lf 17062194735)) (node (lf 115423) (lf 33885845556) (lf 115423) (lf 115423)) (node (lf 67500785) (lf 8596276678510612) (lf 67500785) (lf 67500785))) (node (node (lf 5298136284355380230) (lf 15421659725908) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 29178038921) (lf 14042147085340) (lf 29178038921) (lf 29178038921)) (node (lf 62771943) (lf 17487018130528) (lf 62771943) (lf 62771943)) (node (lf 204075) (lf 6908391025828900) (lf 204075) (lf 204075)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cdc37207e4f330ef84da100840618f80be758855e72f4e8f3248aa1352d176450488b8ae85a121bc23272f46cf1d78603224879d12dc88a21b8aa1127e2a275e84b67518e8e018809e02b80a672a9d6a734849e3999d722f384b6751a2a275e8e8e00b80620279caa02b9d6a0299cd21278e5e75f8e6675c8e520d58f3e0f186ce3628d8e74e8602196848e1b09d168988d491b3c4b6751a2a275e8e8e018809e72a80ae75a80a6734849e3999d7226983563cf848e74583c21b39d3a0a986660b485ea3e2917e40846cf8a89d7a12d9d463a3802e018809e72a80ae75a80a6734849e3999d72123a26274583c617d865a3db449f0d58f3e1279d261b389a6419906a3cc8f363e38f6a0b4801a3c94f473d18fa136ccdb20b4a27a45c63030f18bce0fc50633829d6d3a3c49e0f183f22f08bce3a38f1a3614e8f8a89d7a12d9d4675c8e663cf9afe3c18e833a08a7a3a34f270918179352c13e0f0906241a8f263cd8ff23da845a0628c5e31b884275d8d4a33562ff1d7879d8bec0e628862d72ff8c598b4cca216584bb8bb913d12de2a275ea29275a8baa12e8bce75c84b672a8486745a26231a83c204f88528b444bb8a89d7a8a49d6a2ea875a0f183f212184b612e80620299d168989caa75c9cd20f0813e31a8852269845a1de90833fc917e42062a38a8a2d61219d458bdc0da10662f33d8a2ef460900d8b9c412105803a2da84718b5e2a21228bd612383c60fc9caa75c8f3e02b80a675a889e73488520d598258a8cbd612783c68a8a2d6133809e0fc62d7745a2a275c8c6a89883c212da29272a9d6a04f88522e8a2d374484598a8dd162f583c612e9d468a8865a1999d3a89d802e0fc6263745849e749a256139a2620369cbd8a8c4be72a84ba7519d160f08bd63cf83c60fc80260299cd28a8a263745849e74983c6136a25613a841a3059d753dbc4be72a84ba75180a673483c28a88f3f0f1a2d2898865a3db83f200ba2d675e8f3e89d848e12e9d3a745866675162d70f18f6e0fc80a6734802e8b4a262196861e17d9d393dbe2d289883c62f38f6e745a2d672a84b675186668b99d398b5cbce3db9d161279d722f59d7a8b583ee2e28b568a49d6a1d6a2d20f1807a04f8852329913a4508f263cc8ff2422845a1de84da89589a2269841a734a2eb00f82e58b9c65a17e85f636482b275e862a7344f433d091498b8d17e3f662d30f09d161238f6f3cf8f6e75e62630f1a2622f383f212e802e0299d46734862a183a2d275e62db3809d6d898e29275a875a0f19d723cf9d7a2e7a2d63db9d168b683f2018809e0299caa734813e214a262899845d8b6cf3e75e8f6e745a2d675c8b9e8a49d6a0f18b5e8b69caa12d9d46184862a74ea2df8829cd18b6c13e2149d1211762930f180ae8a462d73cf9d7a75c8c6a7458f6f0f18486751861218a9d3a73480a60fc8b5e8824f3f75c83c62f583f200b806202780ae0299caa75a9cd23cf8c6a8b54f3f75c8ba2214875a0f18ca645091463cc8f3e4228f6e1de82ce062813e8b5dd161219d46183a2d374ea2cf36485fd897e25e3f662cb3cc8fe13efd15e3ef62c71d880de2378c121ee62c331a84558afc5968aecfda45f90098add0128accf3244b8c2d8abc13e11462ab3f7a2a74608ff58a8c35604f86c2114a266418629f8998f5d8a6c75e02b8bda1e562971d780ae2f6879989ecf3e3e5626745f8ff122acfde4609025227c8aa29d889d127c3c6129849e128847675c9d4672a9d1689ea26675aa2932f683f18a3c18a8a2d1468a1d1023db62833d9a27f45d9089899c4a272a807a1299d722148ba21d6849e7518476745a27a04f8c6a0f083c60fc8b5e2f59d7a3998caa44e91423c98f323fc908a117877a19686662699d3a8999cd189ec13e31a83c20f1802e01880ae0299d6a734875a2e888520d5818a3d78f663c98f323fc908a117877a19686662699d3a75ea277364860189cd14289bd1763f2626b2e9807e0fa62670ac8601898cf5e420818a0b38779897cf264498c2d748cf324488b51744cca63fc917e44e4fb30f080be1428405082c9ee3ec917a4394207081803a0825d0b7399d461889cd156edd1274295b223e95b9744d5a66e689026e95d0b245890a6ef5cff02e8be61015cf373f9cf274284ee7445cff7489cfe1389cf5748c5061379d21896c1623208471428d16642862577409d261379d1573ac4361099ce988bcb0288b6253156a249893c7fa1f98a21892cc8e34d62473938e4a2e1482b0cc805d207c82a27d881d890c75e26f8bd21e74c8b3228c862a8623f4428c3b46390c930dcc3a2cc8c3588ec82e21762372c087a620d8926239623338e84661b686a588bc7a623b622b1e98afe24d88e5889ce463b2494f2bf894e2b58b1d34fcc8e11c4d3b34f8b6a34e469f0c986b219b469b1a78a9e1a6622331a8ca1887cbe231b8ce5886c572108621732d8cce2e162130cd8379883c5d219446630f085161988455882c2b217f62070ee83e1) (ReplayFast.packedGroup 6 0xae9d3a1279ce60f7861a75e861673483ba0f88062021860275a9d728d0a2413ccc3ba3f28fe20f880020ff46972f9a2d91a2e2560ae9d3a1279ce61828f32745849e73983de1a28fc272f917e15d869675d400f0038b513ccc2ba74e856275d8bf23cc8fda45f8fc20ae9d3a1279ce60f7860a895c73e75143df1279ce60ee83da0f78062021807e01d8ba62eb9d6a7349caa75c9d7a224a241742c59245ce2ee3f1516f05a8aa1419c54a3e29065423c3d289550671279ce60ee84da151845a0519cbd198c4da14a86627454f972958a211a5cc6e1a54e6731d84d1398dd7672f8dab31b851a0518459365c53e302a2f51a2c0be14283ba36584062cc8b420f7868a1b04d970ee8fda3f7917e4608fc23fd83de2cd86c1362d6760ea95ed26fd46a1e7c3a653c46cb2ff8d311b0c14614284591a5c50e2fc91711a0cad227246631279ce60ee86621149d76051854e72f44ab2d0840d108c75a21487790aec422365849e73984aa72a80761a09d720ae916a75e8bae26f865a0ee8daa39983ea3f291764198e6112ac68275c849e73982ba45a9d7a2eb89be19684220ee84aa11f9d467458daa3998c6a1a583ea3f08fca45f91763fc9142419845e32a86ca04c81462109cbe09981a6026834e73446971a09d72108847e7458c6a0ae916a75e84aa7518e6636a849e7398bae26f865a0f483ba001807e1179cd23fea20a45d8d8a1e7468b8998fc11a0c49e73982ba45a9d7a2eb89be19684220f483ba3e586c21a086961a29d467459d6236a908e74283ea3f0917e3fc845204f916d742c49e739807645bc4b272a516b0f4a2cd423c512141916e72f80da7404f970ae8f8f0f48d9a17f4f3f440908d1b0c9be10884ae12086c1398c3521b24dab0f4849e73986263cf85fd1e7d16a36a46c78b88fc11b0c7421a942bb1279ce60ac9cd201f89be17c82ba0a8805a00b865a0ee9c12705a2627519d0a1b19d720d386c275e8bc63988e5238e86ca41991763f28f8e0fa82d22ec89a21e74e631279ce601f83ba3738e022689d6e0b48b9a3e583ea4408fd11b0c49e739807e0ee8bae0fa8fca45d90661b046c70ac849e8989d0a7519cd226f865a73983ba89a8fca45d90661b19d7a399834e1b246c70ac849e8989d0a73983ba734a26a3f291764199d4626f865a37e9d7e39886c5898c74a108516f13685061049d0126fc42236584221279ce60f485fa3649d7a17d82b2734862e26f506b5e595f636bc39a60c4d971d29d4535bc0be10349bf3628b762d7849e73983ba2eb807e0fa8fce457916e3f291763d98daa36b8e523978e662699d7e75c9d6a35b8cd621088921209caa745835619fc13e0624423749849e73984221099d020f4844275b8c0a10780e2039803e7049c1636585fd108dd260f4906a8cd865a1089d1619f841e1279ce62db8c163029d7675b8b9a8b7467f196802600f80da8989cbe364a34675e4423749906a8cd8422136867e26f9d45108c3d2108a26210462df0f4849e73983ba13a8c6e1158ffa45d8fca0f8807e8b762630f4803e17f5913051a339108c65a0f49c162db85f2364842275e802603880da72fa346745867e1a186968989d620e184fa0d999118d1c49e7398bae0ee84e605184523fe91763f283de18b82d6734633f0f48b6a2dd842200f86058cdc3d28cfa33600f85f58cfc3d22db85f98cdd06a0f4841d198cc6e19849bf8cb89bd895c03a01284222db860541add260f49d0241a84da13ca25613d84ee72f9d767588162323868611c506b1279ce60ee906a45f8fc28ca83e2018807e73482b20b5632b127a32a73949bf0f4849e73983ba1aba33675e8d928cf9d722e989be0f7633f0f48d921279ce60ee86020f689bf8829d09180cbc61279ce6018808601f807675a9cd272a875e26f86018cdc3ba2eb86260f7633304d821e05e506b7409d260f4a33217d85fe3649d7a1279ce62eb865a3fc83ba8cf9d1619f9d4618983de3f18fca46091764039066164a33675c849a41a633f3fc8fda11584522d080121016337196849e73983ba8b09d1619f9d4639986c58cccff20f482b2734a3368cf85fa364a33275e63432108ca51e7dd6a12d879d8ccdd261279ce601f83ba18b8bae8cc633f196849e7399cd201f83ba1159d1619f9d4674283da3f29176419834e1b063371279ce60ac9cd201f8ff23f69d0274983ba2cd8b4210180128cd865a8ce9d1619f9d0a8cc633b0ee84518cdcb361279ce60ac9cd201f9d260f483ba17e8d9275e862e8ccc3e68cbcfc6460900e165632b2eba3272e6a2da75e63232e6a2d98c7ca462884d97365a31b3848a218c5cd4631663131279ce6186a30f3809d798c2c0e610763073078a218a8c49e73986161869cd275ea27b02aa241898c3ca1279ce67519d0a182862674e9d7a364a20944bd17644b433f0cf833a01751730f08fda3fc8406004845941ac24672a4f634608f613e8cffa8b28fb13e2cc6e75d4f6f08785913dac4fe1654f3f3649d79)) (q (ReplayFast.packedGroup 6 0x26489c9270c77e2704ff726489c13fcd11a445412f0ac85f504ac12a009812d17bcc4a17b4fe72ff8bb68c54fe33468d222e14fdf33c8cfe2e14fdb0cc81d20dd4fcb41f90493eed1a24674fab3158d853e7ce3a3e2cae63308e893ccc3362c2a2121a8830217f4f2b37e87553c0caf637587023a84b3f2bf8a4a2b48b3d398c6e6861465f2bf865d35bc7a62094c1f46391892f7d19221b89b12d3d0ce39b917a4644b4717486352cfcf1e2c94b3b43288ab463909921bd17a4334697462868b46391a5199d0ca4638f9d198ce463778b063bb871e3b1465f29484a9180cbfe3b045ef3778b0630f8b863908cf23b045eb2648dca3228b85179cdb63708b85178d11a3ee45df4638fa912acada3c08b25118ce1e39b43e302183e10f7cade1df89c50f5cc8e34c42bb2e48c2d007d16a364805a2e140170f28c1e8c2400f378a305002c00a0079d261279ce60039d6e11083de3f1918240384da165400f00280167408c0a0f5801e74983ca0ae400b0f5801e749800a74083ca0038c0a0aec41e036886d003c2ba74e849e739860a75184620079d2613683ba75b84422e68596404900a45d917e3f28ff20f8800601da33a72a8492745400b0ae9d3a1279ce61869d7a118801e749800e75884da0ee863e10984aa75b8b9a2f98f3210091763f68fde450917e4608fc240983e2002808618085ee75a9d722d3a3428a844ab0aea31274e40170079d261279ce610982ba74e800e758863e11884da0ee83de3f0917e3f690220ff801617743d7118801e749800e75884da0ae9d3a1279ce60ee84aa72f83d674085721559d767458c6e115852f3fd918212bd00e16743d718f8426164901245d83d63cc44ab0079d260039d6213682ba74e849e73983ba12a9d0218f842602f85928ae83fd12ac2ba74e849e73984aa75f84ae45d852e1868dfa75e44af12a9d7e0079d26136849e739901212b859114bc01e749849e7398fca0f784af110906112ac4620039d6213682ba74e849e73984ae1869d7a12a900a45f8ff241b9912745855a75d8e9a0d9870d12bc4620079d260039d6213682ba74e849e73983ba12b9d761569d16051a33a3fe8ff645d91823f2902a40384aa75e8bae36383ea00285e912bc3ba3a6859e404900a45d917e3f2902a45384ae0fa800a17a8b4e2d18ce112bcb322cd8ce112ac01e74984da1279ce616484428b644630079d260039d6213682ba74e866a1979d167518462156855675d9cbe12a9caa0a4821e12b874e1679d7e35f900a0d98e9a552917e174906e1c444af75882ba74e866a745865e1259d4512ac00e75882ba74e866a745865e1249d45118c00e75882ba74e866a745865e751801e74984da1279ce60ee9d0218f84261189cbe1599d762fc84023f6917e3f084aa1249ca912ac49e73984260ae9d3a0ee80760f783e2186a325118c01e749849e7399d0210982ba74e800e758863e1979d4619a9d1613683ba02f83fe3f68fde45f91823f08f2a0f785d61249caa01d81360f88b3e008401f0039d6213682ba74e849e73983ba12b9d7a1868bae363801e19a9d1614c852a14d9cbe7409d7602f863e2fc840e3f68fde45f91823f09026179800a0fa401f0ae9d3a12b9d7a363849e7398bae18684da0ee9c12705866674584aa74083ca150853e1989d7672f81461188ffa45d902a44885ea0078b522f78be21079d6e03980e237da31912ac66674582ba74e84ae75e8d8e1279ce6186800e75884da0ee863e178902e4578fe63ff84aa72f854e75d8c6e2fc852d12ac14602f84aa11846670ae9d3a12b9d7a363849e739861a0039d6213683ba14c852a14d9cbe7409d7618f80be2fc85e222a840d0f5cb3a2cc83ba3f8902a10083d617844af1279ce6199a32212b46670039d6213682ba74e849e73983ba2d08662740863e1999d7614d854e7459cbe19a80be051840e3f791823fd8451199cc6e3189d161209d71198c52a1508f8a74544af12b866275d85421a59d01198cbe28b644af12b9d72199866275d46670039d6213682ba74e849e73983ba14d85421539d167409cbe1a2863e02f8ffa8b2840d198c4ae75c800e75884da0ae9d3a1279ce60ee86664608ff61a29d1614c852a72f9d0202f863e1038fe245d9156198468b0ee866a8b046670039d621369152198cdfa75f8e9a33844af180866212b9d45198c2ba74e849e739860a0039d6219784da0ee83ea3f0917e3f68ff211586627459d0214c863e35b9cbd14bc40e0048461003c52e0039d1514bc68a1279ce614b85527498426740400f1a2849e73983ba00391763fe90667498426740856e15a8e61003c68a0ae9d3a1279ce63f291228ca866614e854a7409d7610b8c6e2fc9d6e8c383ba1868d8e00383e9199e32a40a8fca1a2849e7399d261109d6e0ae9d3a1279ce60ee8e0275e861a36383ea00285ea199a2551a2c2ba74e849e73983ba1a29d02154856e15a9d1675d9cbe31b8daa3fe900645d907a3f2914a0f7861a75ea322) (ReplayFast.packedGroup 6 0x906c7a62386417159a249904c82e43a640f0288791902cbd21e664071e891a18e3caaa28a89121dba38d07cc79a2f288a107bc1ee07c805d41fc0da41f64033b78e2e8ffcdde3b063fb375a3858fdcbda8bf511342f91118fcc7a626063ef0bd83198fac0a21e563e728783798f8c93a8ea63df2af82ca36989b18f6ca9622963d7031811d8f4c7368f263cf00f82d58f2ce463b14fb742f8fb58f1e33a2a863c3025808a22763bf22580a21e64a632988e9d8eec9ee42887e1459ca4245963b73188b8e30c8ca643f91298ecc3360e163af01282d52cecb3a26a4c8b27987dd236cc8a236883d8eac7a623963a78c1a3a38ce8e858e7c7a222e639b02587918e5ca528e4cf162cb5d0374088b542bd0ae434638f26b8c3a4428b198d4caba1dba35226b638b0c0805d8e1ce1e3a862e72f487958b3e2068b0d17216962af20b88b989acb3a1f7621b43790c573fcc161065ceb89ba205704cbbe1e54e6f2b38e261ae8e6d468c82e22d518f02a8795460cfd28a1818d45fc12645ec08e02589c51e2c78a3fd51772f18bca3858a1620551672b48b1d17acdba17a5163375a2cd17bcee617b401f0f4801d457cb0270443e32ec83e1453c3ce8b946c30ef86c1108cba2108513f10c9ce944dc43a73f511f0f0a2ad446c3c28b051030eea2690ffc3be0ff507f0f2a219101c3be101440f0ef840d100c3be100445b0f08459114c3c2114445f0f0845d115c3c211547731d687711ddc75a1dd477b1d687790fac3ba0fa48bb2bc88b926cc98e26c49ab26389a926dc98e26d4b1b2bb8b193a8caf63a8436b2be83693a9caf63a94e9f2bd8e9d3abcaf63ab48c32bc88c122dcaf222d48bf2bc88bd0f9c3ba0f943db0ee83d9417d07e417503b41f903943bd11a43b402345d80213d4d1763d4508746090853f1d1823f150ff460913d42bd16642b50e345e90e140cd17a40c50e746390e542ad18e42a50eb46890e9413d1a2413507b41e916143ed07a44d509341e90913e0d1023e04f574408f5541cd15e41c4f934578f912d4d17e2d450f745f914d41bd17e41b4f7745f8f752d4d11e2d44a6b43f8a6943cd0f629a50ef43e8a6943ad0ee29a50e743c8a6927bd0ea27b50e343989ed3cbd0e227b40233cb8021102c3be102638336482b617f49c32918ade2704eab2bd8ea9180cb06180514b2bf9149734cf0a734412f0f4812d12acafe12a4dab0f08da98bdc3ca8bd625b0f3a25989dc3d289d6253305a251889cb068894d3f0f38d3d0fcc3c60fc478f1d7878d1e6c75e1e64d9f2668d9d107c3ca1074b2b2bf8b292c8cafe2c84b1f2bf8b1d106c3ca10644170f28415104c3ca10449c726489c5273c992273483f1d9883d1e4c75e1e447971d78795239cb022394b2f2bf8b2d1eec7621ee44730f3847123acb0223a48e32c088e123bcb0223b48f32c088f13b0cb063b04ecb2c18ec9181c3d218145ff0f485fd17dc3d217d45fb0f485f9882c3d288243832c283810ddcb0a0dd437b2c283793b1cb063b14ecf2c18ecd8b7ce2e8b7502f379902d365c3ca365494f293894d2c9cafe2938b258dfcafe2948b250e1cb0a0e1637b1ea8a218ddc83622863733158e158dbc1e20cd872e0dfcb0a0df636b02281198d9c0ea0c6460337a86018d8cb021e98a213f6cb0a3f6635f1fb8a212f7cda62f7634f2bf8a563c5a34d422cca6352cd4a4224bdf2638ace1af8bdd465d0d646548ab1e8a23a1f788aa42a635b2f08c592f7ce6e0b38bdd8d5c3fa82f63532ce87d98d3c9662cb634b07481da01763472b5892a225633b38d8e322e1509f45e909d8cdcb861798dda385463310986313ebd07e3eb630f2b6a30d734cada734519f4688af64678ea18cac5d2844505338a8af61bb8dd63a8468b1a290518c9ce2a1bb869d734cafe73450272c287a624f90258c8d0b242549af26389ad8c6cafe2c949cb29289c98c5d0461954f3b00891023ce63132ed8b85435d11a43550b346890b18c3cf0a74562cf1bfa2cd73cc0fe73c630b385902e17b49cb26489c9270c99227043df26483dd8c1cde230f8e158bbca223858c561ee62df2c18ede3778ec5272cdc627262132c2a2118b6c58e81c4eff3bf8f898b3c3fa19562a324ea22d898c6b639b5ce72c18ee2739625729e8a7e1a86243235820575fcafe3c89cd175ec32a75dc65275cc66e75bd04275ad18e4145d63263876e26a5d3b3878f0140fd1a240f4d1b3469d25437d1a243789ed749cde637a8b85745cafe2598a4e2c75d0346b90bf45990bd739ce2e3b15cd325c8b2972fe0ee1d284de845469f174869d72ac99a2a85c173028c59704c94a23b50671b59065644cb0a6444a132848a1e644c71a88449cb2b889c9462c1ea88d46832648681452cad62578b21448ca9e3a15117189a00d433c652411d17a41150cb3788dda2e1506738e8e85418cb061ca8ec62a78379412ce4238f8b8540bc99a38f8d9d40ac51a8504ed32c18e461cd8ed1409c1e623950232648ade2724fff))) (q (q (ReplayFast.packedGroup 6 0x63667270e9964d9c8c3925de671f305841d9c6c38a5de6717519948e0e694299c4c80e048670f8a78da99c2e6c60fa6707302841d9c0c0ce03185819bfc34a8cc66fb30280ce10766f731a84599bcc39a58566ef30584159bac0da10466e76a98eda6a566e33188ca59b7c8b28875c4370c9c4a1099c419b6c0ce10666d703384119b4ca8229ba50567ecb022c19a1a6698cde67e66cf08681799b2d8f6668839a59566c793081799b0e28605e66bf02ea6999aed00e16666b71448146116440b02e84099acc7d630c667b99e949d9abc88694666ab31b84599a9cbe230c66a302f85269a6669f2ff8b022c18c763518d2d9a6cbf2101519f31b84ea051919d9a5cb022c18c8e2ff8d419a4c16234f668f041a68b3d490119a1c40630ca68343e8fed99dc8fe539666b2bfa676998e66a99897dd99dcb0a99d978d99fe67a64096220eb949d99ee67a0e6839e50c667b59d839653c666b0e2a66999dcafe2c2990299cc3a6588666f57ba66b0e49675999d78e998c39a57b64cb01d83d9193c2ce932464b19389ea192665f2958125996c07a1dca28205f665701aa205039c0e603688e5994cba6991a64f89c8ca5956cbe2956664b04fa63d956cb9a956a645913cc763058d4e235a44d991c07688166431fda29998fcc6e13a919f166919e116663b02fa639060c59a8bc818198ecbe698dc4f298cc59a8ae840598bcb322d08ca598ad0923d6662704f84de11664fb1c8a4f9988ccde3a9661f1e8890622e659302282629645bbf9879b9a2419bbd987c8fe2449ba5986cc76335661709c8989984c0ca97b660f2928ae23718ff58f1cae68f1660b2008bbe0258799981cbb62f18e150abca362418b19057c2ae057805d46bca362ac8b19274d1ae46c90be3fc88b62748b19980c47205584d597fc0962ef88021e565fb5efa5f70e9965197cc3a659265bb16a8755837cae22b9a2fd816c3ce0f283d296ea0ee81684ee83765bf2f28bd23a05cdb736844210d844a7355cdb736844610b9cf5736e5be73665ef023812597ad9420e29711979c42e10d9fdd978d67a977c39a64165db010804674965d71568415974d4d65f183aa66d65cf5fc83aa54165cb94296ed971d85a0e996f1970c3920ea94ad96fc43a7ee65bb96e84e2141a06996ee116137a09196dd7f20e9968941fcc1641f65b32b48a428c665af0e9927d96ac3aa57d65a73b28ece37a9049968c3ae51c659f2ab8b19966c72a8d26597028a59305481a5963cd862358d79962c0a602b89c5961cb722de8d35960cff69608ffd0accffe3fd82b2960c0aa0b5657f29e8a7e1a9657b2868306239a57720e805d0f7ca460f76573291882595bc6fe740656b02680a22715d0333787a220b9d023ab634b950a34a20ae5420e0837e0c18829959dd263b365630548201346d04a3b18d1a3b2655f2d785f9956cc32955d0fa3f565531c68755074c1e20748d3d953c3360df41df1ec81de239654b0e69795951c39e50a65430cb83020de653f3b5875594ec6121946537910877194cc302644652f3348e8994ad6f61749715949cc320418f5644c65233918a123b15ceb1698ba673a9011947e3261a29051946c8d62606517055a51302281a5943c5fe1a8650b0e883a655a65073318e89940c2ce7e1638b0c1a38993fc71a1b4875593ec1e20df64d72b5a4d593bcefa93b5ce738b9ce593dc2f60bc979993cc722078838193be3e68c6a4eb27e89fe41864e71d5872634d63e729f8a7a1caa3e6938c72a3b155c32bd8af2570648b2b5a489937ca4e25a8b2d8eecaf21e8a3b9936d0a227b5ce73a1873e73964d72578b29934ca4e2598b2d933c7a28864fb70708fb60da64cb3699f99931c6f25a2503726c903618d64c389b8f6592fd0362d164bb27fa31992dccc613562eb009a2e992cc02a01282e192bccc6131480720187ea28864ab3018c02288647f2aa89b1863cbba91f60570f083e1445e056863911685e618f184861a80b6057815a18e87a4cc33308b19929cb0a2c18739926d6d29269929928c76e26b5197465846165dd76e0e69975927cd92882649b0e5954d925c1461398451924c9422ca618f182a18d923c71646dc4661a950d71d3a3193f2cfca46d50374359035922c95a2ca4b471ad8b45921d0521bb82f617490cf37590ce46a62a70bd9d6f17486ee375a32675b8651467e2a64034ea33d08ca539bcd0e3b3469738786fa39b86963a84cc346791050bacae633088950b7c2ea00b82dd920ca5631588151e0c78232e889591fcbb63a0647b1caa2dd91dce1e2f74fb73ed88c191cc0ce8da646f1d98aa191acd0a23864671c98d2a3b364632ff9049917ca1e0e1645b4128ec1915cbc6914cc762e16263389a261913c57234d644b1508d35911e2821dc64434248fd5345cd1e3458b8590fcbca1e5643b1ee8a2190dc2ce7e2643306ea39d90bcaba88e90ae26a642b38990e9909cda60b386be7e164230bf9d3a37590e246a641f2f4878d466c66e4179199) (ReplayFast.packedGroup 6 0x4d88520606947003a439a50cdd6195693f2bc8aae9044e7f2b88e2e39f680ba02974d230c9922668dcd22fc8c222f89e2298675f079a75e29d8a7e2398a672868375082ca66297820a0da60c71bf83fa831693b3918ec1a4dc02e00985fe2db841da4cc0662e38852a4bc7d21dc692b0518451a49c68634f69232b88dc6419639725ca395a47ca523baa319a30cc523119049a07c04201381f91e2cdca292878945dca5645d67b31b58efd91fca2a91f64a328ba4a18cfc2629ec4c97325a81d423c5521a1908e8cf84718bbe3068bb5d0323e9d0195bcdd695b657b0c0a579908caf690848ab23e88a93cce8c23cc4e6f3778eee39b691b3648dcda45cc461ea8815a44ccba361690f3058d3594bc4ce8c084c1673ce3a3c1a52d53bd4ee03d99cda42c46616b84cda41ce1e39c4eff38e8efd267c99e26685fd6bfdb023b69afda40ca4a40867db24fa7d9a0dcc4e3108b8591bc99691b4d6b35aa835a3fc83623a68fb20d892e22855bf07095bd906c836249a41972acb868919ca9a3dc7ae45768f33368581a00caaea0068ef40b8fdd427d0ba42787dda3ac2c626c68cb05ca8c9a39c03201582d5379cde63b168e32f2a2fda37c55e09884c1a36e2ba0ff68d741e8fed8b9c9c68b98ffda34d0fe45468cf16b8289a32c28a0a781aa23d88b91a0cda21a068c710ca6bda30c3d20f38699a2fca7a3b168bb33285c613547df1e888fa1f74b4f036841d2afcabe2d368572afa855a2dc0c601768b3258829da2bc2f20bf96f5a2ad8d6626876e62c489b57295aa1db95b507cc1f2226622b29da229a29da8206e9525a28c962227689f8a28ca5a26c9620a5689743b9059a24d88e23e98b9a23c0da07e649395a81a5285e492342894229d8a7a2388a163b0640723ea405a22e2ca9a64b2324a8b21a21cce2a20d07a3f5687f40c8635a1ec96e361687744f97e11e3cbca1e368731e9893e9ed63531e8a351a1bca4e24d8b1da1acd1223a6867325883da18c90288e6507868885278d6433245882e90c468329086813c2cf0a9416823290a56aa08685f3d88f4d924cef2924685b3bc9d15a15c2ca2d3685320b90e5a13c93e88b49db20b90b243a89da468684b32f8bd61326847027a7f5466d19a8986843003841d2dacb562da67972dc87622de87669e5683f054a83b03181f939bc72639b567359c80fa51463f702ba3f5a0dcd4e3b0683320b87a2a0bd0e243c682b02983f1a09c41210580e2003682329086828b9a31da07c16e11c681b0f183ce1305c131fc9c11a05c48295f4b6b2da8cd5a04c0fe756680f0318119a02d7721db9735a01cbd2028a2fd2ddcb5e2dd8cd590acafa90a680320b88fe33789d23aa67ff23fa59d9fecb560fc67f72f583f19fcc46615f67ef1c787559fac71e88967e71b8875532cccb22e167e33798ecd9f7c5ba1d563cb1c7a3c98fcc8228fc881d9f6c7a607567d723a88f21e989899f4c91256967cf1c9a2dd9f2c02600a81f99f1c7622658a21622e7be23f98899f0c192065805d9efc8fa24498bd9eee13285189a67d067b7209881a2efa2fd9ecc0c602281219ebd1a675a866d439c98e2ae90e52ced2964a6805d1f6d27e49e805d043cb3a1f6410b0428002043642b0caa4294b4d2ce4b4805d4bcd2f24bd805d92ec37e0e08a7e92e63ab24fa3a99d7c9462c889f627f88e69d6ca9a0dd64a32aea4a1739c43698e4ee33b89ce58d4ca2e8d451772ed9175948c736948648f1b4a48d975caaa9d76577305a5d58f7ca328f743e30ee83e1108c07a108631f290a75937ac8ee23a87b295d4de737a8de64128fde3b248db264a31d22dc9061e888b5059caa205988d99eac3362c28e3a2b98aa1987c82e98767a73c4a5b1877ca3a28c940186cc9622264b4f3698b4e26c5e4786ca1de2149e458d1c75e1d9a34507ac7662de87622dc894607a88e59e8cf1e9e7ca522b5a3199e6ce2a38793c507ac1ea34c88e19e5cd3223c67932a78e897f2ccde4d45d2b74a91f20e591c574ac38a0e391bd741d2460e292a944fdcda74a913e7f2843e741678f197a76f9dba78b0e6839247c42eb25882e99e1d23e980c3a24a8468f1a38aa191ae60213153e324b82e94f4c8f692082ea4f3d3ce23f89124f453cf4f889064f342eb1d787660ba607b2529fe71d9876291a5d2b7369d2a7f9842a81e64831d78762920678329289c59dfc3a647e677b4aea7770e992559dcc2ca0b092994bad2ea9dbd23e0e292a19dac7161d5483b7cf9ee61099f09075c1d620e88e59d9cee68ff67639868cd631e8ec19d7ca2a2c6675b2b489c59d5c7328f24c872ff8c862e15c837039c491b3c0a22f286cd718cd0633e8b8570adc2a72089a67186753009802a08353574d5935a2e1674f50b83aa57a65470e4839a951674b0f483ce1aa67473678b8598dc0be98d51370ef91359d0c0ce046673f9558c2d9cec8b25d6673730284159cccf563f4672f3dd81cd2a1ca862a091b5703dc0e10f9c319cad85261c86ee)) (q (ReplayFast.packedGroup 6 0x1c885b615e697f1bfa97daafc32638a86b29eb6abb28e8cc1aadc71a9534ef33758ef24146ab31bfa801aabc4aa27f99113bccfca8834a173bc8a15883c2f68836aab1b1a655aa9c936a906aa33c7a4dd8e4c9428e45aef1f780ea6bb626b2b08a3e89a9859aa7ce1eaa6cdd61bf9d01aa5c2161f769478bea945043ca2e1db88fa1e8810daa4e3260b3905621ba4a1aa3c80e262468b3758e2a8c9868a3ab6a670bfaa65915cd869158d81aa2c2f64586a8789c83e1a4bc06ea4b6913313a9119f1c046016830a9f164bf369a4bd918cdde59ca4623b16a8329ea91da9fcd56a846a7b81b9ea6142a0e122ac76e22a6a772c1a6eea09aa732a3a3fda94c3faa946a570feaa55a9bc56e9bb63a702a8791573e60e3718ae296fa3a51a8ce3a1c683361b586a61a899121d5a3825736a6b95085f68246a67174832a1ad9d759dac6d69da5d7375c8649a98c3820df8a1e2a7a4e1a97c4169ba84122dc802620a6a57174aa531b9a0919dac5ba9da68cb0e894519a1c2ee93c4667199831975ec5d275e66833379b1992fc2ca92fa3dd971cdba3f764430b29b19704c87e704630b2efa3e973fc54273f5b572f9843a30ca6823ec4f872fc88b20738ce641e8f856d4d0f633940cb03281196d1c42e2f980be9a15b3f1508419327cd4a3274db32f9a25d363c09690f408326980820a98d8e1878db16cdcda20ac47772ec87766c9e4420f85b1ba97a4a16c3c3a25b25aef1e8882ea32a239690cdde8c24a632aa8ab26bb48b70ab8cde44190b23ee8a6222d585b0b189ad5bcd56e971865e6d1556f5bc985aa948c022b59b2629f8a7a61696f2a959b3e0b1898e6d48ace55baa626d58af63878f1e937aa126c689469289b36431882e42c90ea90183263379b0e9239a41a98d85a5bc82c655b8eea8ffa4dea848cda6c689469289b36a97d0c642ca405a95cb3ea956a5b078a34a95a917a0a26a5761696f2a94c3a66d16a4f0cd8aa1a3acac2a3a6a4b022811ea91c03a069556f61696f20e8956da90ca523c78b2da8fccde3ab68632b28176a186a3b3778eea8f46a371a686a60cec33a45a6a3334daa2f2d58bfe3738e152becaae23f8af9a8ac6f63378e2a3ab48272958825a89c87e9656a232358d39a87cbd6a0a68bf377a8bea47692f2e5a92da70cbf231b850ea704a0f8b8a2663ec8b421b04a0328389f62868a0292a87ee3166a1b83fa0ae1429ec1897e25e1016a172ed8cd5a84ca522cb6a0f879a10a143a0bda82ceda526620b267a20a3668aa1a81c1ee157a541a80c0da1558411a7fc0420138201a7ee28206269f7089821a72769f31f4a659a7bc136086a37d9c2c852996637f2e9a70972ddcb608e9d8d300cf1e8df479b300a4aa8938a4a1e669eba09a0bda79d9160e296a1573c4821d48e81572c71e8b7440b01a840a1b1a205571c08e559c26ea0355432e9a645546c4f6339548b42c8fba46889e23a74b232b58b21514d48a51454bf02382e5522d5c6550948a2948f1e5608662573865e8c695ca29e8a7e1afa9e652f871a55994520b782c256086d29239f721bf9519a79e9e65224fb71e88fb59f7c7229f769e70e29451a75cf2292255c757183a65225583514a9d65599452550958252283a68a995c693b95cd9ebc5d29eb9051a78c73e1d3874a85566231d0a19d2beccde20b89d2988420b2be87a2070820a74069df17b8e3e9d9519b38985d21ad9199a76ce3a1b68e89a75d4be0e29489a4fc8fe967a93e44169d316590128b2a6a13e8cfa21b056733778ecd567c556302a2f553bd67253b80fe03c959d59cd6725c966b731aa6b585dc8461f28771248c8b2248600b27f86217fdcc6a1175ee7332889d188c01610780e2288461318b9101183c60e184834a0d39df21099e15183c60e76783527ba460f18383527d084267c3460f7698426768460b183862218686261829f69184c34a0d39dcd183c612183a02a1879ff5183c60e18aa009184dee67ba86127bf461b1889f5e1869f85188c62e188861685d69cf00e802a04669cb20481290f9cbae18b807e0f9673301ba73204169c70518daa0738f824004fef3fb9006a70c4060048459a6fca9e0e169bb25a8a4e2c769b73b59051a6cc5d275d69af031a5610cbc32e0dd675f251a75d8fce99e8fc8989803e9aea6c9f02183a00da6cc6221829f6da6be02e7e2861685e69ab75687d286d69a71ea8821a68cbd28fa699f2958a52262699b00aa999940cda6940699b058a52da65c2fe75b69930e498fd4b4d2d20e487d9823c73e82367339cc83e1a63d2aa0e492eda62e2920fc8bc220869870588471a60e302133697f810874a867697b0fea0cda5dc1e660a61f73bb8dde4186043855a0ce10d8432109a1f6759a042a5cc092a5bcbc20fc696b0fe99b5a59cd9217e696302d80660858105917cb8e2f9a6b1059c166917695f9e392ed22fd0b23ee88bda56cefa96c47b323888ea1ec81f9a55e7823736953110a645a53c0be13c8405a52c0ce0494183) (ReplayFast.packedGroup 6 0x48091be48291fa93c82ee47c921a75b92114c0c86e9db52033a482e22de8b721368d424c08cde136865a2df805a2dc8046181921a10692024e3a099480c3fa480538f174921147ec86e9db91f94c0c2e221b93020bda5ae4e5530300d805a01480464c093960e987d94c0c6f6375aa2a46a904688391624c0537b478934746f930f0e991c54bcceee59c50f343c92a22b38ac24fd52d300d805a01480464b450f32ac93dd21bca520b8803601680520119cae3c7930e7349d0621b92e22ceaa4293b84aa23d9aee5028c024e38a7e0e89452937a4fa4f5a56e4d1486f7348aba26382e272b9d0620b8f1e2948af200d805a014804612aaa124de925e4bc83260b18e2643c886e0e8a4a2473896a4b6537b0b89cae3c7aa1223d8a5212a9cd27418036016875e014804693b9aee4de87da4ae86ee4aaa3966a491c6047928a1db80f695b8632757537b29484aa93b9aee2ae898e20b8af20c982c643c886e9289d2e507a3de4de5d2f8e59a920e891d9741c82e4c38a522bc923647c91fa2638aba0c9a4ee12a9aee495921a29a86ee417869e4845cd3734a7a248a5cd3734a7a24a383a24775cd3294914a8e593e572bda7e74a5c9b8e59451216cac6263876e28ba42a42990c62168e5a26a5aef38a8e265095aab23da48249153df2ad8aaa4fc509f1db8a326c6a4060c4909d4f4c2e224188f64f4a4824f75aa71749f5d6a4c9669205a6b03c9d594fec96e92053f71d7941698394014fcc75e00d805a01480462cea60e4ac538726180094dac0f622e530f1d7803601682d68c7529338e922f2c2833691b42e34e1936a69a93f200d8b7e0168b722d8804648b82e20b28a324a493fa3738da68f790da3d1930e10783f28fb9f2a10a9efd4a4d22e19792924fd5a7f8e59d0569cceda9475a6b2cf93f648b92930e99291699c19a045c1160a75a633188ba6328a2729955a5729fa79133bce3a6954ceb33a8b4233b5a578958e89694cad62c74cb332f8cb1693c53e8bd5a472b68b1d68ed07a4014f873188f8568dca523ba8e15664cbd6a46569b31aa6253bcc3ae514463303786321c88ef2548551701e81893bcd6a60e8980d037c0de1c68722664968e18c871a1c880de5428ef23c8a4d269380fa96c9a569229a5268d82f6545866728b866692855170b197f5037cef20378357250aa41037cef20378a7e30040df3bc8f2293486321c8873e96ca48a1ca80de0dd89fe0bb84aa0b7835542fe96e3cbe7f638543570d5812a3cb968a5ab95f275b96853cbcf2e28c90be69895161ad96970b29ccd5a4dd1e570c23272e55175fb83a25a140df3bc80de289c8f6a9040df0dc8ef23c8a4d218c87221cf8742922872a2c280de0d3c152a6640df06a8202037a5b2009812a8ba81a60d5834e28990be54583a25a496965a788ba5a655175fe97fe60188ba600462b5fe97fe1db98050d3e31a29c8a2237c834d0d5d99653b943628c90bd0d3c34e570862a7559d2e0d59515570dcce7328352545462b18a9d1e0d29517091946d18ac35618a97ed0d3dcae7289c9a18a834e5fb48bb1e8876e20b87de8c888b9544c7a293687dd42fd50654a946e50d9452543951257095160bd8e2a37583262638ac2a0c4f2f68e8f2e42f9805665da4659580f66655a6360483a25aa5a4703c80fa5a4556f68faada6a74ef33bc956e1c895f21c8863255b9a2b0eb946d573cda640d556f18c87220e983aa50d4ef31c896a21c687226969a3e68b872aab49a9d18cc71a1c8872a18c95ce3bc9a3e696aad66a74ef33bc8e5257387221caa75e55b82f68e59aa669f8af63758b3e3c79a8a603a4de935898e28c82c66999a72933a4a155be39655b585b2bc89ed42fe2a668a4f2f2cf9a913bcc6321c8872a3bc9a9e6aa9cd26a94ef357386321c687223bc9a3eab59a5927bc8fa1e8898e2ae876e3cb90de27b90aa42590be6bb4ef33bc8ed62bd95ce1c8a75e96ca4de935865e6919a826a39a6a69d82f6375898e28c8aba1e8876e3cb8c3a61698113bcc6321c687223bc9a5a1979a613bcd5ce18c87221b88ef28e5865e6a84ef368f8ef268b55cf1c886325a8a3965a946331c687221ca86e296d863257395f21ca87221c6a5b61b8863257398161ca87221c6a5b61b8863257397ee96d86323b686e21ca87221c6aaf2573c3a65a396ae5a18edaaaf463396d871a1c8872a1b8aaee5a396ae5aa9686174aaf68c986b2aaf90563b5903241196a61cf85ca5a1920648295ce0b7969e595864a0b386327d06af71c895f2abbc7220e997ee1ca87220e998161c8871a96daaee0e986e2abccef25fd6aef0e9aaed573ca4a5736aef1cf8ed6abba5b61c687221ca86e25fb981260597f63758e2a883980e41191aa3ab8cda3318e823808d79abbc722172980dabad68e0e997f596dc72296d6ae7415886e26c6ae33328d7d957e55e0fc6adf0c9a32620ba895ab6d6a2ab5da2eab4e2a66026acf73884327ef6acb28a8cc1ab1df8a0c49d59ab0c3ce0f281e2)))) (q (q (q (ReplayFast.packedGroup 6 0x5f183fa60645b71c681e6953436328a8bdd0bac4da105aa510b9c5b61d542db2b68e3a1b68f09043d0de0bb8379037c75e00d8b7e0168b6204380de0b6925e0baa9d66a492de4b6865e4bd8b3e4b8876e4b282e63738da60b39f9d0d1e40642d90aa2b2882e2bc876e6c690e60d1885d0bac2da04392ed0b8c5fe89542db74a9a7e037c0de04392e9047d256488937a491410f0ba836204391e604392aa0e89245043da92a7586060b880360168052011aa422cf88f604391c64a1928e4a28b3aaad8a2e06a936a47c410f2cf8036a759a920d786060b8805a011810e4eb93aa4ec8a2e488811e0b6886d043cc022a9aa4223d8b3e29484aa3c59a92a7582e22df8b622848dce3858c2622f922a489924e48d9212369810d22fc8be0b082c64db48bf0e891de476a35251443630ba80de48fa60247842eb03786060b88b7a2dc80460ba93ba0cd871a198a4fa50693964d38d421068cde83193150bac2ea8e5a4ee50842eb294914a8e586060b88b7a2dc8e9234b93e68e582ea8db93bd0bae3962899fca4d493be197a396aa8939a1d786fe4f6a56e3868e1e48b8ad21c694061dba1ed037d1be0d880de0ba88be508a36e3b448bf4dea7790bac60600d80464f292221ca8eee59caa6207481e241f93064cea5864fe85ca4ea812673c40df0ba91be0d88a5a22f82e218189ee3a488fe1d780362de805a2dc80de274a79a9838f064ec936627893aa4fe92860b98d2e4f540df2c289962dc8cda33793be4ce80de17281e293c858a297ca1e80249ef2bc875e3b693be4f193fa172a60e4ea93b24d98a362788cde3a5933a9a189ed278db1a0b3928522fce920ba91be0d88a5a0b888be3b589e229786a24e849e33b68ed60cd8cde93e89e1297ceda2de8b723b58e92011a36e350841a278871a1a8a0c64ca49e31a8935922fcafa3758ab222f88fe2ab8af24388a3a0bd8b1a330910629790de1e8a36e27850e32ac88be43c8a361e888fe2ab8af22c68cc2441910e29790b298790e206a82ee8ec872e48250f349193fa4894afb22fa36e4cd4ab31b888be23f8aae8dba54e48281aa28e8b1a44190b298789e343c933d22fc8fe33789e2a0086e21bfa54e06a88be441a7fe28e9219278c8fe2ab89d62788b1a44491a1296c6060b893ae2aca36e4e08ed24d093ee33786fe3758afa2968eaa46c8ff22c68a3a48a4afb3b58eda1a893e92acd3ce4fe93e5296cb0e2a98a5a2ac92922be4363a6393de0b886060ba91be4fe93ce4b583924a183923a792ba4fe83924a2928e28d87a20e48af29e393a64be910642ca61e0d892d23ee8dd63c08a5e43752fb28da59e46b93e94b5d3fa18182e233692d69e292de4b68aae90190b244182ae3b58b7a2dc866235092fa9da8eda4bd52d74b583924a14e9f3778ee6a4e49d32ab882e274948a3a791062758b194d1ca5620851bf46f93450bad1be0ba934546fc3ae46f51fb3c6a7dd0bac6060ba928618182ea0e9922143cd3fa4d442eb19882ea2c382e200d805a014804643c938e4fd91fa4ae87da1c08dd65008e1e4e154039e392b14fdc3924e3d38e4f7e77e49753d70b39fb14f4cade9e042eb3b593d20ba8dde9d542eb4e3a98e0ba93a69dd8eda0e492f54f4d38e1988b7a2dc8d424f494224be82ea0e493a54f4ceda4f482eaa5753d3014804608382e22de8b7e2dc8b624bd935650781c233789624f49ed94e3c2e21d98b7a2658b729eaa36e3b48d424e393a60e9924e3b692554e9d2b23b692b94e8d3a23b693a54e3e36e1d989969ea938e4f583a648653d71d989969eaa36e4e3a7764f583a648253d73758b0e43c86fe33788b60e992261c69aaa255a1f14e3cb0e43c8036016805201192b247e92ba1f6926a3758e1e1bf9387aae91f13b4cdde4dea5863b4537b3778ee68f4530f1d787662b7a1b1271cae21d7803601682d627151eb0ea945121bcf2296c886e00d8052069875e016804647a928a2ce91c61db88fa03d9ca608688b947acf2296c875e0e891ce476958293b876e42782c647a9fa23378e9a0379f8d2bed4164fa8afa509486f1d7876621b5303258819e7b9486f2b5895a332889520ece6e4e1457315c8201181c86e181a786181883a46fc3aa47c483b0eb860721b91be181925650683a64ae4607181883a49d520300d805a0b5920120ec606484886e18183a64dd460721b937a43c865a00d8b7e01686060b592024c0a772877883a4e594024a885d21ac90367d7873e369a2de5055303016865a2df860600d82d64808b7a0148b72011921a48d91f217482ce4918e6e1728472106920a7cf9f321379f0920ec05a00d82d6480886e4dea7720e9805a1968b7e18180360148b722d880461f685d210792620fc85be20e52033778eee2c1875e29289c629ea4e29f151fb241928a4fe92a946fd20247ea5ae46f520346f91fa4c092024c386ee37582f638a938e3c683a6497926a93ea7de0c786ae75d85d249d538f0e992a947ed1be21b92a24e5a2a64dd51bf) (ReplayFast.packedGroup 6 0x7719dca0c59d850f9c0720d283be6069e7618f9e6d0ccc30e04e86d2006847a12584920cc43db66d97c60e996590ccc73e01f81d20f3835e950837e0e08a7e0cc89fe34f85f613683da0f9840e7869e1218f86165ac936260683120b1882a727917a6ac440f1098232164901289ba2ca100e2062cca94d0f9dd8e7669d92109863e18599b10f6c07e0d283be0f684260918592404a26e550a4ca1859eb10f6deaa1b69ea10efc21a04d80be05e81c60edcf763d7430f04e86d200681d211e84961b78486124830e7ee9dea81f9e8601f834aa7b873e185a54217da0690c3c1d20c39dc2799824601ca6fe8a1901a1cf9fc213e859d0c3c07e074873e950837e0cc8d3e17d84da0c3861677b9e8a091a6fe8a1901a167430f0e089fe0df8a7e1d390d6a98830e0ec834a77f9d8a44082323f184ad0ecd83a60c8eda60f430f01fa0da7829e9a0d2a9ed04ec01a11e84961b48486124830e7c1813a7b7430f1cf83be074835e950837e0cc8d3e17d84da0c39da67b89f527979f467cf80762e9821a04d80be18f81c63de8f7e89ba2ca41c83ea103870a1758b4a008430f0c39d9e796824604d80be0718f76402859d0c3c4260c39db276a9d820c5c63e08c80bea3685910c3c4260918076164901289ba2065508b320f941d3159a69104ec4967c88ba61249da201d8246006847a1b486de0f3874e1cf9f2e8b3844210f9f1e731813a0c383160748e5a3809f29074d5b66f381d235582950c5cbfe323889e355880e04a81d224caa6234b430f1d780968d2a80e20a413b210885297f9f15006c47a12586d212184920f3835e0f684020069f267b79da27c8824601d8ba61d3873e7cba5427c48e9a13f859e404900a89b906e0fa87121c385d217d9f09006c3ce12484861b4849611e83da100801a7f39fd2770873e0d28072091835e9509fc213f859e40390163d88fbe9bf886e06383b2799813221483127f19cd61d78096a2d401b1b484920069e020c3861618b9dee04e9e050c3c4921259dfe3188ba64408fd63f18f424038ca21cf9df613f85961109dfa1d38e027828e5a781401b11e84961b482460d2801a834830e51c83161ca863260f8502337a9767a54317834a0c213f8a250c3c61618ba096835813b89d873e950401b1cf847a12586d21d3a5422e9807e0d7801a18585f604e401b0d2824601f835ea7b910251ca37e5f18fce3f4801a10f8f923efa28660d82d20ed818e35f896e28a884e252982222e982904ec34a0919c368269c3a827a0923188e9a13f859e402900e405906e43d8f6243f8fbe1c38ce233a886e0638ca20ec8e262fa8bee20b813a215830e0c5a82d100dfba77aa07e7c1834a1d3873e9508402450a26e4408612185a08689da069100e082822a0723a68ba63188ca23298e5a214a08681da2762f4875e81a861660fa7e260d43db1cf84020f6847a12586de124a542176a1627889f560d2874e85a885e185862e849916a859485f60e97c6396842e8598e0285746db18f861660645db2fc84020f6847a12586d2124874e1769f467d69da67d485223a68c622e98ce2455915289b90fe5508ca610b842a21088527d39cca97f9f49176e5420d78bf217d85da1b68616606834a7879e267868c624408e9a148a8851b6cbf284aa1168488e9a1488c6221745db2fc83be1b69e1a0d285d91b6c63e1b69e11176e14e8458c622e98616440981e49c8fc21768b511b6cbf2148863e84aa1223a68c622e98ce2455915289b90fe5508ca610b842a21088528479d1a97fa119100c3da11e84961b484860d79fea7fb8c622fc873e9509fe2148874e7fc8e9a338915a41c871218f85f67f643db11e84961b4848612483da13b84f6100873e80e44031258492109873e793a1fa091a2c255043db18ca54222f83da1009e527ea82460d28a26185862e862916a880440310984020919d0a55044032e9842676e807e8cba2050f6c4269508bf28cb83da0f995421b69db218f85f676a43e71099f9676d824699185922eb90127eba2ca89d840218f9f650f6c42601f83e60f6a2061858ba627882461649012403a2ca3d8a69a004886d278de2e45a9e5522fc6320d789ee22f89e27bd9dda091834a28949e33188bf218c835e1d389e2091859e40290f63388a260d29eee3a69f01289d7ee51c81e216249ef7be9dde091859e01c82460d2a04e40390163d88fbe8cc818e0ed83b279f8842214884e2c38312811a04a73ba5fe1fd82721d38d7a26248bf2fc88be7bb9ef67678c62091859e40290f63388e9a1d39f0122fc8be80d9dda091874e167a0524028e9a41b871218f85f680148bf22f843610c8bf231889e20d2824601c859e404900e8b28f6221b818e0048842214840e17d89ee187863e80f8e0280c49ef737a00297f9ffd278cbf2774874e7798e9a338915a41c871218f85f677248bf2fc85961b69012403a2ca3d885f69a68002004886e774863e772486f0d28f25217c712338907a41d46db165a2ba1004607)) (q (ReplayFast.packedGroup 6 0x2d1ceee377a4661c9967229e935a2d1903a17aa91e633503b4d68a7aa47929d2d1cdae0d1a3de436903a0b28da64d6936229ea91e2d198554d8ce4629ea91e61d535b39b925b0e697b51e1c39a49645eb2928d220378dde38f8a9e29e8b063f885ea1e18ffd4d4c39a5eb4daf60d8dae5e5aa8260c927649ba5a24d3ce4638f8e6e17e8eee1ca96723f78e422a7a59a172837e93aa9866908196a12534393e849136bea8236b52ef0e5948d3efc39a5ee43473ef8e2e0d1961a391934238f85fa38b8e4661f985e17497e63bb967238b985e391987e2a78a7aa4798e212b839a5ee8f6293e907ea9498113efce2e0d1961a1ca97ba0e6aa826384eb31cf8cbb85ca11213a85024bb48972ef8bba3fd434722583a60d1889638baa822cac38a65f43470d18b29225c34638b88965938b2b1ca92f1225ce2eaa0a7211e0c39259343474d08e2e1e08e465c583465de8a9e38696f659f839259388961b996aa93e895f0ea945d225d7165bda52a0e4964e1a79056411864a0ea83fa517a4fa5aa434729e8e1a38b8cda3ac878293b964e0e38b2a96c8b2651788f625789465db97325d283465d7478338b8e460e987826e1a4ee0e299451e0c3a63ac8ebe4d08e3e38b8e462a78782aa084ae0e2997e93e8f626a685fa6d281d241f85d21b9a0eea9aa17e137827684547872d58a8e29ea5823fd803e0aa878690e47831e088f60e98eb238b8a7a2ca9bf91e0c8f60e993420b08eb23af8e2e29e8d0e34287826f79a8293b9d7e45999660818fbe0b786f2798478323d83a63ac8a7a1e0890a23e8b2a2d88eb238f8e2e2a58a7a50495d66f28fde1728cba3618bbe225478323d8b6233f83a63ac8e3e3908e2e4d394126ec8782a0d890257585ca32ca8794d3e4ee0e2934d1e0cb6238f8e2e2a58a7a5049bca1e09bb14d3ce2e29e997ea169d7e654890a53247831e08fdd4d0ce2e60e934264aa4ee5b483a66bd534338b983a0e296d14cfc0be2f984f2897533b47f8e3e17b96794cdd9be17499c14b7d2de82b405b01680361d782d69e0532b0e997094c1d07e82f52fb8a48bd6a5552f781b852685052ef7aba98683a52eb0b29f714b8dd1e10ea1394b7c4467ef52db828a12e109843610ca012864a97274f52d724a88368efa3754b4c2de90d52cb08f818d4b0c5021665293a27818d4a2e2f216652733808e8549ac2460635257318885232949970f3899a2659255497dc2e1109c65495cc828c4524f156a6d9482c436482524700e8d3d48bc07601c9c2148acb8e329456b15aa6e9489cc1615b8419488c4ea9aa521b024a981482cbe6a5351e7025a8e1478cb9a10b8be630c51df13c8591476cd5694651d72ed8d6231651bf13da8c5456cbfe45651a32c59bf9456c99a2658bb691451570898105454cd5231d8d35444c0b608a8105103c4f210341f32a2899229c81f21e4492308b89213e1c2223e149232118921443cbf29a8a8d63394b5b2d58b5a34c51032479b9943cc04601481f9439ca2e7584e6734c83d639950e30f8870a86a50c31a381d141dcc6e143907542dcc6e143813e41de6be8aa84591a3c6921a3507301982420414f8702f8f85248cf261f2a27e43089213e1c52604d8f85405c7c621b4fbfa2981b656f4fab037935241c8fbe4d3894a3ea4fbf40590724d380de1d9876223981e63ef507303783564d45017475920a0e892693efd2c20e492693ead1d60ea926915cc15209a88d603685713dfcd5e9464f7b146a9c521bc08621b4bab2559a65020cbaa020468b1bb86893d8c72aa98477702187753c9cba285d4ab32b98ab11decbb21de4f173779a353baceeaa2f4f0b09aaa253b4c262a0f4d8b28ca8e9327c092a524bef158a9252dfcf06a484b7b9e580dd07ac1ea0374b73024a7f505bc16ea19478b2b787892d8dfe60374b5381e80dd2d2e3460374b3b4f880dd2c6c0de8bb4afb09ba8dd276caf22764ab31b599cd2abcb0e6224a5b067a8b9289cad2a08477b021877927be9720a749e3929841a038a2f926fc9523c68fa922fd6d60b1983d108cb9621484223528cad21bcbb294d83e1217c0ce73f485718c87391c3c0a21b3889295ca43d1c2cba688146db13981469bd44af12b83ae0e898e1184d45258383aa5d945db17695d25dd83a263745db0d7945a0ea96150d7c3ae0d745d763a97820e99bf913fd8126a683a65aa44af57583a652544970c59431124c496551849250e44971259b0e60c449796a84930eb83a651c448710b8426856447b5b896065c0a51e5d343e72e9a6550efcba232787790d7d5d20e994910ccc3a25f8430f0c3831736283a20eb97dd0c3c9be50c413b53f94f23b694f9006c3ce1b4801a074813a0c383320c58d3e00a80521cf88290c5c47a12586d21b78486124835e136872295085f60c583be7749dc67769dca18f8436775874e7798e02778861e3969ab90efc0720d283e60ef9e6a79b84361879e7a3809e810c5c5f60c580720d283be79d9e6e18f97c90c5ddd2) (ReplayFast.packedGroup 6 0xf483262b38a7a1a082c22f485d21e19f6e3be93492f4c3c60f4938a4e48efa29090d6803478717486e67db8eb67d84683481921648e92321b9868246646770e9924119bc05a04782ea0d18e1a1e18bd219b83a65da83a636982ce91f90c65a996f24138fb519bcbd21e1811e0ba834629e86760e2866ea47976519bca7a19b8c025bb466f0b38da6386866d19dcbd20b787864b3805a0ba83460478ffeaa0867665ba4be64c46770b08e4638f85fa1ae83263908e2e2a78e1a1ca86761749b3a28ca8569428ed60dfa4ea37792f2079aa3119ddf627cf927a6ce9a3e8f784e2431904e19d527b1b9a4be6a14fff3918e3e17eaa8259196a25bb97661ca85d21b982ce7d84bd33ff8bd2016a95a5dd4fff2f4927a01682ea0e496492f4c2ea0e982ea1e1927a01683460478e1a29e8ffe368a91e0b086ba0c9935a174866e2f4535b0e2993149ec78601682ea0d1811e1ae8326386a4ee4d683a66a596f2174927a682535b1e1805a0ba834604786ba0c98e1a5a996f24d3c5d249e96791e1d2ce0ba811e1e1872a93b934e3bb92f29bb936a0e996865ac935a596536b68b9ab666d935b1b9a0414d3c78693b84923b587861ca92ce0168e3e3908e2e2a78a7a0de837e93a8a1e079aa764bc80de34da34a2ffaa2e45ea58a44f99b94bed2fa4db96294b9d35a59152cf16faa8201685d945fc3a6418c38a65e4fb71b9869d1edce3e3908fde959405b016a4ee1ca82ea0d1811e1ae8e6e4bc8d0a1ed8fb60c98a9e386837ea7f85ca41883a64b950634e4934a4b793113edc5c20168e6e1ca92f23bd8d0a0378e3e3f7a6ee29e8dde22582de4d38e4617e8a9e93a90620df87560069a420c18fb51edc05a1ca92f234280de93b87b6483917d1edc05a1ca92f234280de93b87b645fd34e1244fb7958a8491edc05a93b82ea193c3a64dc405b0ba8a7a1938e6e0ba834604786ba0c98e1a0168fb658b96264b79621016ca7a0168e6e0ba834604786ba0c98e1a0e287b6174a91e0e98bd3645927a64047b72928a7a3778ef62258a9639b8b523918e3e17e8e2e4b385ee3f7904a69092f21d098fe499aa76308913e1ea87b645f405b0168e4638f85fa0ba834604786ba29e82de1e1936a0b09f5e174838a2f4536b1ae936a590962e0b39aa54dac6ba3edce6e0c98e1a29e8392a4796ee5a892de59d47870ba8a7a193c64e58a8392a4796c9193c2ea0e28a7a4de405b19385c238f8ef604782ea29e8dde225805a2928fb64da87853edce6e38f8fb60e2873e4bc8fde4b9d20648585d28164fb73ed8e3e29e873e43592f24b98fdd3edce3e47d87873f78785193ce4638f85fa0ba83460478a9629e82de39b8b523ed864e4e0964258b96260b385d21b9938f1cf9f614e0cbd20e9a4be65b933b29490d52f4c3a6a479931193c38a39b86ba0c9933a19386ea931464f1708e4638f85fa3bd8e2e1938dce2e28cbe2f48bd635e8ebe4e096ea0b3838e7d19f927e39eee1109387021a2cd4e0c5d20e39ffa8459f62860807e110a2cd4cece3e38685ee4ce920648592df1749279193cf161cf864e4d44fb72a58e6e2d485c23bd832638f93824e1838a48396b25a185ee3ed8f164b74fb70bf920e38f8e2e29e8dce2d58cbe9158d7a23d8cda34296c23ed96baa1692dd4e1c6ea1bc9a214e0ca7a58a937b0e9a91e648536f0e999214b9c3a64b9536b48392c70e292c519adf9a7ce866a7da5367009a3cd4d8c38a4d6c3920e394554d4c3925d952fb0e292df0e496c949ec6e60fe9d7119bc6ba0c985d21ba866ea1f9055499ea1e4be51c34b79cf943cc2de3739f853acc02a8eb411f0ba8e460478eb26e083a65c44eb3391811e0baa4ee97a411f29ea91e04782ea39193b64ee970e0e2993e4d38dad225ca4a2254daf0e895852d4c7620378b5243c8d0a23c411f0ba8e463a483aa0e483a636b811e487934e5104daf391963132ec38a5c348972258dca385435f647838a5ad42eb391835e57f835e0ba96151e1c73e4bc42eb0d78786aa096120d195fa1748e4638f85fa1ad8e4239b95f20ba92f21ca95ea95185ca3ac42eb0d795fa1e18e6e57c85d23918e3e17e8ebe33f82ea57b478757d835f36b834638f8e460d787864d886b617e91c23af8e423918a7a1d0873ea47980a61585d232e51c33918e3e17e8dae0d787864d88eee29e9672a47980a61585d29bbaa525f7478739187864a092860eb839a51e979e4d398791e1cdae0d186b60d78eee38f8e423918a9e17e87861ca967249e85d292f93520eb837e41fa9864709266603934e51b52671b9a16e72faa69470d2a6499a05a17291c14d4d2024a6527b49e96f249f934e40ec3ae51d47871e1a4be0e697991e1c7861ad8eee38f8a8e2c193524808a4a0e697b65e4979a69085d23728fdea09978e4bc83fa8234e631748e613ffceee3778a8e29e8b064808a4a3ff8ff6385a58202aa8c222582aa1e68c592d1c3ae51e435f40e8a9e2d1a4fa93b8e6e0d7503b2d1a4ee39b98dd))) (q (q (ReplayFast.packedGroup 6 0x3c0a7b29709871409c20a3c0d9720e498d139ace6a5cf4ef30828ef139cc6fa0ca8e2a39c433b119871695f869a38e8f063a1833a88c4e6b6298e6a0e99bc1059ce460594e6b6f18e6a7264e731ada7ad39ad73e0e898a5059c3362c287368f481668894d9b05b868d33dce1e37582fe1c08f0246991aa307904639aa53a39c4bd36c987792e0cb4211643d30f383d21c586992d9d1d24c2891e4c44a9f12f921a0a44a672c285fe17d899e366aa4d20fcd02a3d464f024a3010dfc09ea5b428f756a02e111a1d5017c1e6252805e17289b9077c5e63a0405f25281e61938a9e28693522a593ce0178a9a077837e172829620d8a762878a0a27f804233da75e2c28a663c68c56385828e20f4a9f25281e64f3805e01083762a69026299c5ca049829926ec29a02282951f6e6ee005915d193c1e64f3894a172829a0a5808a01781de342864d077c1e625288ea4578a9a299405f079805e95ea75a077464f25281e617282960a6808a0b58cf63408d1216d85f625281e617282960a6808a08286ae9d7864e010926e1f692ae47b929e4ad92823b6a485193c9ba1938a9e48e921e4949a724854a9f2d98a9e4d7a2a64cc4b672d983a64ed4b670b08bd20e9939126ecb822d9924a4d5939e4df93c20b08bd120fd2262a8883e3448d0a45a894a4fe89ba11c8856172820a0a6808a01783c61318f1a351917a47f924a0e9941147fd1fe193c64e48351ff0f186bea86aa7a4f784424c483a647f517b0f1926e4ab929e4ad8eda80349bb9d2a7c10a3ceb20b782d620f89ba026917a25281e60a353fb0378b0291b420b17286de082a4ae3c38cc63a084ce065a7f54fde6ea9b582894fbc38a5f753eba9b87554f9c70e20753e302e8be694953df79c9fde1399fd54f6e1021409e9d4ecc6aa2a693b20cf53cf1d993b14f1d1be81744e34f1a0ce138a0654f1c4de13ba10d4d2c1ce3e09019238c7621d988e2037506b3808e81346e2a66604b1320991e620542db0b28665082d3c657282da3c385ca1b7a55208293424d2420b3318f0e4f186de11985ca9548e822c4894a4f3a4b609f82092c4ce02361420b1b78f0e33185ca4f1a5520b6820a4e28e823808d7a95d913d082d3c63c386de17287561a186e2331a9da2b88a72119846e0b6a7b29548e829b483ce3808df2381906a0b78d8635ea87a9f1a82625285e63048a220bb93ce92d827e44f8d1a4f5a00e3758b1208253d70e9839a5e3420b5959622599966e08296694f3c48a2dca7f69d482894f1c5ca4f150e72ae90e54f2c38a65b53c71b78f0e3318e820f38e0236d8dc235e8c8e4ea93be91a802a9fd53bf0f393aa34f4dbf2b88e3236f8e854ecc7624d480dd4ebc38a5b253ab34480de71853a32bca8514e6d39a7a4844a72c539b10d8432730538f13ca05d4e2d7de59d93830e2990141ad2fa41a537b58397ae0e698cd4dcd36e65b838a5d9536f0e98392590536b02482894d0e5fa0e493414d6e9e6602535325288e532eccba64f534b5df99820e298e54d0c39a58753370e9963120ac2ce0b0970907bc1ee20a52f3337909d4b3c3a253552c705a83754afc2ce0b097711b2cc7635186c949ed27a68986ee688527b1bd86fe6ab52430b196b5481d6aa646838a60451bb1bf96f143cc0c6a738201435c39e6684f8f1a68f8e1a94fff53d891a67a4ff763e965a0e297c50ccc5be17083313f8c5be17085d93b1cdde0168ec53edc31653d4f373cd8fb65884f373cd8fb650c4f370e58f353edcfb60e5838a51a4fb752783a25e34f370e395ed0ccd67a0cc94f53adcade2928ff5348e662640a6725e34d1ba6497c92c8c5caa2c4a9f2a7aaea6964a9f8e59a5d2a3ca522c84a074cd99b5059ca06059483b2958dde3b9a3711e1c56603188d609c86751a0cba201e877119dc162080466f2e68446881466b02e842a04145fb04f842a41d45eb36d8d9d132c26695844870f38bee9d143ef2928a210d1cade8dd40d70358f350c3ca5620642eb0378d363468d2d047e592756405b19b87262a78eb60df866e1c986763bb8dde91980de1a083460ba811e0168786aa092f217a82de3ad8a9e93e8e4638f85fa87d89fe9818d222a38b062978302286854e07481ee0fb84ca02881a2022898220695ba20e94ee36982ce19a9f1a7bc830e2ee84853adc66e1c986763bb8dde91992f217a82deaa0878601682ea0d1811e1ae8e3e3918a7a17e8eb65bc85d27d89f5e1ba93825924eb70b082ce386d352590478729ea91e0ba866e2a793424be468338f8e423f8a56519dc67648386820ba467719b82ea2a786760e9839247da4fa0ea91b919dc346047805a19d8a7a2928eee8c6940d19dca7aa47939248ea4be4ff466f19b82ea19d920e1a0c64e483a4ee4b1467719ba8e60f38b660f4805a0ba834604786ba38f8e2e19d86822688da60b38dce43c873e19a46831ae86823b5878648ea95a48c47870f482c21e18bd24e2a5b24e44bd317486e64e39f5d1e1d34a0e2a4ee4af4683) (ReplayFast.packedGroup 6 0x6e041d7075805d502da766ca83fa67b540769b9b220fe99e5500c8e60374e3738d89ca3718a4a264a582a3982aa8ce90ca92a8e154ffc3ca0f38579255c956a4548bb28b88fa22e4af32bca4110cbc32e01750af3788dda32c49af28b876e0b3a23a42b89ad4feca2e91d53df551956a94795854f2c2ce0b196cd4b5cad64b551b788aa86d1cbc3361cb91b522fc2ce22f53c338a8326414a51e4699ada4e89ae54e7e51e6bd537f4e891a54decbbe31653732ed9c154ccc7a223e90b28ab532b031867540adea640aa0e11cdc73688952f74bd9ea53b2cece3b28a1ea6f530b0d29f414b1cd3e07492c54a6c4c64a5c37e133524b131a8461334b531d98b5145ec806a5150bb412a3fd18dc2ce36986352a4ca920dd5027a5a9ab53bdca563854b231f593e1184c426806419b0668e6a1848b22409a4ee6368ef63c8a34e62390ba0cdaaae64498d661489fe387a31a2cb8a7a25098baaa6a48e60150bb2c886123bd90ba0d598b942ec19a39a8b2218490263bda34e623a4ee636987238a90ba601aa9a61450bb2c8987218490263bda34e6238f2293b98da583819a39a872207da4ba62ea89206a882e8e790ba41198529ca982e375a20d2a6ca962a6a48d409cb225eb917a184a3963bdd8d22c8c6120668e6a2c88ef63c8924a409a4ee0cd871aaab97720dea34e5db96ea38789fe5c9a31a2cb8a7a2509752aa6a48e5a7524ba328ef68e5861148cc7aa3504c4f32f8c4e3615217009aa453bdcef648594513bdcb221848ef63c7871a88489feaad8b2e09da4fd47ac9362cb516b251aa1107dc72207da4b92c8cb2219786112c8c61245a90262c8976e6dfa4ee4cc8ed60668e6a3008a7ea329b4293b9bf69d7a4de93e9bda6ebaa9a6a34b23184902645a819a39a91ea48c8b225c25233184a34e93b819a39a8e2648c97725c98c020d58a7e5d496eaaa686320de82ee75b96c548ccb2218451eb5da9b7aa328e2693b8c0229f8ed69d7a4de93e91ea6fc4ef73bd976945ac61245a92328e5924a184a396a329295492e8ca5c25233184902645aa4ee2c8977145ad76a18490260669bee39a916aa328e1e3008a7e3c7a75e937a4fa47ad6f26f59baaaa69a8945ae4ee6fc50271849026590976a8e59179409c6122c88ef70e299713bccdde386e6069d84b238e5a8c9184c612633960e3bc86126338b226358e1a3b69231386c6120668aea58398ce2c890263868ef66369852375871a0cd819a39a83ae953945293e81e6601aab262e502718498d1386d37a184cb2238690265d9976a18486624c250270e993caa328b224098e1a3b585ca93f50273868ed62c890261a89249409dbe21989299386d16a2c8865a4ca90265d9819a39a8e1a47a96e9386d32a386536f375aab14d7e7d6260532b2c8916a49292533c186a1492d36e4f2516b0668e6a2c88aea4dc916a5d996ea5da8ef65dc91eb37591ea5a7aab25d483aa16d945147ac33693e91e945ac3a645a4ef73bd816545acb225d99be66ce924a6a186626fa86fe375916a8e1524b2c893725d9833693ea8c92c8cb22633960e49298d63bccef2634524b2c898ce5839872492935e634524b4de8b232c8932a2c89252492937e18497694dfd30a4c0936d492cb224db930249252530e98b21379ca762a58e852c8db765d99b3a2c88ed60e2996e6baa2a64949be92c8d37e5d9419b9e8939e210819a6339766379a8ca3b58b214e7c8420669be1485c3a25da4de79e88de545ad1aa411aa8a67f4de7210819a5d998ce4e79b76379871a6ce82de6ba82c21b4866245a9bea6f986be7dc86fe0e89a868db9451379c84206692151edc7b6379539f9e8939d45ed17a514539f210819a5d998ce4dfd37e3bb838a494996d4dfdaea5d99bea9219b39485d7664f298cd45ec3960e3960d066c19a48591794c0c72a48d517b634960e4c098d645e935f3c6925261498da3b6a48660b53033bc960d2c8c5ca0678b222588cca4c0a60a3614f8b8ce8f894d5c72648d53531c887554ccce2a3899bf5184c20a184521748583a65da529b6fc8eda6fb524b4a69249485c19a48591e94c2d76e3b697714abc5c21b78755492c3a65dc52173c69216492929b0e992975baa51e5b152174858f1a492c3a64db92525dc52170828eda485523b016a76548dceee3b14a5b4c0a29229651ff23c80dd3c0c952a44419b39a8f0247f98724a5929a2c3937a0eb871a514a34a06698d148cc662636419b06689622c88cca8f051ff0e98f0339a8f02583970a5ba91fe198977147fd70a5da8dd62ad923648c936e0ea83361c694528d2a4fa17285b65a78baa5d488b65c9517b2c3937945ac6d61c68e3a2b98f0645e90653c0cf0245a923a49291fd494c72a3b1524b3b5a5225dc83a6636523b3b698d6485c3a65db516b45a8f023b58ae63bc9b7a38e90661b5871a45ecdb63cc4f033c0917a4d051ff4ca987145ec66261c993a0e29709409d77257297093c0ceda65d90263c0516b5daa7b25c24f03)) (q (ReplayFast.packedGroup 6 0x1b4982d0b8cf1e0e382e206692d291d8da61b489d628b86965bfa4de51042e350ea3965b341f75b5801a3c78a525e2838e5188b3e452a4de06682de4afa80a3699fb69079fa104bc2ce928401b07d801a0b8812e64886de2c293763c18abe2b8a60e371a5be38d8e850fdc3a2530412f07d801a1b782c23c192d27e28b7e9838dc604b42e33c486de9e98abd04bc12e02aa5be0fc9115006c1f6225801a6bd99226be99b66ad82f637583f618e8a066b084921bb905216f82e24b64a076ad82f60fd99b60cd849216fa4fa5889a2e1bf92d918ec6e218ca3fa3f2aa890fdcdd666d86d21d3874a1cf9ac21bb905281082e30fd91a9006c1f6225801a65f9c022c29b4a4e786d21c683360b884e3119a5323e342e36839b4a6a686fe0fe9c56867a0a2383a825006c1f60b08896006998238794fe066899229283a253085be64c99020bda51e64f86d20b884e2119a57e1a682b29278639138d90264c99161bf9c5aa0992d90b8c6e21c5a3fa64580a746a9046458401b2f78e1e53f819a0b083a20298e1e53f819a29289924f785be00682e21d58f1a50342e32c286321c88746a09a14a82f84f213784f67b4808f84281d2879401b4f785be38794fe0668a4a2648b0a0b0874e1cfa54217d801a0b5809a023828a0788e4aa0982e2861a04228142e31bd86fe6c2401b29289927d682e22c28e4aa09801a13842e393e8a7e3ee875e9e040a70cd871a1b48a4a953a5323e38466a808dfa0b580aa029809a38287563ca84d63c6a5823ad8b760b84e0b16f83321d4956aa5f951d37eca4a7e29f727c3875237e8e0a7d089ce7de84ee8a4a5e66684e4b55b9a592f7c3a257685be2f79b8a38994fe0668a4a3929b4e38983264b79a11392d41a18c9a9e93e8a7e3ee4dcb8f081da0494bdf2678f1a6ff499f16fa4fd225c89626783a2529a3966494abf06682de0b19f89267c89626783a2532a396661499f225899e38794fe5dc499f3c78b3e06692d253f86d23899949225cf1e9e88b3e06682de0b19f8a0e888962679b065539aba1b4a75e4f09ac9267cf1e7e28c0229f899e2afa75e8e5a4fa34e9fb268c8cde6b84abf3878b3e066a7a254b953a1b495320c9905255291a60d593a254f499f554a3966c048973c78b3e06682c60e89f8a2af86d22f1899e8e588952f1d5e68e59c052afcf1e2cf819a0b183a27e28a3291d8abe3898a868e586d26e44a871b49591299c46619d499f55ca51e563489722596f107dc1f619783d35b28f061b792d22df941107dcf2207d83d2504472f3898bdd0f4cf2207d964611987161b4869a267a57e2a183d22a685aa0cd872e299a20a48f977a5b28e4e3928302372819a94099923738bc61314dcb29282b23729caa432800e2888c129fc463b37e9f8907dd80616a93fa1c8a5423c7a7a22cf85f607d819a0b7985260b8e1e18e96b25ad96be5b083264df905118ecda60b384627ed9f5a4648e0240c9fa618e8442597a51e59858530b796fa5c696d64af85d27db582f5c596f694796d1118cace118580711987161b4a57e30051bb94c8a653c8cf2246e94135df96ee504970d46ecf221b4977e5bb96465a8871a1bfa19e3c697753c8d1ba3c853fb58b965258aa51e58c4f233c896f260196ce49ee51e5c44f236018f228d3a9d696c819a49e96b25bd93fa5b7527b375835660b96865ad927a5b496be5ae96c23899d0160be51e5c593fa5bf58075e296ae5be971a5b58ace0c986e64668da65dccb3e066576fa5c9d5946ec6d246e962a3c78b3e4b4d2d206651bb1b4871a0cdaab6644a5323e391ba16f976b3c7a55146ec30627f86768e497863c7a19e46e96a55d9e1e65d5d3067b456c7747a1361f2a1311f6e6ea1f643f70fda3152dec0de07993ce2de4eb374782167a94e6b31b80ba2fc850e101a8d63384ac3171819ea2c4a432b08aca39a4a272908ad295a81a63ac8a25274c8fe27456671ba96c5546cbf2546440b10a84094abce2a5994deb2388de93c3cf0e4ab4f7f2e3a6e1248c06e2484a5f09d8f7d282ca0a297575310ea45d19bc06a19b4683214868117acdda17a4f2701b8f255d0cb9aa54573f0289c115c9ccfe33c8d0a0378b855c2c54e09da2415bac6ea75e479b2d587995b1ce26a99569f13ca9d1599c6ee9eb56230f2aa5d583cb9a6d155bf146a6dd560c3cea8154ff28ca85553ecbe28ed54277de834a78e53ff2b48a4213584c6055a49147fd03ea504fbb07893fea964ee720b9425195cdd638a903e4138fba19586723b98ead3f7c7621d991fd3b9c3f6113a8f13b7c96225b894a5d0972aaa6975539fcee6377948a36e8fde48e48979479b8d19ed7765039bfd180e60e1d789ca3718ae22928dde8b7a40238b8ede39f88963858e8631d860219e85eaa398b8519ec67a04b54ef3778ee648e883a522a5c5535cd620a7549f037894a238548b2928dca3128e15509c8fa8e754231568d41507e2a65bc5417413a325504e51e5b2539f4e79b85503d6f26bca2a6) (ReplayFast.packedGroup 6 0x87987360594b1f047a14a756823e524445319684da119a10a04f84528a781791aac4e684245b305ca1e21358852443453b0869ed1080c24a520416751b94863379499047c16616c820262a948e602811e14e86aa792a5920229ed206981be056a3e262f46ab16c854a8788d52120a6d6a83454b213885287185471fda1b514ec2023a3411f5f7853a0479e4914edd5a16c84a280b828e10a832b9cda0bd080c166934812a059a4d27568166543820235c84b24599191080c166756950e878820279284a20ca828e35da30a4f0432b756950e16c946a5f097d20ca89167b4a1c69658d764b942038789d5a059808e196914a4f784768718d760a3823a51a4167637808e196820212084b2129a10a792a02e0f0813e01d98520599d5a1528a7a29f8ada2b4a57e1aa8b7647991ea14e854686d84da82f9ed21d6845202f8ffa00882a217f454b2c99851059d85208084a680b84b27928482842808e059a57e47a854a14e982d059d852293820212c9e4a129a02e01d8482842813e023865a0598b1e13684523fe900289ba28619b93fa8759ed21fc8d9686da0be10a83e1614c202129812a75697ae503582f87985fa82f57af756a02e0a3842a568cbb6705a0bd503d46a57b80f65f44203023865a8788202842940e5689d5a5eb84a280b982e95f91ea136854a14e911a879a0be3fe80ba10aa88947ac71a47a81c160bc08e080940e5689d5a5eb84a280b8a4e842a1e21969c8a72481662c784da4468ffa89b83e60a3842a1faa0be3028a0a601cdf628857af842a1e21969e4a04f80667fd90025e9e28608e8179568c7be023865a5689767022972ba7381a5568e10a8789e4a134813e7fd8ffa89f868286da3f69909165503c202023865a4529e4aa92940d545cdf6188514b842a1e205c813e1349ff68a6900286da2862149515080e1e2023846611d846a11fa02e79295a20809d5a4f7a1c624d81c2452aab5080c20286d87f687196a321398ad080c7be01d88521a090923dc818a04d9ed2031aaa608055a304a940f5039d59564c28e0cc550f52097d603e9885530c8525204a074598a068714167023a86e070816634ea1e660398c233798ed4f7c84e4f7541386d885208e9481503d49262580f658553fb04d821605e53df09094814f0e1c64dfc84686d44578b8a26692584521159ed20048b4231b84064c1d306879510f8a6a1b52fee0be318910d030cbfa03084054b1d20a82f523f28b9859464e1c67928a07213884a2814cf7235a415047c23a756408f33d808e8e5811d0cadd5a06f821608b9e4a87184a22508d760a397d9047e4d296c89e20ca811e170a149278e5b27b491920cad48250a947e514876e86da39a48f408f33d832a4df89e2078980a07998be172a14a1d5872a6398e0a337808d278d37e0ca9ed233d85ca852a7de722980a13e84e614084f2867a10a879a0be4b18c1627f8a1e278537f523937e85293c2047c246094811d4f0d37e852948e4e7c2327b4537f1708cf53cadce682f4e8f3a3812a7568f2a3c8c0f23c85247022a80d489d2464894e8f04a96763a39d5933dc32a6378cf6937a5b262b9896634876e86da39a8e9aac6585511710c946933dd11633d52e7a6aa1d547aca4e47a523f8e9aac5464c2260869d5a45bea4a7924cf793b9492603987a63b86f686797e21638cf5452d6f260397e29baa3550b9c7220b951171c8a5b9324cc92a614e4fa67a36133dc74285246f36e29b4e1b99a9d16ed50e03f94d10caccf61bc832a8e5a34e0d581c216ea14a39391150cad8e661d97b20ca98564ab9831275c24e08d825a27551173cd812a51fa81250a4e4f08c82460949ed2792a33e7564e1b875844280b46f333d8e6e1bc8a168e581c30708e191bcccf639b8e4e61d980a1bca19e615980a5f783fa82faa6e9ba914e8799ed2146a1093e3c4361098432875976e80b4f2b56880fe53c4f2303d99d13a3d45603e9729393ccf639b991664c964639385ca8528e0a640a10a0fe8e8d393ce6e53099023939a693c4d46a0e595ed070c2067b481b706d9486070946d06dc1b606e98013b7c7261d54e1b5e497aa51982063864e8f453a0bd393d90264c99169b5a35538dd7a65e8876e5eb4e1b06f9ed1383c85e82f4e0b13784e613a976537ed16e11c4cf7637a5b206698ae225a4de58598965f8876e03fa1b68e69d592f7cddea678e192afd63a590876e58d4a07878878e86d49d77b4811f0479e49225d49258586970e597b5194d4965ee8396586463b58197a60e59481178c4c691a8c963a345df8a79221118cb8e36c43d30f492e50fddf8a0d29e490f4c38a0fd41f758aa47659341ab12a9789006c01a0e281aa07d941106ac1f606a96c90dac58e68241ab00681f65df86d20c883d25bb977a0bf87023758ace3879d3a33d936246991aa46c8c9a16f85de307904617884620da863a06a835a05ca90a0a596a23b7977518ec61e19442e3171819ea2641f7197801a07d8f1e2cf82e25b492d2))))) (q (q (q (ReplayFast.packedGroup 6 0x8a190fa8cca6a67b4a1e609c939f353a5194dfc07a093884a911818d4b9c0c64b9842e82f853e10452e731b83e23f0a2e2899a9c2116a0be136a6e94a4ca5e2179ed282f842e2838fc20f851eb01ea9fa1dc424b092a1c5479c80e1e1a1d63dfa1e5207c44a44b8f529a98106444a1e602e9ed2913a0bd1dac7be756823e452a1e201e876a871881e212818e3d98f5e89fa266464c7722cd915e45bc48e842515f04fa626116a0be13684e6302a2f67b4514b01e88521a0a2820635133792a14a08f807a80b843e0f8a7323f480129b0511f08e818d201c266201a1d619b97a63f4480735c82660238b0e7229c92120a10a447817a3d9a26e995842a82f8c0a2828df6201511f08482162609ed22358d9660b5083090884a9964f2b80b9d5a01e88521a0886e424828e10a8f7282f93fa3659ed13a3c2720484e1b842813e488483f80b83e25d0883d37ade4a01ea14a0238b0e80b8dea3f4a2868cc9ed2386a6168714e1b093865a0634deb0f8974210995a28754c4f8788ba2852807a0238b0e25e8c2a7b4821e8cc8f723d092568798d563408d12875a6da3ca4c2b024a3d52ddcbfe8d64b27871806608f808e2c38ba2214818e3d98f5e3dca27e3dd8f42a4b9256875a1e6355897622b88d67b480b604d81ce13684f20ca4ad30049071281cc6a84247339f495b118ac18e8a2a6e1114c286262436775683668718d76357845287945f32e38852a7c44538758be22e39d5a114a1b68a6a02e0a3a73e0f944532f88b8e1f4a9323cf913230a4367090884e0d985c65654367213824201987d61f2a1d686d8d5a8a6a1e680b8c622e99291099c13e120a109070c13675680b6084806605f8f5e3dd81ca0d9a621047cb0e262a1c6090884e56c408f04781c262a84521cca14a18a808e09997de17c84be80b89e3110883f109a1d61cde6fa82f45f325ba1c6878a87a211a5fe86d42671cca14a11481c27568736756862a047808e25ba1c61cca14a11481c262aa1e2a1e88465f7a1b610f80a21fe87e6a62a02d023c62a1cc8452070929e62a92a2047808e624826609f8262022a1c69ef883e1e4a43e86d87c68758bb6351a2464578dea034849a32c85f24ec4793871a1e236188461e447cf2f2a3e91f0c7d61f2a1d61e4e30a86d473712f89e11ccc11e1718629114c1c262a811e792873211497de1cda14a637896e871884a86da5fe87584428a4a02d1cdc1c262a87327928452152a1e2047828609ba1c67b4862a354a1e688b88b262f44531cc9e4a07098aa0478212023873618a896e871884e878a14a7568066114980a1e4848e382a1091e4e14a2789d591cdc732070811e1cd896e637473707098aa792a1c6213a1e2212a1b61cc811e0239d5a01982127229c9211484a65f7a02e0a3842a1fea9e91ccde4a099862a04781c262a865a87182727b482868528212023914a16c980a3538502879465b213884a8788d8e86d462b07098dd16bcd6687542670709d5a62497de03f9611070c11e0708972a8441c3047a4de099811e0709e4a09faa11070c266070a14a0478212023865a25182724529ed296ca39a86d862a16b86a9196ca0662b4267047a4de099445f22c98c1099dd5a0999e4a04781c2852845e96ca40e86d826a7b48946023865a16ba10a139a49618a8ffa401a36e89b8f4238d83661cca1e212fa02e10fa0551ccc62a023a19e1cc811e8db8e368429c8631a8b762e8988632a984a62d87ce1f0a42116bc08e119862a13c850282fa252879445f459a1c6903a1b61f29895099dd5a01981c2852811e084808e1968266842813e05e8f5e8998e0a447426775680660478212070a14a96c98ae16c848e1e3a02e86d843e0f88fd28a1817a004a7321db8199070c11e0708286a8441c3047a4de756811e023865a0709e4a0a08266065847e12ca5b28719ed21e4a10a878a1b60518f264209ff5070c11e16b9d5a023865a01981c225182767b481364fe8f5e8998736842a92a36a845e142a1e6317a90e82f473775680664fe8f6689b9c8a724848211da1e280b8ba6881842a82f8a52a0941c3281988658180fe5f5411f047a14a070948e1cd9e4a3a38736792811e85281c25239d5a08a9ed205481a602789e380b843e5f74737047a14a070824652341c31cd811e852808e19689e252091920709d162598ad28718c4e45b9e4a964808a2c99ed246da2fe842948686da49613988b2211a266879a1e24028d4612f8e1a166516f152884a87891e686d41c31cd916e46489e25208736047808e281914a07051932789491452c46605c8452130807a990a1b5278c11e85287362789e4a3a3e5924e74b776258b1f1db98d1278c11e091a1491cddd5a1cd9e4a278a4d22c74b2711a849a069a1e2028937d2c7dd5a2c79491278c9e2047a14a05481a6027a02e10f940d2c7c11e094a1491cddd5a047a14a023823e01994821148b1e0709d162598ad2871884a86da3f680b843e51a41c3520811e02385b2281894235381c2) (ReplayFast.packedGroup 6 0x478976084827622b9ed202d81364fe8f663d7a26e3dd9542073828e10a84da0ca4283036815a792a1e21ef97a63caa1b5036c15a792a1e20a0a1c65a88d86135a9720569e4a878a14a0a0a1c621396a235f80da756829241fa0be10c97d50a0c0da0569e4a878a14a0a09d5a09c9ed215ca64286d807a2e891e68cc8f663dca2ca3d0925687985b2875920a327a0bd16ccd562dd457305684d50a0c8f603682120569e4a878a14a13582821ef896e452a1b61fc989287542830569e4a8788b2644340db852815a792a1e2036a1c6275884e52040db0369d5a852815a792a1e20238b0e135a64286d91e63138989036c15a792a1e2852806608f93de520a1c621485b2133a1b61ef87f28758b8e11293e25248e6682f893a35e9ed2036855a19d415b878808e05685720a0827a87184a21f94573056a1e20239766128a02e11fa10a2c39d5a1f9806a87188da0f98fc23f4a2663d585727b480b636aa1e6357898a1ef915515cc4a280b83e63f590fa3f0a2668b88ba611fa10a9658a5e86da1e61fea9c2262a0be1ef8d969a9a1d5056e1e285285729649ed2056821209f886280b848a1cda109218e14a278a1e2871886236197e1218e5fe86d88465f5415b15ca5927b4808a852a1e20238b0e0698156056a10a13184e630a92c687189d6520946e52488fea1a948515ce14a8789d5a15c848a027a10a21890aa476a1d6361989311297e1476c37e15c50ab084826a31cc7367b4486306981527b4822a1cdc6da139852d15cdd5a852a1e280b843e0f98fc6403857208485a515cdd5a878a14a80b843e0f98fd643e8fd23d58f3e01a808e2c384c605581a6028a1b63c9a1c61cda1e6218a1d6a6a91e2444a0be15c9ed1218cd56476898a7b487be4444737756843e0f98fc64038fd643e8fc28b88ba646f8a0682f9ed2567a1d6a6aa6a5000cb9a2f991e2449912a8b88fc610180028814733126a10a0229c8a724a5fe86d87368798d461cc87ee2048df642a473713a88621ef8c72109873542ac0ca2884c73815886e3f1891a9ae486302287761098122033a0bd1dde0563f0a26636aa33e7b4417380ba14a2c3827e623a1d611088f63268172126a10a624a1e6353a51a2629ed21ef87f6139814686da0561dd886e3f08aaa975a266442845a42a8c722185893623a1d62e6844262487be1fda6a686d912a3f1a055624c4ea623a1d6110897a36388ae86da21ea20a055623cd62aa358731ef843e01a8d46879849a84284ea98f859a004a68d4e7cb9a10f806a3f48fd63d590fa444a6a67b4939e879580780b8b9a756a14a10f898a353a1e61f3a1b6a6aa6a644a8fc60f8483380ba14a5cfa1b62ec8b0e358898a1ef88f610f806a3268172995877621b8fc23f48aaa975a2663d5910a44490aa7b488624e788328799222126a109539cd7620384514b1c08a7229c9209f848a84292c6875843682f80ce202c0ca048880aa1052c731a827e203988a262897a8cf80ce35588ae7b4a0be87986da68e951930acb0e2fea1c6122a10a30a8d863ff4c2b871a14a878a5fe86d8ffe2118d7e539985a243999a34499e12fee14a122a10a2fe87be20398068759ed2051823261c4bfb09f848a842a14a878898a25e88ae30a9ed22fe86da8758d7a3fe8d02344a2ca9b692c52fed88a355848a033a1e6a838bf9622c08a09fa711440c84621b47331cc891a4405807878a1d62e3a14a09a848a8428c6a5d4a0be15ca1e635ea6a62f884ea260912622b9b515d4c4de2f98c3243e8fed4b0d1bea359519281c22a4b048db80b9d5a7229c920a3842a35da0be260898a3028e1228287a660147fb35d8d5e875a1e61f4a6a51f9e02e7569c9223d988a86d80a2281828e10aa30a1fe87e682fa7b63028a0a37d88d9281c8f62e99d5a01a83e63f48fd63d58f4243e8a066238b562efa1d61f5975230c810682f8be202c9b3e879588f0289d5a8faa2fe1ef8a4604180b202d80ba7b4a0be365853e35b84c9281c91a11f8a06329588b80b8ba675687ca2118f2621b8f3e0a3842a451a0be9b8a1e6150a73561ce63e879985a1669012402912e899845a2cd8b4230c585b13984de5d5585305e891a0624ad3019a2863d58ad205e4e6701993faa17911119ae02e7929d5a0198bca1d787be19a824287188061fc8b9a875466b792826680b806605e8f663d7a26e3d4a26619ba1d63999ed2365866a82f4e673598482842a02e792a96236a842a879a0be2ff83ca150aa6e9188e6501cc13e31a9f8a32980728a357a775680661efa02e5e9a14a08f843e0f98fd28a1982f3d5817a00481055e9e02e75680661ef808e2c397a687187f2875828e19b8fd28a193fa7b48a5e956a1e55e9e02e2e99d5a0199c8a7248242213862a063a1e63d9a26e881828e10a8bfe82f8a0a4dfcdf689351e71ef854a2e886824528f3e4df91ea0879146871813e7b491e684255a31a08f3e4518ba20238b0e47a8f7e04da1e62979ed14f0c47684253b35d084423f48fd6)) (q (ReplayFast.packedGroup 5 0x86d813e899875e8fd92228798d462ffa61a36fa2151f0e29a86d884a1f2988517cdd5a852815a792823e019801203685f21ef87c2875844a123a10a04f817a3d98f52207810a2e58b920c4a1b687aa27a7e247c379280da8528d62123a10a04f817a3d7a286899901a4579222317a1e62ff949224f8d36136859d17cdd5a852815a792823e01980da004a29a86d85f2875a9aa2e5881e3d98737123817a04fa10917cde4a85280da123a10a04f817a3d7a26648882033f9a1e5056c012047c4be03640138529d5a80b843e047821205687be080a1c60049e4a2b48fd25d0a6460a0c2828754013756811e056a02e85280128758b9a084843e14ec06a8b3401385280da1efa02e10f806a126a10a004a6560a0cbae380a1e9004c2123f08fd28998f5644481067b4801202e92224c142031ef8212852a02e10f806a0368202792913286d87f28758b9a5d0881e3f48f6660b4203852a02e10f806a09a9ed24448f4e3f1820219ba1d5080e14a80b843e5cf83e286d415b756815a871a14a80b843e5f4843e02389125f5415b0478212756a14a80b843e01a80da0238b0e0569e4a080a1d65d08fd28a18f5605e80120408106a6a83122f2918e7e242030238b0e036811e0569e4a756a14a80b843e01a8d6225d820299183e22eba1b687a878e1308c82371aa15080c2120238fd28a18f564fe817a7b4801207993d6040415b0849d5a852a02e10f87ce09aa1b67b480b6056a1d6a6aa731056c0b61f3a1b6852a02e10f8d6225d849a22b83e28428fc205184e69cb411f756a14a80b843e0479e4a08f9469047e02e8529d5a036808e04787be056a1c6275948223f948652487a661c93e5056e02e8528b0e20ca1d64e7866d047e14a75680da023811e87189d61f0947d047dd5a2c38832601a1d5036c0da16f815a8789e4a047a1c62138201070c1220318539047c08e2c380da04794e6875815a792a1e207087be15287f6568a1b5070c28604a411f036815a792a1e27568282047821209d9ed204d81c287585f20ca41c30569e4a036811e09d9ed204d821287881c21ef87f286d8ba29c241c30368d7604782767b482820569e4a878808e2c3a29a25da1b622b885207045731fca299047c2820569e4a756a1e20479ed20859482214832b8a4a1b5047dd5a036811e875832a10ea0be0d9c53e9ba432b5f885c2036411f75680da0569e4a878808e35d811e1fc94110a0c15a7929d5a01980da878808e2c3a02e0a08366) (ReplayFast.packedGroup 4 0x9868bfe31d88120449c8a72492aa4a98b868cea7c243285ea0ad8a2105eded2871a1e623b845d05cded2036808e7248d46310a2a2879850222c98025f6960a109839a82f97aa282a4f102cc01202380da852815a871a5927b489d605c9bbe22b80b20804173004a5927b4a14a056a1c627580da351a1e622c80b3022849a8428f7a02c8125056e02e8528012036808e2c38172792807605687be203a1d62e693b1056e02e0238012036817279280768528d8e86d883e37a8fd2358a286875a3321109ed209c824651a40130368012129801275680da80b815a8718276792826605ea1d60ed87be19aa1b62ec908105edd5a056a1c609d9e4a0908012036826605ea02d0edcd662ed9c16120a0be84285fa080427700484b2036415b756a02e01a801203684b2792815a19aa1b62ec8805056c01203684b2792826635c9d5a80b806a0238b0e262821209d9ed202d815a875817b01aa6c619b415b0368d720238b0e26282767b4897622b821212c9e4a0998bb6705848282fa10a14281ce0ed8179004dd5a85280120569e4a17ca1c61cda1d611287c21ef823e2b4901a169473775680120569e4a17ca1c61f0a14a08f80660368bce0f1848e1cd876a8428f5e))) (q (q (ReplayFast.packedGroup 3 0x11487f686d94e687584b279280760998482842929287992e67b48daa400a2869b340b302c811200480da024848e94b411304780b38528012036a02e056a1c602c9e4a01d811286da5fe363a1d61ef9742110a55a3f48fd6879a28643ea3324789755044e02e01d89d6004884a0638f6689b883d02ce14a056a1c6275a02e00480da9649ed202ca1d62e6844204487be126a10a13981461669012402912e8998b8230c4113852a1c687580129649ed2036808e363a1b61f198866258aae3608d1212686aa5fe40b30368bb6852a02e056a1c6004a592023873202c81721fb817a) (ReplayFast.packedGroup 2 0x871811e1efa02e036801202c84b27928076099808e7229c9212098528428f663d7a26e43d815a86da5fe02587fe8758b9a991842e82f885e87995be7b4826e69380ca003415b2ec884a47a411f036801202c84b27928d8e196a1b662187c616b98ad044e02e004808e2c380b20368d72)) (ReplayFast.packedGroup 0 0xf03680b21298112))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,3699313056173605),(2,14317174956040),(3,9021243294513180),(5,102055),(6,17471952156701),(7,16867739158707),(8,7154040715702963204),(22,130811),(23,8493679984059018),(28,317367906258030629474255255565),(32,4370911592200213),(41,13484349277884950),(48,20213067698215),(50,20304695940),(53,6732192562617994),(55,105667),(57,14321487269511),(66,9293627408785417),(67,1952092667828043727807558),(69,7332185669703813),(74,52502665),(75,11968538019654173),(78,4584539095698788368),(87,3500503850672786564),(89,4582917178604140560),(91,27702433451),(96,515375243630093319019012),(102,108628),(106,8952321416951832),(109,7259957174745103),(112,619916229532109727698264589),(116,32126883471),(117,4348802641728185489),(119,2365749203880813099170),(122,17487018428049),(123,3501490389229839492),(124,7438223057164420),(125,1191495956782456847743512),(129,14179607584911),(130,66445969),(146,4619017304279097869),(153,2365459280724065524235),(160,4618309490458261541),(163,2365369207839256508457),(171,12393708111568457),(172,16797136956083),(174,24754742676520),(182,1533938093598714888),(183,108693),(184,32400286350),(185,17617464934033),(186,1211143742593697291271330),(195,14320680929416),(197,58740753),(202,9020140695881788),(203,4348764152375090314),(204,90664),(206,34006464175),(207,6838640511356036),(209,8318177033165452),(211,25279143563),(213,63292111),(215,12803044304925),(216,2310249452542388765),(217,46485135),(218,8459655361879569),(221,21381065870),(222,25543128214),(223,61164173),(224,25543126158),(225,13078081645710),(236,8954177917315100),(239,2237627807292230148),(244,15414406987805),(245,8953355323399339),(246,58746920),(247,28642218644),(248,39209685029),(249,20080727443977),(250,20079522630148),(251,8670639901215894),(252,59853444),(253,4618310869686712349),(255,10347922430381574),(256,2716933309988328447492),(257,10351220965264902),(258,3595685158734345),(259,3372498558468),(260,45698694),(261,60382375),(262,30915776134),(263,60378758),(264,4370366676896269),(277,941754949781697119651386920),(278,20492643227146),(279,8458420432943119),(280,3842318287261190),(284,16105367754378),(286,4582847632337037848),(289,310080955790626680631388362378),(292,58794036),(293,30102540312),(295,14315832778760),(298,66437848),(299,17347410720793),(301,4511953607518947994),(302,187185),(306,7260167389125254),(312,6697975103176346),(319,17347418585134),(331,40143969296),(334,3521809841659913),(337,2364955335719777241148),(338,1210783108930026486396941),(346,50155151),(348,16039743163045),(364,16455282561189),(365,27832172177),(366,3609011684425080841),(373,33885896828),(374,63029392),(375,18500450276874),(376,571663385148801294184040602),(377,8918513877615778),(379,8988677403673762),(381,48850578),(382,3908425483557385),(383,63530642),(384,66976469),(385,6991662620),(386,8597929985124405),(387,1737170328962028556829),(388,1921853866328222618151),(390,4402140150213143077),(392,8671190866568359),(394,1025761389192065063428),(396,50150958),(397,5552838636654060573),(398,14040017442844),(402,21311373730854),(403,62212745),(404,17338552350748),(405,511695605839509748597001040918),(407,129761),(408,130747),(409,1533938089839831048),(411,39219120649),(413,7259960828305030),(414,8953353298559005),(415,9434640178747908),(416,22279759104525),(418,4475982331013661),(419,4006951489216804523),(421,16513888170513),(422,13081982624938),(423,5660817893913029149),(424,34426156703),(432,20492642438671),(433,151333),(434,17486887375534),(435,31865277069),(438,20493046666767),(444,4583551325965959231),(450,20080727443972),(451,4277589541349825160),(459,2310247114462751261),(476,11406618723912196),(477,162507320060298200354020827877413),(478,22276404709925),(480,8877336112151064),(481,16452051345033),(482,60140237),(483,16315023724741),(484,162558191975805403981681174551100),(485,15695473642116),(486,4205497726623100036),(487,7891200328872464),(492,2198916836731160961162),(493,4620674625356528802),(494,15833181032070),(502,16589222661777),(503,5911824375046506504),(514,2051378980898033962116),(521,15970888682632),(522,7471876504042005),(526,34289607369),(527,707223341427691415801979405),(533,17480431524910),(534,610339731838715503605279),(535,32124522121),(539,5232362016805),(546,20278834384912),(549,32253747228),(550,2328115997146575047184),(551,16245767637132),(554,850138490570293909512),(557,1182883607762180018735),(558,2996110820121608),(559,17471680821781),(560,33887209683),(568,62496963),(569,14321487285390),(570,16383207117966),(571,16383207115918),(572,16383071587470),(584,3912966614556169),(595,34418825929),(597,8142460926920849),(599,8876374039476760),(613,16317849118379),(615,34408840849),(618,11970670340647492),(619,435243146983887380691468),(620,11970670340647444),(621,11970670339852308),(622,14317311564933),(623,16593123119792),(624,32805067465),(625,34013817539),(626,66431636),(627,16796599290004),(628,2310319823034555981),(630,3811454284453059009050),(635,8212276013507212),(640,16524007018121),(641,10703683564084745),(642,30928359063),(643,26737658318351),(644,64845471),(645,34288812751),(649,7931148401451149),(656,28507683357),(662,32400308369),(664,17345787771444),(665,7260854181502598),(666,7786519121491432474),(673,8949837852079120),(675,59088589),(676,28361698446),(678,53311151),(679,2189692794403995067022),(684,66427579),(687,3826243861036153880),(688,32400286344),(700,7444245411029359130),(702,3447376825221979785),(708,2190126127609652810438),(710,620133976649548905773083782),(711,8458828184324636),(712,970258356408856613380),(714,4547520598082861593),(715,34418831568),(718,34020367043),(719,115413),(721,6554201847511065),(722,31734471363),(723,60378767),(724,17555864247454),(726,17487022115502),(728,34288804035),(729,7895065158525480),(730,17349582638796),(732,64309897),(733,16524813635749),(734,17480965242513),(735,66431675),(746,14114516705925),(753,8954178050783248),(756,5782654701605),(759,2365785796041045809296),(763,16449637537418),(766,83226610312249065582758727929329704),(768,115420),(775,213885),(781,48345944104),(782,213845),(796,1210662376113244335265296),(801,4530145099213014178),(802,5911824443227778568),(804,17273598858895),(805,27295046827),(807,26887408265),(812,8531211309384866),(814,7894102402167837),(816,605636479971047367548990),(826,25168269057070),(827,4620603907913119410),(829,8460704181212815),(837,4602202692574348450),(838,615193585480638165889333785),(840,58801192),(846,17487022103726),(847,16448965138058),(850,187205),(858,8989227832695505),(859,8177645703238280),(866,23380213643801),(869,31319215759),(870,2051559162755627710123),(871,17212950832818),(874,40026002959),(875,4041779467837258265),(876,3701237201522182),(879,17626206939836),(882,2180470022149251604105),(889,17626207196860),(894,1182753896725524536450219),(898,4618309484539043371),(899,2365495309522310297638),(902,1409629787833663140946445),(909,3826243861036153884),(914,8952248683511854),(915,1163919554466250991414416),(920,2364612248773882309167),(921,1298763479456160265),(922,4440864526978569),(923,66970287),(924,2310320022336858655),(927,8988883556861090),(928,17626207213756),(931,7367296891030660),(935,34288819387),(936,27983484602444),(937,13449243308645438),(938,13449243307596862),(939,13449173917031486),(940,1737169482601117786637),(941,32805067460),(944,17626477227246),(945,67239614),(946,9024754715016846),(947,17626476174526),(948,11978432912009),(951,17626460938415),(952,17557488265436),(953,22962928652814),(954,66962110),(956,4620675382892671180),(957,17625267687625),(959,17418427922619),(960,9023791438336688),(962,28103220877),(963,66446014),(964,19337854492),(965,34289602785),(968,7895056134709769),(969,22279761463817),(971,9024135441238660),(972,8812748686325407),(973,41492520),(974,7298155903778819076),(975,207685),(976,208749),(977,221977),(980,203529),(981,207625),(984,34426666638),(986,20905635635752),(987,10699422553873933),(989,199439),(991,25028816327244),(992,207631),(993,3912966606691853),(994,1211263682318095404857506),(995,4618309484539040295),(996,204565),(997,8670639496203414),(999,9024617682663611),(1000,3736558609911311),(1002,51207214),(1003,221981),(1004,10351220562611727),(1005,32271048744),(1006,1040916718497013652340369),(1007,8877336112150553),(1009,201509),(1010,196407),(1014,21380014731),(1015,62490254),(1016,114865),(1017,32140284616),(1019,7317582353863036967),(1020,220001),(1021,41445416),(1023,8458287427396136),(1029,3699935565598757),(1032,16796599294612),(1033,15406061346343),(1034,2198555455842092605487),(1035,34289608370),(1036,215861),(1037,1071571583011992658964),(1038,9908637939737),(1039,211767),(1041,215863),(1042,8989294401258658),(1043,211771),(1044,26268053304887),(1047,222011),(1048,8459663695690265),(1049,17626207205563),(1050,17626205115068),(1051,199487),(1052,4758656093816885766),(1053,3908425618297865),(1054,208751),(1055,62738063),(1057,201541),(1058,22348487510092),(1059,25682597543),(1060,208709),(1063,3876132708717081),(1064,217929),(1067,17006119453858),(1068,211791),(1069,3908425618299401),(1070,4620674419475448994),(1071,17625260313220),(1072,2208392868297508214415),(1074,17005177570466),(1075,13484350219510806),(1077,7893262721367569),(1079,7444104811786046486),(1080,2697482941874086889988),(1081,23380213668425),(1082,7444245549811274778),(1083,7732475925962986522),(1084,14179603914377),(1085,199535),(1086,208745),(1087,201581),(1088,3840672517083173),(1092,4758337853920645636),(1093,5069922076991497),(1094,20493049027627),(1095,9434638161547780),(1096,9024618089248923),(1099,203625),(1101,20217631100425),(1103,8174891275718697),(1107,25010198183),(1108,8425382369387182),(1110,16455825729186),(1111,721730866746836016202798605),(1112,10915890115400214),(1113,34418830032),(1114,34418826897),(1115,4620037656053577770),(1116,156453),(1117,17624055783625),(1118,1163855207281272557227670),(1119,16522780621337),(1120,10314247464557060),(1122,14252499099281),(1124,27612468690694231706720352211410543188484),(1125,6147422235541944380),(1126,605617924223379307260442),(1127,3908838338076687),(1128,8882984539453521),(1131,12393711870976073),(1133,17622439400078),(1134,15145445975711),(1135,20218437193225),(1136,2143214871364120891942),(1141,16317849117384),(1143,10699421748305935),(1145,317399527307352862700293339149),(1146,1804118820297644554),(1150,32395845279),(1151,14539881382169622),(1152,66955971),(1153,17340703504430),(1154,20217631886863),(1157,27418237575),(1158,6626779440945289),(1160,20493315102218),(1161,8422215359485607),(1162,25028547105356),(1163,14521860102661),(1164,4584082394396855982),(1165,130750),(1166,66970350),(1167,1625929723878000857622),(1168,6550142162319893),(1169,19364911753),(1170,16867996557482),(1171,16454869929609),(1172,66418335),(1173,12814753958234637),(1174,16513906259993),(1175,4186777297999651369),(1177,17350255032485),(1178,9434640984054276),(1180,9024618897979580),(1182,2216964479302306642456),(1186,18492127989776),(1189,8319548730201253),(1190,16249118613674),(1195,2310315555570870810),(1199,8951415964973589),(1200,3912760048242185),(1201,83218985827382078096726563113427497),(1202,4830536183835791876),(1203,9902594472473),(1204,4619158041767471645),(1205,4259435575464794824),(1206,3429362495678609449),(1207,1126334332071501910554),(1208,2143215221273492738599),(1210,1755832607058751941145),(1211,7891207845591065),(1212,2290824721524350489),(1213,2198555455567214698543),(1214,30106216477),(1216,130719),(1218,3392909547818465805),(1219,8494098487779980),(1226,7259960828305033),(1228,28391767314958),(1229,6555163920186397),(1230,59095229),(1231,3701237604175375),(1232,34132786273),(1233,15969948371080),(1234,5497139089662284806),(1235,1134494290220786353189912),(1236,17617465204383),(1237,130735),(1238,15416558141486),(1239,2217904611379554885774),(1240,30102535709),(1241,76423),(1242,6203807700162693),(1243,2310318100881632815),(1244,16524545200295),(1246,16524007542981),(1247,8213242659048086),(1248,7892169920625177),(1249,3523185439951376),(1250,30106239016),(1251,1737062235410834150415),(1254,4185190836398739982),(1256,14680278366460442),(1257,8954174025024028),(1258,8531211577286306),(1259,15406061338141),(1263,4367980327573477002),(1264,4618312865906980906),(1265,1390112808202592697209865),(1266,32234551829),(1267,32397664910),(1268,28642216084),(1269,21231849497),(1270,2198555242800705986090),(1272,970258039749507813892),(1274,17624313454759),(1275,15406058192409),(1276,26205005852),(1277,12118025642636),(1278,9431337881833988),(1279,2180776548677667866768),(1280,14320815146638),(1281,7895341500241959),(1282,8880503926069287),(1283,13763233200137),(1285,14539880979524125),(1287,8452984607619609),(1288,4584082397619377831),(1289,4185965305452853277),(1300,28491950096),(1314,17625266899669),(1319,32408962705),(1327,28493292681),(1328,3680011345206452237),(1333,4349824772268693640),(1339,8988604917712034),(1342,3912969837645864),(1343,2310249450925222425),(1347,7191375148759049),(1348,285751209015147019488996360),(1349,8213794029413543),(1350,12885122293981735),(1360,20080727443981),(1369,23794094724),(1371,8952247052432942),(1376,6837817086647940),(1380,2365369208736369934396),(1383,31317642895),(1390,8458432946446417),(1392,3391712454533980680),(1393,23795670665),(1394,66976443),(1395,1154581931343685641236),(1411,3699313055910415),(1416,25547067039),(1433,4406163342649887),(1436,34426707134),(1444,3392909145705292296),(1445,1736664864831927759368),(1446,10492439893397005),(1447,7634449092111),(1457,1921998832548505221168),(1466,1127379202644571864598),(1468,122934),(1474,16452052925583),(1481,8988677405264034),(1482,14038137639556),(1487,31327619725),(1488,20080192932365),(1492,979572471141701013543),(1493,4620108019813862414),(1498,15487164309663),(1499,4619896918565222408),(1500,115284),(1515,620105577147257239013193769),(1558,2365495306144700456491),(1570,16039726617222),(1571,4277625826711773321),(1604,49102486),(1637,13767261299209),(1662,16522650639912),(1674,6131989379299353),(1681,17626202222800),(1684,17622441763021),(1685,17626205091995),(1688,4370504641169929),(1727,8954180064821812),(1734,3876132708717076),(1741,15147331839605),(1749,1895035234288410121),(1795,4023836817830732329),(1802,4403372845578627644),(1808,4023837646518253609),(1824,4023837646242478121),(1837,3175539957498389006),(1846,6203878968185385),(1849,7222131957775),(1850,3838469190459396),(1856,1173570162493812407343),(1858,20141395431440),(1860,20561781114956),(1864,7155734524663464994),(1865,8989020060222626),(1870,13449243309403679),(1882,213819),(1883,4472477100292630),(1937,2254761084115815012924),(2064,4618383166065900585),(2097,2198591129836156902953),(2103,17416687291012),(2147,17626204326588),(2177,20079519484420),(2179,5588619562386745881),(2181,8918308121838754),(2182,6147068119103343638),(2183,12885122159762475),(2184,25030561155115),(2187,16383207117454),(2189,27836912270),(2191,181077),(2192,8423450695245967),(2193,8847113526539938),(2194,8460704180427947),(2196,16524806543015),(2197,15212555105970),(2198,16311526184591),(2200,6849983638758520373),(2201,199467),(2202,785430348292074779144),(2203,203557),(2206,32936921749),(2207,203589),(2209,207629),(2212,101029),(2213,28506688165),(2214,27432946341),(2215,153357),(2217,4472477100292633),(2220,27295751915560),(2221,20973560055848),(2223,39607098408),(2225,32130567823),(2226,203559),(2227,3521809841659908),(2228,2237627809432624168),(2229,16524813650120),(2230,1755617066012769537041),(2231,66976446),(2232,199463),(2233,3970782161138690180),(2240,62212740),(2241,17624998465240),(2242,16039071025805),(2243,34020377289),(2246,34418833624),(2247,30254925972),(2249,11056628142729757),(2250,1737206702443975174704),(2251,39338662952),(2253,1211263556287815114392738),(2254,8918925657080994),(2255,26881104521),(2256,25041432794212),(2258,6838846670840452),(2259,63292105),(2262,16524007542949),(2263,2273154701721233337481),(2264,8670227180917398),(2265,9861050570910740),(2266,19364385414),(2267,25144671889),(2270,4439684908055106198),(2272,64317079),(2274,6836922120737924),(2275,4510276845343252),(2276,32405565647),(2277,63292049),(2278,14595962014345),(2280,1211263736361292946569378),(2282,14252096430734),(2284,13081841052814),(2286,558200063828146558086152),(2288,16245767606917),(2289,612804715951486085588665498),(2290,34426711227),(2292,17626476148383),(2294,8847524772546700),(2295,23381421615641),(2297,34426698399),(2298,15695473642125),(2299,9857678887364616),(2300,2217796524988496421000),(2301,28507736741),(2302,13449243309407287),(2303,34426713326),(2304,66976494),(2306,16864778488452),(2307,14595962014349),(2310,31998188233),(2313,4402138085548386845),(2315,1071499419523797518348),(2316,11757019470249489),(2319,16313948932740),(2320,1984579946863159833),(2322,4331880818486633127),(2323,16455819415183),(2325,620129235836674767940313250),(2326,2365785584796439774370),(2328,4620674075600714914),(2330,4259644135578885284),(2332,22452181641),(2334,66976415),(2335,23380216818196),(2337,4512334934207001),(2342,17338552350772),(2344,23376050819604),(2348,55650955),(2350,17622434922126),(2351,4403895599917593),(2352,150285),(2357,34418825873),(2359,34418823825),(2360,17626477227167),(2361,1211282111364845629175984),(2363,66962079),(2364,23529860241),(2365,21213753879),(2366,23529862289),(2369,1921998830070982023740),(2371,4512127327398605970),(2372,14038137640073),(2373,14041762306697),(2374,4331880128472752271),(2375,4512334934207005),(2376,34426680991),(2378,8879260245976600),(2379,12942928582788),(2380,49102483),(2383,25550741633),(2384,49888915),(2385,37798431),(2386,10870710089753),(2388,17617468088479),(2389,185125),(2391,25011505796),(2392,7259957204163206),(2397,62740135),(2399,15212555105962),(2400,16797136956050),(2403,4620181701090173071),(2404,27417975433),(2406,8985368246166148),(2409,4620674419198098594),(2412,67224277),(2418,15412515335197),(2419,11976541760558),(2420,30102546472),(2421,24206461151824),(2422,17556679805063),(2423,16513906266137),(2424,32253723176),(2425,3392910653373043239),(2427,26882675334),(2428,16513906261021),(2429,8947705124764701),(2431,31326309001),(2433,17625265851096),(2434,31328406153),(2435,66431684),(2436,26883205769),(2438,8882986581084364),(2440,9020142306491452),(2441,10492233734966797),(2442,166665),(2443,48883879500),(2444,1839195848674385926),(2445,3592178586361871),(2446,3697731702628367),(2448,14389802781321),(2449,20079519484429),(2450,3908838338076685),(2451,20149464254540),(2452,3842391033268749),(2453,20079519484425),(2455,29161229444),(2457,21231849500),(2458,114216),(2459,30075272728),(2460,10870706945053),(2461,3680010522196725776),(2462,15414406959120),(2463,30106263592),(2464,2290824721524350484),(2465,23529857559),(2466,156425),(2469,16455286217899),(2471,32140284639),(2472,20218434833935),(2473,12674015933009960),(2475,2217923084206349557389),(2476,6488884845312495625),(2477,20493050336783),(2479,10351839440555529),(2482,15416558115880),(2485,45698697),(2486,30915776137),(2488,25028816324684),(2489,4584116887260297774),(2490,45698703),(2491,62741671),(2492,32237698588),(2493,20493045880330),(2494,61165193),(2496,8385998717784711),(2497,61165190),(2499,36133688847),(2501,15414406952976),(2502,8881871597354525),(2503,62738054),(2505,8877336112151581),(2509,61168807),(2510,8458420432941071),(2511,20148926335016),(2512,22452179588),(2515,10877030120472),(2516,14179607584389),(2519,30253334161),(2521,34291180270),(2535,67224269),(2536,115405),(2542,2254040225876890908720),(2544,6836920374336134),(2545,16934844335774),(2546,11978433175173),(2547,66976431),(2549,2217904611242115932302),(2550,27835835019),(2553,34409111615),(2554,34426707131),(2555,17626460944048),(2557,64309892),(2558,60639876),(2561,16864779537037),(2562,4583130353941121560),(2563,19364909700),(2565,8353908740159153),(2566,25279153804),(2567,11979107934351),(2569,15284770004135),(2570,59853461),(2574,6132957785691273),(2577,64309901),(2579,16383071298190),(2583,137993),(2584,11686650724760081),(2587,17622442811081),(2588,1996074709655453241476),(2589,4331630533551394844),(2590,4620181701088600209),(2595,6133578140294794),(2597,5678834495882040346),(2600,8495679036007052),(2602,4547101556921633308),(2603,33855389207),(2608,8989294796833954),(2611,12045407295624),(2612,188269),(2617,83605),(2619,2356363878522562372770),(2622,8495681052187276),(2623,16383207119502),(2624,32805067412),(2625,6849983777409644604),(2635,22279223282185),(2636,11407241090701833),(2637,47009413),(2638,17626476174523),(2639,1182792796278001277466),(2643,10351221367918095),(2648,9293627406424585),(2649,64320691),(2651,61164164),(2652,61164169),(2654,2364611826561819893289),(2656,6626779440945284),(2661,4472477100293661),(2663,16521854556304),(2664,16863704746637),(2665,8178677567555720),(2666,2364720687567690043964),(2667,7259957204163209),(2668,577218187818277337838614),(2669,26285367391799),(2670,17622442807953),(2672,10505161318092839),(2674,31329689737),(2675,37820041),(2677,63292109),(2679,8988608281543842),(2680,25400736816),(2681,7893277768440861),(2682,1210977306718549770795046),(2685,6202088480580111),(2687,14179608895631),(2688,44912271),(2690,4580732652604373008),(2691,2365477294646656792623),(2692,67224272),(2693,8882986311865036),(2695,64309909),(2696,8953355317894287),(2699,2365731541876997992660),(2701,8812954844755626),(2702,34284598943),(2703,6885977045511994415),(2704,115408),(2706,14045654620809),(2709,1755653094604706962985),(2714,3429291438800135206),(2715,62750375),(2716,34426707155),(2717,17626468277415),(2718,1737170469836129591343),(2719,17624595288801),(2721,49007579173),(2722,10915890115400217),(2724,1172902186774968429085),(2725,1549749288972191403351565),(2726,2292126543291641391),(2727,2292232096407907887),(2730,20285677914633),(2733,49102478),(2736,23530913425),(2738,605636479971047366762558),(2739,1736990112672209195556),(2743,157513807641708847110612085277),(2744,9023792647084720),(2745,11091061038426644)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33584,get4 s33584 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33584 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11080da8718006003884205c414b80ba14a0038012001811209da0be10980da8718842052a10a0a09e4a01d824e0638f663d7a26e899a2062cda6250a0e14a09da0be1098842224a1b621b87be3f942773518bfe2ed8c760f28fe69b6907e88d811d052c112036a1c60018012852800e210849a7928076093818e3d9a26e8b2814a7b4827682f842610042772ff924d052c3ce7229c920318566074959e1b2a0be39184260f8a1b61d780960cf84b5044c0da871a14a87980060038842044827684284be792824e04f814a48842770a08111052c14a4004113036a1c6001a14a003884280b8112875844205cc2767928892405a1b5044e02e036a1c6852a1e600180120038842044a0be10984f605c9e4a224849a86da10a21b87be1dd417301d824e4a2818d036c0060368bce00480920038886792887a86d807a852884205ca1e63538c76056a1d62e583fe842813e06291ea3d987be8b285b282f920a05e9ed116cc0920f180ce305a6da048856e24c82e90ffc0da0a0c48e001417300180da0038886792887a86d807a852884245b813e1778189036c0060038886792887a86d807a004a14a210883e3f4a28649a4007004a14a003884287883fe8758b8e0a0a1c636180da792824e001a1e605ca0be10d97e1001cb8e3df862a4518006052e28606140db87883fe8758b8e85280da004800e210814a16c8173878a14a41f8c167b4a6da1568171052c2820ff8d8600480da0528262024a80d0a0e1e20ffa1d62e3a14a036801200388421179e4a17aa1e616ba0be10d8be60a0a10a1e19ed2190c21e73945eb878800e00480da0ff845e79285ea852a1d62108f7e4518f428a1901e190a0be10d864713d8595190c0920038842033817a0489ed2084813606145eb004a14a4798545117e1e2875884217a845d17ccbd64ea45eb2e3a14a21085ae16ce0be10d8be60a0848a84245af033a71d117e1e2875a14a879845e82f84362f88b8e3dfa2b2450445f09f8453024a7410ffc0da0ede972004417b0318e8d056c80e16c40db852800e210a02e036a1c6056a1d605e9e4a09dc24e01d91825d0417b80ba14a056a1d611080da361a1e28718012003884205ea0be0729ed209882750a0cc6a1378ea23fb4277097949105ee02e05680da361a1e2004800e8f080ce05e84c6080cc16156841905ec012033a14a87584420038842879814a53e82621ef8121056c4d6878a14a036a1c6004800e8f0a02e210815a82f8426072817a7b441cb08d84f298d859a12ea62d05ec00e067a80e004415b878a14a80b8ba6004800e2108c0a9b6815a41f855a7b481738428c6a74486d9056c0129b680da35f814a15584c5052e1e6871800e7b48143a3f845d036c0da13541139be8011036e1e2852a02e2e98012003884221fa1b602180c287584421c28fd63d090fa98b8c2d030e02e021a1e28528ba630980b282f84261c2886e2f48fc23f58a2e8b88f429b8a1e613188f603a9c8672381561e19ed213c80bea5380c20ff8bf61f890964378646190a19e2fba17902cc0ce622408f0198136a58a85e05f40130238012756a14a003884202ca1c609684be79280660638f663d78f5289980da044a1d611287d641c8e6602e9755044c00e004808e8529d5a02c84be7928066210a1c6096818e3d9a2ca3d7a2660368112842915e2d0814282f80ba10c84de10141433518bfe31d8bce0f1907e3f9a23634d811f15b82e9044c08e1238011036de4a852a1e61238e1902cc00e210887a221a1b6792806e08f818e3d98f5e8a1a2ca89fa266406a92e87580b282f80ba10c91be87980da842915e1378b4210140b32219e4a21ea1b62108c0a47587be464408f0049d5a852800e210a1e20239e4a019823e0638f663d78f728a1912e8b2a27e8998f42406811284280b2871889e98b811e8758b8e112a6b1047c0aea5b411331a915e48aa1d502cc84202ca1e608f9c8a72480da875844aa4ba62e166a1b62198876044a0bea5384ee7b490c2867411341f9ed213eaa6e86740db08f8d562ff8cf67b480da82f843247740db2ff8bc2894a23631640b39b88ba22e7a1b687a80ae9fd408f8529d5a023a1c6096a1e2004800e067848a524a10a35f8c72756a14a41f911682f408f878800e21fa1b62e880127568842122a10a31a808e875908aa4b408f0df8013756a14a003884280b806a10f80120239e4a08f818e3d9a26e5d08282995408f852a02e10f88422218892871a1b61f2886d004dd5a852a02e10f806a0038842878870a3f4a28600492ca7924013003a14a80b9d5a10f8012871825a0679469004dd5a0038842852a1e280b8ba601a843e1c28fd63d0a6e28798fd23cf887e86da92e8758bfe00487721ef877a3f1900e3d584c60678c8e33d9ed208a80b6040808e523892a34d84da164408f00388423f58f4200488f67219c8e2c38aaa9758986441910a22b8c3a023814a05090ea3198caa8f79471023cfc23dd839a07240133558ca6318a1e5) (ReplayFast.packedGroup 6 0x82ca0b67a383e645c8a0501dd73e00184c69cd84da15480767f7a022805a0263188ba28b48e5a380a02901dc4da01a80764388fc640380e608a8599039e13e8509a6202fce5a023ce0285140777ae9ea67b29eb60f891723da407384fa1428518c623968ca1003dec60038e5a7b34023131959e81b9fbe82c80130f98fc64038252169400f7b29a627b14007001802212980120018022354800e2109c8a724a02e01c8076756885e82f842e8758bb62808fe61ef88122008df686d8a2202380862ec877284290923dc80be05c9e4902fc08a09e80c901de02e31d8d5203a842a0a397ae82f8bfe365a236912407380b80220048006003884201c9d5a023a10a12c9e4a01d81723d9a26e88183e22e6a1b687588023f9407380b80120018022354800e210807282f80ba02fa1c6023a10a0399e4a05c81123d9a1d63d48bb62ff90721ef8c59039c0ba01a8842224a1b62ec87ca1dc90923d6825604140bf80b8022003884221e888686d9e4a2ec808e8428172930a655023c022120800501cc0ea0048022001800e1508c16454883601c80e6106407300180220048c161509152354800e221a44e2499e4a7b4937202340230048006003884287880228758b8e02f9e4a05681222278bda11da82a01ca109048c0120018122756885e82f815a024800e878802287580be79288420a1817e11d9ed28428136142a6f6400a28619f818601e85460704123048815a0038006004a1e2008a1d602f9e4a210806610ea0be41f8476a9b9ed2842a19e19fa29e9ad4123056800e001801287880228758b8e210813e756885e024a0be2f984768428c6a3e88ca67b4914209b80c644b81221ef8c3105fc28615388d643c413f0038006004a1e2008a1d602f9e4a2e3806604fa0be05fa1c60908b2105fc022875813e82f8be60038006004a1e202f9e4a019815a210818a7b48136085817e3d9a2ca3ec93c1062c0060048d5e003a1e2008a1d602f9e4a019815a2109c8a724854e5c2aa2211da10a19f8f668b2a27e44da92e141a1b6867886621d836e3af8aa1056c0228758012001a02e056828e10b8e0d056c00e0018012878802287580be792807621095423f4a28605c818a063a10a04c813614d8d3e7b4824a14d8d5e5c28cf6a888c0e8f440bf02f84a280b40bf11fa10a31a884202f9d5a217a0be10b885e82f8be611fa10a31a8b8e3e89ed2329914289b870a01f95c67e240bf2e38842993866d008e1e200480060038d5a2ff813e82f827679280228d6815a001801211da10a2ff8d5a8d687be0038842019867e3d9a27e1a08329008c00e001801204fa0be09d84d204fa0be0a0a02e10a9d5a0038006004827679280762ff8d5a210853689281fa7b4a23602f8136316818a2ef8f66008a1b507ec53689288360f5826e0318cf605881fa8f988a10a0c00e001801204fa0be09d9e4a2ff8d5a878828280ba35a11da10a0a8815b756815a200889d0a8c00e21080ba01982a23d9867d0a8c7be89f8f521a0907286d87f287142830038006004813e82f82767928bfe356a1e221080765508fd28a18172063818a842813614da24a7b488d60d1a1c622782429829d5909dcbfe356a1e221084a280b847e8428c6a0cc842a75682827b480be05186c23fe8276008c086008428309e924509de1b6200937904fc01200180db150a6ed004c00600484a6036408f875800e2109d5a0a3821602387d6a6a887a8714113003884219b8fd28a18f3e05ca92e86d889279240db036a02d008e27e89b83ba1d68bb21de80220fa89a20a882be52f9f89036c0128798006003884212c8482792a10a0998c6e05c8f5e899845a145a621004e1e687880060038842004a1d63df913a89980da0449d5a02484768428daa5599ed1044c0da879800e2108f7e451a286001800e210847684284a2792813e0198189036e1e600388423df91468a1914289b913a899a2e2001a02e19b9d5a036a10a36a9ed205c9e4a044a0be10ba9c105cc07619f411314f80c6132a41a8cf40db00388423df914289ba02e00180da82f842e550847e79240db80b866e756800614aa6d5004e1e2004976e00184a2792a1e60038842019847605c4013878a1e6001800e210a02e0049d5a0369e4a01d811205ce10a04f818a3d7a26636aa6f67b48d96a8341130038006879a1e20049d5a0369e4a044a0be05c9ed23e1a1c60a1814905cc26e031853219da41a04a4113302852a9b640db80b8ba6210847e84280da044414b2038129036cba68cf87be200a1b69b880863528771004e02e2e9a1e6001806a0369e4a052a0be36580127b4a10a9c393f9052c06a003884210aa6563f4a28644740db2e9a1e6001800e036a10a052a0bea8380ba10a8bf2aaa8405052cba62108d96044ded236a90063d0a6e1036c47e0014013001852a9cd400785280da8718172875814a0448006004800e21084be792824e123a10a616813e061a286406859a10d85ae82f41730ed814b80ba14a052a1d6)) (q (ReplayFast.packedGroup 6 0xa7041a37538e5a755417309495c1052ceda68641133028e1254540877439d4e1b69cb901fd8f643594d101dd3da13a84e67b2400f003807601f8086044817281ba5e684ea9ca0528d7e84d9a5252498de247890e625a41a6304113021807e01d84d609f8d7e044a13505cc07e033a36a135408701f807684f80060218d7e84d817262b88462c5a1326379166937a39905cc4d605c807d021c07e13184d6055828501fc07674780761319fde003842a81b8446057a13901dc00e135807e06781a202181ae9d08076135800e01f819e06880869d081ae35fa8fe52498c2163980e16286325ed81ba0979ebd01dc4d6210887e01da0228099e7280582762e881fe9b84077109a0b682c9e8e09d807607fcf4208c901e16741af02184d601f81a206784c605580c68cfa41a037867656081fd021c006135807e067800e131806209b959e0219ce279c822a5248d7e254947e03f9429021d59e30988420ee843e7539d527029cba3188ba6329828214081c244e91424518f4223d887e74f906e43da27e4079d423a6877a1d6808633a8ce2167877206c81ae06e8bea28b8f3a1c482fa8ee407f00384c6135815601f82a6808827a7efa5e6807a5fe805828635f82ba806427b01f82a6809a0223189c2e70c84d69bea01e2f882a2806a59279c850222c823609e8ce50a9c00e13184d6055844210982a682ba0b297fa0a60a18d7e82a82bb21198ad0a9c4d6003a592110808a033a6fa35ea1ce7b0925e71aa1ca0a8a1ba22c98ae630884623b88ea88ba1a627d8a76903a5ee8b942a3033808a09f880901fc00e01fa02610f9d5101fc00e018826e3028006131959e70384d601f828270ba0228069ce279c89228058a0a4dfa3090a0d59e10f9cba751850208d88b20709d3e3a68cea09ec27a167426f09b9ce2112a01d09bc44210f9d4901fc00e0189c0e00184c601f826e70b9ce279c844a08a85028078c0a2828e12070a0123a6859e40290f633a88ae37d917909bc26e001807e0038062131844210f9d4a72e85020709d3e3a6980e63b84663b2987a5ed86ea5bc426f35e800e01881fb131815f0708755050c0269c1413f08c859d01fc00e018aa021314073524858e6034063ab3843e1099cf9003c06284f80068509fde2e98c620039d1e135826e2388d7e84d8072210819e329914289b83e21c2a13201f88722239f4205084d60229c4671284c605583ce031813e057a12e2a88e9a01698ed01ce13e7f784d601ca13a97fa13221199e901ce13e8508ba62f881fa84c807244a82ba9a9a1461efa9a101ce13e2e98fc643f870a01c807e89e9f4109bc4d60038062747808a84fa1423189fde131815609f81a62e9884221f8ca6aa1a13104fc68e04f417394584c5018c06205c41fb1f19101018c00e1358062210887e07ea026754a1ae21b87be09b9eca0a08d7a5f8426f8cf84d507ec4d6018888221a887e210800e131815606781fa70c9c2e8089ce28058c622e88ca63d0901e3daa0121a3813e79c8502165413f157813ea0e41fb018800e5f88842135887e0a88d7a25480b28cf827607e826e01da32e44e83e28b8a6a27ae42a37539d42aa18075018c00e13184d605580627548287022827e06942835cf80b286ba0b60f884f23f1900e08c8599018c00600384d6018821209a827e72e9ce275385023188ba68b4a2ce396808601f9d56750a27a733406300384c613581560698062026808a0289ce27539cce75090e22e98fce3f58fc63e48f4243e900e01d8f6a74f864673e908e1549d3218582a60b4876e9a9a736752427b41e901d09dc4f61409e8d09bdec686a824b9a886c60f841fb8299e8e0f885028cb41c3154a735050c1427a94113001a4d62c598dd003c172044800e85088427f7a13e318818f2e9a64e0f941130038842135887e21a888206781c213184d6055811270c9c2e808a0163188ba2329913a3d0a2e240791be2818f6a7ef9e72063a011044c4c6135815601a90e23f08fd63f1a2e23d0900e46f8a063da811201d9c6e71ca0b2865818f06385561a3813f0db85e101dcba69b8400f01d800604f800e07ea1da870a0262e9825a14e41fb07ea022807a01a2e3825a1f5a6a643e901e16941fb004a1be87287d62e6866e955a6a5063c556a23400f0018076003813f1359fde84fa14284e8ba669883e63968fd685190fa9a987be1f4a9a284c400f01d8006135818e003a1da873a0262e3813d003c00e8089ec68728a0645c866d003c00e8079e722e38be28ad8a05003cba60f98fd63f190fa4038a067b0800e9a987be1f4a9a27ae41c38768012809413f01a813d063c4d609a807635e8252524418b096822a7af4187096a2cd01dc4d601d817335f97e101dc00605c8075023c62e023417f31892c105cd73e05c9fde84f806a4388ba63f58f42380807105cc172876a02246f806a1b190e105cc012809815b46f84f68af413f094a2cd048c5521d54077008807603941137ae9eca7b18bb29b840e781b9fbe) (ReplayFast.packedGroup 6 0x20e8c8e122817e35086aa0ae8b560fc80920ed477b4a6800e35581a21cd848a27b4737068a396003800613184d63238156065a46a198883a1d586929bb80621ff86c73238bfe3128c5604980463808df61214293a5c82910afcd0a3778cf22c18ec63af86c62f5948a38589f20af46c73b18ebe0f18d0a33c8b065c983f2266802a0af8dba1b142bf122a8a22ba82bd166c4ce09a862d0afc16e3668df9068c00e33680060af8d12166a9d64d4877a0688d86259812a20f87361338a2620d819a63198b260e961a91098991cdc55a159848a0ae939a0d1873520fcf125e341a300382be166877a068855a4a6477b1ba800d166c00e0af8d0e001855620e859a1f1867f355837ea5c836d166c4c620c855a26f87790afc00e19f82be33c866291aa6ee0688f169fda84600a8d3e13342bf19fa9d6003859a9bb81a23618942259812a0af97e65f097ea5f597d25f6aa9e5f241a38a4a9d60018d563158e02a5c837e459836e068459b19fa9d600384c6135815606993fe026808a066a6ee018946a57b859a5f1467f003800620f8cf21988d0a91aa6ee3b1872a0818d22012867e9c5404b012929920fc556207858e20ed7e65f78eda5fa4837a11aa4a0be483313184d615681569448061207d8126058eda6024813027848a069815218b41ff07f8199202cd0e122a6ee18b826a0df8d850dbc5e20db47cf1318c8e34387cd201c3ce01686c5108e0b28299df2108a0ad1ffc7fe109843680747ff7ef844282b45f30f185f11fec94e34e8b5a24a91664b547f782a884682947ef2dbaa2d1f9c62e946a0fa137a0a91f8c71e07447cf9fba4691f1c75615d856e19f47c386ea0aa8688b9636c477b04a80611ddd52a5498eda547446b9fd8839012cd0a03783c63128cfe4128e021b1a8ee012846a17d4773295871202b87591dad4625178eda515475b295a9a602487111cddcfa7399d491ccc56689047139fda3050e1e38a0e1470b2e9933d1bac54213146c734280de33f8cf274984861ed46c3081a3d207446ab78e843677c467f08c9ec210d9e8d19dc542133466b31a8e5a8b4462f18b9e9e1379e8d196cb56350464715d875518bc4e64e3461772e84e674345e3096823e78d45431588755062c18a751823672e417f3238c16508407b1f485e9003c17e9e7817e01e800600398de15085de63a417f01e817e84f800600398ae18598ea396a146a11a292178462b2c7a131185c07a05fa13e62b800e3a08dc68fda132214a84678545eb2dc9d1d178e1322149e1516bc852213a13215ca13501ec17e84fa14231880060038d7a01ea29284c407b2f08e02a0a837e8519f427858e5a01e417f003800605f85ae17798ea150a7a263745df8a48ae63a08e8aa11a3d916ce29622945af05f800e0f1800635f8d7a256892e2588bc20378c3ea778f8a1558e02384a82a40883b2a5c849e066859b0949695155d48ea82949512ddbee6f88eda6fc42d357895de3b695d105fc00600382d205f8d7a12d98ae15594922dc8e8263a85426378b3e8fd819a9379e466258e5a1dba1a9155c00605f8d7a00382d212d97e2133858e603846661e8b723a098ea389855663793525ed8a5238596f260d8dd2162c2fe5ba45573b698ee151c72659c45379b99aa112dc17e35e82d200385365f898ae12d98de2cfa4de8fd819a0a28756625856a1db82ba75044b715198ea3a0aa1e9fd80ae60d83be37184b6585454700185433b698ee14fc05a8ff414b685814a682453705f8d7a0b484ce5f89492163834660385560af45330198105134de4213d9df1132c9f627e83eb308a45905fc00ea5c800e0b4817e62ba2920038bc2001a82a3808e123a09e4627398ea6348e5a0faa1a905fc17e0038bc200182d20f18d7e25b949e25ca29a082a9de12784a2a0a8e0238483be27383b212dc2ca06644a362c98aa3b698b5127d6125868eda58743eb0ef89a679143bf7df9dae2149f7509dc27682d84f27b2417f003a29205f87be0b484ce0fa82521d581c20ef445b63b98de3b698e9100c16215780d505fc00e2f080060b484ce8a6a82a3808e123a089cea5b80269c1817e068c1a20efc3be51a417f0d1817e22b867615787550efc43277ca0b2530a0a501ec85201e89a60ef417f05f9ca27539d527509cfa3188ba2546a8d249543ff82ea0a62699f0d068dd4206888990fadca27539d52750868231888522e890890eedca20eddd4e2149d410dbdca2093849d05fc23e7909e3e05f9df10d1c346728821e72e434708a823e765433f08f9d510b4c00e02782d20cf8d7a0d182621228076603a702160a7fa10743470b4800e02797290cfc2d2a5c800d0b4c00e02780060b48d7a5f8a7f63a098ea0bec2fa068844a87442fb0688e5a112a1c90b4c37e00342bf0ae9d4a10d9cf90aec44a10ca0ad0a9dcce0689d5675089a668142870a080f6676428309e8f2203d8eda677427b59d8eda5a041ff71f9c5e2699c2506bdd0e7549cfa1378596404900a8b2a266))) (q (q (ReplayFast.packedGroup 6 0x38b98ae524814e293a86e6918d3aa119e161338852159a1327a9a642236414f62b98968a6a1321dba5b2634405332180524a3814e16b9e1507ac00e068808202880be2b68e8a38b8e3a695886613184d613f8156159856284b814e05f98ee61e82a606fc6fa0e197b505fce328638c85053c03607a81a502fc0a20208ada3a28e3238b8e3a3a081a2003a30e1778d8625c894225680be17ca29a84ca84684f9e16133885207481bd04cc09e12281a6838815231a8fa27a940bf84e84c61359fde13f817e159a9a2136aa4a81b9ea684c9d1e1f4960d028c0a204c8082068a13e00198ea396a1468a4aa1e8c7814d028c0829e784d61318156003813202081a2028a13a0a981a602fa25281ba5e65f840bf251916605340a302f800e1318c8e04c80822ff80a22028d35028c0a245a8081028c00e2ff80be04c81a284f9fde2e984d6131815632381a6009802e02280a20809d1e84ca06e10aa6563f48f3e3c9a136106897e34d8c521de441b0688dde0208a527119c4a0038d2a23384fe288aa3a0c240bf00184d6131815604c8082068a13e00380be62b98ea396a14610681a69378b3e625a9a218a441b13582a7009808a080a87502fc0060688132020800e1318c8e2ff83d634b873645a84d68c2a13284f93fe02fa8a904cc082068a13e00385de84e8d8625c896625681323438f160a9a29a1c48b7284c9e1674788521f4988506fd8a25ff948206f9ea50a9ccfe343a13a13184d605593fe069a40e009808a84c841a747913e1f497d104cc0821778d86250895a2598972068a13a84f800e00188a28a6a13217a84da04c9e16133885215982a6520413384f8b8e027848a069a0e204ca6f6401924a3d0a14624bce5a88845eb06880821778d86259895a001800e25c8942228a29a84c8a5284ea13e1c49e161338852323988635087d217aa3051c4e29a84c8a5284f8b8e027848a069a0e200e81527a9aa4a1c49d1e10687d26d5a06d228e13e84e8b8e13184d67f7817ea92a06e7369d1e2f980ba5f697d65f497ea5f9840a2488e56aa646775f9895260445df020aa7e003408306880821778006068a13e19d808263a8e5a198a14661e9836a59a32a5bc481f7d08773273881d19dc082068800611685df3a08dc6053c19a60d96160b782ca7d04083068a13e001800e0538d0e377866213f85de84e805a8a4a6ee938a13281b8d2210e9d1e0248b7211a8126957a1464d9a11239680827d045df24b814f068a13e001886600385de1368d063448cfa03781de1dc88a284e8b8e0ec849e19d8006a11a1461228e5a83898f2617a22237582f644ea2669bd911a0538e2a1bba9b1228c7720688c4a21bce02384a82a8a4a1462739f4284c881f26981991dcc00e1ba85df068a13e219800e2078e82082889a323886e217a8469fd85de8a49e1600d809284c81de74788521dc950d21bc4d6228803621b481f068800e001881e20ea6ee81b83fa61798623b69855254c3fa617492f003886634280de312a462012886633f8d0a0378c4a4128dde33c84c613581563808485228c92a84e8e823718e5213184fe0ed8efe3058d0281ba5e6228492b2ff83b622649271dc893a35049239798db123fc42a74748eb3ac9e15236c21674748a384f84d67f7a8062e9a1320f88fd63d090fa32b8ca22118b4284d8d5684e8c321ef87d225e827e747486b08b9ea50a9c21a7a941a3068865e21a81a23a0800e0a992aa371983663497e222683b630587fe177a3f6a11aa1e62b83be0b296150a9c1a2226820a0a9489b4928e810a9c1a23a08dc62198dc20038db64ea82a621a8d860ed8c1634085b21dc87fe220c31651a45b325e8ae63e784fe325848a16c487774384de73e486f0148b3a069486b41a81a1219c3c60f384c5218cc8e892a7da11c485f2ff837ea5b84ce00d83b520cc1d212283450edc3ce32381dd0a9d262471858e3ea41a30ed87c606898ea0ed82a6198987a58588326378b3e5bc819a20de4be60d4833198961600384fe4aa92a620d84ce027883120dd2aa4a98c8e11c802a20ce59a496480b1588ee90edc1a20ed98ea63b8e1e4d497b61d596f21c58dd660d858a61e43b70a981a2003800634e916a11642a70ed82a61f1c7263b1477b34a80de0f3856291842a70ed81a200397e20a987c652442a700181a211683b60038bfe0a98bc28b592961cdcc8e15991b634b42a70038bfe00181a211683b613184d632385660558d2e2a391b638088328c281a6a92940e289809a0a946ab19884fe4a58662323847200aa96d13fc4c6323a4690edc1a2603949216397e1068c00e00181a208483b61368d0e8e5883a15084ce167900a89984fe361827e09a8756021856e0ae44ff00386ea15092950a4cd560df82910edc1a200380068e587360ed877a361a87a258a29a3b182be1ca84ce348827ea11880a0be84fd128c03a00a81250edc736068a3960038006207877a361a87a25289628a684a20ed84ce09a8756a9b862d0ede396) (ReplayFast.packedGroup 6 0x78fe273e811a35f80222f08c5603989628a6a82a3808e1225640e70468fe2007a06e73e906a48e8409008c022039401f0468fe200782562ff828205287c61aa428322693220ed425741a807b0528d221ca9671007c11a3f8801e355825608282828a4929a0df82920128a5a01e856611b42833128c3e3808e1237d87561318c8e1358156158a69613fa5521a4a7c612142570a0885e095804a19f813918fc72a34842573558c56747a13609585d753c94e204e890634294e90a0cc4a00384d613181563808e82201818d007cc4a315811a3f888660038d7e00782825278962a77a29a082827aa0a8e0238489ce0df819a0b19f7e0ef9f8639699ed102c25204e401f3f88d7e04684d6007828209a82761d5863234842833f8811a003906a48e818f09e83a204e408f0a099d9007c4d67479fde023801d026d4f20e99431023e13e2e9a14235f826a7a9aaaa9a8401f7f784d6007809a7d0808e974401f84f9fde2e980ba7119c4a13584c605581a6210818e9958c5e2d08c623f08fd23f5840a850a2e23cf8f423558bfe1018cae84d84da3968f2613fa14684c8bba21c888e007868e844863e84b442301a9ce9046cfe20468422207a0b281b88ce1ff8b7217548cf207a0b20468e02175ce82175a0b9207c4220468fe220788ce10d87fe8728b723a085d687448cf84fa13a9798b723a0a146175ce5a175481f108a972207477337b8dfe1dc481f108811a3f884d6710808a20784268089c2e38087f63a0a02a09f8e5a468a019207c4d60229c4684f8e023a0a14639687f62339bf91fdcdf638480ca1dce35e04a44233f8800e108a06e73e80620ae8bc2a0a881e7c3461b4b8843610c9d490d2c7727d0411b3f8800e046861a24a87f6361a87a09f9df20d289427c347f724a8fe2186811aa5ca0b2135827e09882e282aa5fe2c587f60829bca3968e0282e492b3f8861a81b9cfa01882ba2f0a82a7c38fe2003881f0df881d186c11a3f8800e108861a10d892a361a87a09f8942509492b108a9723f8811a108861a10984d680887fe09f826235fa01a4f39e722c584f2380892a80a8e5a1ba9a99186c00e1868d86a1e827e785834a7d089434d9a5ed186e97284f84d61319fde022827e09888ce0558d7e4f38c56380892a8518e5a1d59af60498bee4d98619233c27e2c5a1351dcc34a78544233f8800e23f89522338fe225388fd046cfe2250877282c896673e80922dca0ba396a9728a483f204a811a3c0936648583fe10849673f8877281b89420ae8bc2a0a8e02384a292256c3fe2738199207c34a77c47732508fe221b809220784362dca292a5b812a046a1a68748a564d987727de481f21b80922dca1468a4812a046a1322959366207486f21b843610c9d4a2f08e12380a82a8a49d567338772750486f747843a84e8bc221b494f254894e0034953254843610c837e7524953747843a0dfa139233c43610c9ca27528bc2a0a88cd253dd1e785843a84e8bc2a0a9309250cfe213584c6055894281b893a01849433f884d6131815623f893b02281a626f812923fc06223f9fdd14cc0ba14c490b001842a10ea02e8758bc223be82a0d29f89106c41a765822672848dba738d3d1dec092377877a3cb45f39fd8e8115cc5f277c446f11b940a5018eda67c83fa6cb43170c5813902bc0ae15ca3f68a68a463cb48cf0d29ccd229c34a7c3446b024846a04a48a31d08ec521fda960ea9521212c2c67c39f821489f71211d9a266a8eda66b480b1d0a50d1feca562098d6e48c477b29581291cddafe6bc47131d0814d1bec8ee56ea0fa870851a7af462b82aa0fa143a1c106fdd0e06f9d5116edd46728822272e451366585ba50d450b144850910bdec210b9e7117cddce10b9e3917add967a39ec20e19e71177c3862f9820272845af86ea01a1119d45147cbe608045131449e8e1419e9d144c51e144a05d142deb6828850a83c446f69d9a7a3b69a6d106c21a08e9cb9020de4277c850e783407b01ea1be0209e3d0fbd14e104841611ba93a2d5a5d90e1cbe62e68c2e955a645068c1a247042a73a78c928ff41a3068842e10e9ce109ec27a59f42032e684469cf866d07add0e754851a72e41bf1439cf9068e01e752842a82b417f26483ed028c17e028a0b6141a10105fe0f2866850e828414fa9c8b063b389faa0940bf8cf893aa6b40a314885168174083212a1a901ee506213884678c405382a9cfa82987f61f29b966e78eda6e8400f020805293581a2003886602880822b68e8a0148b4a05fa13a02f8e2e1fe9a567119c4a2a58e820538bd68f18d26630894e6259492242a13601e88a602ba5b2902407b21f807a84c414f02880822b68e8a38e80be00381a221980522d2817e61e8e2e63b87fa69584c6135815615985620a981be84b405300381a202080a202f8ada3a28e3238b8e8284f886607a8bd6014a13a62b814ea6e98968a6a13221187d2214a136747827e785414f068800e02880822b68e8a3a081ea02fa13e)) (q (ReplayFast.packedGroup 6 0x35e92963f88d7a07e8011030c18a0309d1d021dd1e1859d1e14b8085007c01e16e418f9978f2d03ac0ea10641872c585ad060e736004417b7d0a146187a11105cc632528416b0d188e904cc88a46f411b0668aea70a8aa1042caa21a3816a34f408f0239691039c4d22229ca246f9e41014c05273840c321aa135023c1720899ea5014c3e2750401f0079e360859ebd007c24208b9d95004cfe2004a1e282fa14a0078052875843602380c202480e679284ce04286427b4878605ea1e61ef854a53e410b8528436792800e87880c2871884e67a889e2f688ed039e14a8758436007a1e202380c26828b8e046848a871a10a0398c6a1ef9751030e14a10da02e13584c6030800216587be404a33e8b2920a7b440c313684ee13c84f68679ed287981d21c68ed1023e14a10da1e24c8931a2e38be6756808e056a1e60309e4a133823e0198c8e73993e27b487d6a6a8566074a1c62f6aa22749a3c9030c43602ea1e22e3848a84284de36c408f756a1e22e3a14a80b808e01a818687140533f8801282f8052756a9720149d5a878a14a0078f8e80b84d6042a1c6203827e5cfaa4a86d8842030410b68280e61ef8802440a1b5039d9d68cf89120729ed1014c01e003a14a3e3a1e201480e6871815a8798b761ef87f286d837e792823e14ca62a1a040e73e3825a682815a169a1e64048b763d487be0e98109014e1e28528f8e80b84c601483e61ef8fc23f48fc68b88f3e40391be8798bfe8b58bbe86d8f268718cf67b4822a477405302ea14a878a02e131806a0f98fc23f4a2e23d591be0419112879825a7b48bfe33da1c5007e14a878801e8758d8635e8be62e384364cf8c2e7b4912643ea2e2899901e01480e61e1811a842969a792405385284362f99d5a0239136382a10a1229e4a08f85a5007e14a8788c563e38132756801e3558052871a14a878a33e7b481ca210879104ccf8e056a1e6355a1c609685a6404a26e89f83e63c9832a80b411b1178bf9039e14a10d84c61e19ed213ca2be482408f756a1e22e3a14a80b806a19ba2ce3f584d608a90fa7b48c323c2a9a9007e14a35fa1e6203969e7b4817a8cf809213540133f8811a004801d01eda0a01e8e82371a40236899ba0669a1a0b3a47e431904e0e499061a899c68c996f1004c0123f8808e3618d7a039827e0828962252875613384d69908c8e15882be024865a0fc40e73f8808e35e8012039877a1f340e73f8808e35e8d86004811a039813202485f22118182323892604a418313380be026413313584c60558939039c8660038d1233e8d0603781de063408f3f88012023a97203984d613184fe02281561d586921b140e7a5c86e9026c62ea9e408f0048fe235f804a09f8053a5c84d5012cc5604a402309d92f5004cfe20468012007da0a00383a659e4013008801e0468fe236182820128212a1e8962014808e0268846004859a82c9cfa82b80e6122a29a77ca0a61f48852672409b18f8ec5004cfe2046801e008804a084a87a3618962014808e252828209e884613784f2004a29a026859a323848a3508b56a0a846e0c483bd026dd0e12283ba11b4013135826a79c83b60049ec5023e06e747a13a0958be68a68201014c01e3f88d860128962a1e82120468022136840a168901244b805273ea0ae0398c368a687d2829405313685a2404a2ca89b842244d80ba87284062cc80528a684868698566122806e7b0818278e4053995a01d012cfe2046801e0088d86003804a1f1866213fa2920238132014a0b273ea0ae82987d230d912a421a92ea4c88422049df1014c4de13b809a20c805283c413366883a6595408f81b8132095404b3f8811a00780220a08d8604e829221181320129cfa82b823e08a9df27a3a58e3c2a56282992161f489be023404b09484de361804a743413384fa06e747a13a2f98b8e30b912a43f820204c848a08e9e1504ce13e84e8b8e81b8be6133a0e204c8c6a8d042030809fdd0a4cfe2046801e008828204e84da0a4840a118a0b273ea0ae08f822a2e39df27a3a846159a0ba19aa05d118c4da10880ba08a84861599ec21189ec5121c4cea11809e0fc8b8a1658db2403a1ca83fa1d243f892d108c4da7539d4a2f98b8e30b90fa4078595102e13e81b9d1e84e80ba118429313684c615982921029cfa08a9e8d102c3b608a9e721479ec10eddd4e7389d4a1c29cb90a4e13e81b9d1e84e80ba2e389210a0cd862198e8236d8dc6370889a4ea820a0a085f28a480360ed8d021d685b10a0c20a3a08db62198dc24ea8dc636184d613f81562ac81a6a0180360ed8d02304934616c425784f9d1e84ea1322e387d201b93e1014c72a1c7a24220c862d012c1721d587321c681d1008c01e0468fe20038d7a682807a90099ba6868392641a552671941e59e401f0468fe2219801e09593222ff828205287c619884fe2f0863e918401f007a0b23f8a06e73e811a0088d5682a825a039885e31585d6012a2922968051039e06e82c84227ef4023) (ReplayFast.packedGroup 6 0x7859e4277c82925a79d95012c04a09042bf30188f20aeca762a592710a4de1677c8426773424309081ae018800e002814a126826e0a48e020a8c062002800e1d5828a157a25a2678b7e1a182de1828ff50a4c00e052849a2ed8c820f394f605a8cd22628982a678c461fa8b0226581c228884021d5426f020829e53d424306b8062003800a358849a33180820a7813906bc00e1208009039d9fa71e408302080e684d85e275140e7090824e747408378585e2728400b002800e02084a602484bea60408314f808203981ae0ae81be05241af0ae80e6020800e0028bce052a82a3808e128a489ce0a48199039c082002800e12f81ae8a484a633481be095821203942578fc81da53d41af003800a0208bce0aea82a380a292272819a9ee83fe21b97e206b93ca0569f81070d3224324083003800a2f383c60209672900a3fe39b872a29e8c7a38f8b522e1a9de0954083003800a12f808208485ca07080e703981be81ba0e28509d1e42d9e15070c00e020800a17281c1062d90a6408eda6434083003800a12f82a20ae81be331813a09b884602081890aec00e12980090a8c00e00284be2f38d6635881da331813aa0a8e02384a29227394520a4c86e0ff418f024818d095c4ca499a30506fc61a095a06d039c25606f80e5095c61a095425f0cf9e41095c2ba73e41bf16981ae404a2ca06fa0b6840a1ce137913506fe64a4f14083020823e06f41db0db9d1e785824284d41c312f94d5039de160399df1060df0e13d9f81057dd260fa40bf31f935d028cc22179400b05781c213080be028800a669809a09a825618a400b02880be08481c2130815e136858209a82620608592404a2ca095800a82a91be8704183095a135028c0be07084c2057949e06080a259c872a9b2809a09a8d8218aa9de2c59311028c0be05781c2130820a060884609e809a028818a09a817a360862a3808e1237d8b165f7a66a4e0837207981da2c6418316081e234840bf07084c2057800e02f8292669809a028818a05480d6060a4028ff872a2a582061ec88862f7418305e814a53d836a4c8931a3348cb63338ffe432862a2608e4e262417b70f84f671d40bf07084c2057800e0a48cbe02f8e922c1aa7259c817a377872a2d4825e026862a0548182a07820623480d61328a21097d67201fc72a01f40bf0038cc6211813a026818a094825e06b80be18a429305781c209bc57e136863299f42572c59a09070c332057c1c20a484c2018825609f8262057809a160826d0a4c5be09542835a983a6603426f2c59a95095c1c217641df5df83a263941c712c800d070c00e17084c2018813e358815e070826202685821d586322c59359070c5c204f804a018418b81ba0e2143a141060cd62315a1c282aa0fa8cf8e6a751417b9d98e3e23d8d822388c562d985ed057e136184a0a904fc7fe81ba5e684e406323f806281b40b3179a3a1004c42e7a3400f004813e95d8012003813e062800e02c813e878a1e61229e4a11da14a0ca8ba2140821e49584ba16740b3003a02e05ea14a04f801295da1e605784d602c8182140818ba809ed1060c12266940b3878a14a2e9a57602c415f80ba14a110815e87540b335e8d7e567973e02c9ed286d9d5a08a938505ec01204fa57604f800e80ba1e2001a1e6318817a170847e792a65205d85be53d417b004813e14a800e9cda6d60a341430e281c504fc00e842a1e20048182852814241f9ed213986da899900a04f4143060800e878a10a062a14a133814231a83c20019c8687984ea05ea1d62e38be20709a0a4c7a2d21659012402900e44b9d2243d845643f8c32388a21e0c9a6e228da93d070c00e8529c9272280121129d5a0a8a1c69b5800e8798006004845232782620b9a84e7b4917e9ce417b0609299050c00e060a14a062a10a8788012133814241f9ed213986da899900a165859e08d822a8719d5a3558179062c4c6060c00e842801206080da879418300380061708742867851616f85aa21f417b11792c5050d29a35e407b1549225003c00e1f180129bb853d003c01201e8256004800e3f88121027c142a5b40879bb8075003c07a3f884ce027818a17c814a060821200380129fd83f2a5b87362d58b5e2d3841e00f80ce4d985fe021817a0be844a5e082c27de407b3f884d61318156004807a1f1866234f826d01ec0120628fe213181de003807a0a0855208b81c213142833f8875509bcdde13196728ffa93a1548e4291a420395d83ed060cfe200481821358202095c4161048b5600983f1080cfe2004818204884cd077cc1615683d501dc07640a418300481829bb80120778183004818202782029fe8415080c1821228fe200482021c98ece1618c1a2d34203060809e3f8818a004a7f63a082d211483f22d58b4e02341833f8818a0038012060a472080422f9b581f9060c1823f884c60488011080c07a07ec26e7f79d1e111a139062c0120628fe24fa41df3f881cb15b8755062c0123f88d7a0578fe2)))) (q (q (q (ReplayFast.packedGroup 6 0x88d8cd691e802e018808e99e40370f3809a4bf402f0f183f200b803617d8d16179902d054c00a0038c760258bfe34d893e3f9409716a8095032cdde3bd40973b78001014cc760f18bce0ba40130ad85f5000c00e0328bce014800e00280020048096032815212f81be052a29233482560a78646a8840cb0258012000800a003815204f814a03284c215981d23348d3aa888b7e237815e2958b11057d9ea68099d61e3876e05740cb03281a30228262a0340cb032875615d8d3a0798181032c14a00394f69ab800e682931a032a2c6675870e247a1ba75187d286840cb31d8a5645d882630480c9054c6461b24097004800e025815212f936a8c041530008152025801200281ae06884c20a587561588d3a231a3aa1288d3e267818106bc096004828a068c002054800e004849a026875618c8181062cdc61b341839789a09054c152004800e04f8bce03b417b8ce8d9e88541530258002003800a31d8bb61b28bfe3f98d2e462a3aa0ae8cd5025c012000800e05484be02594f61938169025c00e0548bce025801203b41530258012000813e3ed40cb0708e164c885e5025c012000800e0028c762ed86ca9a78bfe3f98d2e29587a688d8cd602580ca0188df60f1848ea5b915a15e802600ba3621c88309032c00e0028c76004a69e2ff800234b8fe61e9a2362ed8cd602580a302394f5025cbb6623803a2398a762a28a9602c8e8600c80ca1dc401316f800a000800e31d80121538d3234e87aea8880a212980960688331025c12aa038a560258815004c5be000800e02884a63ed80121d084b215c821a12085aa1429521028c00e00285aa1b24023008824e02840030038cbe331800a3538d46354817a000818203b829e054827a074899e062838a20e4183003800a3548cbe3318d4603b8315054d21a13040ef04f81be014c0920fc400305e800e331800a3518d5212f849a04f800208482621d58576211805221d81521379fbe03ba0ad054dfd683f80ef2e68539014e06e7f7a13a1479d1d000c00e331800a3518d5212f813e0608cca0be817a054849a3538c7604e8002211827a01492461fe828621d40533538d527129c4681ba1368388506240891a245a12e4c599f667480d642b88de3e54003002800e3518d5212f813e331813a0608cbe35384da4ea8dda03986ce09e80d20008596404a26e014825a03b87c1000c13e81b9fde84e96c6000417b0038cbe331800a3538d46354817a12f848e0fc80922a781be05a813905ec00e331800a3538d46354813e06b84c217a821e05e827215085a6211901213ca26e7ef974282b421f04f85ea087802106bc00a0038d46354813e331849a026884615e872234841834c9932e3b6931105ede1677c82be78e40d304aa36a29580d2205415f78ca0a6805838686940e72928dba385404b2e6892100ec7621d99401008c236765400b003800a012a7ea0088546896402306b8022002804a00380e6123803a04f8546669403b06b80223f780e6002800e320804a9fa848e0f3a3fe151a8c211c99a600e802a0498061039c00a01280e6003800a320804a9fa83ce06b8cbe3f7a5a61c9847200a9d263b0904a1ca8cca123817a04f815e1ea879609282769b2417b3f7a9dd039c2a61579671028dea6088a135012c00e002848e003800a126804a06b813e0608c820f3814a4c89a0a028967a0a4831203987562be839a896899e64140e7012818206b800e002849a04f9a0a0528cd20f38c824c8967a0c480a20a4832a09b82421d582a21578e7a89699a6039817a1a3431304f83ae53d429304f9a0a17a829209c821e09d94f6669a4f2977421f087827108dde1608d9e35028ca1e0284183003800a123800e3328181092e06e7f7a1427a9824a84c427304fa06e7f7838684e425f00b85f5060c04a06b813e36081f2002800e126825e252896e06082720a485ea250883a509834a19088a5060c04a04f827a003800a126832a0cf828a0588756157a25a211899e9d4820e0c4803e0b58181097c00e002849a07c804a06b813e0be813a097812a1ef834605d88390d1c13e7859df27739e3a1348001097c13e0ca825e0cf823e0569df10cfdce273e85de752432b04fa06e7f785de84e40a327f8a1a0288e150afe63a7654243232816d07cccc6003404b003804a1238009012c00e01281ae0af8cd205281f221e8e020ca41f3003800a090804a06b849a0af8cd20529c422ed8e020caa60aa4088020258c5a07ca6121e6432b1168eb612d82de0ff93ca0cfa7b90afc00e002824201281ae2ed8c8233583460ca880e25d82720af91d50cae5fe0038bb60028c82335a60e0f388e24328e020da8c460ca8b850dae5fe0038bb61268c5a2db8296031812697b875600b8afa06685fe89683fe182899e4be860668c434701285d9093c24e0879ebd012c00a0f3800e3208d622388bb60908d660128c3e2e190ca38083290cfc4267ba432b12687560a58afa89686921a18d9d0bed9f267b8eda6794293) (ReplayFast.packedGroup 6 0x3338cb68fca99e260875e2c0a336305a7d62a2a825002c5aa000800a033803600b841e306818e8da80c9002c02239b802e00d800e00284be07e80960238139002c02239b8036002802e003816a025813a07e876a12385861c885560e983d1025c1f2008409305a84be07e402300d800e024816a12f81fa0084093002803600b800e53d95d207e848e51685861c8839a531400b00d802e000800e305800a3538d0e0308002003841e009a30207e8cc604e400b003803600b800a011c4be07e80a1008c02e028400b000855a0038c7600b816a1308bce008800a0b4403700d80020f2800e3518fdea77802e0118d66358a6fa030813a9c180263028cb226680927208111024e302003404707c803716a800e0008c0a2ed8c5a00b83ca005a7069be8026011803642e8096030830e0b4a0de8ce80920628e85025c0020f2800e2ed8c0a9c1804600d90ba9be802e02582d205a888602f8cd5025e70601180b1024e7060118bb6031809e13040379c180463028bb63168a560f28c76456a69e432862100bc00e00b84b2024402f003809212f803600b810a12680760358d8209f81fa025820a211410b035800e02484be00d802e360827e07e82e634840d700d800e0008d629be829900bc03600380023058d4e00ba6da0a6403f1798de500dc00e02484be0008036126803e00d80d39bb800100fc076669a73608b403700d803e151404b0f28c0a2eda8c2316403f012800100dc00e02484be000819e12680d20528b6a107803e03380e207ea4f22ed8c5a00daa161618c7e31e87160a681920d08a56065819e1fc8e020b589ce07f8119034c09200080d23f7800e02c8cb633383ca432819600384be00580d607e80ce09fa65e0498e160628815035da0a59e83a65f840b332d8cce0f28c0a316a21602c8a56432899a29b8621034c002003800b3058cb633383ca9c7833a00f804617d8009032c122130409316f80924fd8001024c0020488091031cc820f28c0a26580b229b8111024c4c24868289020e52e009a71d018d6d65b48eda5b2404b15b8ec500bc1ca000402330583ca34a811d002d0ca1798179000c00e00b8cbe000800a00b8d0a34380220038d4e0248206a7f8b6233f8c764129d269384023002800e00b8d4635480d204f8002343802212680923428d4e02694d2668999e2439ebe86ea01a82a81b201240230248002002802e3428d0e0038d5202080c6130932a003800a00b8d520318d4604f8d4e0088061031c00200b80820248469020c09200b8002003800a3538b623428d0e3518d5231d808206f80c613091d201886c232f9d25018c002002802e0248d0a53a94f20038d4e3518d52332a67601840c7003800a00b8d4e02480022d88d0a34383c62f387b6031872a08140c7003800a00b8d5235181be3538082024800234394d21238099024c002002802e343800e3518d52032809212f849a098813e02680973d8a6c9024c0ca000800a00b8d0a343800e354809203180d202584c1034c0ca193800d032c002002802e0038d5235181be18f8755025c1d2058a522083409300b800e0028d4e3548295018e1367afa1ba739a0a900dcc76067aa1500bc02e228800100bc0022c1800a003803600b80ca024809622480628da808a034804245687f5018c0623ed40af31d8bfe3f98d36237830d025c00a00d8092032809600084c202b866223640af018808253d409303280d600b803602580020038bce12f848ea0a8dde19883f28a480924f481da514815e02680ae9f28dce38fa4e1032c02e00d8002002810a06780ca130410b00d800e2f384be0fc80920a740d700b8cd200340cb1d587e20a5402f00d8096000800a0038dde19880ca00b80d604f99a668294f63ff839e84da0aa64187e613b84f21caa4e23249ed5035cdde31d8bfea858fe634da2de1e98a563808ee23798a72239a3620d380d5032c0021988096003800a00b80ca04f967a67181823bc9a162929a0266e80ef92f96f1032c66231d8bfea858fe634d8a5621884c20658602a1c82620aea3a900bc66231d8bce12f848e335a47a03280ee94b802e669a75202640cb1988c762ff802e34d40af9ee83fe137a0f67cd89a684140370258002003800a31d866205480ae00d887a22180ca34d8986295a9a61dea9ce34f84c1032c886235a23604a81be05a94f500dcdde2c1800e31d89822f7a99e9468d1e91e8e16981a7c603b803617940af0008152025800e0028c7602b893234d8b563b180ee18f40af00081521988dde0258b06003800a31d81ae34d89763048b6a0328a5638ba2de39e8dc602b810a09a81d2130410b070827e130816e34f810a92c9c3e70b9c1e7119c1a48b840d070c8221b3828902bca5602b8b72a6941af0008152003800a31d88d606b8cd62f3813e3d88d2106bc00a0008662003802e000813e060e47a060402f3478c762f3802d057d452542950650d952692f9501054c0021988096003800a31d8bb62ff8d362358152475880e)) (q (ReplayFast.packedGroup 6 0x26380be5af973a5c796e20b38da61e88a2e37589b2431904e437a3260bb99125c040bf0e8809501bc06e05d83a25d7973226b96d102cc0968d380b255296f251680bb8a986d256240b78a986d256340b3a9089368d380962bd8c021d3a5b2066898e2a9804a02c8e1e5bc80b60e896ce5d6882e1b497120c9a8968c940b70e8974502cc0968d38a5212a83a25e040a30c990e9025c0b252480b2585874e96c80b202880960668a5212a80b61b4809d02dd89a617983a03d82f60b640b30288af61d3a5b2066898e29484aa8e480b251c9496521947651f942a8f787a237582f628ba21902cc74e96c8a528e480a20258af63008a7e066898e12a804a1b4808202c80b657d960a57e960236987a2aa68dd628b90e618c810e43140b728c80ae0b2a3de43490da4288f4602d876e03d87de8fb984d02dd86692f984502bca322bd898e608981a60a876e02b40b32bd898e586a8aa626985e6318a3202bc2f603d8dd654440a31d3a5b28d3819a29484aa1b498ea027d61660d80ee61e40972bd8a52012984a3758096621809e8e498ad027c74e96c819a28b804a609984a29484aa62c898e62887a2581a3de0bda219025c04a8d398ad024d486059909d01fcac601f40833878e2a61f407f1db8a2e369919626a407b20b88fa21640778d3838e65540670c9806501bc3a25d2406b4288c89019caf2429a861014c3262bc404b2b59339011cea63aa8e1e38a8dd66c4403f38a867100dc036a7d9cb500dc25208c8246725402f03f8665008e54207b40170059471007cda61749035005e3de514400f078a8cd002caba22a4007001800a000800e0058d961299591005c0060009d5a0039ed200580020038006120a10a0078006000800e00d84a60a3401f0009ed2007a1e6146800616a85be534401f00180da00240170858069001c0027568006003a14a005843e80b8bce12fa82a0fd4017000800a00780167b4401f00880028529d5a003822a00fa1e6140802e1689012402a26e3d48f760078066875401f02d80020038bb6358a1c622c801e07387be1f2813686d9e4a224a3e900fc22a02d80020038d4e351a1c600fa1d5008c00a00580028529d5a00da1d6112800a7b4822a008a1e614085a2404a26e00b800e000806500bc00200b4023000a14a08a80b6112800e31d8c1695daa6e008a10a0518046000a14a00384be0149e4a22b8049019c48e19ba02d008cc1613684fa1398d32008a19d012d34a3db404780b9d0a19b4037000800a7249c8a044402f852919e8424023842871e01e400b0009d5a003a0be00280223548d6687980668754023000a0be756a14a10c8022000a0be756800a852802e8758be610c80ba0038d4e871825a1f5a63216984de404a10a3d4849a011402f10c80020038d46358a1e600da1c5002c00282f800a00b804a8754067120a10a019806b12c9e49019c43a000800e0999075012c002756843a0cc402f0028002756a0be003802e120a10a012a1e60719e4a17e8069012c00200384828428bb6756854e01d86ca01b88d602b875e012854e1d092fe918402f002800282f9d5a7b4802e879800200384b2792890a000800e00184b27928066085826614980ba9af8fea3d58f82050810100bc0027b4800a82f9d5a01b802d01dcbfe16a915100bc00e3f987be00084b200b9e4901bc002003842a01ac4a680b402fa5880020038f4a1208a0e842400b000a0be756a14a10c800a008c15a879400b000a0be0029d5a852843202e80228758be600ba1c6096803f1f585a69a2801d00bc43202e8002003802e98c821208fa6ae792402f000800e13684ee137802ea884023000a14a10c80ba00380223f9a1c61ef825a0078f56406859213684de1b2a10a198a259007c00200390720419e4a01a84be80b400b0009d5a85284327b4822a13c801e875800a04ca1e5007c00285284f2756822a10c888a482400b0038c760009ed28529d5a2ed8fe62ff800a007803a2958c7688d87a6239a61a2068de600f8dc61b3a819002c4f208a8432000800a3d5901a164404b141a621011d072792403709684f604c402f867a10a1c7a259008cc762358bfe007e4e634b400b1ef87f2444806e86d4003000801e0d98009007c002002801715a8755002c002005800a9b5401700785c20078022005800a00b800200384b2120871214d82d203a81e9007c0223f78016002802e00083ca003801e00d814ea77804605a8092126807601f4047008801e000800e00b800a0058036053820201d8172547839a50d403700d816a030849a3588076024884500dc13a1dd8076123a73607e401f0088fde005800a00b8002003801e080a3fe01d804a6698092548401f14d801e0b4402300280d1005c00e3318015007c16a1268075005c00e00584b2003800200b800a005a7360114017002802e000800e9cd8022007803612084a6334833206180169bb951e20986f900dc01e54894f607e848e0208075008c00e000802e002a7360f28cd2) (ReplayFast.packedGroup 6 0x10483068ec4003000a14903acd3a5e196a659e975a337a0c5036ced6000403f1bd803d02dce2a02d40d73328ac20b8896237240d336b970d033d79e0e695fd02bc0ae0ea83a651040c3171819603040cb1bb86f697340c703183a60eb9499031d61e0ea9461030c96e04540bf1bb86f65a240bb64c838a5bb40b723d8cc102cc3924cd40af2d195fd028c082027e6f25ed40830e4a5f101fca7e27f8fb901ee74e0eb83a651940770e683a65ed406f019878258640670e98fbd012c962ab8400b002874e012405350b963658e8abe58f964228b8da6439a42e43190d242c90a2aa58ee5012c73e3b1401703e88b9002c00a005804a0e28082005800a01b804b1ab874e0128052197800a005806601da5b2066898e290aa12294998e64b82ce92890c64368fae1b4994a38983262bc835a65a8176251a3925784077657838a5d340671d3800a019a4de8e59bb5019c0160028052019806f0e3838a5184067533807666240170028016526a39663b40171d3a5b2066800a19798f260f8da601298b6028989e43990c642c80525ef8a5290c98ca8e498ed002c74e2c386ae005806e006aa1296c819a01f80660e2809e387800a8e589461b4975a0c8898e2b2807a2bc80ae6b1400b00586ae2c3801a027806e1d3a5b2066807e019838a0028a5202ca39251640b3387838a1b4944e0c8898e2b2807a2bc953202bd0c604b409f005807e0e2800a197945e8e59781019c01601f83221d3a5b2066898ea8486ae01b8aca002806619780ae8e5894602c8e1e6b39ba60b38da602740b31978066005807e0e2973102bc98e2b2953656a82ce3698e1e5698356566809f2bc8fa6431918602d835901fc74e96c819a263aa12005806e2b2800a0198af6197805201f80ae8e58946661992665882ce20ba4a2431809e1b4994102bc0521978066002801601f874e96c819a263806e2b28af652994ca0b394c6928835643194ba1b4882e02794ad01fd4b28e5994d01bc016012806e01f838a5d1407f01b8052012995901bc00a0058052012a39652d838a512400b005838e005800a01483a2592400b005838e005806e01f874e96c819a0e88356014963e1db8a2e05d800aa1882264cc90a501fc0160e3806601480160e8963501bc016014804a0e8838e58e401700596161d3804a01480ae00598ae96c819a263aa122bd86ae28c80ba01b97b60bc9492251983601f82ca8f790c663087a202c9b1901bc01601b40bb0199896005c0ae8e5942a02b80528e594660129482019947e2bd874e1ab8a3e0bca5b219783560669496521898e1e89472005807e431909e02cce9643740af02b961602b874e96c819aa8488f6014804a0d5960602c95ea02e876e28b960a57d81ba36988ba08ea42d02ec06602b960102cc65e58640af01486960e5874e0128052019a5b20668a320d580b219797ba5e897aa38d80f61f7909a30ea3de02b40b30848639019c06602c874e8d3a4de51640b739d885226d40b302880660e3a34e0149649028c0668d3961501bc65e63a406701b83a2019406f014a34e1d3a4de531838a019e34e1d3a4de52480528d38695014c052019806e020e3965e1406f0198052294806e8e4978501bc0a2020806e01980521d3a5b2066aa4223d804a02c94625cda80a5d896d605d8a2e369a42d02cca52019805206a40a301980528d39785027ce2602840830198052587406f0198052012974d019c0521d3a5b2066806601ba3961b496f26e4a4be6c0406f1d3a5b2066806e01480660e89576554a4be2a1406f1d38052019986296c819a60fa4be1b49881019ca5212a98f20e88bc5014c74e96c819a014a4de8e58066020806e58540975b497325d796aa0b3a681020c0660148a5212a86d216f8c0229fa4fa8e5a75e1d3a4de96c819a02096f237582f6025923e6dca2a66b840976b3a2a66d74083020809e626985e631aa9a6044067014a3960129746014a3961d3a5b20668a5212a804a1b480660279b665079ad5019d8b26ca9ada8a99b69014c74e96c819a294809602c806602d86d2014a39255296f2569aa9256240531b48a5212a874e96c819a3008096019805202d945e3878af62638aa6513943e510aade50e40b701480660129449014c096019805255280ba5bc405302d8e1e0128a5212a874e96c819a30080b2019809602f8a320b18af62638aa68e486d2030a4a2431805237582f643787a254fa2a655f4053558805255540c354d955a8a9957902dc0960198a5212a957202d954d02fca322bd898e56d959654e955e8f78dd60bd95b243190de8e487a256b406702c80961d3a5b2066804a01980be5d1806f5bc972e4f296ce92890c6413a3261b49711019c09602c8c021d3a5b2066898e2a9aa4223d8a5212a804a8e4806e38780c205d83a21b480c628b876e01982ce369a4a290b90c65b994165c140675b080665ad40c72bd97225ae96feab796dd030c04a29484aaa9088f61d3a5b20668c022a9809602ca39201b8af6))) (q (q (ReplayFast.packedGroup 6 0xeb949604098e9028c71a03b803e3b680a21d485be0cc811640e8eda0519a29045d5fa57c86fea5e40a31c6803e1b480a21d58f1a5f840a31c6803e03b8eda02886d21c687563c696f23b681460a040a357b95fa57c86fe8108f1a585407b01586621b4807a16f80c501ec03e1c687563c698ed01bc4ae586405719886d201b846616a80a20158079029c0da006407b1c5869a17397b263898e6615a53e01e40a301b85aa1c586d2028875501ec2fe1c090ce74e406f19886d201b807a015c05603681420458b2901ec06e04686621b496125f797b260298e24a898e64a7870638798560298dd60fe8396aa280da3978556411845a16f91aa04e8eae62f8cda1f6894a3608d7e3128c3e3808df632ca246832a08636784ea1a1a06101bc14a01e814a0208a4a04686d204c806e04580d904cc082264806e0e483a658b962a58983fa04c414b198811f999811e05297be3b697b9052c39a127411f04797be57a979205297b9047c11e4d0814e0e695f1053c0a60e695f9052d79a051ea8a1bf8fca8fe41331af9c92a7a40a70bf80a674e411b19880a204c8ed6015c01a046805600641435de86be5b2413770086be6be41333c698dd01ec07a99c40a33c680a1049d7ba047c39a58640b355186be575406302c8061046d9221af997d045c6be4be40b395193624bb9611015c0564be407b99b93d64fb406301e83d25ec40571afa719010c14e0188eee3b180422c381361ae80b20e48e260208eee3b186e200f920204683a658b91f658a869e53b905a3fc805502cc73e036406304d839205283920478eda00fa5f5015d63a0459635010c3aa0e4814a01880822b7803e3b6804253191ca47394ce1e280b1010ceda0208ade00f819e0468cca4c3a8fa4d0923a33f8dde1e28b062b780b20108056a39830a0f787ba05f40b348e8a4a39f82b2a3b4063050803e02c83920208ade05286ba0c9808248d8eee016a3fe292803e2ad8b0e0e992fa58b873e01840830ea839204c839205181261988082082803e059815a6634167020820a0518eda05341470e481260668662046820a28a803e0e981f64d0412704d8392020819a00f814604992361b88e2628a803e2ad8b0e0e992fa58b82ce369aae61a7416352994ce8a994a9051c146056803e049c14e0828125056c03e054ceda4d0414704c81460828149053c03e01b414b00fa725051ca2a00f83a61cb9629020c03e0204143047813700f80b104cc03e049c3a650b411f0e4811e00f8b0e0e992fa947962d047c03e4d0411b00fa5f1045c91246b410f1c8802103acb0a9ba8a92a0940df378a37900fc3a603a871a48d80de0ea80ea1c6803e3c39459037c0de00f810d037c0ea1c6923603a871a0cd81161b58b7e3c18e3a06682de1a980de4b482ce0d4875611f9dbd045c11600f895d045c3aa037803e518943e1af80ea1c68b0e1768f1a04586fe50d86d247e41171b4a19d03ad30200f80ae03a8b0e03786b2036803e1b7810f2c383aa1da40eb00f80ae037803e0ea80c6947943d037c03e2c38491018c5d21b88eba4669b3685e403f4c0803d011e23e975403f0e9803e3b5899e03a820a00f804603980de1728ab62c380625e2971a5be8122174810e01f819a4af8a2a573410f08281220c9978a38996fa5ab92de09e40633b580e60828ab62bb8eda5d7a52a5c596f60c986ee38a868a8c98cda337905e01286325d2a54220b85f67138a69011c03e03a820a2c383a6018403f0e980ea03980de172803e0118722078aac28db807e00e819a25b89620b381168e38479011c03e03a80e62de8046040cf1a2674047082811a011978a5c681365be40e725280e6286830207540e70798fda0cb40473c6811a172820a2ad8126011921e5b69716375936e387836222d970206681162588c56270877e0398102915404704681263378ab602f8e2a1a2804604396f646991b20d88c1e3fc819a89882ae368811d049d6e6947970500fc0ea1728ab65b5803e8db81325ac403f48396d648480ea1728ab65a196b2375803e1c685b68d296c24db88b65af8baa5ae411f270811500fd6d62ad80ea5a196b208296d21bfa3fa4699d6a5ad81260c9803e1138c1ea418c9a48385ca04796c2079894a00e873e021411f5b596b23758ab64db88b65af89be04540eb0e980ea047813f3c186de0b9411f03a92525b397865bc96a65c486b20c98e2a4d340eb03a899e047413b37586fea8f411f0e997865bc97823b6811d04dc1220c98e264b79681046c11a5a240eb0e981361c685b68db80ee03a96f104dced604796f104ccdd6ab08722078803a23d92125ad807e1bb8e2aab2819904bc07e06641275ad86ba5b441235e286be5b5411f5b3927a5e1411b5a196ae947968d045d6ba5cd96de94796fd044ca7e44840870218099043d68a5b996e233789d101fc72293c807e93e410b1b78339012c5c601241070029351040ca5625540e737680e503ec6ee19540f71af863500ec03a26ea34903be6ea) (ReplayFast.packedGroup 6 0x33284c5015d4ae0e2944100dd58e0e39945005c0122bf803e3c78a52005874217085aa48d8b3e01e819a0b7803661f983a586867600682ca7c44037002987a006961620d981a04d92e9005c0123c7803e00580360418b3e066865201c805602b806358795ea57d806e57e405701595fd00dc016004803e2bf8a523c7807a0028b3e1d5a7a206682de21580628e4a34e04a8036525961a19d858e03c9cf500dc12a01c858e0258e2602c80f2747803673d40b358795fa581960aaa69601025d5fe620986a61b92f2619407351e809650a406301c806260e961a19d82ca7c1406361e961660d82ca1ad9f4100dc3fa04d40170048f1e002803e93b9356377805a3b08b3e9e8aa42066a242018865202c8a1635aa34e33c8d5604a801691a8f16025a84600d40b3585809602bc3965e5a4be5e6409751da4be51c408b60583fa618406f3759665005c01650a406357f947a015c3965e7401b04897f21bd9861004c03e0068742170874a00498de48d80a5004c01a16a874a17087521d0803e010923602b8056047809695085f601892360048491018d8126178e6260e401b00f808a01b935602c80a61cf807600680c603280629728492077a54217486ee75b85f684582ee09482460e09d360689e29032c76a57695468a99569031c03e034408b02c929e00f98764a8948e638806e615935660c8116639961217486ee37580f2921966603697b21cf810e95085f674da116022824678a40b300f806e01080ca1d3873e4d580ae0258132025811a12480b217480c639c86ee92195ea810a18647b91f2a4d8021032c0424d580ae025813201080ae02580ca046d8f2617983a9219619032c4920048722018401302c86b617480c639c86ee92192ae57aa16e0c780120de4097155949a51d9472921942901bc03e01b80961ab873e03292360068e4a972814216395861da95da8a99545032d48e615980a046858e0fe80c9025c06e176803e3c6814a0538096029414f523980a045858e000414b48d80a65239856602858e050c3fa03286fe1bc40cb81c914e9bba6ea839a1521469ea901bc03e010806e032873e48d8141032c06e00f80420328096050c55604cc3ae12740cb94f806f00f804201b874e1cf80ca04c9236048a042588806101bc03e01085da3c6814201b813202588561639496526814650a406f852849202b86b601b41431768f1a00f804248d811e2c2814204c8122810914e9bba6d601ea10e87f9d6629584ea1444143855a14a048813761798421ad981904cd47616397f1048c1221b986fe62041235fd86ee605411b615980a1b99875032c73ea78923602b80ca031411763898761ad9831015c056127410b615980a61daa5660c40a701d80a502cc3ae57e40971ca806101dc0766e186b26bd40771af86ba6b0403f00f80763c186a21978d2101dc0b2368809616f803e1b4810a1978b7e0668f061a8820a5728076020a9e69f997760e28d8a64c998243183fa0bd91fd02cc03e025820a02c871a1d190662b68ae201d8082418977501dd61601d98dd040e54a57d40b300f809616f86d201440a34eb9921025c03e38e86d202887421d480b2a8d848233b8d923cc809502cc6d2419a8163a040a300f86d2025871a014409700f865e01840533c1875500fc6d20148716119a57e300803d014c05200f99120c189feaada532284871a0cd86d2025875217085be8c68b2e29ea25695fa38229989361d48e162028b5e2db8c59025c05200f86d25da405300f8052025a3965f8967a0e29905025c6d200f805216f80a22cf819a2bf8096a908f1e294a39625a82de01e80b20b1838a649998603bc6be9099f427c38e0210d9f7902cd8ea93d8a3263b98360b2a3de43190da3d1831a03f97fa40faa8a5bc40971b4803e01485be0288b3e0668afe02caa423c78a528e5a7a2251896a0b7807a59296f203b81020259749040c3225a98e1e0bf916241097464e8975903bd6ae04888be0fe9f0d02ce39658540a31c78efa1d5407b105a736a098b5637888c2385405300faa422cf86623c7a7a223d80b201e80ee028a34e0d583a20e3962a014964d03bcb3e066a7a2225a34e0d5883e005863a0e597be5e497aa4bc97a1005d5ea581960258281b6005407b2cf819a9e8807a024a34e0d580ee0e2817253394b652e92f252c40ef5189436513944a517943eaa7944501ecb3e066a7a2524948250aa34e0d5807902cc6d21d585c22258092028c3a20e39649024d45a0e294c501ec09251f40570eb82d100fc6d2015871a00f84661a6a57e2a691b900fc07a00f80561c686621b480a202980ee0459a0e6a69b4a1bf83fa02ca0721709bf902cc58e6fe810202c4117050871a03b86be66d9a2e4099ab61bf81463b5899e6bc80b2170a2d9028c07a00f86621b48136029407b015871a0cd86d2138805600f961219898e663897de1c6980a61580ee05186fe0fe8ed6116899e170a2da523403f015871a0cd86d2138805600f807a028961a)) (q (ReplayFast.packedGroup 6 0x4904003004803e000820a003800619e800e00080821b78f060054007003800291e801a020938a003801a02080029f3a47a00485be00f800632e86b2028401b1808001003c012000820a6378012000820a5f88012000820a5bc8002004800e04f80120068001003c02200480021b785be00f800e2158051003c03e00485be000820a008987a1b780260fe8f0600d80160b7802a60d98ee58585d292182ca0369f0aa59800e7ca86267b7402b104a6ea038837603a8e060444027603873a61e81220fe983663b85d2192904646aa9b61d54023004800208298de000a47a004801b082809d003c25e957400300f8002010801a00399c268499b666fa2a659d400f0068002003803e0109b867009af66d2a2a65de400f00f801216f800200680220098e260c98042029873e01d8ace00396ee6ad93924e59b4e0b0a34a19e80e60309b320359b166c880fe00a9a3e93c807e0bb802e066402b23e8a3e1bd8cde74089da27a8f9a0c6400f3898326004a54216f802a0bd8032ab0a4f2078830600e93766be807e9f080fa066800e3e68a320b1a36500ee4be8a9819a506807d00cd56e4b79afa6bc916203990466b791aa04e402b0c996ca5df92de75ba68655b4027004803e000804200680a61cfa54216f93b64ee9b8a8d28e1e00a9b0a5c39b820178dd60bd80c26db9b5a0359b62aa6923e04b9a59008c02201080ba009838a3469921009d6ca591a9965df40230108cb9006c01a4c08d21006d35600f8002010807600485be001c05a3bb92368ff873e9bb8039000c03200485be00f80064c080023b5849e0ec801a4ac985e63c86ee3758e2a88398ea410904603991aa631813a3ab9812336807e93e804a066831e4e898b1006d30200083b21278b0a1ad80da1cfa54217d801a5f792a261598e692f85d21bb819a7148a4a01fa826042401b4e98eda5fa98624ada4be174a34a066802601f8412006808a82440034c0811a00083da57d981a49d926e60f81461bb8dd65fb8632008807e07889ba60c8a6228e80b5000d3020468e262c286b601194fe0668992292804e92197ca49f807e006a826000a0421d392d9013c9922c297ea61892ba174807e006a826022aa6a000c7461cf8001011d5ee58795fa1bb905217492ae46a831e411a4fa19283fa57c400700c803e001804612783b201398e2045985663997b23898dd6162404f0548065011c11a018804660c804e6154047018839a5e697be9219795001c03e348803200485be0168eee48d93568ff873e9bb8006045803b0368001001d2361cf8eee00485be00e8006036403b000800704986b60404003000800682f842610da02ea5ca1d500cc03e5f392864a0987661f801216f981e57f984200c98823b681460e697f65e78722078807e00e819a23d80468f7403361d92361ca80cd004c056004803259783a2536403300c865e0158032004806e02380925dc92ce025e2a692f9a1d024c32659f96825968ace3898af675ba326277967a416a9d60d590ee59a882e59b408f00ca4ee0048f3501bc056004803e53783a2598405700497ca015865e00c4057004803200f97ce5f995ee5f1a4be5dc404f92198e500cc032004804e0e8879d013c01222040331258013004865e00c85d9005c9922928ae2371a60e2728dbe271801500cc0123c186de00f85c233180323a08e023818df23708db64928d7a32393be4eaa46a00a8f2d00dcf061b78e5206693f22648a4a2b88dc698389ca36f80173a18e82960a8e602aa2162a08cd290f82aa037401300f801600d874216a801248d804e01b83a20c9978a5b496f65aa8e2a1ac92dd004c01200d875296c819a16a85c21d080162bf803e015808e1ae8a52a9082de01e80920e88afe294807a96c82dea9086ba066800a0e3964a92ea542a8885f65b382ce7dc9f0e7e09f5e02f85221749a49024e5b2002815e024a4baa88884a516408f56283a25c440571d0923500dc016004803e3c7805600d804e01b83a2021c3265e296d25bd8e2a1ac9d6e4b7a8ae5aa8106593406f5799572517a2a6553404f013958d00dca523c7800a93b9356377805aa9d8ec22cfaa4289082de481806e02680361aca499015c012005803e015808602383a21ae8a523c7800a2bf838e02581062cf875601e819a0b786321639f4281b82ce0fe96b1025d62a594962e8c985d2415903203d9771023c03e0048016015808638986ba0c98a523c7800a2bf808e0e281620418b3e1d5885601e819a0b782c67c380ee0fe952d023d43a50f946237592de1629436041942d021c0860e88a523c7800a2bf96b60e396320418b3e01e819a0b78071021ca523c7800a2bf944254c82c20e294ae0418b3e01e819a0b780ed015c0122948f1e005800a00fa4ee4d58dde016aa763b08b3e9e8aa42890819a0b7806e01580861ae808e04aa9ce944a34e3bc84cd021c35e01cc82a03b4057015815e1ae808501bcd3e00a815642f860d013c3a25c5403301380320f183cea0681a6) (ReplayFast.packedGroup 3 0x29e8aa62518016001800e671967a5bc809666e400f5f395ee5f197ca92f97e5001ea4223da7a2197819a001800e00782c600880260069ad26eea2a66c740270b196f20bda4be00b9acd008d6f26b5a2a66f4401f1978f1e02186ba5cb8a2e5bc96ce4f2801d003d6160038a3262580fe1db8022928802e01a90d1008c2ca60d401716f8ef21c98dde8ff87ee89284ce131929a0658f2d003d8b2612a4be60940070b7819a00380065c4838a0059b5e006c0fe00b876e279a269005ca523c7800a2bf9b6a64d9abe01c810601e400f60795fe610986661a82ca0bd802d001c82a))))) (ReplayFast.packedGroup 1 0x485be00f80020028b3e0668f1e8e58c021978a529e8aa429378756))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z578:=zu 11 0 [9,15,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  intro h16 h56 h78 h84 h86 h92 h96 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u124 (R u96 (R u92 (zu 27 1 [26,31,59] (by decide)) 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 (zu 27 1 [25,31,59] (by decide)) 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 (zu 27 1 [31,11,59] (by decide)) 92) 96) 124)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33584 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 4 (by decide)),(zp false [17,24,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z958,(zp true [41,47] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1879,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1879,Z1879⟩,⟨bk113.2.1.2.2.1,(zp true [47,61,62] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z162,(m.conC 4 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z162⟩,⟨Z1158,(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),Z1158,Z1158⟩,⟨Z2053,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z2053,Z2053⟩,⟨Z2819,(zp false [3,18,39] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z349,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),(zp false [53,54,57] [] 0 0 (by decide)),Z349⟩,⟨(R Z1305 u90 90),(R (R (zp true [11,13,35] [] 0 0 (by decide)) u76 76) u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u84 84),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [5,18,54] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [19,25] [32] 0 1 (by decide)) u84 84) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1591,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u124 Z3302 124),(zp false [9,17,63] [] 0 0 (by decide)),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 26 1 (by decide)),(zp false [17,30,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1002,(R (zp true [7,11,28] [] 0 0 (by decide)) u76 76),Z1002,Z1002⟩,⟨Z1943,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u91 91),Z1943,Z1943⟩,⟨Z2660,(zp false [18,29] [46] 0 1 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(zb 53 2 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),bk1.2.2.1.2.2.1⟩,⟨Z1181,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z1181,Z1181⟩,⟨Z2083,(R (zp true [14,28,55] [] 0 0 (by decide)) u56 56),Z2083,Z2083⟩,⟨Z2839,(zp false [3,29,33] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z366,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u76 76),Z366,Z366⟩,⟨Z1374,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1374,Z1374⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u91 91),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z665 u78 78),(zp true [22,37] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [26,41,61] [] 0 0 (by decide)) u91 91),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3328,(zp false [9,23,29] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 0 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u86 Z1125 86),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1984,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1984,Z1984⟩,⟨bk113.2.2.1.1.1,(zp false [29,57] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z270 u22 22),(m.conC 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),(R Z270 u22 22)⟩,⟨Z1197,(zp true [7,28,41] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2099,(zp true [14,47,62] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨Z2891,(zp false [5,6,9] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z395,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z395,Z395⟩,⟨Z1498,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84),Z1498,Z1498⟩,⟨bk109.2.1.1.2.2.2,(zp true [22,38,61] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3206,(zp false [6,17,57] [] 0 0 (by decide)),Z3206,Z3206⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [26,37] [32] 0 1 (by decide)) u91 91),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1769,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u76 76),Z1769,Z1769⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [28,47,55] [] 0 0 (by decide)) u56 56),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3388,(zp false [9,29,54] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 39 2 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨(R u86 Z1142 86),(zp true [7,14,47] [] 0 0 (by decide)),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2021,(R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78),Z2021,Z2021⟩,⟨Z2774,(zp false [3,6,51] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨Z320,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(zp false [29,39,54] [] 0 0 (by decide)),Z320⟩,⟨(R u96 (R u86 Z1242 86) 96),(zp true [7,38,62] [] 0 0 (by decide)),(R u96 (R u86 Z1242 86) 96),(R u96 (R u86 Z1242 86) 96)⟩,⟨Z2202,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z2202,Z2202⟩,⟨(R u124 Z2983 124),(zp false [5,17,18] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z471,(zp true [14,22] [32] 0 1 (by decide)),Z471,Z471⟩,⟨(R (R Z1540 u22 22) u32 32),(R (R (zp true [11,25,38] [] 0 0 (by decide)) u76 76) u90 90),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨bk45.2.1.2.1.2.2,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3258,(zp false [6,29,51] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [28,61] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1841,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),Z1841,Z1841⟩,⟨bk113.1.2.1.2.2.1,(zp true [37,41,47] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3488,(zp false [17,18,30] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 23 2 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R (R Z983 u84 84) u91 91),(zp true [47,61] [16] 1 0 (by decide)),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1883,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1883,Z1883⟩,⟨bk113.2.1.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z174,(zb 47 3 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z174⟩,⟨Z1162,(zp true [7,22,37] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2060,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z2060,Z2060⟩,⟨Z2823,(zp false [3,20,30] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z353,(R (R (zp true [11,25] [32] 0 1 (by decide)) u76 76) u90 90),Z353,Z353⟩,⟨Z1314,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u76 76) u78 78),Z1314,Z1314⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [5,23,24] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1597 u32 32),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u76 76),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u16 Z2454 16),(R (zp true [26,28,61] [] 0 0 (by decide)) u91 91),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u96 Z3306 96),(zp false [9,18,30] [] 0 0 (by decide)),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 28 1 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z1063 u22 22),(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1962,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u78 78) u91 91),Z1962,Z1962⟩,⟨(R u124 Z2668 124),(zp false [24,30] [40] 1 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 54 1 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1185,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z1185,Z1185⟩,⟨Z2087,(zp true [14,35,61] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2870,(zp false [3,29,54] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1383 u28 28),(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp true [22,28,37] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z3158,(zp false [5,53,54] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [22,55] [32] 0 1 (by decide)) u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u96 (R u92 Z1669 92) 96),(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,⟨(R u49 Z2505 49),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u91 91),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,(zp false [9,23,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 5 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u86 Z1129 86),(R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1988,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1988,Z1988⟩,⟨bk113.2.1.2.2.2.2,(zp false [29,63] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u86 Z276 86),(zb 61 2 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),(R u86 Z276 86)⟩,⟨(R (R Z1222 u22 22) u32 32),(zp true [7,28,62] [] 0 0 (by decide)),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,6,24] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z402,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z402,Z402⟩,⟨Z1507,(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),Z1507,Z1507⟩,⟨bk109.1.2.1.2.2.1,(zp true [22,41,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3211,(zp false [6,18,51] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [26,47] [16] 1 0 (by decide)) u91 91),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1779,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1779,Z1779⟩,⟨bk49.1.2.2.1.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u56 56),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3417,(zp false [9,30,51] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 3 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u86 Z1146 86),(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2029,(R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78),Z2029,Z2029⟩,⟨(R u86 Z2780 86),(zp false [3,9,39] [] 0 0 (by decide)),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z328,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),(zp false [29,51,57] [] 0 0 (by decide)),Z328⟩,⟨Z1255,(R (zp true [7,47,55] [] 0 0 (by decide)) u56 56),Z1255,Z1255⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2999,(zp false [5,17,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z484,(R (zp true [14,26] [32] 0 1 (by decide)) u91 91),Z484,Z484⟩,⟨(R u96 (R u86 Z1547 86) 96),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90),(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨bk109.2.2.1.1.1,(R (zp true [25,35,61] [] 0 0 (by decide)) u90 90),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3263,(zp false [6,29,63] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [35,38] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1853,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1853,Z1853⟩,⟨bk113.2.1.1.1.1,(R (zp true [37,55,62] [] 0 0 (by decide)) u56 56),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3495,(zp false [17,18,54] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 24 0 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z988 u91 91),(R (zp true [55,62] [32] 0 1 (by decide)) u56 56),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1887,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),Z1887,Z1887⟩,⟨Z2626,(zp false [9,17] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z190 u84 84),(zb 48 2 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨Z1166,(R (zp true [7,22,55] [] 0 0 (by decide)) u56 56),Z1166,Z1166⟩,⟨(R Z2072 u56 56),(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2831,(zp false [3,23,30] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z357,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),Z357,Z357⟩,⟨Z1324,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),Z1324,Z1324⟩,⟨(R u107 Z2241 107),(R (R (zp true [22,25,26] [] 0 0 (by decide)) u90 90) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk45.2.2.2.1.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u84 84),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u96 Z1606 96),(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2483 u80 80),(R (zp true [26,37,47] [] 0 0 (by decide)) u91 91),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u96 Z3310 96),(zp false [9,18,53] [] 0 0 (by decide)),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨Z35,(zb 29 0 (by decide)),(zp false [18,20,57] [] 0 0 (by decide)),Z35⟩,⟨Z1068,(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),Z1068,Z1068⟩,⟨Z1967,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u91 91),Z1967,Z1967⟩,⟨bk49.2.2.1.1.2.2,(zp false [29,33] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 5 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1189,(R (zp true [7,26,38] [] 0 0 (by decide)) u91 91),Z1189,Z1189⟩,⟨Z2091,(R (zp true [14,38,55] [] 0 0 (by decide)) u56 56),Z2091,Z2091⟩,⟨Z2878,(zp false [3,30,39] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z380,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),Z380,Z380⟩,⟨Z1468,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),Z1468,Z1468⟩,⟨bk45.1.2.1.2.2.1,(zp true [22,28,61] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3173,(zp false [6,9,30] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z729 16),(R (R (zp true [25,26] [32] 0 1 (by decide)) u90 90) u91 91),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.2.2,(zp true [28,37,47] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3373,(zp false [9,24,30] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 35 3 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u86 Z1133 86),(zp true [7,14,22] [] 0 0 (by decide)),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1993,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1993,Z1993⟩,⟨(R (R Z2756 u22 22) u56 56),(zp false [3,5,29] [] 0 0 (by decide)),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u86 Z292 86),(m.conC 6 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R u86 Z292 86)⟩,⟨(R (R Z1226 u32 32) u56 56),(zp true [7,35,47] [] 0 0 (by decide)),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2155,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z2155,Z2155⟩,⟨Z2946,(zp false [5,9,18] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z406,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z406,Z406⟩,⟨Z1515,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1515,Z1515⟩,⟨(R u109 Z2328 109),(R (zp true [22,55,61] [] 0 0 (by decide)) u56 56),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3234,(zp false [6,23,24] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z788 16),(R (zp true [26,61] [32] 0 1 (by decide)) u91 91),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.2,(zp true [35,37,62] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3439,(zp false [9,33,63] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 1 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1150,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z1150,Z1150⟩,⟨Z2043,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),Z2043,Z2043⟩,⟨(R Z2809 u56 56),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z334,(zp true [7,47] [32] 0 1 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),Z334⟩,⟨Z1276,(R (zp true [7,55,62] [] 0 0 (by decide)) u56 56),Z1276,Z1276⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [5,17,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(zp true [14,41] [32] 0 1 (by decide)),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1572,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u76 76) u91 91),Z1572,Z1572⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u90 90),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R u96 Z3294 96),(zp false [9,17,23] [] 0 0 (by decide)),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z906 u22 22),(zp true [37,38] [32] 0 1 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1862,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u84 84),Z1862,Z1862⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u56 56),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3501,(zp false [17,23,30] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 25 2 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z995,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u76 76) u84 84),Z995,Z995⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z2651 u56 56),(zp false [17,29] [46] 0 1 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z194,(zb 51 4 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z194⟩,⟨Z1177,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z1177,Z1177⟩,⟨Z2079,(R (zp true [14,26,47] [] 0 0 (by decide)) u91 91),Z2079,Z2079⟩,⟨Z2835,(zp false [3,24,29] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1328 u28 28),(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u90 90),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [22,26] [16] 1 0 (by decide)) u91 91),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1613,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1613,Z1613⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [26,38,47] [] 0 0 (by decide)) u91 91),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3322,(zp false [9,20,24] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 30 3 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1094,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),Z1094,Z1094⟩,⟨Z1976,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1976,Z1976⟩,⟨bk49.2.1.2.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z247,(zb 57 4 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),Z247⟩,⟨Z1193,(R (zp true [7,26,61] [] 0 0 (by decide)) u91 91),Z1193,Z1193⟩,⟨Z2095,(R (zp true [14,41,55] [] 0 0 (by decide)) u56 56),Z2095,Z2095⟩,⟨Z2882,(zp false [3,39,53] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z386,(R (R (zp true [13,25] [32] 0 0 (by decide)) u78 78) u90 90),Z386,Z386⟩,⟨Z1490,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z1490,Z1490⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [22,37,55] [] 0 0 (by decide)) u56 56),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3182,(zp false [6,17,29] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z767,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z767,Z767⟩,⟨Z1754,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1754,Z1754⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [28,38,55] [] 0 0 (by decide)) u56 56),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3380,(zp false [9,29,30] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,(zb 38 0 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),Z88⟩,⟨(R u86 Z1137 86),(zp true [7,14,35] [] 0 0 (by decide)),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2006,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z2006,Z2006⟩,⟨(R u86 Z2764 86),(zp false [3,6,18] [] 0 0 (by decide)),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨Z307,(zb 62 4 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),Z307⟩,⟨(R u86 Z1231 86),(R (zp true [7,37,55] [] 0 0 (by decide)) u56 56),(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨Z2178,(R (R (R (zp true [19,25,26] [] 0 0 (by decide)) u84 84) u90 90) u91 91),Z2178,Z2178⟩,⟨Z2971,(zp false [5,9,30] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1525,(R (R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90) u91 91),Z1525,Z1525⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u90 90) u91 91),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3239,(zp false [6,24,53] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R (R u16 Z798 16) u32 32),(zp true [28,41] [32] 0 1 (by decide)),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.1.2.2,(zp true [35,47,61] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3463,(zp false [9,54,63] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z158,(zb 44 1 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),Z158⟩,⟨Z1154,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z1154,Z1154⟩,⟨Z2048,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z2048,Z2048⟩,⟨Z2815,(zp false [3,18,20] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z343,(R (R (zp true [11,13] [32] 0 1 (by decide)) u76 76) u78 78),(zp false [30,39,54] [] 0 0 (by decide)),Z343⟩,⟨Z1299,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u76 76) u78 78),Z1299,Z1299⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [5,18,29] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,61] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1586,(R (R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u76 76) u91 91),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3298,(zp false [9,17,39] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(zp true [38,41] [32] 0 1 (by decide)),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1875,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u91 91),Z1875,Z1875⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [41,55,62] [] 0 0 (by decide)) u56 56),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3517,(zp false [17,23,63] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 5 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z959,(zp true [41,61] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1880,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1880,Z1880⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [55,61,62] [] 0 0 (by decide)) u56 56),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z164,(zb 47 0 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z164⟩,⟨Z1159,(R (zp true [7,22,26] [] 0 0 (by decide)) u91 91),Z1159,Z1159⟩,⟨Z2054,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u84 84),Z2054,Z2054⟩,⟨Z2820,(zp false [3,18,51] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z350,(R (zp true [11,22] [16] 1 0 (by decide)) u76 76),Z350,Z350⟩,⟨(R Z1306 u91 91),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u76 76) u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [5,18,57] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1592,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp true [25,61,62] [] 0 0 (by decide)) u90 90),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u124 (R u96 Z3303 96) 124),(zp false [9,18,23] [] 0 0 (by decide)),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 26 2 (by decide)),(zp false [17,33,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1005,(R (zp true [7,11,35] [] 0 0 (by decide)) u76 76),Z1005,Z1005⟩,⟨Z1955,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u78 78) u91 91),Z1955,Z1955⟩,⟨(R u124 Z2662 124),(zp false [23,29] [40] 1 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 4 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1182,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z1182,Z1182⟩,⟨Z2084,(zp true [14,28,61] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z2867,(zp false [3,29,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1377,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z1377,Z1377⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [22,26,61] [] 0 0 (by decide)) u91 91),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z676,(zp true [22,41] [32] 0 1 (by decide)),Z676,Z676⟩,⟨(R u96 (R u92 Z1658 92) 96),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u76 76),(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u91 91),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3339,(zp false [9,23,30] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 1 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u86 Z1126 86),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1985,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1985,Z1985⟩,⟨bk113.2.2.2.1.1,(zp false [29,63] [40] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z271 u22 22),(zb 61 0 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),(R Z271 u22 22)⟩,⟨Z1198,(zp true [7,28,47] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z2100,(R (zp true [14,55,61] [] 0 0 (by decide)) u56 56),Z2100,Z2100⟩,⟨Z2892,(zp false [5,6,17] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨Z398,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z398,Z398⟩,⟨Z1503,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u90 90),Z1503,Z1503⟩,⟨bk109.2.1.1.1.2,(zp true [22,41,47] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3207,(zp false [6,18,23] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨Z776,(R (zp true [26,38] [32] 0 1 (by decide)) u91 91),Z776,Z776⟩,⟨Z1771,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u76 76),Z1771,Z1771⟩,⟨(R u113 Z2521 113),(zp true [28,47,61] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3390,(zp false [9,29,57] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 0 (by decide)),(zp false [18,30,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u86 Z1143 86),(R (zp true [7,14,55] [] 0 0 (by decide)) u56 56),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2025,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z2025,Z2025⟩,⟨(R u86 Z2775 86),(zp false [3,9,18] [] 0 0 (by decide)),(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨Z321,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [29,39,63] [] 0 0 (by decide)),Z321⟩,⟨(R u86 Z1243 86),(zp true [7,41,47] [] 0 0 (by decide)),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2203,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u84 84),Z2203,Z2203⟩,⟨(R u124 Z2984 124),(zp false [5,17,23] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z472,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),Z472,Z472⟩,⟨(R (R Z1541 u22 22) u32 32),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u76 76) u90 90),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u90 90),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3260,(zp false [6,29,53] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [28,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1849,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84) u90 90),Z1849,Z1849⟩,⟨bk113.1.2.2.2.2.1,(R (zp true [37,41,55] [] 0 0 (by decide)) u56 56),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3489,(zp false [17,18,33] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 23 3 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R (R Z984 u84 84) u91 91),(zp true [47,61] [32] 0 1 (by decide)),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1884,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1884,Z1884⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z180,(zb 47 4 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z180⟩,⟨Z1163,(zp true [7,22,38] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2062,(zp true [14,22,47] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2827,(zp false [3,20,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z354,(R (R (zp true [11,26] [16] 1 0 (by decide)) u76 76) u91 91),Z354,Z354⟩,⟨Z1315,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u76 76) u78 78),Z1315,Z1315⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u84 84),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u124 Z3099 124),(zp false [5,23,29] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u16 Z578 16),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u96 Z1600 96),(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u16 Z2455 16),(R (zp true [26,35,47] [] 0 0 (by decide)) u91 91),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u124 Z3307 124),(zp false [9,18,33] [] 0 0 (by decide)),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 28 2 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R Z1064 u22 22),(R (zp true [7,11,47] [] 0 0 (by decide)) u76 76),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1963,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u91 91),Z1963,Z1963⟩,⟨(R u124 Z2671 124),(zp false [29,30] [40] 1 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 54 2 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1186,(R (zp true [7,26,28] [] 0 0 (by decide)) u91 91),Z1186,Z1186⟩,⟨Z2088,(zp true [14,35,62] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2872,(zp false [3,29,57] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1385 u28 28),(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp true [22,28,41] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3160,(zp false [5,53,57] [] 0 0 (by decide)),Z3160,Z3160⟩⟩,⟨⟨Z688,(zp true [22,61] [16] 1 0 (by decide)),Z688,Z688⟩,⟨(R u96 (R Z1675 u80 80) 96),(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨bk113.1.1.1.2.1,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u91 91),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3357,(zp false [9,23,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 0 (by decide)),(zp false [18,24,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u86 Z1130 86),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1990,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78),Z1990,Z1990⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u86 Z285 86),(zb 61 4 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R u86 Z285 86)⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(zp true [7,35,37] [] 0 0 (by decide)),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,6,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z403 u80 80),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1509,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1509,Z1509⟩,⟨bk109.1.2.1.2.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u56 56),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3216,(zp false [6,18,53] [] 0 0 (by decide)),Z3216,Z3216⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1780,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.1,(zp true [35,37,47] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3418,(zp false [9,30,53] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 4 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u86 Z1147 86),(R (R (zp true [7,19,25] [] 0 0 (by decide)) u84 84) u90 90),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2032,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z2032,Z2032⟩,⟨Z2781,(zp false [3,17,18] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨Z330,(zp true [7,22] [32] 0 1 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z330⟩,⟨Z1260,(zp true [7,47,61] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u84 84),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(zp true [14,28] [32] 0 1 (by decide)),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1549 96),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u90 90),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3264,(zp false [6,30,39] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨Z898,(zp true [35,41] [32] 0 1 (by decide)),Z898,Z898⟩,⟨Z1856,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1856,Z1856⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [38,41,55] [] 0 0 (by decide)) u56 56),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3496,(zp false [17,20,29] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 24 1 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z990,(zp true [61,62] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1888,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u90 90),Z1888,Z1888⟩,⟨Z2628,(zp false [9,29] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(zb 51 0 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),(R (R Z191 u76 76) u84 84)⟩,⟨Z1167,(zp true [7,22,61] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2076,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z2076,Z2076⟩,⟨Z2832,(zp false [3,23,39] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1325,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1325,Z1325⟩,⟨Z2242,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z2242,Z2242⟩,⟨bk45.2.2.2.1.1,(zp false [5,23,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u96 Z1607 96),(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2484 u80 80),(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u91 91),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3318,(zp false [9,18,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 29 2 (by decide)),(zp false [18,20,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u86 Z1070 86),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1970,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1970,Z1970⟩,⟨bk49.2.2.1.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 9 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1190,(R (zp true [7,26,41] [] 0 0 (by decide)) u91 91),Z1190,Z1190⟩,⟨Z2092,(zp true [14,38,61] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2879,(zp false [3,30,63] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z382,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),Z382,Z382⟩,⟨Z1471,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),Z1471,Z1471⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [22,35,55] [] 0 0 (by decide)) u56 56),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3176,(zp false [6,17,18] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [28,37,55] [] 0 0 (by decide)) u56 56),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3375,(zp false [9,24,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 0 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u86 Z1134 86),(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1994,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1994,Z1994⟩,⟨(R (R Z2757 u22 22) u56 56),(zp false [3,5,33] [] 0 0 (by decide)),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(zb 62 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R Z295 u78 78)⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R (zp true [7,35,55] [] 0 0 (by decide)) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨Z2175,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u84 84),Z2175,Z2175⟩,⟨Z2965,(zp false [5,9,23] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1516,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u76 76),Z1516,Z1516⟩,⟨Z2329,(R (zp true [22,55,62] [] 0 0 (by decide)) u56 56),Z2329,Z2329⟩,⟨Z3235,(zp false [6,23,29] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z790 16),(R (zp true [26,62] [32] 0 1 (by decide)) u91 91),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3451,(zp false [9,51,63] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1151,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z1151,Z1151⟩,⟨Z2044,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z2044,Z2044⟩,⟨(R Z2810 u56 56),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z335,(R (zp true [7,55] [32] 0 1 (by decide)) u56 56),(zp false [29,54,63] [] 0 0 (by decide)),Z335⟩,⟨Z1278,(zp true [7,61,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [5,17,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [14,47] [16] 1 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1583,(R (R (zp true [11,26,38] [] 0 0 (by decide)) u76 76) u91 91),Z1583,Z1583⟩,⟨bk109.2.1.2.1.2,(R (zp true [25,38,61] [] 0 0 (by decide)) u90 90),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R u124 Z3295 124),(zp false [9,17,24] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z907,(R (zp true [37,55] [32] 0 1 (by decide)) u56 56),Z907,Z907⟩,⟨Z1866,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z1866,Z1866⟩,⟨bk49.2.1.1.2.2.2,(zp true [41,47,61] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3503,(zp false [17,23,51] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 25 4 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z996,(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),Z996,Z996⟩,⟨bk109.1.1.2.1.1,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2653 u56 56) u60 60),(zp false [18,24] [40] 0 0 (by decide)),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 5 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1178,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1178,Z1178⟩,⟨Z2080,(zp true [14,28,37] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2836,(zp false [3,24,30] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z363,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),Z363,Z363⟩,⟨(R Z1330 u28 28),(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [22,26,28] [] 0 0 (by decide)) u91 91),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [5,29,39] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [22,26] [32] 0 1 (by decide)) u91 91),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1614,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1614,Z1614⟩,⟨bk49.1.1.1.2.1,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u91 91),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3324,(zp false [9,20,29] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 30 5 (by decide)),(zp false [18,23,33] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R u86 Z1122 86),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u78 78) u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1980,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1980,Z1980⟩,⟨bk113.2.2.1.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z262,(m.conC 2 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z262⟩,⟨Z1194,(R (zp true [7,26,62] [] 0 0 (by decide)) u91 91),Z1194,Z1194⟩,⟨Z2096,(zp true [14,41,61] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z2885,(zp false [3,39,54] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z389,(R (R (zp true [13,25] [32] 0 1 (by decide)) u78 78) u90 90),Z389,Z389⟩,⟨Z1491,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),Z1491,Z1491⟩,⟨bk109.1.2.2.2.1,(zp true [22,37,61] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3183,(zp false [6,17,30] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u76 76),Z1755,Z1755⟩,⟨bk113.1.2.1.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3382,(zp false [9,29,33] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 1 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R u86 Z1138 86),(zp true [7,14,37] [] 0 0 (by decide)),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2017,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z2017,Z2017⟩,⟨(R u86 Z2769 86),(zp false [3,6,23] [] 0 0 (by decide)),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨Z308,(zb 62 5 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),Z308⟩,⟨(R u96 Z1235 96),(zp true [7,37,61] [] 0 0 (by decide)),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2180,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90),Z2180,Z2180⟩,⟨(R u124 Z2973 124),(zp false [5,9,53] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1526,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),Z1526,Z1526⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u91 91),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3241,(zp false [6,29,30] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨(R (R u16 Z801 16) u32 32),(zp true [28,47] [16] 1 0 (by decide)),(R (R u16 Z801 16) u32 32),(R (R u16 Z801 16) u32 32)⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.2.1.1,(R (zp true [35,55,62] [] 0 0 (by decide)) u56 56),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3464,(zp false [9,57,63] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z159,(zb 44 2 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),Z159⟩,⟨Z1155,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u84 84),Z1155,Z1155⟩,⟨Z2049,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z2049,Z2049⟩,⟨Z2816,(zp false [3,18,23] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z346,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),(zp false [30,51,63] [] 0 0 (by decide)),Z346⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u76 76) u78 78) u90 90),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [5,18,30] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,61] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1587,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u91 91),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [25,47,61] [] 0 0 (by decide)) u90 90),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u96 Z3299 96),(zp false [9,17,53] [] 0 0 (by decide)),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z936,(zp true [38,47] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1876,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1876,Z1876⟩,⟨bk49.2.1.1.2.2.1,(zp true [41,61,62] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3519,(zp false [17,24,29] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 23 0 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z960,(zp true [41,62] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1881,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1881,Z1881⟩,⟨bk113.2.1.2.1.1,(zp false [3,29] [40] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z166,(zb 47 1 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),Z166⟩,⟨Z1160,(zp true [7,22,28] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2056,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z2056,Z2056⟩,⟨Z2821,(zp false [3,20,23] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z351,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),Z351,Z351⟩,⟨Z1312,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u76 76) u78 78),Z1312,Z1312⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u84 84),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [5,18,63] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1593 u32 32),(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3304,(zp false [9,18,24] [] 0 0 (by decide)),Z3304,Z3304⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 5 (by decide)),(zp false [17,39,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1008,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),Z1008,Z1008⟩,⟨Z1956,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u91 91),Z1956,Z1956⟩,⟨(R u124 Z2665 124),(zp false [23,29] [46] 0 1 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 53 5 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),bk1.2.2.2.1.1⟩,⟨Z1183,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1183,Z1183⟩,⟨Z2085,(zp true [14,28,62] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2868,(zp false [3,29,51] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1381 u28 28),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u76 76),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp true [22,26,62] [] 0 0 (by decide)) u91 91),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,29,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z682 16),(zp true [22,47] [16] 1 0 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨bk49.1.1.2.1.1,(R (zp true [26,47,61] [] 0 0 (by decide)) u91 91),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3351,(zp false [9,23,33] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 33 2 (by decide)),(zp false [18,23,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R u86 Z1127 86),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1986,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1986,Z1986⟩,⟨bk113.2.2.1.2.2.2,(zp false [29,63] [40] 1 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z272 u22 22),(zb 61 1 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),(R Z272 u22 22)⟩,⟨Z1199,(R (zp true [7,28,55] [] 0 0 (by decide)) u56 56),Z1199,Z1199⟩,⟨Z2101,(R (zp true [14,55,62] [] 0 0 (by decide)) u56 56),Z2101,Z2101⟩,⟨Z2893,(zp false [5,6,18] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1504,(R (R (zp true [11,22,26] [] 0 0 (by decide)) u76 76) u91 91),Z1504,Z1504⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [22,41,55] [] 0 0 (by decide)) u56 56),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3208,(zp false [6,18,24] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [26,41] [16] 1 0 (by decide)) u91 91),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1774,(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),Z1774,Z1774⟩,⟨Z2522,(zp true [28,47,62] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3412,(zp false [9,29,63] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 1 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R u86 Z1144 86),(zp true [7,14,61] [] 0 0 (by decide)),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2026,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z2026,Z2026⟩,⟨(R u86 Z2776 86),(zp false [3,9,23] [] 0 0 (by decide)),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨Z322,(zp true [7,14] [16] 1 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z322⟩,⟨(R u96 Z1247 96),(zp true [7,41,61] [] 0 0 (by decide)),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2204,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z2204,Z2204⟩,⟨(R u124 Z2986 124),(zp false [5,17,24] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z475,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),Z475,Z475⟩,⟨(R Z1544 u22 22),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90),(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨bk45.2.1.2.1.1,(R (zp true [25,28,61] [] 0 0 (by decide)) u90 90),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3261,(zp false [6,29,54] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [28,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1850,(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84) u91 91),Z1850,Z1850⟩,⟨bk113.1.2.2.2.1,(zp true [37,47,61] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3491,(zp false [17,18,51] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 23 4 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R Z985 u84 84),(zp true [47,62] [32] 0 1 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1885,(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90) u91 91),Z1885,Z1885⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(m.conC 10 (by decide)),(zp false [23,24,33] [] 0 0 (by decide)),(R (R Z188 u76 76) u84 84)⟩,⟨Z1164,(zp true [7,22,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2064,(zp true [14,22,61] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z2828,(zp false [3,23,24] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [11,26] [32] 0 1 (by decide)) u76 76) u91 91),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1316,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u76 76) u78 78),Z1316,Z1316⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u84 84),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3105,(zp false [5,23,30] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u96 Z1601 96),(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2456,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u91 91),Z2456,Z2456⟩,⟨(R u124 (R u96 Z3308 96) 124),(zp false [9,18,39] [] 0 0 (by decide)),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 28 4 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Z1065 u22 22),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u76 76),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1964,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u91 91),Z1964,Z1964⟩,⟨(R Z2677 u84 84),(zp false [29,30] [46] 0 1 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 54 3 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1187,(R (zp true [7,26,35] [] 0 0 (by decide)) u91 91),Z1187,Z1187⟩,⟨Z2089,(R (zp true [14,37,55] [] 0 0 (by decide)) u56 56),Z2089,Z2089⟩,⟨Z2873,(zp false [3,29,63] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z372,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z372,Z372⟩,⟨Z1466,(R (R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u84 84) u90 90),Z1466,Z1466⟩,⟨bk45.2.1.1.1.1,(zp true [22,28,47] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3169,(zp false [6,9,17] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z696,(zp true [22,61] [32] 0 1 (by decide)),Z696,Z696⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u76 76),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.1,(zp true [28,35,47] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3359,(zp false [9,23,63] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 35 1 (by decide)),(zp false [18,24,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R u86 Z1131 86),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1991,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1991,Z1991⟩,⟨Z2734,(zp false [3,5,9] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z286,(zb 61 5 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z286⟩,⟨(R (R Z1224 u22 22) u56 56),(zp true [7,35,38] [] 0 0 (by decide)),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,6,30] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1513,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1513,Z1513⟩,⟨bk109.1.2.1.1.2,(zp true [22,47,61] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3220,(zp false [6,18,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u91 91),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1781,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u78 78) u91 91),Z1781,Z1781⟩,⟨bk49.1.2.1.2.1,(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3432,(zp false [9,30,57] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 5 (by decide)),(zp false [18,53,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1148,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u84 84) u91 91),Z1148,Z1148⟩,⟨Z2038,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z2038,Z2038⟩,⟨Z2787,(zp false [3,17,23] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z331,(zp true [7,35] [32] 0 1 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z331⟩,⟨Z1267,(zp true [7,47,62] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [5,17,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u86 Z1554 86),(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u91 91),(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨bk109.2.2.1.1.2,(R (zp true [25,37,61] [] 0 0 (by decide)) u90 90),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3267,(zp false [6,39,54] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨(R Z904 u22 22),(R (zp true [35,55] [32] 0 1 (by decide)) u56 56),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1858,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1858,Z1858⟩,⟨bk113.1.2.1.2.1,(zp true [38,41,61] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3498,(zp false [17,23,24] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 24 2 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z992,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u76 76) u78 78),Z992,Z992⟩,⟨Z1889,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z1889,Z1889⟩,⟨(R (R Z2649 u56 56) u60 60),(zp false [9,29] [46] 0 1 (by decide)),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(zb 51 1 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),(R (R Z192 u76 76) u84 84)⟩,⟨Z1175,(zp true [7,22,62] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z2077,(R (zp true [14,25,61] [] 0 0 (by decide)) u90 90),Z2077,Z2077⟩,⟨Z2833,(zp false [3,23,51] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z359,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),Z359,Z359⟩,⟨Z1326,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),Z1326,Z1326⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [5,24,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u96 Z1608 96),(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2485 u80 80),(R (zp true [26,37,61] [] 0 0 (by decide)) u91 91),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3319,(zp false [9,18,57] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 29 3 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u86 Z1076 86),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1973,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1973,Z1973⟩,⟨bk49.2.1.2.2.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 57 2 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1191,(R (zp true [7,26,47] [] 0 0 (by decide)) u91 91),Z1191,Z1191⟩,⟨Z2093,(zp true [14,38,62] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z2880,(zp false [3,33,39] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z383,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z383,Z383⟩,⟨Z1477,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),Z1477,Z1477⟩,⟨(R u45 Z2312 45),(zp true [22,35,61] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3179,(zp false [6,17,23] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z750,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z750,Z750⟩,⟨Z1731,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u76 76),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.2,(zp true [28,37,61] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3376,(zp false [9,24,57] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 1 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u86 Z1135 86),(R (zp true [7,14,26] [] 0 0 (by decide)) u91 91),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1995,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1995,Z1995⟩,⟨(R Z2759 u22 22),(zp false [3,5,39] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z300,(zb 62 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z300⟩,⟨(R u96 (R u86 Z1229 86) 96),(zp true [7,35,61] [] 0 0 (by decide)),(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,⟨Z2176,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z2176,Z2176⟩,⟨(R Z2968 u60 60),(zp false [5,9,24] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1517,(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),Z1517,Z1517⟩,⟨bk45.2.2.1.1.2.1,(zp true [22,61,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3236,(zp false [6,23,30] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z792 16),(zp true [28,35] [32] 0 1 (by decide)),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [35,41,55] [] 0 0 (by decide)) u56 56),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3452,(zp false [9,53,54] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,(zb 42 3 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z141⟩,⟨Z1152,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z1152,Z1152⟩,⟨Z2046,(R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78),Z2046,Z2046⟩,⟨(R Z2811 u56 56),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z336,(zp true [7,62] [32] 0 1 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),Z336⟩,⟨Z1279,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u76 76) u78 78),Z1279,Z1279⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u84 84),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,18,23] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(zp true [14,47] [32] 0 1 (by decide)),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1584,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u76 76) u91 91),Z1584,Z1584⟩,⟨(R Z2381 u78 78),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u124 Z3296 124),(zp false [9,17,29] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z908 u22 22),(zp true [37,61] [32] 0 1 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1869,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1869,Z1869⟩,⟨bk49.2.1.1.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,⟨Z3505,(zp false [17,23,53] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 25 5 (by decide)),(zp false [17,30,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z999,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u76 76) u90 90),Z999,Z999⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u90 90),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2654 u56 56) u60 60),(zp false [18,24] [46] 0 0 (by decide)),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 53 0 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),bk1.2.2.1.1.2.1⟩,⟨Z1179,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z1179,Z1179⟩,⟨Z2081,(zp true [14,28,41] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2837,(zp false [3,24,39] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1333 u28 28),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [22,26,41] [] 0 0 (by decide)) u91 91),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [22,28] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1624 u91 91),(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [26,41,47] [] 0 0 (by decide)) u91 91),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3325,(zp false [9,20,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 5 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R u86 Z1123 86),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1981,(R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78),Z1981,Z1981⟩,⟨bk113.2.2.1.1.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z268 u22 22),(m.conC 8 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),(R Z268 u22 22)⟩,⟨Z1195,(zp true [7,28,35] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z2097,(R (zp true [14,47,55] [] 0 0 (by decide)) u56 56),Z2097,Z2097⟩,⟨Z2888,(zp false [3,39,57] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨Z391,(R (R (zp true [13,26] [16] 1 0 (by decide)) u78 78) u91 91),Z391,Z391⟩,⟨Z1493,(R (R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u76 76) u84 84),Z1493,Z1493⟩,⟨bk109.2.1.1.1.1,(zp true [22,37,62] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3201,(zp false [6,17,51] [] 0 0 (by decide)),Z3201,Z3201⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),Z1756,Z1756⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [28,41,55] [] 0 0 (by decide)) u56 56),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3385,(zp false [9,29,51] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 2 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u86 Z1139 86),(zp true [7,14,38] [] 0 0 (by decide)),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2018,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z2018,Z2018⟩,⟨Z2772,(zp false [3,6,29] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z309,(R (zp true [7,11] [16] 1 0 (by decide)) u76 76),(zp false [29,39,51] [] 0 0 (by decide)),Z309⟩,⟨(R u96 Z1236 96),(R (zp true [7,38,55] [] 0 0 (by decide)) u56 56),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2197,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u84 84) u90 90),Z2197,Z2197⟩,⟨(R u124 Z2975 124),(zp false [5,9,54] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1529,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),Z1529,Z1529⟩,⟨bk45.2.1.2.2.1,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u91 91),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3246,(zp false [6,29,33] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [28,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1833,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1833,Z1833⟩,⟨bk113.1.2.2.1.2.1,(zp true [35,61,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3465,(zp false [17,18,23] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,(zb 44 4 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z160⟩,⟨Z1156,(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),Z1156,Z1156⟩,⟨Z2050,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z2050,Z2050⟩,⟨Z2817,(zp false [3,18,29] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z347,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(zp false [30,53,54] [] 0 0 (by decide)),Z347⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u76 76) u78 78) u91 91),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u84 84),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [5,18,51] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1588,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u91 91),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u96 Z3300 96),(zp false [9,17,54] [] 0 0 (by decide)),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z941,(zp true [38,61] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1877,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1877,Z1877⟩,⟨bk49.2.1.1.1.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u56 56),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3521,(zp false [17,24,30] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 23 1 (by decide)),(zp false [17,24,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z962,(R (zp true [47,55] [16] 1 0 (by decide)) u56 56),Z962,Z962⟩,⟨Z1882,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78),Z1882,Z1882⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,29] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z167,(zb 47 2 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),Z167⟩,⟨Z1161,(zp true [7,22,35] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2058,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z2058,Z2058⟩,⟨Z2822,(zp false [3,20,29] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z352,(R (R (zp true [11,25] [16] 1 0 (by decide)) u76 76) u90 90),Z352,Z352⟩,⟨Z1313,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u76 76) u78 78),Z1313,Z1313⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [5,20,29] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u16 Z566 16),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1596 u32 32),(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨Z2435,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u91 91),Z2435,Z2435⟩,⟨(R u96 Z3305 96),(zp false [9,18,29] [] 0 0 (by decide)),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 28 0 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1042,(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1959,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u78 78) u91 91),Z1959,Z1959⟩,⟨Z2666,(zp false [24,30] [40] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 54 0 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk1.2.1.2.2.2.2⟩,⟨Z1184,(R (zp true [7,25,61] [] 0 0 (by decide)) u90 90),Z1184,Z1184⟩,⟨Z2086,(R (zp true [14,35,55] [] 0 0 (by decide)) u56 56),Z2086,Z2086⟩,⟨Z2869,(zp false [3,29,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z369,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),Z369,Z369⟩,⟨(R Z1382 u28 28),(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.2.1.2.2.2.1,(zp true [22,28,35] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [5,30,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z683 16),(zp true [22,47] [32] 0 1 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u96 (R u92 Z1664 92) 96),(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨bk49.1.1.2.2.2.2,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3352,(zp false [9,23,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 4 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u86 Z1128 86),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1987,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1987,Z1987⟩,⟨bk113.2.2.1.2.2.1,(zp false [29,63] [46] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z273 u22 22),(m.conC 7 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),(R Z273 u22 22)⟩,⟨Z1207,(zp true [7,28,61] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [14,61,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk49.2.2.2.1.1,(zp false [5,6,23] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1506,(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),Z1506,Z1506⟩,⟨bk109.1.2.2.1.1,(zp true [22,41,61] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3210,(zp false [6,18,29] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [26,41] [32] 0 1 (by decide)) u91 91),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1778,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1778,Z1778⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [28,55,61] [] 0 0 (by decide)) u56 56),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3415,(zp false [9,30,33] [] 0 0 (by decide)),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 2 (by decide)),(zp false [18,30,63] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u86 Z1145 86),(zp true [7,14,62] [] 0 0 (by decide)),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2028,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z2028,Z2028⟩,⟨(R u86 Z2778 86),(zp false [3,9,29] [] 0 0 (by decide)),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨Z323,(zp true [7,14] [32] 0 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z323⟩,⟨Z1254,(zp true [7,41,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2205,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z2205,Z2205⟩,⟨(R Z2997 u90 90),(zp false [5,17,29] [] 0 0 (by decide)),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z478,(R (zp true [14,26] [16] 1 0 (by decide)) u91 91),Z478,Z478⟩,⟨(R (R Z1545 u22 22) u32 32),(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u76 76) u90 90),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨bk45.2.2.1.2.1,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3262,(zp false [6,29,57] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [35,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1852,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1852,Z1852⟩,⟨bk113.1.2.2.1.2.2,(R (zp true [37,55,61] [] 0 0 (by decide)) u56 56),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3493,(zp false [17,18,53] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 23 5 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R (R Z986 u84 84) u91 91),(R (zp true [55,61] [32] 0 1 (by decide)) u56 56),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1886,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),Z1886,Z1886⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z189 u76 76),(zb 48 0 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),(R Z189 u76 76)⟩,⟨Z1165,(zp true [7,22,47] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2067,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z2067,Z2067⟩,⟨Z2830,(zp false [3,23,29] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z356,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),Z356,Z356⟩,⟨Z1317,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u76 76) u78 78),Z1317,Z1317⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [5,23,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z618,(R (R (zp true [19,55] [32] 0 0 (by decide)) u56 56) u84 84),Z618,Z618⟩,⟨(R u96 Z1602 96),(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2482,(R (zp true [26,35,61] [] 0 0 (by decide)) u91 91),Z2482,Z2482⟩,⟨(R u124 (R u96 Z3309 96) 124),(zp false [9,18,51] [] 0 0 (by decide)),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 28 5 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z1067 u22 22),(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1965,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u91 91),Z1965,Z1965⟩,⟨Z2681,(zp false [29,33] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 3 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1188,(R (zp true [7,26,37] [] 0 0 (by decide)) u91 91),Z1188,Z1188⟩,⟨Z2090,(zp true [14,37,62] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2876,(zp false [3,30,33] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1467,(R (R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84) u91 91),Z1467,Z1467⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [22,28,55] [] 0 0 (by decide)) u56 56),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3171,(zp false [6,9,23] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z724,(zp true [22,62] [16] 1 0 (by decide)),Z724,Z724⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [28,35,55] [] 0 0 (by decide)) u56 56),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3372,(zp false [9,24,29] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 35 2 (by decide)),(zp false [18,24,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R u86 Z1132 86),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1992,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1992,Z1992⟩,⟨(R Z2755 u56 56),(zp false [3,5,23] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u86 Z289 86),(zb 62 0 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),(R u86 Z289 86)⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),(zp true [7,35,41] [] 0 0 (by decide)),(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2942,(zp false [5,9,17] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z405 u80 80),(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1514,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1514,Z1514⟩,⟨bk109.2.1.2.1.1,(zp true [22,47,62] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3232,(zp false [6,20,29] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [26,61] [16] 1 0 (by decide)) u91 91),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1782,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1782,Z1782⟩,⟨bk49.1.2.2.2.1,(zp true [35,37,61] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3433,(zp false [9,33,57] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 0 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1149,(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),Z1149,Z1149⟩,⟨Z2041,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78),Z2041,Z2041⟩,⟨Z2807,(zp false [3,17,24] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z333,(zp true [7,37] [32] 0 1 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z333⟩,⟨Z1275,(R (zp true [7,55,61] [] 0 0 (by decide)) u56 56),Z1275,Z1275⟩,⟨bk43.1.2.2.1.1,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [5,17,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(zp true [14,37] [32] 0 1 (by decide)),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u86 Z1560 86) 96),(R (R (zp true [11,26,35] [] 0 0 (by decide)) u76 76) u91 91),(R u96 (R u86 Z1560 86) 96),(R u96 (R u86 Z1560 86) 96)⟩,⟨bk109.2.1.2.2.1,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u124 Z3291 124),(zp false [9,17,18] [] 0 0 (by decide)),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z905 u22 22),(zp true [35,61] [32] 0 1 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1859,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1859,Z1859⟩,⟨Z2575,(zp true [38,47,61] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3500,(zp false [17,23,29] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 24 3 (by decide)),(zp false [17,29,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z993,(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),Z993,Z993⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2650 u56 56) u60 60),(zp false [17,29] [40] 1 0 (by decide)),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(zb 51 2 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),(R (R Z193 u76 76) u84 84)⟩,⟨Z1176,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z1176,Z1176⟩,⟨Z2078,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z2078,Z2078⟩,⟨Z2834,(zp false [3,23,57] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z360,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),Z360,Z360⟩,⟨Z1327,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u76 76) u91 91),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [5,24,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [19,62] [16] 1 0 (by decide)) u84 84),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1612,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u76 76),Z1612,Z1612⟩,⟨(R Z2486 u80 80),(R (zp true [26,37,62] [] 0 0 (by decide)) u91 91),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3321,(zp false [9,18,63] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 30 0 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u86 Z1077 86),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1975,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1975,Z1975⟩,⟨bk49.2.2.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 3 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1192,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u91 91),Z1192,Z1192⟩,⟨Z2094,(zp true [14,41,47] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨Z2881,(zp false [3,39,51] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨Z385,(R (R (zp true [13,25] [16] 1 0 (by decide)) u78 78) u90 90),Z385,Z385⟩,⟨Z1489,(R (R (zp true [11,19,38] [] 0 0 (by decide)) u76 76) u84 84),Z1489,Z1489⟩,⟨bk109.1.2.2.2.2.2,(zp true [22,37,47] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3181,(zp false [6,17,24] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z764,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z764,Z764⟩,⟨Z1742,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1742,Z1742⟩,⟨bk113.1.1.2.2.1,(zp true [28,38,47] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3378,(zp false [9,24,63] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 3 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u86 Z1136 86),(zp true [7,14,28] [] 0 0 (by decide)),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1996,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78),Z1996,Z1996⟩,⟨(R (R Z2760 u22 22) u56 56),(zp false [3,5,57] [] 0 0 (by decide)),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z304,(zb 62 3 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z304⟩,⟨(R u86 Z1230 86),(zp true [7,37,38] [] 0 0 (by decide)),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2177,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z2177,Z2177⟩,⟨(R Z2970 u60 60),(zp false [5,9,29] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1519,(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),Z1519,Z1519⟩,⟨bk45.2.2.1.1.1,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u91 91),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3237,(zp false [6,24,29] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z795 16),(zp true [28,37] [32] 0 1 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.2.2.1,(zp true [35,41,61] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3458,(zp false [9,53,57] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,(zb 44 0 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),Z146⟩,⟨Z1153,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z1153,Z1153⟩,⟨Z2047,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78),Z2047,Z2047⟩,⟨(R Z2812 u56 56),(zp false [3,17,54] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z340,(R (R (zp true [11,13] [16] 1 0 (by decide)) u76 76) u78 78),(zp false [30,33,54] [] 0 0 (by decide)),Z340⟩,⟨Z1280,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u76 76) u78 78) u84 84),Z1280,Z1280⟩,⟨(R u43 Z2225 43),(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3080 124),(zp false [5,18,24] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z512,(R (zp true [14,55] [32] 0 1 (by decide)) u56 56),Z512,Z512⟩,⟨Z1585,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u91 91),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [25,41,61] [] 0 0 (by decide)) u90 90),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u124 (R u96 Z3297 96) 124),(zp false [9,17,30] [] 0 0 (by decide)),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u86 Z928 86),(zp true [37,62] [32] 0 1 (by decide)),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1873,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),Z1873,Z1873⟩,⟨bk49.2.1.1.1.2.2,(R (zp true [41,55,61] [] 0 0 (by decide)) u56 56),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3506,(zp false [17,23,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 0 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1001,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u76 76) u91 91),Z1001,Z1001⟩,⟨Z1939,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),Z1939,Z1939⟩,⟨(R u124 Z2659 124),(zp false [18,29] [40] 1 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 1 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1180,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1180,Z1180⟩,⟨Z2082,(zp true [14,28,47] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2838,(zp false [3,29,30] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z365,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),Z365,Z365⟩,⟨Z1371,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1371,Z1371⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [22,26,47] [] 0 0 (by decide)) u91 91),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [22,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨bk49.1.1.1.1.2.1,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u91 91),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3326,(zp false [9,23,24] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 11 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u86 Z1124 86),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1982,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1982,Z1982⟩,⟨bk113.2.2.1.1.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z269,(m.conC 0 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),Z269⟩,⟨Z1196,(zp true [7,28,38] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2098,(zp true [14,47,61] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨Z2890,(zp false [3,39,63] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨Z392,(R (R (zp true [13,26] [32] 0 1 (by decide)) u78 78) u91 91),Z392,Z392⟩,⟨Z1497,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),Z1497,Z1497⟩,⟨bk109.1.2.2.1.2,(R (zp true [22,38,55] [] 0 0 (by decide)) u56 56),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3205,(zp false [6,17,54] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [25,61] [16] 1 0 (by decide)) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1768,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1768,Z1768⟩,⟨bk113.1.2.1.1.2.2,(zp true [28,41,61] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3386,(zp false [9,29,53] [] 0 0 (by decide)),Z3386,Z3386⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 3 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u86 Z1140 86),(zp true [7,14,41] [] 0 0 (by decide)),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2020,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z2020,Z2020⟩,⟨(R u86 Z2773 86),(zp false [3,6,39] [] 0 0 (by decide)),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨Z310,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),(zp false [29,39,53] [] 0 0 (by decide)),Z310⟩,⟨(R u96 (R u86 Z1241 86) 96),(zp true [7,38,61] [] 0 0 (by decide)),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨Z2201,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u91 91),Z2201,Z2201⟩,⟨Z2978,(zp false [5,9,63] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z469,(zp true [14,22] [16] 1 0 (by decide)),Z469,Z469⟩,⟨Z1538,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),Z1538,Z1538⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3252,(zp false [6,29,39] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [28,55] [32] 0 1 (by decide)) u56 56),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1837,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1837,Z1837⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3472,(zp false [17,18,29] [] 0 0 (by decide)),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z161,(zb 44 5 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z161⟩,⟨Z1157,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z1157,Z1157⟩,⟨Z2051,(R (R (zp true [14,19,26] [] 0 0 (by decide)) u84 84) u91 91),Z2051,Z2051⟩,⟨Z2818,(zp false [3,18,30] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z348,(R (R (zp true [11,19] [16] 1 0 (by decide)) u76 76) u84 84),(zp false [30,54,63] [] 0 0 (by decide)),Z348⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R (zp true [11,13,28] [] 0 0 (by decide)) u76 76) u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u124 Z3092 124),(zp false [5,18,53] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [19,22] [16] 1 0 (by decide)) u84 84),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1590,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u90 90),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u124 Z3301 124),(zp false [9,17,57] [] 0 0 (by decide)),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z957,(zp true [41,47] [16] 1 0 (by decide)),Z957,Z957⟩,⟨Z1878,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1878,Z1878⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [47,55,62] [] 0 0 (by decide)) u56 56),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3522,(zp false [17,24,33] [] 0 0 (by decide)),Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
