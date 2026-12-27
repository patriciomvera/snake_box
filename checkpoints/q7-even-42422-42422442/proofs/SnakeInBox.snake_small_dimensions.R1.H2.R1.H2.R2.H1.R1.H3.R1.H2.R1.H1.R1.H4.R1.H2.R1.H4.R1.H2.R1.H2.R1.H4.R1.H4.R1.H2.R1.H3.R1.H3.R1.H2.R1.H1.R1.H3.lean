import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s18624 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94566053412888) (lf 57349) (lf 57349)) (node (lf 97318390292621) (lf 1144019866925072448) (lf 97318390292621) (lf 97318390292621)) (node (lf 112163408068740) (lf 8707664933691781955620) (lf 112163408068740) (lf 112163408068740)) (lf 17249067261)) (node (node (lf 112709673787525) (lf 7084306415907579953182) (lf 112709673787525) (lf 112709673787525)) (node (lf 797232803100295312) (lf 1152996279987929096) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1007643) (lf 1071953475719856176) (lf 1007643) (lf 1007643)) (lf 3490133)) (node (node (lf 3959676955) (lf 864783495485456424) (lf 3959676955) (lf 3959676955)) (node (lf 104465887019174) (lf 7010555458514021908492) (lf 104465887019174) (lf 104465887019174)) (lf 66527500509225) (lf 13087752250)) (node (node (lf 26940786663461) (lf 105565196386356) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 8707610881700160389140) (lf 1564735) (lf 1564735)) (lf 138554908639412) (lf 783705508053106704))) (node (node (node (lf 7158066364012550996100) (lf 98964099989528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 138552156323916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214667) (lf 9003056033251550101540) (lf 5302214667) (lf 5302214667)) (lf 3391773)) (node (node (lf 113811198713999) (lf 9297969747952281223198) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538930286643) (lf 6493893502061884063756) (lf 33538930286643) (lf 33538930286643)) (node (lf 2072797) (lf 1098976173398360114) (lf 2072797) (lf 2072797)) (lf 3342701)) (node (node (lf 12751986842) (lf 102266124582956) (lf 12751986842) (lf 12751986842)) (node (lf 35737953443865) (lf 8560136003903971360780) (lf 35737953443865) (lf 35737953443865)) (lf 16846250155) (lf 688195)) (node (node (lf 57728186064937) (lf 105565330604086) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691405495) (lf 9445525680646158417940) (lf 106115691405495) (lf 106115691405495)) (lf 8523833403) (lf 9298023783451228373008))) (node (node (node (lf 9597689991) (lf 102262634922008) (lf 9597689991) (lf 9597689991)) (node (lf 97318524510375) (lf 103359663538232) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 9445579733737291612198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3244337)) (node (node (lf 114910844559503) (lf 9298023791147809767454) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538661720085) (lf 8559955859918876213260) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892547) (lf 1062953972912341048) (lf 1892547) (lf 1892547)) (lf 3506557)) (node (node (lf 1368227) (lf 6715425586424339398702) (lf 1368227) (lf 1368227)) (node (lf 7010609527555859234970) (lf 9002677718788222386190) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 9298226494919463764140) (lf 918813493921251344)) (node (node (lf 32438747504683) (lf 864793391090106426) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551833775) (lf 8707709960891962720276) (lf 140200551833775) (lf 140200551833775)) (lf 114852565098911132447113276) (lf 1143993478646005776))) (node (node (node (lf 92368641532038) (lf 112158239719448) (lf 92368641532038) (lf 92368641532038)) (node (lf 1450033) (lf 738665109437841416) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 1153014971685601322) (lf 14027448465) (lf 14027448465)) (lf 3342661)) (node (node (lf 46732801155093) (lf 1144001175227400222) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574676) (lf 747674507715854348) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16443580645) (lf 9003074060844199149628) (lf 16443580645) (lf 16443580645)) (lf 13086916632)) (node (node (lf 8412490009117514285188) (lf 138550143057966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389107757) (lf 9445579720543152078862) (lf 8389107757) (lf 8389107757)) (lf 16443662515) (lf 6641584550441164013584)) (node (node (lf 59927477723179) (lf 918839882200711232) (lf 59927477723179) (lf 59927477723179)) (node (lf 141300197744829) (lf 8707610890496253411364) (lf 141300197744829) (lf 141300197744829)) (lf 115457138711704186097745982) (lf 783718697226534936)))) (node (node (node (node (lf 1204357) (lf 918829986595848216) (lf 1204357) (lf 1204357)) (node (lf 130304812884139) (lf 113257751363656) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729259987013) (lf 855774093315080228) (lf 57729259987013) (lf 57729259987013)) (lf 141304291885248)) (node (node (lf 918828891648401546) (lf 6862963501421172195358) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 32439284441139) (lf 9002857859474782650376) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810587) (lf 8560136023695180660784) (lf 1810587) (lf 1810587)) (lf 3424599)) (node (node (lf 12550627467) (lf 113260972589096) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136309) (lf 9445525676248111906828) (lf 66524279136309) (lf 66524279136309)) (lf 15638249700) (lf 12886237248)) (node (node (lf 31339370061863) (lf 12080185396) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956091) (lf 765693304271880212) (lf 69823350956091) (lf 69823350956091)) (lf 70926621122665) (lf 810727105817378832))) (node (node (node (lf 9463472261) (lf 864791188308672536) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 13825409102) (lf 26941189349415) (lf 26941189349415)) (node (lf 8634004080183119200394) (lf 9445804912619148918820) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3178789)) (node (node (lf 6420178585566483398790) (lf 819742001653530654) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661834789) (lf 7231763265011608305676) (lf 33538661834789) (lf 33538661834789)) (node (lf 778271) (lf 8781496953679609561138) (lf 778271) (lf 778271)) (lf 3408249)) (node (node (lf 253977) (lf 11543314476) (lf 253977) (lf 253977)) (node (lf 94298575369917379513745432) (lf 9445579719443640451084) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 68726792233005) (lf 1597560)) (node (node (lf 97318121824421) (lf 12214403126) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691372719) (lf 9445534687845413175316) (lf 106115691372719) (lf 106115691372719)) (lf 16980598971) (lf 79172890853392))) (node (node (node (lf 1122313) (lf 918839882200645656) (lf 1122313) (lf 1122313)) (node (lf 105015240155303) (lf 5460866824533992112136) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 6936768498711723900970) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3408183)) (node (node (lf 114910844559497) (lf 1134993975838048286) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337364) (lf 6125057699778824273932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1925283) (lf 1099008059235991608) (lf 1925283) (lf 1925283)) (lf 3408255)) (node (node (lf 29140078370853) (lf 102266258800686) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311931) (lf 8707601871202370748430) (lf 68723839311931) (lf 68723839311931)) (lf 69826438094895) (lf 1134986279256260624)) (node (node (lf 8633859947400709554314) (lf 112162668904506) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9371810785588751483038) (lf 8707718968091217477652) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 141304224653501) (lf 783713199668314136))) (node (node (node (lf 11476770955) (lf 1135020364117164056) (lf 11476770955) (lf 11476770955)) (node (lf 11215908654132681343016) (lf 747672308692598792) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327135043605) (lf 9445579735936314867754) (lf 64327135043605) (lf 64327135043605)) (lf 3457353)) (node (node (lf 12080816260) (lf 783718698971414568) (lf 12080816260) (lf 12080816260)) (node (lf 31339772796967) (lf 8781397853597086302220) (lf 31339772796967) (lf 31339772796967)) (node (lf 15906676901) (lf 9445777905315035807806) (lf 15906676901) (lf 15906676901)) (lf 139651063988248)) (node (node (lf 30239724216359) (lf 7084369478396991160372) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399665325) (lf 6272631656766815633428) (lf 103916399665325) (lf 103916399665325)) (lf 68727597867123) (lf 756683910288834576)) (node (node (lf 59926672416805) (lf 112163071557696) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620231151792) (lf 6936741473815424745508) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 141304358985919) (lf 864783491727163416)))) (node (node (node (node (lf 1204359) (lf 1135002771930857496) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 16912449608) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 1153011673150717988) (lf 57729259970569) (lf 57729259970569)) (lf 3547567)) (node (node (lf 25840603766799) (lf 6641611579735509680158) (lf 25840603766799) (lf 25840603766799)) (node (lf 102816619602099) (lf 8781695088973470040072) (lf 102816619602099) (lf 102816619602099)) (node (lf 137453719077018) (lf 8781713125362212110384) (lf 137453719077018) (lf 137453719077018)) (lf 3440987)) (node (node (lf 172045) (lf 139649252048936) (lf 172045) (lf 172045)) (node (lf 31339772715033) (lf 882782497342423052) (lf 31339772715033) (lf 31339772715033)) (lf 15638233256) (lf 1144021520621748288)) (node (node (lf 57728185999399) (lf 12080578612) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638576148527) (lf 9002776801278559600660) (lf 34638576148527) (lf 34638576148527)) (lf 13872528070710259515496) (lf 819734305072136208))) (node (node (node (lf 10000375941) (lf 100063611633688) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060967) (lf 16912449620) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 8707655927592038826022) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3162407)) (node (node (lf 1187857) (lf 837756400163045406) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 9445372553860781031436) (lf 64324987412517) (lf 64324987412517)) (node (lf 106994141370981130044981282) (lf 9002866889763781591090) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539321)) (node (node (lf 4362330137) (lf 113261241024556) (lf 4362330137) (lf 4362330137)) (node (lf 33539064487979) (lf 8781695091172493295628) (lf 33539064487979) (lf 33539064487979)) (lf 130307900154029) (lf 1144052856904466556)) (node (node (lf 128104984289445) (lf 12214501430) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117039) (lf 1062930883168108564) (lf 140200686117039) (lf 140200686117039)) (lf 2072701) (lf 113259361976336))) (node (node (node (lf 40133852274697) (lf 105561169854488) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403519221903) (lf 639585917635510280) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 801734195918815274) (lf 131405666967695) (lf 131405666967695)) (lf 3211577)) (node (node (lf 936845489248256136) (lf 927828392710619166) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702859460787) (lf 738667308461096972) (lf 134702859460787) (lf 134702859460787)) (node (lf 8929278100447367282850) (lf 8707746011679214305340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539327)) (node (node (lf 88255274414894044026257412) (lf 112161863598126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094124077) (lf 8707628892800135020558) (lf 4094124077) (lf 4094124077)) (lf 140203773452463) (lf 6715326490739862650896)) (node (node (lf 26941055131685) (lf 12482936890) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362592313) (lf 8781713109969049321492) (lf 4362592313) (lf 4362592313)) (lf 9445872513900345131196) (lf 864777994168942616))) (node (node (node (lf 13624500363) (lf 983064) (lf 13624500363) (lf 13624500363)) (node (lf 106114751783085) (lf 765686707202113544) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308434414017740820) (lf 9003074050948594499626) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3359055)) (node (node (lf 31337759301641) (lf 7084369471799921393704) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407855654) (lf 765688906225369100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003074085041038983332) (lf 9445804952201567518828) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 1135014320159031342)) (node (node (lf 100617059377319) (lf 9371765743541136310324) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472885) (lf 7010501419716539875348) (lf 139101174472885) (lf 139101174472885)) (lf 68727329169461) (lf 6862963493724590800912)) (node (node (lf 33538124849165) (lf 12885590080) (lf 33538124849165) (lf 33538124849165)) (node (lf 140750441906352) (lf 792723698129174564) (lf 140750441906352) (lf 140750441906352)) (lf 1153061709118554302) (lf 1134999473395925016)))) (node (node (node (node (lf 1335435) (lf 864790088797028376) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 1144052852273938504) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077023240) (lf 9445579732637779984420) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 3408153)) (node (node (lf 87420906365067) (lf 7084360459103108497438) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 9445831918823750402056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369933) (lf 9445804919216218685488) (lf 8389369933) (lf 8389369933)) (lf 3228003)) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 66524816023605) (lf 1071933684510556172) (lf 66524816023605) (lf 66524816023605)) (lf 15906726091) (lf 112163273244748)) (node (node (lf 31338833158153) (lf 1144013269855305780) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216705583) (lf 7010555462912068419604) (lf 69823216705583) (lf 69823216705583)) (lf 13872528070710125199416) (lf 837748703581650960))) (node (node (node (lf 13221666949) (lf 102259413696536) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 139654889193596) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 1062940778772758566) (lf 130306155323533) (lf 130306155323533)) (lf 3457321)) (node (node (lf 97316511015053) (lf 7527136360068471586846) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524332597) (lf 6567707499954620760076) (lf 64325524332597) (lf 64325524332597)) (node (lf 1876163) (lf 1062952873400696888) (lf 1876163) (lf 1876163)) (lf 3391869)) (node (node (lf 303139) (lf 11543707692) (lf 303139) (lf 303139)) (node (lf 94905178124558541550600218) (lf 9003074034455920082956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1135037413930598604) (lf 783705503086870544)) (node (node (lf 1044928033423917192) (lf 1135007169977974838) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 105015911243935) (lf 7010609506107596963860) (lf 105015911243935) (lf 105015911243935)) (lf 68727329366077) (lf 9664659472))) (node (node (node (lf 92918464454791) (lf 8053653528) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458746027) (lf 8707529810309797806088) (lf 131404458746027) (lf 131404458746027)) (node (lf 1712209) (lf 855777391849963562) (lf 1712209) (lf 1712209)) (lf 3522875)) (node (node (lf 12013707411) (lf 10604183582) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 8707601870102859120652) (lf 134702859460757) (lf 134702859460757)) (node (lf 7315693605) (lf 8707908141265799938108) (lf 7315693605) (lf 7315693605)) (lf 13087408144)) (node (node (lf 99517413499013) (lf 9298086850338686091310) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723839311925) (lf 9002803819577788989454) (lf 68723839311925) (lf 68723839311925)) (lf 1076488969238724782) (lf 711647914015047696)) (node (node (lf 33538124898341) (lf 139650460008506) (lf 33538124898341) (lf 33538124898341)) (node (lf 4362575921) (lf 6494001601647080685604) (lf 4362575921) (lf 4362575921)) (lf 9445872510601273245884) (lf 10603446296))) (node (node (node (lf 3020005381) (lf 139646433427480) (lf 3020005381) (lf 3020005381)) (node (lf 106114751766697) (lf 855758700152291336) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422855913029654) (lf 8781451916583824146480) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3375445)) (node (node (lf 10330428896601853558792) (lf 9371765736944066543656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 104465887019174) (lf 9445498654650347634700) (lf 104465887019174) (lf 104465887019174)) (lf 15638257831) (lf 100066497855542)) (node (node (lf 8486285992611741450374) (lf 9371783757939645825076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1135012671898730676) (lf 9445471637450629873684) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1135041812513980596) (lf 9371720687753653223440)) (node (node (lf 90673421238059478307651596) (lf 12885884992) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1613893) (lf 8781442902787499622436) (lf 1613893) (lf 1613893)) (lf 70927023841401) (lf 837764092583575576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144008871808172056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 13690830920) (lf 130304007577771) (lf 130304007577771)) (node (lf 125357547602052) (lf 9002812838871671652388) (lf 125357547602052) (lf 125357547602052)) (lf 141304359002305)) (node (node (lf 112711552868493) (lf 756691603649003550) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 8560136001704948105224) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608356753915930) (lf 1098975073886732336) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3539285)) (node (node (lf 10671579283) (lf 92364614467624) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558581) (lf 8560081960708442816524) (lf 35737953558581) (lf 35737953558581)) (lf 13282128667113555558440) (lf 1144016570873266234)) (node (node (lf 31338833174565) (lf 864790092555223092) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356244535) (lf 9445480644649884631060) (lf 35738356244535) (lf 35738356244535)) (lf 8523817079) (lf 6862999522521609830416))) (node (node (node (lf 4630585349) (lf 1135006070465789976) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 139651667968076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214411) (lf 9445777891021384646692) (lf 13893214411) (lf 13893214411)) (lf 3440925)) (node (node (lf 96217938911371) (lf 9371756724247253647390) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579237) (lf 6567680478356856487948) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980353229) (lf 1153019369732112434) (lf 16980353229) (lf 16980353229)) (lf 3285391)) (node (node (lf 104464276209806) (lf 837764096744439852) (lf 104464276209806) (lf 104464276209806)) (node (lf 66524816023593) (lf 8707709956493916209164) (lf 66524816023593) (lf 66524816023593)) (lf 15772246187) (lf 1597524)) (node (node (lf 57727649128457) (lf 864791192066850870) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691405487) (lf 801722101290909716) (lf 106115691405487) (lf 106115691405487)) (lf 17114833147) (lf 9371810759746200797200))) (node (node (node (lf 11208302727) (lf 1135009369000722456) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155307) (lf 1071960072789844028) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854107422429315212) (lf 8781713119864653971494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3162419)) (node (node (lf 97316510998665) (lf 9371810767442782191646) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325524299813) (lf 8707529812508821061644) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892515) (lf 1098982770468175928) (lf 1892515) (lf 1892515)) (lf 3539325)) (node (node (lf 1400995) (lf 98967723868206) (lf 1400995) (lf 1400995)) (node (lf 9224227824150620029098) (lf 6272631653468280750094) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1135037413527748780) (lf 79170474541072)) (node (node (lf 102816082665643) (lf 9298023806540972556346) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551833759) (lf 8781496937186935144468) (lf 140200551833759) (lf 140200551833759)) (lf 114852675792886373586534460) (lf 9372080975723843518480))) (node (node (node (lf 92368641532036) (lf 1135019264605519896) (lf 92368641532036) (lf 92368641532036)) (node (lf 35737416622121) (lf 6936714436824497684488) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432081) (lf 7010609518202224869418) (lf 14027432081) (lf 14027432081)) (lf 3375433)) (node (node (lf 5704687637) (lf 9372080983420424912926) (lf 5704687637) (lf 5704687637)) (node (lf 1098977826827436180) (lf 6936723446222775697420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15638241445) (lf 9445795918614033694780) (lf 15638241445) (lf 15638241445)) (lf 1335320)) (node (node (lf 8412526037914533249156) (lf 139649654702126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187765) (lf 8781713106670514438158) (lf 106115557187765) (lf 106115557187765)) (lf 16846315699) (lf 6862945479326081286160)) (node (node (lf 59926403964941) (lf 12885491776) (lf 59926403964941) (lf 59926403964941)) (node (lf 141300197744817) (lf 9445480653445977653284) (lf 141300197744817) (lf 141300197744817)) (lf 115457138711701987074490430) (lf 810740295393411096)))) (node (node (node (node (lf 1335429) (lf 95663149137944) (lf 1335429) (lf 1335429)) (node (lf 130303739125901) (lf 1135020364117164104) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 1044925280483213348) (lf 40136939708425) (lf 40136939708425)) (lf 3252619)) (node (node (lf 918828891447050372) (lf 94568603549726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 32439284424723) (lf 9445579717244617195528) (lf 32439284424723) (lf 32439284424723)) (node (lf 2056395) (lf 8707709976285125509168) (lf 2056395) (lf 2056395)) (lf 3490135)) (node (node (lf 837756402512576650) (lf 11274977320) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35737953558569) (lf 801717703244398604) (lf 35737953558569) (lf 35737953558569)) (lf 128108541542568) (lf 13087801408)) (node (node (lf 26940786663433) (lf 112162266251316) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356211743) (lf 6936741465019331723284) (lf 35738356211743) (lf 35738356211743)) (lf 70926621122617) (lf 9297969740255699828752))) (node (node (node (lf 10000343173) (lf 918834384642424856) (lf 10000343173) (lf 10000343173)) (node (lf 34637904994347) (lf 138552290541646) (lf 34637904994347) (lf 34637904994347)) (node (lf 1679437) (lf 9445831934216913190948) (lf 1679437) (lf 1679437)) (lf 3195173)) (node (node (lf 7600842263877932630150) (lf 7084387480700872769566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 8559928838321111941132) (lf 33538661834773) (lf 33538661834773)) (node (lf 2105553) (lf 9002857882564526833714) (lf 2105553) (lf 2105553)) (lf 3424633)) (node (node (lf 253969) (lf 112161729380396) (lf 253969) (lf 253969)) (node (lf 94300641405253634983526424) (lf 8781505939988143390732) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 13429788191944845590572) (lf 16912769148)) (node (node (lf 128104447402149) (lf 112162400469046) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691372703) (lf 846758097833099284) (lf 106115691372703) (lf 106115691372703)) (lf 17114816755) (lf 112159850332176))) (node (node (node (lf 40133852209159) (lf 927847081589604376) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318524477583) (lf 630578718380752904) (lf 97318524477583) (lf 97318524477583)) (node (lf 100948774286038799349235726) (lf 8560081977201117233194) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3424567)) (node (node (lf 792713258540826760) (lf 112160789856286) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93091568025198314593222676) (lf 6272631652368769122316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1990851) (lf 1153051255569743928) (lf 1990851) (lf 1990851)) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 105564793733166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504365) (lf 8707610878401625505806) (lf 33539064504365) (lf 33539064504365)) (lf 140203773485263) (lf 1143993478645219344)) (node (node (lf 8633913990596238000266) (lf 9371864826031473524794) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9371806279240076607646) (lf 9002866873271107174420) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 141304224522429) (lf 810734797835190296))) (node (node (node (lf 13624254603) (lf 688152) (lf 13624254603) (lf 13624254603)) (node (lf 11215908654132681342992) (lf 6936723444023752441864) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308438262509879364) (lf 8707908131370195288106) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3375437)) (node (node (lf 2080579607) (lf 95668786282536) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930791) (lf 9002758782482003574796) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443547845) (lf 8781713133058793504830) (lf 16443547845) (lf 16443547845)) (lf 13087522846)) (node (node (lf 88858040197222780681601030) (lf 100067638165556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100906021045) (lf 6493992585651732906004) (lf 139100906021045) (lf 139100906021045)) (lf 68727597867093) (lf 9297915697060171284496)) (node (node (lf 33538393350157) (lf 918839885153534016) (lf 33538393350157) (lf 33538393350157)) (node (lf 140750441922748) (lf 8560054952304818077732) (lf 140750441922748) (lf 140750441922748)) (lf 140204578824383) (lf 92364614205464)))) (node (node (node (node (lf 1335431) (lf 1144009971319816216) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 17046683720) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 8560136017098110894116) (lf 57729796874249) (lf 57729796874249)) (lf 3326217)) (node (node (lf 43432789811215) (lf 7084333437505344225310) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213631667) (lf 9445777875628221857800) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820749) (lf 9003074054247129382960) (lf 6241820749) (lf 6241820749)) (lf 3539291)) (node (node (lf 499733) (lf 95669054717996) (lf 499733) (lf 499733)) (node (lf 66524279136297) (lf 936825693676175372) (lf 66524279136297) (lf 66524279136297)) (lf 7449976939) (lf 1597512)) (node (node (lf 57727112241161) (lf 138550545711156) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576148511) (lf 6567833605142233874452) (lf 34638576148511) (lf 34638576148511)) (lf 13872528070710259515448) (lf 9371765723749927010320))) (node (node (node (lf 11074117765) (lf 1135007169977434136) (lf 11074117765) (lf 11074117765)) (node (lf 34637904994319) (lf 17046683732) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 846767993437749286) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3211559)) (node (node (lf 3288473613) (lf 9297996769550045495326) (lf 3288473613) (lf 3288473613)) (node (lf 64324987412501) (lf 6051198665889813790732) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892581) (lf 9445588747533616136242) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 204817) (lf 9298086849239174463532) (lf 204817) (lf 204817)) (node (lf 34638576115755) (lf 9003056020057410568204) (lf 34638576115755) (lf 34638576115755)) (lf 139104127590605) (lf 711647907975200784)) (node (node (lf 128104984289417) (lf 12214796342) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200686117023) (lf 1071938082557067284) (lf 140200686117023) (lf 140200686117023)) (lf 70926889558125) (lf 927820696129224720))) (node (node (node (lf 40134926016521) (lf 1135012667535654936) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015105904807) (lf 6272559592575707807752) (lf 105015105904807) (lf 105015105904807)) (node (lf 130855844045002) (lf 6936777505910978658346) (lf 130855844045002) (lf 130855844045002)) (lf 3277113)) (node (node (lf 936845489248239752) (lf 10603888670) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 99517816152213) (lf 6936714439023520940044) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852597349) (lf 9445615774628938547260) (lf 7852597349) (lf 7852597349)) (lf 878304191582781456)) (node (node (lf 99517413531813) (lf 9298077843139431333934) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860077) (lf 6567833601843698991118) (lf 68723570860077) (lf 68723570860077)) (lf 140203773255855) (lf 6862900443329807499280)) (node (node (lf 33538393350187) (lf 102262635135034) (lf 33538393350187) (lf 33538393350187)) (node (lf 4362592305) (lf 9003074038853966594068) (lf 4362592305) (lf 4362592305)) (lf 9445872513900345000124) (lf 86866250678296))) (node (node (node (lf 1155085) (lf 16912449560) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 792708304966385672) (lf 106114751783081) (lf 106114751783081)) (node (lf 974931) (lf 9445795908718429044778) (lf 974931) (lf 974931)) (lf 3408207)) (node (node (lf 1677893641) (lf 100066832859176) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407855638) (lf 6936741460621285212172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274535) (lf 9445831973799331790956) (lf 7047274535) (lf 7047274535)) (lf 13087703092)) (node (node (lf 100616656707719) (lf 102266661453876) (lf 100616656707719) (lf 100616656707719)) (node (lf 139101174472877) (lf 8707601874500905631764) (lf 139101174472877) (lf 139101174472877)) (lf 139104664576181) (lf 94567664025616)) (node (node (lf 59927477723173) (lf 105561170018368) (lf 59927477723173) (lf 59927477723173)) (node (lf 565315) (lf 6936768495413189017636) (lf 565315) (lf 565315)) (lf 140754603065534) (lf 1144006672784883736)))) (node (node (node (node (lf 1597579) (lf 98960878764056) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 9298086866831360507980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 9002866882067200196644) (lf 1663051) (lf 1663051)) (lf 3424537)) (node (node (lf 87420906365063) (lf 810734799982854174) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929061900174174208146) (lf 6051171644292049518604) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 761933) (lf 846774590507515954) (lf 761933) (lf 761933)) (lf 3309923)) (node (node (lf 86441664369572064459407374) (lf 100067101294636) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339638497305) (lf 1098955282677432332) (lf 31339638497305) (lf 31339638497305)) (lf 15906726059) (lf 1144026468625399884)) (node (node (lf 57728185999397) (lf 9372080995515052818484) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216705567) (lf 8707655917696434176020) (lf 69823216705567) (lf 69823216705567)) (lf 2056315) (lf 9371783738148436525072))) (node (node (node (lf 13221798021) (lf 918836583665713176) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 1144052852273938552) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 1153012772662345766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3457325)) (node (node (lf 114908697059469) (lf 7600923336363444011038) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638464533) (lf 666609714423037964) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876131) (lf 1071960072789655608) (lf 1876131) (lf 1876131)) (lf 3416479)) (node (node (lf 319523) (lf 138550008840236) (lf 319523) (lf 319523)) (node (lf 105016045559979) (lf 9445795892225754628108) (lf 105016045559979) (lf 105016045559979)) (lf 1135037413930598572) (lf 810727101253746704)) (node (node (lf 1044931881915957384) (lf 1144014369366933558) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 140200551866543) (lf 7231970434992514236436) (lf 140200551866543) (lf 140200551866543)) (lf 114852675792889672658419772) (lf 138548129792016))) (node (node (node (lf 92918464454789) (lf 138546787188760) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971407) (lf 8781316786604770230280) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523156041) (lf 1044928579018096682) (lf 44535523156041) (lf 44535523156041)) (lf 3350935)) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 8781388846397831544844) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852564549) (lf 8781695117560772362300) (lf 7852564549) (lf 7852564549)) (lf 107214597963800)) (node (node (lf 125906229436549) (lf 11677630510) (lf 125906229436549) (lf 125906229436549)) (node (lf 8389140541) (lf 9445525677347623534606) (lf 8389140541) (lf 8389140541)) (lf 1144045712696787118) (lf 9297870661063897497616)) (node (node (lf 24741897609229) (lf 1135009369001230394) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362543153) (lf 747687701855387684) (lf 4362543153) (lf 4362543153)) (lf 2089087) (lf 86869471903768))) (node (node (node (lf 5167751181) (lf 1144052852273938456) (lf 5167751181) (lf 5167751181)) (node (lf 97318390276241) (lf 1044909887320424456) (lf 97318390276241) (lf 97318390276241)) (node (lf 778333) (lf 846773490995888176) (lf 778333) (lf 778333)) (lf 3391829)) (node (node (lf 1269787) (lf 837761897721184296) (lf 1269787) (lf 1269787)) (node (lf 12752183474) (lf 6567833600744187363340) (lf 12752183474) (lf 12752183474)) (lf 16040911015) (lf 107214598504502)) (node (node (lf 8486322021408760414342) (lf 864790089333997620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1135012671898730668) (lf 6494001592850987663380) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 138554908754100) (lf 6641611572038928285712)) (node (node (lf 90673421238059478307602444) (lf 138551351017536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 46734412161093) (lf 9445525689442251440164) (lf 46734412161093) (lf 46734412161093)) (lf 70927023841345) (lf 918828887084204056))))) (node (node (node (node (node (lf 1106053) (lf 810743593928343576) (lf 1106053) (lf 1106053)) (node (lf 103915460059301) (lf 1135019264605519944) (lf 103915460059301) (lf 103915460059301)) (node (lf 1026932878448541828) (lf 9445534696641506197540) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17249067201)) (node (node (lf 774698310208405636) (lf 92369580261406) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 864788446778294416) (lf 8707709954294892953608) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1810635) (lf 1153018270220484656) (lf 1810635) (lf 1810635)) (lf 3359063)) (node (node (lf 10671579275) (lf 112161460944936) (lf 10671579275) (lf 10671579275)) (node (lf 31339772813353) (lf 8707655913298387664908) (lf 31339772813353) (lf 31339772813353)) (lf 13282196222757367775272) (lf 918841539252813888)) (node (node (lf 22542605918217) (lf 9298023803242437673012) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244527) (lf 6494019607249497178132) (lf 35738356244527) (lf 35738356244527)) (lf 8121147447) (lf 7084360451406527102992))) (node (node (node (lf 2483134469) (lf 1144013269854748696) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 9372081008709192351820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 9003074047650059616292) (lf 13758980235) (lf 13758980235)) (lf 3522845)) (node (node (lf 96217938911367) (lf 7084369466302363254814) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579221) (lf 639588116658765836) (lf 31339638579221) (lf 31339638579221)) (node (lf 778319) (lf 7010609522600271380530) (lf 778319) (lf 778319)) (lf 3482023)) (node (node (lf 12751986830) (lf 9371783753541599313964) (lf 12751986830) (lf 12751986830)) (node (lf 66524816023577) (lf 8781496932788888633356) (lf 66524816023577) (lf 66524816023577)) (lf 1941613) (lf 138551552344148)) (node (node (lf 57728185999369) (lf 9298023804341949300790) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691405471) (lf 8707664924895688933396) (lf 106115691405471) (lf 106115691405471)) (lf 16980599027) (lf 79170474934288))) (node (node (node (lf 11208351879) (lf 1144016568389681176) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510351) (lf 1153052355081388115) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 9445804913718660546598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3506485)) (node (node (lf 114908697043081) (lf 10603790366) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299797) (lf 8781316788803793485836) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990891) (lf 1153025966801928248) (lf 1990891) (lf 1990891)) (lf 3359103)) (node (node (lf 1466531) (lf 810743598491795502) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 6493992582353198022670) (lf 1548349) (lf 1548349)) (lf 1957999) (lf 9663873040)) (node (node (lf 6862972516324592599178) (lf 12482838586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551768223) (lf 9002857866071852417044) (lf 140200551768223) (lf 140200551768223)) (lf 141304224719085) (lf 756691601501437976))) (node (node (node (lf 9597722763) (lf 1144026463994478616) (lf 9597722763) (lf 9597722763)) (node (lf 26941189333009) (lf 8560027915313891016712) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912791199888) (lf 8560136020396645777450) (lf 114912791199888) (lf 114912791199888)) (lf 3408201)) (node (node (lf 10000416900) (lf 94569274638376) (lf 10000416900) (lf 10000416900)) (node (lf 1098981675319459988) (lf 7010510422517748121612) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443613413) (lf 9445804925813288452156) (lf 16443613413) (lf 16443613413)) (lf 1597464)) (node (node (lf 8412526040113556504708) (lf 1135002771931463726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187757) (lf 9445804900524521013262) (lf 106115557187757) (lf 106115557187757)) (lf 137455330025650) (lf 756683907872915472)) (node (node (lf 33538393350181) (lf 105561169920064) (lf 33538393350181) (lf 33538393350181)) (node (lf 141300197728433) (lf 6494019616045590200356) (lf 141300197728433) (lf 141300197728433)) (lf 115457101795695841518534718) (lf 819747494782369816)))) (node (node (node (node (lf 1597573) (lf 11677319192) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 688200) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 1062939679261130788) (lf 57729259986953) (lf 57729259986953)) (lf 3293443)) (node (node (lf 918828891648401540) (lf 9297933719155262193694) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 63225878470707) (lf 9445588724443871952904) (lf 63225878470707) (lf 63225878470707)) (node (lf 1663131) (lf 9445579739234849751088) (lf 1663131) (lf 1663131)) (lf 3359067)) (node (node (lf 499739) (lf 11275272232) (lf 499739) (lf 499739)) (node (lf 35737953558553) (lf 8781451896792614846476) (lf 35737953558553) (lf 35737953558553)) (lf 128108541542568) (lf 107215269593152)) (node (node (lf 57727649128487) (lf 113261777895476) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956087) (lf 7010528441314304147476) (lf 69823350956087) (lf 69823350956087)) (lf 66528306077753) (lf 9371756716550672252944))) (node (node (node (lf 11074084997) (lf 100061195714584) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994343) (lf 139651802185806) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162629) (lf 792724797640802342) (lf 59928820162629) (lf 59928820162629)) (lf 3260709)) (node (node (lf 7600842271574581174410) (lf 837756397747126302) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325524299827) (lf 8707502790911056789516) (lf 64325524299827) (lf 64325524299827)) (node (lf 17181671632) (lf 9445579740334361378866) (lf 17181671632) (lf 17181671632)) (lf 3449251)) (node (node (lf 532511) (lf 9298077842039919706156) (lf 532511) (lf 532511)) (node (lf 94300641436780481776779288) (lf 8781532961585907662860) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 139104127639757) (lf 16913031292)) (node (node (lf 97318121824393) (lf 9298077847537477845046) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200686117047) (lf 855765297222058004) (lf 140200686117047) (lf 140200686117047)) (lf 17114816747) (lf 918813496874467344))) (node (node (node (lf 40133852209157) (lf 105558753935384) (lf 40133852209157) (lf 40133852209157)) (node (lf 105015240155279) (lf 6936606350433440595976) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929432590) (lf 8707655929791062081578) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3522871)) (node (node (lf 936828446616682632) (lf 918821193455861790) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996995749) (lf 6493992581253686394892) (lf 103915996995749) (lf 103915996995749)) (node (lf 1990819) (lf 8781505966376422457404) (lf 1990819) (lf 1990819)) (lf 3473791)) (node (node (lf 88255274378863047984037892) (lf 11677532206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094124085) (lf 9445480641351349747726) (lf 4094124085) (lf 4094124085)) (lf 140203773485231) (lf 6198817656675055681552)) (node (node (lf 8633913991695749628042) (lf 113262180548666) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1581121) (lf 9445588731040941719572) (lf 1581121) (lf 1581121)) (lf 139104664527037) (lf 819741997224149016))) (node (node (node (lf 11476787339) (lf 138546787287064) (lf 11476787339) (lf 11476787339)) (node (lf 11215908654132547092496) (lf 8560036922513145774088) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12544200348022960848916) (lf 9003056036550084984874) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3391821)) (node (node (lf 3691192343) (lf 98967321215016) (lf 3691192343) (lf 3691192343)) (node (lf 34638307680295) (lf 9445480640251838119948) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443547813) (lf 9003074085033454960744) (lf 16443547813) (lf 16443547813)) (lf 13087637548)) (node (node (lf 88859811120685952419553314) (lf 819754096281436212) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 139100906021037) (lf 738671706507608084) (lf 139100906021037) (lf 139100906021037)) (lf 68727597867061) (lf 9371702673355143708688)) (node (node (lf 59927477755949) (lf 9298077853035035983936) (lf 59927477755949) (lf 59927477755949)) (node (lf 1153027620231151792) (lf 8707628904894762926116) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 140754603163886) (lf 11274616856)))) (node (node (node (node (lf 1597575) (lf 819754091852234776) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 138546787582024) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101532530700077023300) (lf 8707709969688055742500) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3490065)) (node (node (lf 43433863553039) (lf 95668115193886) (lf 43433863553039) (lf 43433863553039)) (node (lf 6863008549520194945170) (lf 9003074032256896827400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389369941) (lf 9445795912016963928112) (lf 8389369941) (lf 8389369941)) (lf 3318163)) (node (node (lf 499725) (lf 6862999537914772619308) (lf 499725) (lf 499725)) (node (lf 66524279136281) (lf 1044912086343680012) (lf 66524279136281) (lf 66524279136281)) (lf 16040960235) (lf 138551552344136)) (node (node (lf 31339370061861) (lf 139650057355316) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216705591) (lf 792714902036152340) (lf 69823216705591) (lf 69823216705591)) (lf 13872496543863466164280) (lf 7084387473004291375120))) (node (node (node (lf 13221601413) (lf 1144014369366392856) (lf 13221601413) (lf 13221601413)) (node (lf 61027123601455) (lf 16912449656) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306155323595) (lf 855775192826708006) (lf 130306155323595) (lf 130306155323595)) (lf 3227943)) (node (node (lf 82209907429028706310520840) (lf 9371783745845017919518) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 33538930286629) (lf 6124985642184786214924) (lf 33538930286629) (lf 33538930286629)) (node (lf 1925349) (lf 855787287454646328) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 532505) (lf 9371873825534146887724) (lf 532505) (lf 532505)) (node (lf 94902964506261946789871642) (lf 9445777877827245113356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 139104127590573) (lf 756683904919994384)) (node (node (lf 792726454291169416) (lf 138550679928886) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 105015911309471) (lf 1098959680723943444) (lf 105015911309471) (lf 105015911309471)) (lf 70926889558077) (lf 9664364560))) (node (node (node (lf 40134926082057) (lf 5637734424) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218744414351) (lf 6936642379230459625480) (lf 96218744414351) (lf 96218744414351)) (node (lf 114363102478478) (lf 9002812842170206535722) (lf 114363102478478) (lf 114363102478478)) (lf 3391803)) (node (node (lf 3422724115) (lf 86869472346142) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 7010501415318493364236) (lf 103915996881045) (lf 103915996881045)) (node (lf 7047258181) (lf 8707800054874742849596) (lf 7047258181) (lf 7047258181)) (lf 9663963152)) (node (node (lf 99517145063557) (lf 113261375242286) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107771) (lf 792711603501269006) (lf 8389107771) (lf 8389107771)) (lf 1144045712696983758) (lf 7084261372214724771856)) (node (node (lf 26941055131661) (lf 12483231802) (lf 26941055131661) (lf 26941055131661)) (node (lf 8657575999) (lf 9445804903823055896596) (lf 8657575999) (lf 8657575999)) (lf 9445872513899808129212) (lf 918821190502694936))) (node (node (node (lf 3020038157) (lf 17046683672) (lf 3020038157) (lf 3020038157)) (node (lf 97318524493969) (lf 8560081958509419560968) (lf 97318524493969) (lf 97318524493969)) (node (lf 974919) (lf 801737494453698608) (lf 974919) (lf 974919)) (lf 3440975)) (node (node (lf 3825410069) (lf 819747499211669544) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407757334) (lf 8560054939110678544396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449927719) (lf 878307492667850806)) (node (node (lf 6715398561535624495238) (lf 837768494790950964) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139100905971885) (lf 8781388850795878055956) (lf 139100905971885) (lf 139100905971885)) (lf 139104664461493) (lf 774698308798349328)) (node (node (lf 59926403915789) (lf 1135012667535818816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1614019) (lf 8560081973902582349860) (lf 1614019) (lf 1614019)) (lf 140204511707326) (lf 810742494416699416)))) (node (node (node (node (lf 1335443) (lf 918833285130780696) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 13690896460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 9445588739837034741796) (lf 5302231115) (lf 5302231115)) (lf 3522841)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (node (lf 8929061901273685835922) (lf 6124958620587021942796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1024093) (lf 855781789896474674) (lf 1024093) (lf 1024093)) (lf 3260777)) (node (node (lf 105014032031887) (lf 9371765739143089799212) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524279119913) (lf 1152998479011184652) (lf 66524279119913) (lf 66524279119913)) (lf 16040943819) (lf 13826023502)) (node (node (lf 57727112224777) (lf 837769594302578742) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672815) (lf 8781442893991406600212) (lf 69823216672815) (lf 69823216672815)) (lf 8523849851) (lf 105562780467216))) (node (node (node (lf 2617319431) (lf 102260219002904) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585063) (lf 1071933684510777356) (lf 61027123585063) (lf 61027123585063)) (node (lf 8117504253868195217548) (lf 7231970444888118886438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178801)) (node (node (lf 97316511015049) (lf 105563719991326) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864357) (lf 6936642381429482881036) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925351) (lf 1098981670956531768) (lf 1925351) (lf 1925351)) (lf 3441021)) (node (node (lf 417827) (lf 139649520484396) (lf 417827) (lf 417827)) (node (lf 105015911211163) (lf 9445831921022773657612) (lf 105015911211163) (lf 105015911211163)) (lf 1067481769849749676) (lf 837748699420622864)) (node (node (lf 1044931881915941000) (lf 9372080996614564446262) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 140200551866527) (lf 7674692292762348781588) (lf 140200551866527) (lf 140200551866527)) (lf 114852675792889672658288700) (lf 139647641436176))) (node (node (node (lf 79174032212100) (lf 139646433034264) (lf 79174032212100) (lf 79174032212100)) (node (lf 131404458746023) (lf 9445399573259522048008) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523123217) (lf 1062942977796014122) (lf 44535523123217) (lf 44535523123217)) (lf 3522881)) (node (node (lf 3556974613) (lf 139648580960286) (lf 3556974613) (lf 3556974613)) (node (lf 846776247694688404) (lf 9445471633052583362572) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7852564517) (lf 9003056046445689634876) (lf 7852564517) (lf 7852564517)) (lf 105564055535640)) (node (node (lf 6641602578041397330052) (lf 1135002771931168814) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074925) (lf 6936777490517815869454) (lf 4094074925) (lf 4094074925)) (lf 1144045712428351662) (lf 9371657637358869921808)) (node (node (lf 59926403964965) (lf 1144016568390189114) (lf 59926403964965) (lf 59926403964965)) (node (lf 96718788228421268288241712) (lf 6936723459416915230756) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 115457138711704186634747998) (lf 1134993975837704216))) (node (node (node (lf 95117487743115) (lf 6420223629252828135454) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766673) (lf 1062924286098341896) (lf 106114751766673) (lf 106114751766673)) (node (lf 1007709) (lf 855780690384846896) (lf 1007709) (lf 1007709)) (lf 3424597)) (node (node (lf 253979) (lf 9297996775047603634216) (lf 253979) (lf 253979)) (node (lf 12282380454) (lf 792710503989641228) (lf 12282380454) (lf 12282380454)) (lf 130857454854310) (lf 1135014320695902262)) (node (node (lf 8486322024707295297670) (lf 7600923348458071916596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1135011022429913260) (lf 747678905762365460) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 134706416615604) (lf 6715398548333900709904)) (node (node (lf 97318390292645) (lf 139650862661696) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681079912863791333380) (lf 801730897383931940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 70927023808577) (lf 94563637493784))))) (node (node (node (node (node (lf 1138821) (lf 819750793317302296) (lf 1138821) (lf 1138821)) (node (lf 103915460059277) (lf 13825065032) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302198343) (lf 846766893926121508) (lf 5302198343) (lf 5302198343)) (lf 17249050817)) (node (node (lf 7527046280383705464964) (lf 6641602572536254922782) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 8781496930589865377800) (lf 1466419) (lf 1466419)) (node (lf 2056413) (lf 7010609521500759752752) (lf 2056413) (lf 2056413)) (lf 3408215)) (node (node (lf 12550660251) (lf 9298077839840896450600) (lf 12550660251) (lf 12550660251)) (node (lf 31339772813337) (lf 8781442889593360089100) (lf 31339772813337) (lf 31339772813337)) (lf 13282196222757233557544) (lf 107215269298240)) (node (node (lf 57727112241189) (lf 9371810779537410097204) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244511) (lf 6567806583544469602324) (lf 35738356244511) (lf 35738356244511)) (lf 8523800631) (lf 98965710602256))) (node (node (node (lf 2483200005) (lf 837769590141796376) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 13825114190) (lf 1433647) (lf 1433647)) (node (lf 15772278987) (lf 9445795905419894161444) (lf 15772278987) (lf 15772278987)) (lf 3473695)) (node (node (lf 113811198828687) (lf 100066161770526) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325255864371) (lf 6936615359831718608908) (lf 64325255864371) (lf 64325255864371)) (node (lf 1040479) (lf 8707709977384637136946) (lf 1040479) (lf 1040479)) (lf 3375481)) (node (node (lf 104464276209806) (lf 105564659515436) (lf 104464276209806) (lf 104464276209806)) (node (lf 66524279021593) (lf 9002857861673805905932) (lf 66524279021593) (lf 66524279021593)) (lf 68726792478797) (lf 1335416)) (node (node (lf 89464347826477860678582280) (lf 9371810780636921724982) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200686117051) (lf 9002812830075578630164) (lf 140200686117051) (lf 140200686117051)) (lf 16980599019) (lf 9664266256))) (node (node (node (lf 91268995678343) (lf 105557948629016) (lf 91268995678343) (lf 91268995678343)) (node (lf 131403519221931) (lf 5239505895649074839560) (lf 131403519221931) (lf 131403519221931)) (node (lf 61028331806795) (lf 792726996664057898) (lf 61028331806795) (lf 61028331806795)) (lf 3522869)) (node (node (lf 114910844559501) (lf 86869472247838) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987297813) (lf 9445399575458545303564) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925315) (lf 1062977062656868408) (lf 1925315) (lf 1925315)) (lf 3383707)) (node (node (lf 1351717) (lf 9297978763947629002798) (lf 1351717) (lf 1351717)) (node (lf 4362575931) (lf 6936714440123032567822) (lf 4362575931) (lf 4362575931)) (lf 69826438291535) (lf 79172890460176)) (node (node (lf 8633913991695816810658) (lf 102262635036730) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9371810785588751548590) (lf 9445579723841686962196) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 141304224719037) (lf 774706000279355416))) (node (node (node (lf 10403029131) (lf 13825064984) (lf 10403029131) (lf 10403029131)) (node (lf 91880723694654925561987088) (lf 6494001586253917896712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 696403) (lf 8707709972986590625834) (lf 696403) (lf 696403)) (lf 3424585)) (node (node (lf 12080816274) (lf 6641611585233067819048) (lf 12080816274) (lf 12080816274)) (node (lf 1499191) (lf 8707610877302113878028) (lf 1499191) (lf 1499191)) (node (lf 15906676933) (lf 9445831947411052724284) (lf 15906676933) (lf 15906676933)) (lf 138551552344088)) (node (node (lf 1368103) (lf 6863008549512073887796) (lf 1368103) (lf 1368103)) (node (lf 139101174472891) (lf 6125057704176870785044) (lf 139101174472891) (lf 139101174472891)) (lf 2007157) (lf 92368640737296)) (node (node (lf 26941055082509) (lf 7600977398250670227520) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115624304816) (lf 765702100364902436) (lf 106115624304816) (lf 106115624304816)) (lf 141304358985967) (lf 837761893560287256)))) (node (node (node (node (lf 1138823) (lf 95665565057048) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 983112) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 1098968476816965668) (lf 44535120437257) (lf 44535120437257)) (lf 3350935)) (node (node (lf 1171471) (lf 9371720695450234617886) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 8560172030501967134728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056347) (lf 9003056039848619868208) (lf 2056347) (lf 2056347)) (lf 3391835)) (node (node (lf 1812111373) (lf 138549740404776) (lf 1812111373) (lf 1812111373)) (node (lf 66524816023607) (lf 846753699786588172) (lf 66524816023607) (lf 66524816023607)) (lf 15638249640) (lf 1135014321366990912)) (node (node (lf 31338833174537) (lf 12080283700) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956079) (lf 8707628896098669903892) (lf 69823350956079) (lf 69823350956079)) (lf 70926621024313) (lf 100065222246416))) (node (node (node (lf 13221568645) (lf 12214255640) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 983124) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 8560081975002093977638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3326245)) (node (node (lf 7600842271574581174406) (lf 102265185058846) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 29140480991253) (lf 8781289767206029213708) (lf 29140480991253) (lf 29140480991253)) (node (lf 843877) (lf 8707718984583891894322) (lf 843877) (lf 843877)) (lf 3473785)) (node (node (lf 2080579601) (lf 9371864818334892130348) (lf 2080579601) (lf 2080579601)) (node (lf 1531963) (lf 8707908114877520871436) (lf 1531963) (lf 1531963)) (lf 139104127639725) (lf 17047249022)) (node (node (lf 97318121808009) (lf 113261912113206) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691307167) (lf 1044916484390191124) (lf 106115691307167) (lf 106115691307167)) (lf 17114816699) (lf 9371864802941729341456))) (node (node (node (lf 22541666230281) (lf 12885426200) (lf 22541666230281) (lf 22541666230281)) (node (lf 131404458762415) (lf 7231754255613330292744) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644899552838074382) (lf 9445525692740786323498) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3178809)) (node (node (lf 936845489248256140) (lf 9298077834343338311710) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103915996995733) (lf 6567779557548658819084) (lf 103915996995733) (lf 103915996995733)) (node (lf 1597603) (lf 9445588753031174275132) (lf 1597603) (lf 1597603)) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 1135002771931070510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570860085) (lf 6936741461720796839950) (lf 68723570860085) (lf 68723570860085)) (lf 140203773452495) (lf 6420178585559972954128)) (node (node (lf 1417261) (lf 927843785873408058) (lf 1417261) (lf 1417261)) (node (lf 4362592317) (lf 9002893894868871446548) (lf 4362592317) (lf 4362592317)) (lf 9445872513900345131228) (lf 837756396002066456))) (node (node (node (lf 11476885643) (lf 139646433132568) (lf 11476885643) (lf 11476885643)) (node (lf 97318524526761) (lf 8707610875103090622472) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308438262509879316) (lf 9445777894319919530026) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3457357)) (node (node (lf 3691241495) (lf 810740299956912168) (lf 3691241495) (lf 3691241495)) (node (lf 93694038668630720082395158) (lf 6494019602851450667020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15369543845) (lf 9445795942803289505896) (lf 15369543845) (lf 15369543845)) (lf 13087653934)) (node (node (lf 88859811084653856798556166) (lf 9297978767246163886132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557138605) (lf 6936714443421567451156) (lf 106115557138605) (lf 106115557138605)) (lf 66528305913909) (lf 6641602564839673528336)) (node (node (lf 59926672416781) (lf 113262583201856) (lf 59926672416781) (lf 59926672416781)) (node (lf 140750441922736) (lf 9445498667844487168036) (lf 140750441922736) (lf 140750441922736)) (lf 140754603163838) (lf 92367030124568)))) (node (node (node (node (lf 1204363) (lf 837768490630152216) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 139646433427528) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101424440460528091144) (lf 9002857874867945439268) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 3375385)) (node (node (lf 43433863667727) (lf 783713204634501150) (lf 43433863667727) (lf 43433863667727)) (node (lf 8929061901273753084066) (lf 9445795890026731372552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 761941) (lf 9003083061446384140336) (lf 761941) (lf 761941)) (lf 3514795)) (node (node (lf 10478164998019837231116) (lf 810742496564248620) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 35737953542169) (lf 1062926485121597452) (lf 35737953542169) (lf 35737953542169)) (lf 16846266603) (lf 13691805772)) (node (node (lf 57727649128485) (lf 1135006070466347060) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576082975) (lf 6936768486617095995412) (lf 34638576082975) (lf 34638576082975)) (lf 13872528070710259417144) (lf 102264245534736))) (node (node (node (lf 11074183301) (lf 864793387331960856) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 17046683768) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 1044926379994841126) (lf 130305886871693) (lf 130305886871693)) (lf 3326247)) (node (node (lf 79724190736521) (lf 864777994706092062) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286613) (lf 6493920523659648335884) (lf 33538930286613) (lf 33538930286613)) (node (lf 1990885) (lf 1044938474622779448) (lf 1990885) (lf 1990885)) (lf 3375485)) (node (node (lf 532497) (lf 11543412780) (lf 532497) (lf 532497)) (node (lf 94905178124558541550665754) (lf 8781713105571002810380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 139104127393965) (lf 774698303697911824)) (node (node (lf 1044931881915957412) (lf 139650191573046) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 140200551866551) (lf 1153002877057695764) (lf 140200551866551) (lf 140200551866551)) (lf 70926889492541) (lf 79172890951696))) (node (node (node (lf 79791760605864921497911300) (lf 589848) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971431) (lf 8559955857719852957704) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855776895118) (lf 846770192461004842) (lf 130855776895118) (lf 130855776895118)) (lf 3440955)) (node (node (lf 10403094675) (lf 1134993975838146590) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 8560027917512914272268) (lf 134702859460773) (lf 134702859460773)) (node (lf 7315693637) (lf 8781587031169715273788) (lf 7315693637) (lf 7315693637)) (lf 9664225296)) (node (node (lf 125906229469349) (lf 927837188803641390) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575925) (lf 8707655914397899292686) (lf 4362575925) (lf 4362575925)) (lf 1144045712696983726) (lf 86871082516496)) (node (node (lf 59926672416811) (lf 138550948364346) (lf 59926672416811) (lf 59926672416811)) (node (lf 4362575929) (lf 9445831925420820168724) (lf 4362575929) (lf 4362575929)) (lf 9335178535360133824700) (lf 86867055984664))) (node (node (node (lf 42334217707533) (lf 138546787581976) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751783057) (lf 846751500763332616) (lf 106114751783057) (lf 106114751783057)) (node (lf 974871) (lf 8707664940288851722288) (lf 974871) (lf 974871)) (lf 3457359)) (node (node (lf 3825410057) (lf 9297978760649094119464) (lf 3825410057) (lf 3825410057)) (node (lf 105015642841255) (lf 8707628891700623392780) (lf 105015642841255) (lf 105015642841255)) (lf 16040927463) (lf 107214598209590)) (node (node (lf 8486322024707362447522) (lf 9297996781644673400884) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 864795044787683500) (lf 9002749779680795328532) (lf 864795044787683500) (lf 864795044787683500)) (lf 138554908754148) (lf 9297933711458680799248)) (node (node (lf 59927477723149) (lf 1144019866924777536) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663171) (lf 8707655926492527198244) (lf 1663171) (lf 1663171)) (lf 2105473) (lf 819749693805658136)))) (node (node (node (node (lf 1597587) (lf 12080021528) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 13691191372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181295691) (lf 8707908128071660404772) (lf 7181295691) (lf 7181295691)) (lf 3375389)) (node (node (lf 113810124972175) (lf 810734802398773278) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 6272532573176966791180) (lf 1482805) (lf 1482805)) (node (lf 1810637) (lf 1062947375842525234) (lf 1810637) (lf 1810637)) (lf 3342697)) (node (node (lf 10671571086) (lf 837764094328520748) (lf 10671571086) (lf 10671571086)) (node (lf 66524279119897) (lf 7231970430594467725324) (lf 66524279119897) (lf 66524279119897)) (lf 16040943787) (lf 688163)) (node (node (lf 31339370061833) (lf 7527136373262611120182) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216672799) (lf 9002803822876323872788) (lf 69823216672799) (lf 69823216672799)) (lf 8389615675) (lf 864770301345923088))) (node (node (node (lf 2617368583) (lf 12482723864) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 846773492539424816) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 9002857875967457067046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3211569)) (node (node (lf 114908697059465) (lf 864777997927317534) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 7010429357724455305228) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990887) (lf 1153024867290284088) (lf 1990887) (lf 1990887)) (lf 3473789)) (node (node (lf 1351843) (lf 1144008871808794668) (lf 1351843) (lf 1351843)) (node (lf 138001528610987) (lf 6493920524759159963662) (lf 138001528610987) (lf 138001528610987)) (lf 1135037413930401964) (lf 864770297587499024)) (node (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (node (lf 105015642808479) (lf 8560136008302017871892) (lf 105015642808479) (lf 105015642808479)) (lf 114852675792889672121417788) (lf 1134986279257047056))) (node (node (node (lf 92368171745412) (lf 13690830872) (lf 92368171745412) (lf 92368171745412)) (node (lf 131403384938639) (lf 6125057697579801018376) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 1098971775351849002) (lf 14027448525) (lf 14027448525)) (lf 3547567)) (node (node (lf 5704458261) (lf 1134993975838441502) (lf 5704458261) (lf 5704458261)) (node (lf 1098981675319574692) (lf 6494001588452941152268) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15906709733) (lf 9445777904215524180028) (lf 15906709733) (lf 15906709733)) (lf 107215269134360)) (node (node (lf 8412526040113757855906) (lf 11677925422) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389107765) (lf 8707709957593427836942) (lf 8389107765) (lf 8389107765)) (lf 7852679219) (lf 6420223621556246741008)) (node (node (lf 33538124898317) (lf 9372080998813587701818) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115691421873) (lf 8560036937906308562980) (lf 106115691421873) (lf 106115691421873)) (lf 115457138711704186634616894) (lf 1144001175226662936))) (node (node (node (lf 95117487743109) (lf 6641584558137745408030) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751733905) (lf 1071931485487300616) (lf 106114751733905) (lf 106114751733905)) (node (lf 614427) (lf 1044931877552980016) (lf 614427) (lf 614427)) (lf 3473749)) (node (node (lf 483355) (lf 105564391079976) (lf 483355) (lf 483355)) (node (lf 12752183462) (lf 6936768482219049484300) (lf 12752183462) (lf 12752183462)) (lf 1908841) (lf 1144021519950659638)) (node (node (lf 1384489) (lf 864790090139303988) (lf 1384489) (lf 1384489)) (node (lf 1135012671898681516) (lf 6936723450620822208532) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1135041812513980596) (lf 95667175669776)) (node (node (lf 103915728511147) (lf 1135012667536113728) (lf 103915728511147) (lf 103915728511147)) (node (lf 125358017388738) (lf 6936777502612443775012) (lf 125358017388738) (lf 125358017388738)) (lf 70926889590849) (lf 11543085080))))))
set_option maxRecDepth 524288 in
private def p18624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a82046c20101190a3e1918d1282a3064c68741398272054209ec13d051d05be09d816e82db04ec0b643f387e60ff2238c46708e1112e252844a88df119c237446b88ce11aa254c4a70bbd046e254811a8bc3129c2f045dd894e17722f2c4a70bc9113e252844e889b12942264449894a11220a7c139029d052e09c814a8cb3197c32c46478cbe191a345c6970d15185634b86148c571ad4315466f8d4a19ba31dc6a50c7518e6352863888f31ab423c46918d5a1aaa344c6bb0d1119b635d866c8d1b1b1c346465b8cb61a7a330c65b0cc1194e351865289631a6c25844838d26120a347c69109051a3634684828d131a3c24144798d1211e2345c68b08f11a1e34384788bc7129c2f14cf58b0a33d2031c14500c505ae0a0816a8c6b050c31a4d278282349a690c1451a41095e27d82568abb050c2ae4165827e05920b1c13f02c50ffe1fa83fe88070fd4201415f827e057a0b0c13f02c1057609f815c82f705040bd417d828205f20e2c143038905e60a0817882ef05040bb4175828205d2214c3f7085110061fa8400839b050c0e641c78286071a0e5c143039507260a181c88537051414d429d828a0a7214cc14505310a560a28294852f051414b4db1875a35ca105c143041534660a18d18888b07f42224daf884611026d6c09d020e0ee40914dab9ac2164a6b6c3c31ad936a625f850a9b4f03b417a4da58b4636326d1c2bf058e301a69ac57108ce12741af8d349b431a043604d358b7a038c69a4d9f8cca10526cec56b1ade366e6b585948133026404d80209adf12746b74d59893e117c21d46b98b0617e42ce849d06be15b46bf85bc8b231aa42c8467b8b0617e42ce856b0b261aa435d867b0d7235626cccd95124d365e3ff80df126d354e09f8d529b2b04d43ff46c58b4e169426846678d5a199a312c65f0c49165e2cb86a70d8e129c36285de9a5b168425383950b0e177a32acd2d0ca9364e2d08395068536461898d8f8b0a165a6c6c3c30bdd11b6233846c9b1714044944695827e0b7a306c2df1b160b82001c0030d2a18326c5c03702c1362609a87c68d031a5c34046718d8e19c26c3c1370ee536061ce8d809b0b119c071856f092e11ba20cc50100a6101c22e841894cf30bc0d28a669b07128c2ea4d8182d20bd26bfc5931af335e435c4d7d893a119c06f856b08de35ee6b585929adf119c06f8d6e824f041c0934d798d761aa26bbc59f0ada35d61a785bc9ae7180c6ad4d7188ce35be2b5846e876f0edc359445188a202b26b6c489024134e61db8d389ad7141c3544d318b0634c26b4c2f31acf0cdc6b2c6491ac71aec32a439f8b3a0e7a6b0cd3b0d4d357e20386858d8e1a1423c465d8cbe19726aec6cd0cef1a9433b4d5b8b4617ba67bc585061233da6acc49d08ce15ac2de811308dd0d0e14483429aaf0ef467c4d558b4a174a6a7c3671a9d354e271815e9aa30e9467c464b8d5a192a30dc6ad0c35353e2d485d29a9b0ecc6a5c5ef091e04826a4c5ad0b5613426a3c017011515962d5856480c7036414a406180c2001403145518942174a2a6c54d0aa213426a2c29106810d262cf83490b79350e1448ca49a830eac0904d3f820a026408f464d8cbe193269ecd2d0cf534ee36386c49a530d6c6944d3985220bea1cfc4a70b0e0e7c2ef4d378d761ae269ac6bd1a6611ba33ec67d0b7a1ab435e46658cf61aec3324d338d5a19f21dac3b519f134c6253859d0bf634a42ef8d2f8d7234b635d86c88c3319ec35d86189a5713dc2f646218d761882694c5fb1a4b16742de4d1f820a0482359c5af0bdd082e28d80690416072a327c2670c633494315454185d613d4694416b89f205aa257c5cd09ca1502037c06f092102360348d1e81130224003808c82d701140be40018272193c32986b30d4618c4316816d02d612bc000814e8ca318ac35a86509a5304e40c1823d02d918d60368245039118a631a86288c3b18ac69282688c23145429d45d98c2218722e8c5d1090e1762202c3f50809349e02281789a4b1ad431f46a182ea05dc00784bd0399150e09f85428c1f183c35046358d6618c2305c60b0c69145e28b8519092118f631886b30c7911160d4813f048234940b084b3096a1112692c005000e05e425e81c88c87190c359864e9a470fd401d84ef080511160bc800f039110fe2228485087d34862b0829a9a3f090c0e24d1d841e346e019808482a3136401381509a33148c03881ca8d33182c34c84b08a870a5414b8009096e059229fc53f096a150a68bc4f70a1102be246843c815b02b400780ae9a2b0c8c18783250fc9344e189832710511ede3c487b70ae21efa688c2c3058e2952687c03d09e605ba485c90f121a15ac4854d0d8826283a685c1bb036a138c2844d098ac213842bb45118a222312683c6af0cd31a943344511910a140446c450f8a2212cc2874d0588be108c22a425784ae147c2ac45078d7619ea282c507095e1412681c67d0d5a188a680c41d086133fe2d785f08baf16a42eb4a6794ce29cc0c88a748abb147c0e6455b8aba12f42ad434381fe0d3419b43418686123c1a04cfd89c21422296c52d0a66134267dc52f0a6a134267cc107024133de14482f299eb0c542c9447b88ce11ec237496d99ea25b44d18307130533d64288831060620824b6c317061a25b2035c06700d612420a6c1390299) (ReplayFast.packedGroup 6 0x34dc6924d5987ea0fdc6ac4e7d87ee131c26084611cfa1152744c3f507ee127c231843a9d0f09f4742c36f07e13a0e1d883ee9d03368423e4e7f839a086a73ec0a10aae114a73dc1af02c139e624785d49cef04a43724e7586e609f41f84e73828e2bcc0f98e50867b0cf42484e718c4a045a72cce59043939a62d485d49ac316a424845c3836239a22ddc15304f206f223ec5bb08fa170a1e4cd611a25003e002800f010d0bf61e4817105f939b60d8816082a307140e380071cd904ee09d81509cdf050c0e584c70041391e0198e469cdb12d40b04e6b80d20712734c4e31ccf00cc0b04e65897a14f2731c3a907cd398627d81769cbf01140ba4e0f808605d2693c27907cd18a613e83e6807f18a401f416f85d605b201fc03f047e13d40b7465b8e7e04a43aa463780da1572281c5030cb618da330c1290fc111de27d8d26856f0adc15d8c1685e3038c70742ef85e211dc17746358a36080c31a4613804a053202bc0570cc2184a155c2ab17460b045fe42ab85560aa45b64d2f860e34ba72ec5490bc1327e13b83e69803327c15d82a51801327e60682af193d1ab62fc86ac9cb70eac09245958b0a14042ca4c8b95fe2fcc0fa8c8a9cb3071c0e68069044923be4778305060e1fba477c821062223ba61ac169073a30d272bc31d06120c7c3f24e5584e20fb2532ce5518162f7c0c78a649cab39540c1819914d9395653d8185186d13ae27384eb0ba12fee5fd81f11611362e4728d8b1271394e015805e9a1b16246864e4185ca319e06c829c95e7319c7208af303ba2b4a720c1e31c81319e5918c1503b6319a728ce5103be07c45f64e5195ee076456c4e4f915e04a441f4e4d8172031c22a4e4b800e005c0724e49800a00440724e4789d20582442c88502521fb2722cb0f0b1e2ca2721c4ed02bd38f62b78e3c9c8307d45f44e3f8066057271ecd8501c61a0c32382ca9c77091c7144e3998c20a8c5f74e298a3e071a67bc1af02b90e4e44f8e2911510cd60808cf707260cd271bce37062a0c244024e37900e0c7c4a04e358ade366a719c4e902bd0cd63248d63066938c624d807b022d1aae2c186aa89ef13dc2848e2f896a1562224c39d01331524203841d0892179202dce2b0132049202cc05b00b20082705c0331c15019603280aa9c5b13142be4e2b82060482714c2891161389e080834f0b3e387a712c3a50245364e25185370ba90b266c280e3069a0a2416446559b2619546964e2381c62f12075c0ed01d5384624f8e109c4304a446f4e1f85120e4c6b38cf69c3b11842564e1b8c0a353270cc3af1c2f02740924e158f7a17e43dd4d5f894a357a709c129114136762c28d9c93171e1c231898a9b37366c2374e1188c612b267bc0ef19ed189e262853c8237189c08d4e0f8ae22f2a67bc39319ed191623782c98c8a0b226f8c5290b7d26f62c28583137935962b68d648bb317647078df1189207c45774e0f83a2079c0f28af29be307640ed8afe8bb317645f98acd03be2f922ecc5d9159607ac5f44de383a207a40f28c668d6307640ee8c8a8bb307540e98ad288f737c42848471897e15f2206c037081713b40b2440588ce102c33c86830a0e1a142ec86a901f210342ca403980721012205c46708f611c420580f90c2e176434286b11bc5102e20584110d0a1a9c2ca4e0d8f6a21ac09788d29be313846f84e0b89d208640b24e098b0616143c94e019042380444f4e0787f611b2702cda11a491e2e2b7878a9b5716746d584a89c07160c2c288349c0304bc3c44dff9a661af42e040eb81d622a26fec2790449193632686d09bf715ac24a8dbe8c8b1a043224df98ade15b44364df799ea35866b08d2c9beb34ec6964d659afe35da697c0ed05120e542c38d931aca0bca074c59d07361a8c69784a881cf03a400480e68b2715ac2c94df389f205f26eec2731bb937c626f85d09bdf167469a46278c4e11326f6c5a1073212a26f5c167037537a603481c89bcf0fdc2484dc18ada37026f2c4ed0aed378e20485949a9335242f64de1806605926efc27302e206da6eec1710375376e13983e89aeb167c6ba454b8a9e152c2684dd981c62f1a6ebc57b0ae2038c1af8bc49bab161c23c86ca9ba70fe42214dd189c233f425f85788cb30cdc32c86c2880310743464035806a10026e7c4070d2d373620184e70881028e05180a5004136462808d909b9714942e746658b0e19926e4c4ef0809342616e8d0905c9371e28a853c9b8b010c0db4da58c0236926e1c3c30241370618f85929b7f35ec2374dbd894e03b42c3868b0d9e17726ddc48b088536e61e185f4877b0ef435946278cee189a6dbc43b006a100a6dac031010936ce3648d370d45368e18f86b89b3f16742c185dc85f300ac02e42d185a20be26c7c4e119fa360625f85769ab700a40438d29801e0172689c3151b1d343e01784008d8f139429d44499aba112235dc0f314f91ad624983fb1b3e11b206bc0d7023d1ab62c186658b3a12a22c0c42308a515ee2c084b70af518c60a6826d8c6209b2258c665082d000e00184b08d57168425446a58c02356a351c49d0b3e0d542de46a182e20bfa34fc03b09de059234dc5a30bd91a5e20e844883570b4c0d582fc8d270a4417c466b82e20be221ac435092110be21784490ce219aa32fc5871b010b161628da28bbf127469443fd8286)) (q (ReplayFast.packedGroup 6 0x1ac65f98de30d6231225f9cbf3182a075c5f44bfd8ad61a8c6d08d708d3b002414e42c5858a163c2c58cdc858b339c2c68cde85833b8c16282c085870b0c5fe42ad855a0a82321c643054e0af45ff4643980e0ac464d432b8362354a08dc3a71ae5024e203845d0126046a09ec32b0c8604f234bc6530d39177626c81f50c2511d634b84750bb93c461b183a31bb5394616f844507cd09061b183a105220d04349824107cd35d61b183ea998b14a45914c858a5201ec29f8b3a98fb0ebc1f343378b3e0d5407f833695e72bcc63e83df190931f66628af387c20f9463e48559b1a123c6e146598b3e19642de434f8b3e0a241a78d748697338c60c81dd18d10cd61a583348f4b16a41b685d48ecb01a468d47438e861d9402a804f0f491d0e3a18854829f073c29e403f807e053a2afcaf31ca207dc0f08aca827b157c09e4065876635ca020c04100c902fe05f8ad297532ea415d82af19452ea65db82a317513a5e00d800d010d109e21384569c4739c43414cab87463a5a650c5711c4506de03681cc808706f40db804302f9305e2c1858512e1300e1b983f095ff01b40e248ed91da14044c449038ac20a5a16dc08101a5058e16d81628a432bfc481416f831205ba154c52103950a861508c0319560ad465042a18542305c1518cbc85430a841548c0e99170eac1f54bf197e2302c0c68bda95ff2bfc64581e503ce2c8a645caff160a07c46454aff83e607d40f48afe92073c444818acd03ee322a481c1ed12053c465fb8ad903d63052787c5a3094218042e94f0d879a0e2c4b64f0b8a42071a74bc27106ca0f9a04fc09f1d2d113e2f18d5d089d3c262d785ec87e710441f94ee397562ed41618b6c9d9b038c1ae8abc8a47148c0e44de59bca0b8274ec60507d5004e0098019015137463008e9c95a7040c08f49d38a463b3223dc47b1ba1026622d80988893161c22449578ae2274a048c0930122255a18bc317060e2692481c1ef15a51d963b28051120520a62ce85be8cbf0c4432f45479dc6206418488288007151c0014c4f83be313a6f2cde505b933a60a28ce8999732fc66581e118c10eee1dd85ee9e0f0eb42f94d2b9a561b22782c35d1c613c0e06f846e9df301cc77c4eed8a6e020c1ba8eec9e0304a44274eff84ea05c2695cd63067133f66958ee119fa173a77ec04903753bee03e80ca9bd737ac17a41ab837606ac0da45978b06165a769ced31075372e2b38dca860305140a083009df3032c069808f08b2112a77bc6251c613bd618e86b8882f101c22d84169de704a4096884e9de301cc08b4eef80620392776c15304f60892775c50111fd166618e859888fb14941fc847c9a7b1ab469e8d708cfb125433e4dcd9b9a10f21a4c56b06910bf617e82fa9db30984068446b87f611ac6e7c45b1b9d35c624a8d708b3314042cc4a03940614044824ebf88c63afa1c5c30f06320c9440a4387870e0e2c4b3446b9db211aa774c3fb08d53b9e1fd89c488d7124c2354ee58aea15cc2684e998a4610a2333c667082911f674c847c9daf12cc2ac4ea19dae3a844c94ee3863e0c544b4417182e206d233ec0e10cf93b8626f85089d4f107474f449989323a9a76fc2e509ca3a4276ec56b0b793b6e2ba85730a993b6633b867e858332f41608c0e85570aac6038c9b055e2eaa6bac6591ae93b5e750856f146105ae0da816b03793b5628481b69b93094c0db47438fd6014c3a1403b80763722769c3fb10791a3e23c868e89d713ac1ff4ed1863e0c544b74163806e058a720ce4105bd3b3e06c829a9d9b01c40e64627896e189a765c51b0395296609f814304351aee52c86ba9d93180c75744f9837a06d427c8cfc9d8f18143594dfd82a637f2762c27307cd3b0e18a89709d8309e41f84e6384e2398a75fc461085115e625a84c50af13af626281cc9d7718141d685ee9d7316142c188f89d6f12d4262857689cf16142734a5981ea03dc52c4eb58b3e16744ec46bb8d762ec2759cbb701e62a02758c51b038d0bce18a85850d22192c67a82f30ace0a1c1704eaf8b46175267fc3a719fd37166e281bc9d5b15ec5da4eab9bf2208a753c59f1d4d37166e2805c87af0f5c6354ea987361aaa753c3531be11ace1d386b289cf160c4db403989ce00e2752c2730fd93a8e193831f11d93a862b5856d131d38b625a8e2c99d304fc16e4c9f8752327a643c3b11ae525ae6438315063e25aa643c81f061220ba5afc3590ada16f25a8c52913ad0f061e086a4951b2fdc3588c4c93eb16142c189a687b70f6c2b6856b12fd0f6e4c2856f13e90f665af8b4903b22d421ebcc5d0b1a31c203fc1cb096a059203ec07d00fe00821e9ca8d19d2067460e43cf879e0f5c1e883db190d0f3e1e78c7d07b232d21e7c3d3079e31ea74fc46709261a221dcc3b919f13a762d183c50bdd35ee24c83fb1af53a6e1df81249d3336842354e9788c21154246811e9c0f124c70345958626165219ac2890669387e0808e1e856f0afc15b46b183a21ac274ac5fd1d2933de0168cf6811b050c046440d85b6103274ac5a107123a4e2c184a89af715ac6bd846a9aff160c6bf8d24885f10742174e9185ca0b742b085769d1f041c08f4c25984a3a3c15c82c318193a3e65c8ce1057a3052746ccb9054e3382612ccc9184a0ad4670467d8ae219f423746ed8e2e14a43764e8b8d92) (ReplayFast.packedGroup 6 0xe545e64959925a1c8a4aac4a11255253e041853a92570194495471b8bf21c6a4a4c7230ad61cb21a4c5930691251e2b585908b2735e42c949338e1604d437246e9826a1ba2498c313125f15ac2c98d790d4524b606f8bfc9257168c4db45918b7a34dc2c8491f876239521f4c3b107d1157e739855e85870a8448f82c30c85247e15082b90c85245e0768dd51a59229e0288a4e911f0dbc6fe488b825221d23f0c4891cf11dde58d858f16651dce3b985890b1631fc60581e716291dce3b987770b1e303c0f38b1a8eef30840f38b328ee7323c2c78c8285af081416b477181662b8220ac415075e1d7e3bf86ad8266203230cc6191c0d1a1e343875e8d2b17e418a878e8d0f04cc3f046638bf21ab42b58db2882b0ebc4af84150b621a541d583af0766229c1c0831512c6165c4ad4415875e0ecc4b187710bee129c34a83ab075e027c7088415128e25644ae894f12a603b42c384670926101c1fd86870a0e105a20ac5f71c22027c253869507560ebc25084ad08b2032c4af895512b625344a880ed0b0e119c20383fb0d0e1a1428386631dd2162420a4771874a0ebc4a485a10d2a0ebc1c087711d261b244b085070c0e38444a6895b0ee625423b8c3af12bd1a561d7880c8c1b1a5430645978bf21e3a224cc01176110262048bab01ee2952204c0f501e629da0dac1b51be606f21d4c11502262b0216cc93b1b720ea4204809f094201242cb84491ba218042d18e1b0bda38444938df11116173c2ea837705b2365c5db4449813e165c49484a11b2a249c3038e191c2212b44898459124224f4498892b0b4211222cbcd511b3110261d48db9081235443bb4409881226bc18a87fe881324a43bb8e1b0ede26bc20481330ffd102602487710ef21cdc3da8395094e168469680ed08ce125c2cb86c90d9e1a2c2838409082d222e186830f10011dbe2c38585127d0ea6065893b075224f430085a31b1a36c4493876f02621ffa3bac5a319f91dbe6c48926875324ec44783a90ede04a4099888b105e1dd23b7c76f1b560ea23b7c3a9105e245c3bb85830092181c333876f0ffa1ed248bc13307511ff606e84971ca10ea61d489270ffa1cdc417812d0f8d1ff665783a98092181c1d489170e6e04ac3e383b50cce38ac3fa80e710021ff4071856f17ae348417d491787523c4a48ac18318fd223e3ff893b1b56244c0248135124e181c1d583b50cce245c0738bcd0732247c4918915092e160c72847779b0e249a281c0311a8e039222ec3631aa5012649487ff08ba128449c8e35009224cc0998777013e140c2fc888e88bb17dc2568049126211846b34049880e24b43ff804908ba01442588936809338d4024893c8ee7037c7034049927217e449d89390bfa249c3ff892d080e12846f384591cf61dcc24d8d97126e1ad470384b11b1619e433f804904fe19c433787a4925b1ffc49b83fb1259223e094888e925b04cc76b89391c6a17dc3bb8e11125e17e44964ed78bee12842568e7b9256118c3b944b1892e12c420b4e6d8d0a19e47744e43862a032a71acd95124e38ce70d8db89be3145476b8dc69bcf17dc2564caf826e249a63bc24515fd319e63b83df195d29fe24a846e8cbf03b432f467598ce0a7417280091cd90a6e14d82fa8ccf0dc464542c98ade0c2416443f38cea1624333402380460fca528ca7f14e208ec5284197986e065c61648898ff204a4444425d84ba39826dcc7ff1b5704a44454d6782661dca6a1cd6705dd2a3e730869a936f006c00f810b1bcd26ce70889b182661ed249ac0e3126926be3ba8133100126ae1fd8a8e935338cc72185d0926b125c71a491781ba245a499c9350bf224ca30cc61901f11dde3bc85f90eed245e06f8916911b0e0c6a145038252223226bc549123504ee0c984f30822135c281813a934300b473d47ad80f61eaa3a0c07500f61d02205c07500f61eb216bc2d7081509be137821a92373c6470348f39b86123c6dc482f813a3a6a3d2c407083a3be4680444d880e1174226478f8ad6160c6d54669893a0d846f8444b894614dc3d2441781be11b2065c82f0196037c4d840cb914e1e3c2508f1b1342181c2568e11136626a44d8845908c226ac24b89af1c0e0fec20e84070cf219fc35a86710cd219bc280844b082e3404479808f009201cc13f80ca914f20bc09a89a11366246c453882e923726d44d8882f1ade34cc35e86791a7615ac24e89b709ce17e42ef8d7d1a4a2684193891b11e53c6e09a882e9e3319e43388dce914f386c09488a69e07041c2484d27892e3c0a48dc34506c21ab448d83811a4d1e3e41781330f1d3c5e24f845f08793c5630384ac9e2709dc1f7451d853a0b8a214c51d0851312662483e318d113561cc85490b4217920b1c4ed02c50b4e169806287e713541f94ee38bfa160c2f14c4199ca31a411c8c408beb0f1405385f50916115a09ec2a702793a862b78dbe9a6312542b58d309ca315bc18f8dbe9aa70a441d086931ca20d02683c60707d5255e4ab89da9137235444d44199a0e1062673c89d115e0a2445348d791aa227a44dc89b1141235646b88df0ae2235246bc56d0ade235a4ffc5010f4d226e2b5889a93e7280c50f47b783c62f923c5c7b70f161ed21edc3db13fe27cc2b8898299bb3a8451a89910ae228ba3c5c56b0f152ffe1db8f0b1c5217b25f9c0b9023d))) (q (q (ReplayFast.packedGroup 6 0x16c416c42ad84aa2bfa150c9fd13f617e44fc42598bfa0962136cedf0b8a0b92134c0df131d099e13381e703de07545f6426784ce2b640e88af684cf075c0f48aca84bf12cc25a85568153005400d80a884b728dc12cc5fb146908f6589823d162d08be160822f056e2dbc15e8bc4846b08d432182a0847b10b45884237932226042ff8992846b0ab4161423189c215f2117c2c1056e0ad415c8b76845b0cfc19e420981b20392103c56b1dd108162d783ba8347046c495419f8bf2367a0cbce7d0771065610785c2831b0864723407180e23a620c5c0710a4506266ac83b8830303b4179416f800a37120b6c5ff16bd057e6ae844c82b70f1c20a83ca82a3097c23b414d9822302c2c48c0e8273302c0c98bda804f21c4012c1330f71000601380250272057c0bf8001029a0f8403681cb096a12f4285414d87de0ebc09ecaff029a0712013c02502fe00040a8813d075e01b405281cb005a056c01384bd02da05fc286416d82da05bc53381a1033e29b20b7c16d14d230b40d18c3682db05b40b7818b031a29ea0b7c16d14e6064c63f416d831206440c78a7482bf05b40af8bf1031206445fa416d82da065c0ca819b185d05b65ed8bd903422f7a0afc181030e2452052ce2b00da39bc0e280a5024901b60368124827b057c0ae84b5000e072a09cc00107be009c082caff038a04140914027848a0492012c001004a009c57f824500da38ac0528e6f039612d425e8139027a0df40a5c60707dd04f60aa8ed4827300040138aff013a03563b381330fd900fe75b851c804f0494012c001079a0f7c20a83af07560f8475881c715fe071471484c5000e005c034829d004e009416b803f01aa04e4024813d188a08dc5a6413d846208bc5b2403f827a00fc618413d827a310c11b8b4a827b08c41178b62827303540f78139046208bc557413995d208dc54e40d5829600fe06a823f19022e7464c8c79007e325a06acb3f16b62d545a98b59007f03d406a82e90b1604f2013c027007e07a40fa8adf160e08fc550403f807e30c4648823f16ad00fe0f38ae704622cda013c0490272009c64a823119e1009e5d484d902da2e8464c8b5b004e00fa09cc139170505b6118816e804b0094102816d00922f8c1188c28840b2f645fc823f168905b60f78ac904622b6a012cbf717c208bc5a4400186ca00040128125004a09642ae814d820a047a09cc11115d9009612d8636800307fc1048205040e073c1e68001029604e45b38ab5170202cc01284d90c6206545be4139840e08140ff8001029604e40888ac88273081c0888ae902720aec5704139840e082457381cf079a04e4315863f029a2b9411a826b04d206543b8414d840e08245738513039e136409c862f0c1e14ac1b7836506e610541d783e1046e2bb454e85b300da2bac2bc81cc82972b7c0888b7a800307fc1b7820906ca0dcc10381cf02da08b40008415075e0eac1f0814b17422e5455b8b9d1736060c012823f0a2613640a68b3f0c5e01b430781cd0a5612d426285b30afe2e7a0a5c3cd029608fc11e8111160a2bf45508139030603d4036862d039a194c2628329052e0ba457d423d855e0b1c15d8c751206320a0a5c111160d00060b681ff040e0004583811117390006715822d02da07fc1b78365040e073c1e682ff052a052c00081111601000611e811115fa0aec175818301ea0004194414b97322e5455b8b930a82060c01282a30c6618ac0a5422d82da07fc1028207159a04445b5416d86de08241b28205040e073c0b68227045a08c436f836f04120d9410381cf079a060413383ab04da0a5414b80171d7909b6173816f830213640b78ac516322c3401382bb05d203d40a68651065105be0c0816e84cf2cac675816f816609b42ee416d879a1054715816f02da099c173cb3702222f42133c181079a099c059864f0bb9099e26c8181079a2b145958027029a18b43298b1905760bac07a832882db060471584f50c3a1b840b685dd0c7a2afc17382ed052a2ae20b6c18117922b0c059861304ce13743208bd30c1634840b682ed17491b860c080270296053415d84d902222c5a0b7c41502de1b7e5ba811115b505be1e684f50dbe2dc455980b304d61904305816f16d91b7e1e686df0312044456846df89ea18f4173829502222b541768ace8c7b09a431e816c8db712dc6d445f58aa617d234ac1531a11199e26384b90ccd1a1623384a5080e39b226bc4a109590ee673b84d70e021bac1da83b88bbf17e438843b98dd6355c37581070de61ca41dc8d5119f21b7c38786f50e0e1c441c0869487731ca437581070de61c741dc8cf907021a142ff85df0dee1b6c37f83250f1d177e1c083cd0bbe0c3c2ff878f026a1b82342c4a50dce1c9437e86f1137a1c54398846701da152420384790d963b8a336c58501da1a122efc6e90e21164e2b585ff0b06164c2ef410f9b9e19cc336849b083a12941fd891b1d3e043c21846679d12253c33346f387ee12846b0466787ea0fdc231849f087915560838e2489af1ca4499871d0aaa1b9426b872d0bf21cbc70d81290dd5135e37285f7065e12844aa87230e5e037c09486eb095a1c4c09986d908c6386438b84d70ddd1556499832f0e3a0034263801f09821b944ac872d0c0e255439180e50aaa1cbc06f858302522f543fe86eb0a921bcc33384150196) (ReplayFast.packedGroup 6 0xc0e2598d8085e7117c25642f180a2220a177c8f302a2049206ac27904fa035216bc59d1d163a4a15bc0ff0cb10ac615b82b10f890ade0958735056304a4099874c85471824256429b86121ae2131c49f095908fe1338bf7189a076c582423b87be35ca104c0e704120b7a084c1c90316071c08484908457083468a822a8467317c630858918b508ae190830b1061085613183dc84270e946ba420d841a1fa468a87ee841b08344788315120108361868d1511e907fe2598e6482db128c220412391b204a443840118022048c70d815d90d604a4469401182460574008816d056e0d542d185af0ae2038c073857b178a0df413886051d0506de2d5854d0be50046073815d02460adc0b68011036e04a40658e2710e106de09483ad0b4615ec406886b072e0bc2008c1230022386c3ec4011824607fc1d680e702ba00442d685a30b5e037470d88d50af62f2c5cf8895046608ac5a081b7172107fe073815d02460adc2d785ab052e168c70d82f282f304ac3a2415d8246386c1c1401182460adc2d585a30b5e0984181815d06fa0f9410a83df042607fc13e8279041a004414b823b03fa16bc2d58297024605b415b823f02f20a6c1518c670b660c5c65842a385460a9c18b8c1a853716bc2d58297181232741588317198508fe34382d7047e0a2440381330ef908fe585811101ce2e8a11dc23b047e05e4343829b19460b5e182831b100d0a6e1998e38847f2bcc60e82a3196508ee176889110fe0184287817907a50576181812302da0adc1aa85ab0b5a16bc14d85e9075a17ac14b815d04fe09e40e3823b18d208fc17688870382224211fccad0512032a11dc5af0b5a048c13c827f0b560a5c0b682b706aa168c0fe823b062e08fc2d980cb004e0c2465e423f9d1a329a11dc6c70a7613a411a41fd85da22720aec5af024605b415b83550b5a08ec0fe815d05de0d6462b415d8b4616ac11f812302da0adc1aa80ff0b360cf40ae8cf7006e102465082d6867b0d5413e821106790bbe44e82ef038238cc13e82ec83fb07f40e3423b8b5e16ac14b812302da0adc1aa85ad070e09f40e3838b18d232fc60c8ce5195a0a8c1c98c410476397c5b04393900a239c1888940871716bc2d681c70b560a5c1aa85a3090e01241c583930776070462b8c5305460d621ddc2ef0292198443e42ef85de22721c9cc0717d230540e086c71c6e08d44a2438b809214942af80c709590e1e1c38383913a0d0e094881e85370e0c1a14179872e0e443a881330f9900462d585af05fe3c1c27d817900220a6a1c3c16d056e0d5418b806101ce32843a18a891a22298a1c1c60502450d664c88ea3103d0d0e1f58122867b01840738ca106790cfe1178ecf04690cf63a1832995122a2c2d98a84862f168c2bd43039c36048a16bc80b105a1fac182828905ad0bce2bd88d505e61f6c3eb82c90f990bce06e8ba7176a0c7c1c942ef82522012176c12902561cea175c1330eb10b5e1c881691a850aee60882a51809048e2d185af06f205b415b83550246123c15d8983103204a409988990f0a370c04f896912fa25ec18a84a5080e290433686791ade25fa15dc16d056e0d5409185a30b5e039c15d82c781c6037442642c38cb604cc09587d0856f16bc09189bf0b5e386c7274237863e03842b78bb482db0b1c11b86051e0e0adc161816d0b46039c2bd82d7063e0b9e18389b885af037409488d517690b1e15b82c30246168c09488c0856f0b0c0b681230b4616bc70d837913860d342d185af138616ac2478dc3052e269418b82b6858708dc0b681230b46214c1618e1b0fb90b0e2d185af10860d342cd86051e0e20cc70f8876846f08dc09185a310a6121c2cd85a30a8a179c11b8e1b0fba04ac256874908b2118c230886d10b6218c0878868846f048c2d185af046e270c70d8129116508de2f382c301ce05b41a680dd0bd6048c2d185af046e0aea161c0e702da0d3406e85e70246168c2d782bb1a9a04cc094875a857715ec15d42c1890e12b215dc37904730f6c5e2416d8246168c4c2816d1c3622820b6c5a302d908de1f583ef04fa0df20b6c1291045048e0b681230b4616bc4bb8347079a0de415d85a3091e370c4b78997061e16bc4bb8383079a08dc11c4123858216bc0b6835b0b460f341bc82c30bfe0e2c11c8123070604d440b41238b5e05b416085a3079a0de41ad82c30bfe0e2c11c83870b560a5c2d6848f0246259a161c16d026a2082160c48f1b860aee0b6812d113908e61618cb482db168c2d783cd06f208e415d82c10b5e16ac2478dc3052e0d640b683cd12da326c09a8841051220c20b6c359093a166c2ff831902da1b0c32e83dd04c20f3c161c5e9197d0b0609682bc857704b424782bb1b860af609a87d885770e0411c83590b4616bc1e683790b560a5c15d888d0195048e1c08f0d079e326c1998c57057a048c12281b6857b04d43e642bb8702123c09085af04720d6409682bb060622b424e80e30ae2339c32242bb8b5e04d4413423f89da15fa11cc239025a168c46d42398472168c2d78135108508e62d785ab091e370c14b85a306ae0f341bc8239051204d44194239891e370c2d18135106616b42d185af0b360c0c1c18343194a195c2f583c50c9632a41778811047e08e45ae81b718a50ae622f84231b6e36ba15bc28919350ad60738dd8855f)) (q (ReplayFast.packedGroup 6 0x105c70884ad0a8a11641708497021e128409a885710ce217c20383fb08d6372c21741378ad611ba087c5c30aa6043c1ad813705c108561918214826f11441e88d30821f170c096810f05c204d42a98137056e1d1441787d882e305540b842b78e8a1f646d682ba821f0b8409b85af06760d2409a82b70fb20d6c09a85530bfe15ac24b83c3013e0c041dc8dc310aa23cc6b6805b091a15142558357107e217c433885708b6043a1abc081087a11f422042b786b604d42a985ff0ad61ccc39c873d07860e1415b828705f50d2609a82bb0aa50cee2d781351aae1f6218cc4251b990aee41f80cb0b0a0c3c1a44147825a051c2a983190bfa160c31782e0828f18cc0a381350fb2154c170849701c615bc1ab83190c8a0a7c43a8da50c39051e31985b10aa60b8424b80e30ade0d5c18c8645050e38f40a3829f01ce2eac5da836d0b8e173416c82bb08920f540ee8bad06762e22319c55305c2038c2b78319053e18c60738eac8c5f125c0718ea0869312541a445939136235a115c3cd045511462c98552882f180434d4251892e105a060c2510182114214bc675052d18b622d87a4869317fc1a4462b862a367230ec0cb107e0a2440f4613977e0444590460f893a349435188b4836f2104410865510f102561e281b68123024444b809511a1182e1fb8540836f06dc2f745fb84f63bea15bc49d056d17a64a989ad02d2241a298c5311cfd1536071854c8bcf13ac1fd8cd28803129420045dd81fa03fc458458181c6037c40f43698caa032a15cc49f057109be22f858083870da40a981c304dd170e09a88728b7f21d42d9c1330f7916be09a8874877f0efc090438f876a1f621c6c38f071a201a237ce0508dd166e25185a30ba63b6c34d457f880e116c35a45698af632822b1c5b10ae23ab22a9c13510e1153606f88208a4f0f0c17f42e388ee3232005c1450016007409f80e505c511ce25f847289e7154c1dc854c89cf152c05644d3826a04dc3a244c982f21f62087c86710ae21cc42f859f021d130e1fd8b1e88e713142ac43058136011a17ac60109590b8605d826d93e204d4435415d84da087205dc0bb1aa20572114c605074e0fba05dc9d1060a05741148a0d10d626c41708a1d1c36027c513841d094a38642ad80ff0a46126c2618a330b420bd46e786730cee1a243668473147a135405d857e89870b8450e860700f639d40244305845205744e8830510d511d61d780a702490c1607f82e1143a126c4d88e1b013e38642ad8a270a46116430384a5083a28cc2d082f5148a1a2433986c908e90bd62a4895a84d7130c2648558845305742b1886b02ba166c51885af1362386c04f89d10162167425382e1143a126c1e680ff06aa1c7c3908a2f0196139c5138da3079203b418a8d2d1bee0e5420e898f09a61b2436585691ac634dc344864b067212642df82f5060a149c279827d06de1a6451f8641045209aa2d7ce1b1465166e0ae8e1b05c2287409987b5013e20bc5188a3313a216745178a2712b628342c1809987320262245c4850916174a170c86b05c217dc4d9457f882a04922b1ce1b0ac628c20afc4d50a9202540af416d883605b22b1ca2f0bf228ca170c56305c235444694563825221aa170c9d10ac621ac09488d30afe0b843038a3106aa26c451985a1141a027c5138e19080e256c2ad83990a92290c6668dbd0756032a2bfca2f10d6158c519812911a603fc2c1834505c20f843038a311b46263c1b78937078e256c70b89b085c326cc435422185c2088406d8ef08af30eac1f345639c3618147088e0c8abb161c1e3451589460dcc29b8ec8843f145410f454188ae0ee2295c0611501148e2508f148a27144c2918c1303ee2b5a291c1f303ea2c8228ec52913e5144e5978c1f03e233620c3c18714d11436038822c8a170dbc72c44f591c604a443d44dd8252236a14cc3a507cd0a5614c82950ac63c0a26cc1871865078e55e8bc103c62e2a066c03100560332247c58f18ad11de23b8c6903d62be223bc1d503a62ca20f6c6b108ee123c0e981ed17d9123e5fb81e117c911de3588de303e62a32105c0690416113615485d4885b0d9c73444239da620e20f2c42317f607940f58adc88472ca460c81e719190e4e005801d01ca33a21c3c4a5083a03fc2d0868c811712947534017802e0024045438387262daa186c0e31b0a340c78242bf81c6125c7118d848297038c06e883c8147028c092413d827a0dc41c1413d857e0d9c1b98371029610541f083af07be070440f813d1322039c134830d1711052e0a582bf06ce0dcc1b883e5085a01942508125095a039c57f80c1103e11341c381330f190e1e0e0839908460e1a226c1330ef510b61b88277103e04cc3c3442381ea3162133c26701e603d4538426794a603dc5c4423f84ce08fa1e9c0ff0b060f1a1e7c0ff078f16840e083991a5637b215fc36706e225ca159c6071c210a9e07180dd10dd0a961528b8918be0acc62842a5854e2e441528c54854f0afc1538b8687770eec0ea81e317350eee55b81d7158508fe11f83bb03ea1eda1ddcacd03ba2bba1cbc0df102d0e4e19981d716e50aee5d482bb16f10e2e00b800901090e1e0e0839917190d662768de0867b07745cd4333971e2e140f48b68862f2e545d881d717110c364b5830b87560fba182c937124224f406583950cc5) (q (ReplayFast.packedGroup 6 0xdb42b781330f1604a42c983ab076a20bc5dc895707322592173c0dd01ce08e405d857b046e32841738baa8473039c06e810f0af608e2176cb6f178207d455e42cb821e06b609488bc817f02cc05f81ad027a0f720d6c0fd016602fc0e7837f0176037c24b837d025206b41da8593114211bc45141ad8176037c0d68993092e0e420d6c99b071e266205fc2cb017e0bb430380e701fa03740948bb706360c7c07b8a5d11b20eac1f782ff035a2432176c0b3017e0b2c17680fc860f04a42c942ed8176039c0e7837d076a15ec11b812911c237bc46f42eb82520baa05fc2cb01fa02cc06e80bf0176039c1768607176e04a418f830711510bb607380dd0af608dc1768def1c4102fe06e81cf01ce0d1c303852302662edc18d831f060e03dc48686f90df602fc3c843478176039c06e837d0af60e942aa823705da37bc4dc8133060e1efc5d6809d073a2592176c3650ac628ea165c0fd01660b2c17681cf06ee0ed408782e1070a0c6609488be85db073c1bb810f076a04a446142cb81fa0b2c08783d48597043c15e8a00856b0d1c1e841b7863232fa0a4c149063a0b2a07ec87501660c040db844f0c0e03f409e82b5103a02ec2f3881a856b03f415982ec81fb03f415a80bb10be0c3443842b5856605e20dbc44f0c0e06dc41087cb027a160c6a88523102e039c1e78bc7100a10540888e1908ea0484594846508721f820dbc44f0c0e02ec07382b501c60d9c0db847d0fb23864438883f07a6203223ec1cf0e82022456341b78c0e0ad4291836701760acc22f88710fb21d1441f885710ce160c317856f079e06dc4b587ed101a1054350446b90e614a442f44519b42081a227c81f0176125c0718873026e21c2224c10f13d111064fd852913d10a9e4f183fb13d102ce0598129054d0d9618f830713750a9e05982a70b620b64779860706ca39d4176436586e6181c15a42a781660a9c40f830106ca24ec400849d0b3a15b42de86c10d02361405d4365817615ec07380e31bde21dc6fc8d85178a19e41b28d3b1d52210a153c2a7132910f63e087c317fa1e6a153c30110f221ec40180bb0af6039c1538ca117fa0d9442243dd821e26021a3c10f02561e72059c0b3068e0f742d8860705b20dcc1df43dd821e26041ee80b2885f125c23385070d12094420d8dd2813326fc4f189e913de252c2d08098884b043c096441993de15244a540bf94ba34fc05f805887e7043c4fc43dd821e0c3c1eac2e1070a27e21e8c10f02661d521a7c1330f390d1e0598347069d0ade1b282b6877f02ec07380df178d0e364a1854913190d1e1a3838d113e2284451849d0176037c09b438d868e0e3446f88e3070a02ea1c6c0dd068e127405d80e70af6164c237823711c10d1e1a3838d13250e3e06f849d182e04dc7618d7c871b12741a3838d076a02ec06f838f072304dc4c8438f93322ff44bc438d868e0e3424e80bb01be3374237438d933225c460b8315071335f405d4347868e28e405d8a35070b160c3fe435b8b3a0e121a3c35b071a0d1c1da8388871b37bc05d4347927e24743b7834686b70d6c2ce867d01750d6e1ad83898176039c2bd867d046e0e162cf89dc86b70d9405d80e70ad10d3e059810f1302043c4fd830f0b3a19f41364349821e27ea191c10f0f3904b6099879e816704b405942b787420f9a14dc27118f906de20c8598825b16c416c83010c0e0dcc05d80e71d822f1c071854d10361f8c280850f19bd02ce05981b71276043c493880110061f1c3fa8ef50536239409687f6836f02cc489893b036e20043fc8803069e1fd20dbc80110061f1c3fa8349076a0e743fb40b381660ada096c3af0d4102ce0db8323025a02cc3ec433b8c1e1b043408a7e816709c441783bf01f621d405d80e70af60cec24b882310ee1d240718df91b0a2e7c34180b31ce10cee6f7881e825b043c429810f106e2064428812d0d821a046c2884c864706dc655833a836f0d6c0db832286db15c42b78a3a836f06dc1b68385093a167405d8edd1bde1adc40a8df5102d06de0db8830870b210c419865510450db643d8835108a209443c849d1c060c246b2432386b60c8c1874369893a34921adc3011aa21f343ef85870f961f343ed8347857602ea15bc2b7071e043c1ad8819100a205c412839910420d1c05d435b871e21d44398871069220341cc883e86af043c45e433b821e0ed445e4319863232d215bc2b701960cec40f8655107d0d3e1cc83498ada0b5a1a3c8170cc6208a19dc87b102620d44228825093a03fc1c8834f0ada06da191c10f1302043c1b489be86330f8c63d42b78602354415b87da856b0ad405d430f821e27f2180c10f109d0b5e24e82d6857b043c4fa8987134e27dc15dc3090c5d0ade3ee87cd0fbe1f2c3e4849d0ada0e747458664842b140402981a6828f001c18c413588d60fcc6e7412d893a35da087c12d021d047e24b849b1439043e15b82bd026a215c2a9810f09a604d415d85db032e027c17085fd028e207c371883f10ce0d1c07f85a11d2a0e2436486cb0da2358c04586910cba0ce442f8d3f08c60854406882f013a032c08f830f1b22040c1ee87ed00b23b6210ac5b10382085416c8eed0fd90aee2c185fd094216a41da8dad071a041c04f8867101a101c2a484911d1e106c047844e856f0af4269810f0942027c2d786010b46) (ReplayFast.packedGroup 6 0x18140118363032e181c1f283e10342027c433887110e621d4371883f0ad63ad41b4805b01fe1adc0a0840110bd06861a285f70c0a008c1b180bb033f18142fb8607024603a4439408f811e043c3ce808f02e3043c1c440b5917e0c7c44c40a793f20c7c4c040a3821e0b0a047c5f70c0a0f4c1b7836305d6181c30283e507c201e42fb8345004e023c1938315014e0b6451c872b0e5a275c065890f0b0603fc1e3896102e2028a053c027011e17dc1b181330f2e24b405d408f8c0a21d43038873004e160c1b7836305d601e42fb8345107e1ffc3a283cf00ea203407f859d093a129c05d84671dba198c08b86b70d820e5427f8d3b0d1a1854065819f1d36377404780a70fda219c0d281a1088e02d21e9c34500450f2609587de85d718142fb834501760bac1b1802285d7181c30285f702460cf4074ceb505d615ac6b788750fb220fc2c180e884af095c3dd42eb9b420dfa0f7c2eb03dd0f0e094875887370e6c1cc889285df015430c42db818e0a0a040c0e7046d01e62fb810f00f202041a280bf0c020de47798d57117909d606e80d787b618c2040c0790bee0d14302802280f30bbc03c8081021e17dc1a289fb0c020dac1ba89fd137e249c2c183cf05da0b6c4278129117a20bc4f180cb01ae03b41ca83c90d9613fc775864b04ea37aa1c4c133109d0cee3ca8133106d0c5e7408d6e85df0b8416d8079010216c4304810f0bee16c4779884f117a35f403e858501950b6e03c821f821e0d3c1804079810217dc1f083e50c0a087c1b7834506e20d8c03c8197147202ec24b836f05b20dc42c182db01be04a46df85670016236c1b7836306e2016c0a0853f044e0014000831680f302ec00e856b032e21d406f8129125a0cec03c80570e06016c03d81411395087e2fb80810c0a087c16d837102661eea16dc37110e5095e09588da843f087c2d985830711028e71580a2843f21d433d80ba81030fcc04083711469050623182da8103050408789f90e4e1ca41f083e502e61ee4231887101a604a4040805b11b105ce0998870828305042d8810f13f2287c1f0836306de18144ea853f127228dc1cd8529198105062d8810f11b221c401289f9143e0f841b783e50a7e24e429482270d7501f604f83b9076a20bc29383c311e60dec0a084fb05de05cc12b8e2b0ab209ec0a9807d043d0f462c28da6877f152443343bb9cba28a21c8c84510ba200c437845109310e3e2b5849508dd0e16147820c8707037c03c437d86fa1e7a1bfc4951db90df6099885083b7076c027805310b1076e3d480550e8d007624a856b1afd006600c801c816f2d3c0ed8b46808302dc02043778716042a084c51b1d6216a4084418f9506063c65b4359957a2c7c2348b26803b0074085434798262c840ed8c6483eb07d4594433d91b604a443943339c8a2c82195c4150e9d0bc62d18d9285db043c4a542e795c62c3c0c78a4c85ab06940c98c32858f121c6dd4243858e20620bdc10f11fd023612183ea80e305ec67f808d19fe01c215ec4cb07ee13cc2a041dd98ae32e40ee8c0685530aa466c42b58bda3c2478542a99826077463242a1968e07745a74071855217c201fc0710a1a00fa12dc1cf038d06f617381bc84b313f46a442558542096412d85ff1471073661f8c3d08d22dfa0bdc2470a3e08046f4409d813a0f14092415582aa1f4c02987c482ab013c17840a583b62ca2036c51b13a600fe03781cc800b073c01f80b280030294082806d000209540028155097a3a6c0bd42ad90c204a4466423f81be0eec133422786c60b5471581cf01ca140c0038e19038a08fa0f7c74703c704ac3ed41cb82561f7201fce2b06e20d8c00082ad020a01b474d84c5007d045e2c1859d128d01b603681ca80ff3bcc4554073892e118c06d810f013e01fc07e841905f60e040f186c90c42141c23683f9087e01cc08b81e981fe26fa0f1c5e30bc2160c2d089c083af043c24d849d13d907460878129114904b677988c081fb129c08789bf0b42035c07f80cd0d91035e69680ca819b037c24b86211de210ba059c3830666074419e407f88c6027406680d701c901e624b8d710d0634cc31286bd022e120476e4057924a2ff449f403d826e24e2011c0e7007a008c05f80fd178e037c08783bf12fd00f605f8347004708e4011860707b9008e11c80bf01fa02cc09680e70c0e128406e810f00462e5c1708227039e2f040f481ef03ae2dbc7668b8b00660d6403485d700fd008e30380b101ba073c08782e1007a3b34011807b0b8a2f142b789eb08c62ef4117869f19ee2eec52a840f13c900f606184088047073c76682ed03c601e403d869f065633dc2228bbb177e29545bf8411004600f40c98056825b03f411c80bf025a02ca142cb0f0277301c0ed8c56825b0374087860701ce0b8415a812d172e04ec5e082278b8a2f142b789f88277073c0f481ef03ae2dbc7668765171504b630381cf050a0a0c17080e701ba043c09d85c5178a15bc096413b844e039c06e81cf17820af434f832b035233dc5dd8bbf16fe04ec52a42bd81ce03745e082e116de07745c58245084a3a6c1c282bc86db2c3c1b2cc0703ea32e2014c0291a5202121a3c0fd01ba039c5e3423981fa02fc11c42e78052371211cc23901ce02ec2bd80df19ba2f1211cc10f1302037417380e7047202ec2bd8ca1178a))))) (q (q (q (ReplayFast.packedGroup 6 0x10600e85f910e6016c0e8801d035a0104073857b0bf202ec11b8992808317e405d8025023e0d141b1836f008201220d6c0250359074603e8e150039016e12a801d868a008c00e83750b620b641b58371004a11241708301021e016c0f4802680b7043c4f1402787f607e200ec3450046009400e81d106c60dbc05d8a3914460e4402d8529004d07e606f825103af340c71841d1861e00760e883450046009400081d706c60dbc05d811f044e167400e856b022e3b7416b86c10d7e0e04340863b07de098413f82771406362c28e807b040e07ec0fc89c5033607044744227804a07440eb834500460dbc1b182d9023e02ec5108041844e027c0208872844f2844439846701be381c33c89d7070e28aa020c0df0082381c09486831166189407f8e3083af0d14012834905c216740eb838f1dba037c3608681021e2124103884683a30d14011807d004a00040e8836f0112089c3e18779190a1eba113c07d0f6a0d14000802500fa008c0e8836f044e0e3c06f853f01121cdc23587411675089e03e87ba83a30d14087807d0f461ed408787a1071e037c39f41079a7e128425681070b52124475f8e2d0a32173a0cfc59f1bfe081a09bc5b119b902c62008a0880fb05cc0b880b1004a0d1409b807d0b620d9c1b883730a46039c04482d90176116409e8077092603846c282bf0cfe11fc07f866f084610c2070c13d063e038455d407d80fa04cc07e407d826e0b840b880b1004a0d14011836306de02240e8807d0ad6067c02d41d1804a02c40b8834500460dbc044813705c2047c053859d0ad616f43608681040e24a40cfc025000201dc0cf413782e200941a28a1d026e0d9c1b88373017e012409e807502660afc07f883a826f009409b813310c904de0958025023e28740b881370bf2074209bc025068a008c09b81330fa904de01280b106de02241b1858300020d140e8856b026e02d406f838110761fec09283ef079e0e543a0880910562cf412582d083a304cc43141ad8bf228820d0c4650959067e2948b3d16763adc257416b937e0e1c4f7415f81fe1002012c0011c2200920a0c4a5080904b608788c0811f12042e04025893e0004179802510e2023c0128744824316044b58bb481d315ec4118eab000a038c5da408f843e023c70d802501a1023e10f80bb004a0d1404780bf024203a42fc83c881d30d1405f812101d20d9c0e541219aa203a607480fd90e617e443a40e9868a0dcc024813d00ea0afc07f883e811f087c0128001068a0dc41b1808e81a304ac3ec408f817621cc2b580d1011e219a068c38110ea02d62fc82d6811f02ec2b5849710ea3ad442b883f0b0617e40178591101a140475283ee804b087c01281331c3600f60948756804b009410f8345007a0d9c1b88373017e012409e80bb0252037418f856f092e19141438133016a023c3d840b58eba1e6c164879307560bea047cd850cf234ec09485830eae1e5c16484d50196105417d4057945617e4516403d843e04cc1a280bb01be38540118363087a0e3c3dd402f8b06057a000c10f000200bc1f985f7068a27ec2e485cb0c02008c4fe836b06ea160c4df892701fe16841e382ed109e04a445e82e101be00f44f48e310c4634cc1538250807b129c06686c91d260e0470b834e805f16c4000884f005e00f413a8980805f000401780570b62182442785f71a7200cc06585851afa0b8202bc001109e00bc2fb8057137d00be00083f2804f15ac18b400b821e22da002ced10009000630285f7068a02fc1b783630c0e18141f080010bee0d14013808f0176002c51c89d9125a21d2005c6050c0e17dc2c1800b005e275c16c83cf12c221cc0948e1911b500be2c180bb1d6a15ac1c7837f01d2037c6cb86c110be20fc1e786811c323ba44a6400b817618140cb86070bee002c01780e909ba067a047c605011e16fa057c13310e9023e05d80270c0e023c3dd80a7826621ca047c4970b060dbc1b183e1000217dc1a2856b071e045c16b80df09fe20fc3ff8061079e0e5440680cb0cd60b346ef402786de0d8c303860507c200042fb8a3513aa24e41ad849d01fe009c05d8467011e287c33486b7080228a404f8122811f1c9c394802f0245016e401892d1249010609488c8805f118c24f809f1c2e049402d8121008200bc057407d826621ea03cc4a7122d00f6053884e8067390c427400590460c244194001800a00040478079021e00cc01e8d5700f901fe2a3896c80fb01f409480b480fb34e418c8ef3062a229201ec08f00020014019860100f2043c1bc837b007a01f4039820d04f6054c04e816b09560342039c28f0622268a01ec001011e00140198601021e17dc096807f007a015e49682e0807b043c18c403380f2043c2fb83450c12008c2e485cb06d600cc0d6809f13f227f418a8583019620bc04c403393fa0d1401182e10066027c06f80fd105e10642ad80f714b60b3c0394033868a01fc07f8129117e230c1938315094e168444081d1019a0bf436482cd1dfe0e6c35540058602000604785f7068a0f841f286050c0e008c0cb80bb06c60dbc24b81a101be0bac005805b028214fc000893b007a015a000c1410176037c1b78363044e00140008033047d002e25d84cd0aee002a175c1a1068a17dc302802306c602ec303812301d213720d0c08f0176125c23383450bee) (ReplayFast.packedGroup 6 0x3ae07588c705de2332045c46701da0c841778a191192168404f84151416197c0458648864328144678055013e03e450d8d5f0c2d081e10381fb1c0624bc43942078c0a384443980cb0ad6215c42f8321040d0b361668337019618ac4eb4337908a19ec421414b82960e5a190cd6b0b29038e1a680e314a90c7e071834d1c7a29540ce8bbe86330c642c182cd126a25ca18cc3190f350c5e09987da86171d64094874685cb0b741728355004617dc1858316863304cc42242e58f061e6c3cc835f05c90c5e18b85f907850c5e094875c861b04ac3e743098ea604a439e42938b6e2a52118c6db0461080e29a82030afa0a4c1a042eb85d62092183c5830bf237ea181c0df092e160c1838dbe85fb04a445142fb874e18141f642f38ed21d843b68da30ed50bae05d80e71bad0b763a587490e8e0b74172c5f900450b7e09587cb06be1f7216ec73b06be1d22132c265101905d6724817485af032c3a2877f0f761ef4168c65f073a193433242cf86be08e215ec8ed132102861dc80a105790b3628089c4859305fc1898169151e30ea10ac31304ca05a410a42bd89720af20aec00102b9044e0008ec4816b34f408980b48587248c6b787f8857f073c04442bb853a04f214ac7c10caa1e42147c9db12ea0d6c69a42898752184a143c4b51cb109ee0898115158d09d625f830303f1095669789b88487044c69e423f864e0c5447b423b862630d211bcb1d0b1a2cf2113c2c5197d08862cf8e930d92087e3108d631a6e047a100c7991a5a1e420fdc0fd10e101f622d807c80cf019c1bb41f9800239020f4c0010c19079e18a83d080e70c84039407f9e1a01fa0e8c5f9071d0076100801c838f000474e41bf80020e4a0d6c0011bb5069e0008d44833f0004172418180020b7a0b5c00105b9057e0008f0e8293000434a41418002060209ec0011bc904de0008ede826b0004684412780023a42018c00102b20b94018821a824303fc1a883c6823f167400080ff06aa0cdc692882906720a1c2b38525037e0882083c001191503a672f812681c300041f340b390ea0e7440640b1800215e2040c4a31a323ac40e381c51cd6110c25a8007080501c61898d910a02014c3578639034d01a62c283151bf500962b580ba803b01a4038400b81ae1d5a000c00b003a009400080e1017602c425085a306e20d9c1b98c870476020420b8e1d1be2039c09e8e290b9e038c0598e2d09da11c42ac40b18162002c00e8e1b024502c600e800b0162004475d857b0176386c073810701d208dc70941078016039c00e80111d7602ec2b5812081f7161415d40b18016007470d812301f6002c1b78363004a00741a280bb023e386c058833d0a52041c09488af035a2312083c56b107e067c42b40fb8016007470d8025119604a442f40e18016007470d803381ae00cc3ec40d7825601060948744806704cc3ab400b81ae0074019802500020384008810f05c2039c02d80fb00821284005805b0022043c2f68545123612b423088bb0252212a07dc4a1077a215404f841700fe34fc06584290922040c14a8ba313020a244df40e1814600cc000801d0022363408780e105c203ec065837d021e0b2419d40fb821e1e14099881881c3043c00e8001077a0b0a06bc03306f2007400083b7021e01fc170810f00b6035a019c3f31de60b84087821f117a000400e809d10aa027c0128345006616c425085a306ea105c16c8df11a7e173c2148567092203ec070810f109e0a9c0fc40e1821e21244cf89e713c202fe06f8585062a02fa019c10f13f6213c01980cb13de278c2b580df0b0a02fe076814081630b642b580491252081c69986bd0d462222040c5b106e60b6203ec3fb080e04d202bc3c51a95010608788b90252212200ec02500020d1400e804100ae02ec08f846700fa0204250837106ce0dcc2918e1d017e012422c813d00f6038c05883fb1c0e19fc341866f0c4a34040478f048163285c50489c7094e107407f85a11dee120a040c081003a21c2040c07d0082015c05d8467004a047c00e8081146a04dc69381290cf2236404f8d5106b628a40af89d4810301f4012804100ae047c05d801d068a0d8c1b780811271023e07f85dd013e273a040c07b01be02041fd80271c0e11fc07f867f13b619bc29484328103037c2338a15142e271c2ce80ff025238c4463861f013e02c203ec025003a287a02bc01d00fa1ee2020c3f3003b00941a2801d0082015c1b8836706e6148c0248459027a02ec08f80e71b0a19fc3378081011e01ec186847f01fe3b9c218408f8176038c2b78d850d06191c0a4890510be272413f831f01fe2e5471e81e7057d0206020805706e2039c05d801d06e6012409e836700fa0094044808100f60c3407080ff0e790206012807d0f55015e170804100ae00740878025089227f424b84670002043c012884f13c60a9c1288679010204a445e809f020e05aa040c10f068a0dac1ba81e9137d016e08780df0485002e08788470252002a02bc07d06450106020887500b6074405d8081068a0094020801d1446047c50982071a661af433f866f0cf219c41fd856b01be023c024836f04fa15ec0738bcf006a343c069862d08c2015a047c529011e009a040c041004a016c05d801d144a286443d81fb0af602044cd41fb868a0d8c1b789df03d301240d6c0ff004d)) (q (ReplayFast.packedGroup 6 0x118c067809b01a6127c0a380a9005a017c02180bb016b17dc1c08151059e052a054c531044900ce019812280e300ac41988430626081a032ce03108a24c441a4033805609f41f3838100660cf405d856b016a013e44588dc808b3ae447c87f3062a35f2019c033005618147434033805609f41f88033008a227c0948820808b00cc4c9802b0bee181405d827d07ce0e04019802304860492019c6050bee00c41678a34806300ac05d827d07ce008c1a680fb059e032c1d089d6805700ac019804f008a17dc1b9806500620fac083829b070210540b987470f2203543d4406583de00ce01584a100ca013c06b80450bee0dcc01983f100620fac08380bb082a02a42b380710266032c10a885680e3125c3a28e0900e2037c4ff8d9a815302a42e840dd98f6163c64440d9877e2032032c02b008a17dc06b85a30a2a019402783730942057c0df85d5136e15cc67d869b0a9e01862328522809f01142fb80d7042601840278317025601860278d510615013e022802b0bee035c06c83730062084c76083270a1e0184027803c81b3011401585f70e8a112c1b980311d82143c27580610641035e02285f700560dcc07080d704f2036406e80eb006202ec073823100c2076c06f89d514ae038c15e40eb81ba00ac1b9804501c2035c13c815501b217dc01883270176039c11880df17562ebc18c834d11d90376438815501ae09e401587ed06e6038406c881f063a02ec073823100c20c7c18c40d981ae00ac25080e1008a17dc1b9842d01b20e8410140d981b2056c02285f70056354422583731c0200c406e831b017604a407540d982b600ac6a880d704f2038402285f706e6002c018832708f603620adcd510991055606b82790056128407080450bee0dcc032811b1b623b2448182110062039c0fe82ab1cae23bc18d883081c300ac02285f706e612842e985a51a9e174406b82790422085c19f80e70a1e0af414440d7808a17dc601802a815308446aa81f8808b02a40b9802b06e6035c070802b06e602a4065860700623b04030804506262a04029885681c30eac68340d78152035c01583730c0e3b04030850f0a22055454940a980560dcc05480e101ae00ac1b9875702a6181c01883eb1d821d141d5815b0195054e06b812f9aa21d5a070c0d700560dcc0328db10c061d640188c870ea20b243a740a984e2181c1f84013802602a427340d980c2013e0278a7b025e1442022c045006103560bf831100aa05a40308a7914d20ff412e8e5f14a101160bf8311009e14aa018c0d507e100ae0228279005602c4070402b808a00ac000827901b200c41f383af008500c6022802b04f23a1406c80310055010e0a9800104ea010a06cc0d9005505462fb86050471052600083f080570524015804504f200041f886050bee08e44c9834d13ad052602282790156038601582568157000414c402b815600ac0008e62805701140a4815301c202ac000827907ce00ac75b850b026e392417c84f88057067c0c0820905ee00ac0d541498002011413c83f10c0a17dc07080ab0002011413c83e70756052409982e481c30384055414984720b7c16e40ab808a054413c8e85008a05440a980ab000209e413a814907ce0ebc021414982a202ac018c04502a609d4000827906720f9c0a48e4905f2342c27c8253006208220a4c15302ba05246e441518002011413c815107e1018e11a8063045d052e1aa814b12ea34f44bc41518c0a17dc055815106be008a0a8c23906aa25ca021c0430a123b8414340ab81560366022815304f203642dd816f037a0be409b888e81b3054c0a48d8f1c92036417c8eef038606d2092c2fd05d5047e691843b04323732055c04504f200041f885f705f60f9c1d280ab047103660cf80d9030103860228279056d01c619383110f21011603880011cc600cc1d58d4107d6049468f848d0089034609980d081570d7c0fe404585fe054402280ab0956114a059c3ad038d01c6000807101aa0fc41f385f70c0a0e0405980e102660bcc3b587630eda08843b440e180e2035400083e7074a0ac2059c3810fe21cd43f287f3093a199436486211ac634dc09587c5074a1f9c32a811f0fc501c6000817500e202cc13883f107ce17dc1c083af03960c2407081b71065072e059800104e20f9c1d7838107e217dc0388175039604cc3dd82010b0a078c3538dc10f0e1e5c11087bc83c734ec09486650eb9072e07081cb036f0c341e48355047208840f140e18e7a1d2c3a482dd04420802059c0b302ea0384074c1331c2a1ee2070c0b302ea04cc16b40b3819601c40ba81fb00021d141328871107e21cc05981b680e305d46558071000203842fb83eb074a04cc01e40e182ea32ac038813302ea32ac16b407181c201c406540e1800217dc1f583a5099101c626483a501d20384130874500e221c411d880c80e321e4409816900e221720adc31100020fac14a816902b505d60008e1b1d8e181448f833b02ea0c2609981290ea105d605d80df00020fac188812902660004184875b06560d540b48c3302ea2eaa19dce1b09910a5661d81751c1e3aca100c7bf0f321f041008295093a1b2410f8788867300041f383f10c0a0f2a110c49d044106de1898355036d0cde2cb831301950c8642f886b10ae014c28089aa842b1654357863904290bbe2fb892d121d) (ReplayFast.packedGroup 6 0x21c2066c36101be04a40e888d8811f13d443a8a37125a2762045c00107e2181c2fb80bb011601a643a80cb147228dc06f8068811702ec24b800107ce0e041f886070bee119c0158049094e032c2c3808b06c2167433286c90d9634dc1bf88290cd221c42928a1f01da04a424f847911b2283c06680ab080e023a045c873146a022c09486cb11b61aac05589d6811703b4325861b0d220c5404541418b060482096c1f3025a29f40c18a6e825b06640c28c38824b049460f81d918d504960f981e117d5047e03d89f2823304640cd84d882332f740c88c06821300ac02481df03e204245f54023805601241b08022806700ac0198048821b127c21a4015853e005207dc1f303ee2b4207ac12d0a52043c45c40f3841e06a473340eb87c60f7c015804901d6029607981d9014903ce60c81df15b903960728c1915ba07dc61340e581ca07d467140e583e60392075c3e307be0984015804915f22fbc0f88c4881cb07c459d40e381e62aea070c0f501ee292206dcb511391035e03a87ac81ab00042a840d382661b72067c143027e29642ec8048814308740f6804881370004013813f028a08d426684bb0af9009e1ee881f068622740158049131e026c2918d5112e626241a880ff004e04cc4c5409b805601244c9898f103e021c4ca826906c207444c840878686227470d83dc810b12cc71740778b523c2a02ec1f117d500b6015804900460d841a8860712ed007e0fc81e90d3a058200dc42b00ee14a429f8089164500561ae8022801b043c00a872d003e003400d8717002a0ee426384b9093e062422f853b00560a8a00dc02d0036003426584b9002a15dc26387050a7200ac30286ed19e5006e006801b0e2e00b600a8667019e386c385401b802a131c25c801b005a00ac29d8188805b1c6c38c401b8bbe1c32006c05d0bee1c2c25c80150856131c29c8001099615dc1dc800d07ee006c01580490dda33841a9802d039231c40e981df19262ce47268086805b12e400a842b098e14e4267802d0142065a016c02b009210ac00084cb097200542bb800d1d2e2ce4016807702ca058478886d280bb10ac00084cb097200542bb800d098e14e402e870b005601243768cf319c218140cb8e97167200b40f5816104e6324a02ec42b0e1612e400a84c70a7200042658577001a006c01580490dda07246708c7103be2ce467980870c0a065a00fc01512921ca200ac0150136065c36c401582561bac499802b0092026c02e83b9001a131c00f801b098212e400a80010942181c70e8d51095a11d407280851cde117c3778557016a14f41408065035209ec62040b5816a0b8a067c3b90996133c25c826f1a0a13cc009409b926612840d1405d80ba1c5c251800d0036043c385802b0346065c042809a80bb10ac2fb83b907ea003400d80150e46128438983fb021e1c2c01580491c3a021c03d86d900ba229c37240b588ee313c584402d8092131c00d80710a4200b40e4409b87720fd41fb8f1680e3088c2af8049809201c4157893b1c6a0b3c48c4071813624e405a80cb00e20b642b58049019e33d43ff40cf819e043c03882d9124e012435386a91a76141c1cf82c31ade35443e340cf821e01c416c892701a61aa428382c31ade033a069c2d900e215ac0248cf50ff2033e76388028137026c49c8921016b0b640388049125a1ffa04dc10f124e026c1d0869300020a440d382d90b620f9c22e844502d602a675b8e4b0391026e0878241124d022e0a081e71a26036c0b384ff1dfa03e2038c10f0176249a032c34b00ca309c0f08bee80cb07640f98c7280bf043c384404583c22d0a021c2670d76078420440338a4239ac0f6403189c6345a016c247048a182a015c02d0056181c73a402d8002011451a802b0176017c06f827d006618a41d983af07560e94016804507e200c40218a390232160c11f806501fe0bbc04589b480cb017c01580330c520eac13e83b3075e0e940188043008a08fc05d82cd11f9017e015827d006618a41d783a5075600c40218045017621dc03887f08063011401580bb04fa00cc1f885f70c520eac1d283b300be0194018828f04aa265a018c065005602ec02f80df04fa00cc31483af0766039c022809f0ab60fc42fb83ab006200141c68bb280cb0114015827d00660fc42fb86290766035a02fc045005609f401986290766038c1f84045805609f40198629074a0ebc1d980bb013e0fc42fb8381082a0eac24a805f0086019406f80450b3a34f404d821f0d920eea04dc99d05a223ea022c02b0176017c019862907660e941d783ab070209f41f885f70086019406f8a37008a2ff419382cc80cb019443883370cc61f9a032c87900ca1fca02fc02b04fa00cc31483a5076602ec05a83f0805b00ac05d846704fa00cc1f885f70c520e041d583af074a0ecc041849f08c6051c06780d30152026c016811f00be106c02180d502a2125c07080fb01d616844ed803112ed03ee06a802b04fa00cc31483b3075e0e941f883ab0106118c067809b01a6127c0a380a9005a017c02185f7137200c44b740eb894e161c25486c9021a1a22071c5f710ee00c441140e181aa00ac13e80330c520ecc1d783a507e20eac0418463019e026c069849f028e02a4016805f008617dc06bca3b0062266a06ac02b04fa00cc31483b3075e0e941f883ab0106))) (q (q (ReplayFast.packedGroup 6 0x2c60e7818a815f073c75840a7839e189a052c1cf1c7502660e7840c8113073c6ad4083839e150a03ec52f009101e60ac804880a7073c0b04051839e0a02026c1cf0389012e0e782828083073c29f403d844a012201cc21b009100be0e7853a804b14dc024401b8006002e0b880030016006c191830f04da119c2fb84a7004a22f404f8e1113de278c15389e9080e0fcc03e83010832094441786790cda032a012c5fd07e5006e18783f30bfa3c02005c0030646002c00183f31de6043c45e89fd13c6009404f84a70b0627bc20382e108ce006c1768419005e26fc04c812101060122012c3f31de622f44fe89e3013e129c2c189ef080e0b84233849700360bb420c8025005f0ed4065830101da0e7434586cf0bc5009625389bf013203fc2d08ded0242118c36480490d1214dc0b6401b9b5a20bc4df80cb00f2213a005c0030692182419183f3061e0c042c18e111de60b842b5800b013e043c4f482a713c627bc6be8685080e03c422d84b08017231445e88cb064a35ea001c00b0bee000c00d8133000a00ac024802506a21e5c6a8803c804b00ac02480d70f5600040448025005e02ec06f8abd00722c7c1fd87a6805f128401580490002174421685670f2e03fc05d80df03ae349a012c7ab0a7e33143dd401b800a00ac00180890092035c2fb80010e8a217c05d801b02561f646a8883f10ae13ac1a884c280371d1443983610035000e00181fb004a21c442b80050e8a21d42fb800102f21f646a883eb107e00bc20a402590ce117c29140038bee127c002802b009200040948133095a1d5c36a87bd0dae1e9c3dc845f05c235443d8879706a2000c64580ca8007168407f840701be125c2338583094e03b43368395062a1a2c34786170cf235a420280f90d9e107c2108251051a0a2c26d804d0096000c2f2400b801600940208d5101a101060028152804b00140158049000200943dd87bd0f2e181c25080ff06a21d143dc82e101be160c5e383c71c961dfc6da80cd014a31a2012c0250256010430380a6808300ac024835100ea00140008b2900522a2c020887300a22842020c02b00920d44000800500ea2ca404480291516127c1c5820b05c23bbc6348bc70382037c40687d910ae0ebc0d6810700a604443f24025826620fa005c00b000a00943cb812f000a0102012c0d10266354441f400b804a0344002800a804b02bc05880cb005601241b080050f7a0e5433286c91a6e0da401287b8815f00ac02480b1019603fc1b080d9082a157405740d9805601241978361000a000406c810502161ab206cc02b0092044c0008361016203640654111999e04cc1ca887481b304cc3f6887501b20e5465a40b1865e00ac0248361000a00041d580b11cb631dc085875f04960bfa085c1c118c60e642df40a58056012405a80a504e6001a07ec84106a621da06cc313062221c2066cecb089901a658181df189500260c781cc800f04fc000802b0c0e12844d483eb07e2143c06683af0746093c12484fd000e17442ea85a700d1001e4d4813f09d2058402780070012174c085851700d1033625080010056181c14080050566387420b8df11d9102ae40b8353104500360068258812b003404a408f801a17ea045c00d0b350166006805880d300347724055801a152a027c00d0d8900b6006852c804700342684021801a0082002c0010176001413b827f004600b402780df011601a45038a2d121201542878a2903a214045158a830192148a034c00504fe01a44888a13011609dc011802d009e00042878a37064e140465b4069811602ec0028277004600b402780df0a9201a40e8895e811700ac024835106c202ec0028277004600b402780df092e09fc0348a07145a28ac5148909139a14042508607064e160c6a785671b3501a605d800504ee008c016804f01be09fc03485491426244451c8a370a020acc2bf8a2280d325344af88eb12c21404159857f12a1013e06c8874805b001413b80230ab609fc05d802b009200b41b0850f00d21fb4439887110ae148c28080c7009d01a613f850f005601241b080010116148c159860709d6031c034804e8117143c4878a11002a015402780c3152100b600282770046156c13f80bb0002143c66d808b005a2c9406380c319ae2a1c2098a1310ae284450785f9070500b6000827f0a1e336c0888bc31c92394c0168cbb150e06943f6408b800209fc2878cdb0056012429182b3018e047c5924069805601241a8811513e604a459683fb0a2235444e2404f822a2cc2016cbc31976392407b8e53150d008e04f804f00560014230852304fe027c05d8049110a048c01188c50252215a011c4970a02008c43980fd06c2045a011c0df064e0c1c26e4015946a1404508400581760004015804907e20f9c2fb86070702001424b801500460d84016859d019619943648d371a4a0dfc485887105a204a420a88d8805b17dc0344023802a00041f886070bee01a400a800107ce0fc430385f7005601244878873146a0c9c094858311b602ac20a81210599005600083e707020fc430385f70056023c024400580020f9c1f886070176022c2fb802b00920054011802d1046265c4cd83a507420014181408b80020f9c1c083f10c0e17dc05d802b0092022c047cc9f01620e8404780cd09ba21dc408814110850336066883f0cc6) (ReplayFast.packedGroup 6 0x117c21c802301b20264007808701c2038c525400f805600f40ef8267010d0026000800907e10036725813c801300ac0178009001e00c401b80f3032a0032018c03b0061014e0298ccb19921624663405380a633cc2c68cee80a7163c2c58cec8063002400780310056127c00f802f1c3600042f783b11c2212b415c80c108e615dc02980ff0169014e048802b01fe00ac0298aad154e078454f4053805601d4185403b8bd6071a01bc5ed1a460b1a007c01f005600bc000800f00e100be01781150b5a17b2007c009093e007c70d802b0002071c1d883ad1c2212b422f8439015a046402280911c86021a004c009038e007400280370002007c038802b07620eb400784ad057e041c2428e4d0186049c0218473104215f408d400f818e1194007808900a2153c0be8509037100de000801f00e21acc70d85ed1e0e121c2d584ad0aee031c031801383f23802004c01f0026002200fc6b3005602942f983b10225004e015811104fe0afa004c6b3005600242f68f070b5615dc008801f036206a40064009800200c400e802b00de02d406c83ff0d6602ec004801d1c3600ac000805d016600ec1d880ab0025002601580d9000209fc13b80b31cc2014c4868037008603f4004406f8056036400e8001013201ba01dc0010056029400e80710076036402e83b1017602cc70d83cd00a205fc0d881a9016e026416980b50156102c02a8091154a2aac5518a4715622a7455480f705d2024a05bc043019a1d0409680fc81570004038803b016a159420582d306b2010c07e4077818e0afa037c043010d017603b83ea804703ac0158023190e000a011c05d015a01bc01180910666163c09d406f815a00cc2c7809100de077c05b40338156077c01940b783e22d0a032c121025e07c40a680651856163c61040658b1a162c611401d8002007403283f0803b007401540ab82462c3a04dc43f03ee2b8411e8b1b0b7217a2004c00905aa2a0c53b819114d501865978b1703222b9a024c46b0622032a022c3d9054207cc02283d8807b10240434023816e01ba00ec607008100160158001007a007430386050082001415f80aa803b026c011803d005601240158001003a018408c409b807a00ac000809b015703ec1b6409b804601960018061805601040328d7280bb0d1c02e81df00c100ce5f38af103e2315a011c02b0002008c01580ab057e00ac000800501360fb41d880330082128420b8e1d01d902c627280de815700ac3028049800a0afa01ec02b009200f415f808d8002001430283f0807b012401580010047033c01e803900820414053851b0c0e008c0f284df09ca1dca024c04900ef1814001404980560004024800504ee09fc1f58ec70a1e0134020806580ca105a026c0dd01e20132037ca9f15360764553406183b22b5a024c02b00920afc020810500020fac03080651dc201bc22b8427091613940a7406f894200ac000824d0c6a03ac2c7834702122b5c0ec812a80cb010406f824f09ca057c12f404d824a163c0324049809200ac00082bf011a01c2024c02b0002014409f82bf01ba03940d9858b00de00ac03b805100020afc06e81b301ca02c4015807700020344763825b009a012472584b5098a338461280d702d61aec05540b181d207ea03bc001094201da037c02b000204fc15f80dd07d6000403784a11b1e11ac07b813302021eea037c0b1045a01ba09fc02b000204d615f8070824b0494154412f825e2ccc58a858b166904be11b85890eed037609f812e816b048409681f703be0f5a034c0b501ba04d40f581df00d2163c62340dd816a037419981d5091e319209ac13515fa074c57841358256163c0e98b02809315ec0248134827f0394289858f01f703ec58b81f1181904be07285131c8a163c1b2412d825a2bc40f08b16825b04ac0f08b2f0b1e2cea095caf50b1e2be2091caf103b22b42090c227058a32dc2c48cbc819b010415f874108d62c8a037c0b1019a01bc026405d80ba2bd203bc0770ba9016669f8ad300b1047e14f833e80c70a7c0314015802a243a04dc2290009025e0df809a8073176401c408b8002022a01ec5210079024604887b30eb2025c3c04073870a08ac106807310a103fe03580fe82370004073822e8233077408c8be703e6317208cc1d903c23032080c32902020a4c54c41018b6a16e454b40ef94ca0464077812d032606945ed40ef825a2994530819114bd024e2c78411065a1a5c2824021860a0082043c0870fb2047c43a8e1b0601021e180812b0e8a021c439811f10ea00ac1b080010c0a3844435885f008211ac42b807b07f62c8c01a8cd0810f0c0408f8875082e047c43a808700021284764815f0ae615d46d880cb01de046c41f81011ae60e0401586e30a8a037c02a82b310ce215c0498744810f047c43a80870242032c087884f0056046c643883f101a070419a88708243047c43a8db10601047e2ed801a80ef073c03b4117839e0b6a00fc1cf003d04560e786108153073c71f4049839e02a2015c02b009102060e780808053073c014400f839e003a089c1cf056904460e78e6680cf073c033410b85e20122083c1cf0a05023e0478048802f073c00b4105839e07fa07fc1cf1a3503e60e7838a81e3073c73540ed839e37c206fc1cf1b8d03660e789a081af073c14b40d1839e2ffa066c1cf1e15)) (q (ReplayFast.packedGroup 5 0x355c00f40098012005200fc003021e26fa00ec00307e50066087800313c5000600080688023000401c400d80022eaa005c001196d001e000804f005a360a002c001003e001400e800b000e003401c804b0022006c2d182050116006408640118016135a006c00b0022007a003c4a3001612b4005801f0a660074003804b0036017c04a400b8c02002a002c0050035001e000803908720282002c0050002001c05080390872128c17a40078002008c00e8601000e01fc0064023803a008c2d186010027004c20b4023803a0f0402540178c0200040858016803f003c00d401d804a003c00bc02b0015003e00084a1001d0056001817a8027000470884a101aa02c4007400980122994009818714c1004e0ce813880070014001400994ca066c00440058c0a0012008c4a1087212b2007c6011d5d00360198284801306440d28a5e800f0014004811700ae001c004800508c6028a004c263000f00140008077000e002415f80c3017212b424284870912128422a85ef17e6093c04284f708e615dc006810f06ae04a41b08852801b003466a8cd9150a338c6868ce0801b03d4220813108d5002603b82c10bd9001e02080070b46037c2f64007808213940af40058056000400484b500260034046827f1c22143c00e800f000a13b4003801100a6147400a400f801212cc006808d04ee09fc05981771c2200742878001096a004c015800f09da01c406180ef1219003e0068e11003a023413f850f0166002425b86b30056057c007803509e2005c08382bb0151003e0af800909660034046827704fe02cc0bb80011c22007428784b500261acc70d802b00e213bc486801f0bda156470e8461090a115405e800f00c20b9c024809a803f023413f8e11003a0004015890d0a1e121c25680c9001e0184173835101b5003e03d82ac801b071c0048001096a004c00783b1075a00340158119096e1acc00f804d09c2047c0fc8026803f00341d8800f0002002425a80131c3600ac00f849f095a117c05680910089007e0158009000212d4009800f026a00360a483ad0762003c0008009096a004c3598e1b00560034028800109c613b405a8157035e020c70080e700860a9440781c11081003600484ed02be05241d684b70d66003401540118242014c0f0823318da162c637400d857e347407c849f053a01ac006801080271acc015801f07d2096a007c00909d2007424f85330d66386c007801d005603e421b80671dde124409b8010801f002426f84e909ca12dc359802b00020194000811f1c3602cc0094009812e1acc70d802b00020024250815f1d921a94643801d015e0acc3ba81490a46) (q (ReplayFast.packedGroup 3 0x15ac099879d10aa027c06580bf13dd000600183f30006043c0af800f09ca180425087751b4a168c00c8001013e004c04e8e110d4a105c256807d04d611cc2ac803f1a7e15f427d84290922040c08e80050192031402c801100e63bac0b183a90015001669f8021008e01e404780088003000c087860102be003c27284a10eea0054197879d004602540068025002e0204002804b003e1a6c00384fb0002063401481ba804b180425081a08047000c069400d8bea3694006401f800615cc05380051c160002006c00305c2057c00784e50c0212842d1832f0d3601542b9856100da039c03f805b171200341988ba2802b) (ReplayFast.packedGroup 1 0x1801b010e0b2c0018001021e27ec0018015000a0fcc170892d010d001600182e1021e00642fb8087003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18624 : (runProg 6 (evenMask 217) (s18624,get4 s18624 0) p18624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h78 h92 h108 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2273 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2274 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2275 107) 108) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18624 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4963 u76 76) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1124,(R Z5787 u124 124),Z1124,Z1124⟩,⟨(R (R Z1779 u100 100) u106 106),Z7440,(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,(R u112 Z3293 112)⟩,⟨⟨Z286,Z5198,Z286,Z286⟩,⟨(R Z1250 u120 120),(R Z6847 u92 92),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u45 Z2311 45),(R Z7649 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3713⟩,⟨⟨(R u45 Z634 45),(R Z5379 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1412 u75 75) u123 123),Z6974,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,Z2648,(R (R Z4540 u56 56) u120 120)⟩,⟨⟨Z990,(R (R Z5613 u56 56) u120 120),Z990,Z990⟩,⟨Z1572,Z7211,Z1572,Z1572⟩,(R (R Z2998 u106 106) u124 124),(R Z4823 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4988 u76 76) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1145,(R (R Z5833 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u45 Z1905 45),Z7481,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z3452⟩,⟨⟨Z336,Z5245,Z336,Z336⟩,⟨Z1308,Z6889,Z1308,Z1308⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z7695 u92 92),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3817⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R (R Z5460 u56 56) u120 120),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨Z1430,Z7004,Z1430,Z1430⟩,(R u113 Z2725 113),(R (R (R Z4679 u56 56) u106 106) u120 120)⟩,⟨⟨Z1007,(R (R Z5668 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1599,Z7237,Z1599,Z1599⟩,(R u45 Z3121 45),Z4866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5009 u76 76) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1175,(R Z6533 u92 92),Z1175,Z1175⟩,⟨Z1993,Z7538,Z1993,Z1993⟩,Z3547⟩,⟨⟨Z389,Z5275,Z389,Z389⟩,⟨Z1324,Z6912,Z1324,Z1324⟩,⟨(R u113 Z2513 113),(R Z7744 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5509,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1513,Z7051,Z1513,Z1513⟩,Z2785,(R Z4743 u76 76)⟩,⟨⟨Z1044,(R Z5714 u124 124),Z1044,Z1044⟩,⟨Z1616,Z7261,Z1616,Z1616⟩,Z3183,(R Z4902 u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5033 u76 76) u124 124),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1201,(R Z6783 u92 92),Z1201,Z1201⟩,⟨(R u112 Z2084 112),(R Z7596 u92 92),(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3641⟩,⟨⟨Z475,(R Z5311 u124 124),Z475,Z475⟩,⟨(R Z1356 u92 92),(R Z6949 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2550 113),Z7792,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z4100 u76 76) u106 106)⟩,⟨⟨Z932,(R (R Z5582 u56 56) u120 120),Z932,Z932⟩,⟨(R u14 Z1539 14),Z7144,(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u113 Z2928 113),Z4786⟩,⟨⟨Z1104,(R Z5753 u100 100),Z1104,Z1104⟩,⟨Z1655,Z7407,Z1655,Z1655⟩,Z3235,(R Z4938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4971 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1130,(R (R Z5799 u100 100) u124 124),Z1130,Z1130⟩,⟨Z1840,(R Z7445 u92 92),Z1840,Z1840⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R Z297 u78 78),Z5211,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1255,Z6854,Z1255,Z1255⟩,⟨(R u109 Z2317 109),Z7655,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3719⟩,⟨⟨(R u109 Z664 109),(R (R Z5399 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1417,Z6981,Z1417,Z1417⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z4574 u56 56) u120 120)⟩,⟨⟨Z994,(R (R (R Z5621 u56 56) u100 100) u120 120),Z994,Z994⟩,⟨Z1576,(R Z7217 u92 92),Z1576,Z1576⟩,Z3063,(R Z4835 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4992 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1149,Z1149⟩,⟨Z1939,Z7487,Z1939,Z1939⟩,Z3488⟩,⟨⟨Z347,(R Z5255 u124 124),Z347,Z347⟩,⟨Z1312,Z6894,Z1312,Z1312⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7702,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3859⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R (R Z5477 u56 56) u100 100) u120 120),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1434,Z7008,Z1434,Z1434⟩,Z2754,(R (R (R Z4712 u56 56) u120 120) u124 124)⟩,⟨⟨Z1016,(R (R (R Z5676 u56 56) u100 100) u120 120),Z1016,Z1016⟩,⟨Z1603,Z7247,Z1603,Z1603⟩,(R u109 Z3141 109),(R (R Z4873 u100 100) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5013 u76 76),Z141,Z141⟩,⟨Z1179,Z6714,Z1179,Z1179⟩,⟨Z2017,Z7569,Z2017,Z2017⟩,Z3574⟩,⟨⟨Z398,(R Z5283 u100 100),Z398,Z398⟩,⟨Z1330,Z6932,Z1330,Z1330⟩,⟨(R u113 Z2517 113),(R Z7764 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3882⟩,⟨⟨Z894,(R (R Z5538 u56 56) u120 120),Z894,Z894⟩,⟨Z1523,Z7078,Z1523,Z1523⟩,Z2807,(R Z4749 u76 76)⟩,⟨⟨Z1091,(R (R Z5728 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1622,Z7268,Z1622,Z1622⟩,Z3199,(R Z4923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5040 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1223 u56 56),(R Z6796 u92 92),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2175,Z7604,Z2175,Z2175⟩,Z3656⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5331 u100 100),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1362,Z6956,Z1362,Z1362⟩,⟨(R u113 Z2555 113),Z7811,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4120 u76 76)⟩,⟨⟨Z941,Z5588,Z941,Z941⟩,⟨Z1550,Z7189,Z1550,Z1550⟩,Z2947,(R Z4796 u124 124)⟩,⟨⟨Z1108,(R (R Z5764 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1673 u92 92),Z7414,(R Z1673 u92 92),(R Z1673 u92 92)⟩,Z3241,(R Z4942 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4977 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R (R (R Z5812 u56 56) u100 100) u120 120),Z1134,Z1134⟩,⟨Z1853,(R Z7452 u92 92),Z1853,Z1853⟩,Z3339⟩,⟨⟨Z308,Z5222,Z308,Z308⟩,⟨Z1281,Z6875,Z1281,Z1281⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7682,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3737⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z5414 u56 56) u120 120),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1421,(R Z6994 u92 92),Z1421,Z1421⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),Z4588⟩,⟨⟨Z998,(R (R (R Z5647 u56 56) u120 120) u124 124),Z998,Z998⟩,⟨Z1583,Z7225,Z1583,Z1583⟩,(R Z3073 u44 44),(R Z4846 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4999 u76 76) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1155,(R (R (R Z5858 u56 56) u106 106) u120 120),Z1155,Z1155⟩,⟨Z1965,Z7508,Z1965,Z1965⟩,Z3498⟩,⟨⟨Z353,(R Z5265 u124 124),Z353,Z353⟩,⟨Z1316,Z6900,Z1316,Z1316⟩,⟨(R u49 Z2505 49),Z7710,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3864⟩,⟨⟨(R u16 Z783 16),(R (R Z5490 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1471,Z7028,Z1471,Z1471⟩,Z2770,Z4732⟩,⟨⟨Z1028,(R (R (R Z5694 u56 56) u106 106) u120 120),Z1028,Z1028⟩,⟨Z1607,(R Z7253 u92 92),Z1607,Z1607⟩,Z3158,(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z5018 u76 76) u124 124),Z159,Z159⟩,⟨Z1184,(R Z6738 u92 92),Z1184,Z1184⟩,⟨Z2032,(R Z7578 u92 92),Z2032,Z2032⟩,Z3582⟩,⟨⟨(R Z404 u80 80),(R Z5295 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1340,(R Z6936 u92 92),Z1340,Z1340⟩,⟨(R u113 Z2521 113),Z7778,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3886⟩,⟨⟨Z908,(R (R Z5562 u56 56) u120 120),Z908,Z908⟩,⟨(R u14 Z1527 14),Z7103,(R u14 Z1527 14),(R u14 Z1527 14)⟩,Z2831,Z4772⟩,⟨⟨Z1096,(R (R (R Z5739 u56 56) u106 106) u120 120),Z1096,Z1096⟩,⟨(R u16 Z1631 16),Z7287,(R u16 Z1631 16),(R u16 Z1631 16)⟩,Z3206,(R Z4927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z5051 u56 56) u76 76) u120 120) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1229,(R Z6808 u92 92),Z1229,Z1229⟩,⟨(R Z2179 u44 44),Z7628,(R Z2179 u44 44),(R Z2179 u44 44)⟩,Z3680⟩,⟨⟨Z573,Z5353,Z573,Z573⟩,⟨Z1382,(R Z6961 u92 92),Z1382,Z1382⟩,⟨Z2574,Z7850,Z2574,Z2574⟩,Z4416⟩,⟨⟨Z967,Z5597,Z967,Z967⟩,⟨Z1558,Z7194,Z1558,Z1558⟩,Z2965,Z4802⟩,⟨⟨Z1112,(R (R (R Z5775 u56 56) u106 106) u120 120),Z1112,Z1112⟩,⟨(R (R Z1677 u80 80) u92 92),(R Z7424 u92 92),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,(R Z3261 u111 111),(R Z4950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4981 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,(R Z5816 u100 100),Z1140,Z1140⟩,⟨(R Z1862 u44 44),Z7460,(R Z1862 u44 44),(R Z1862 u44 44)⟩,Z3433⟩,⟨⟨Z328,Z5237,Z328,Z328⟩,⟨Z1304,Z6883,Z1304,Z1304⟩,⟨(R u45 Z2337 45),Z7686,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3769⟩,⟨⟨Z724,(R (R Z5439 u56 56) u120 120),Z724,Z724⟩,⟨Z1426,(R Z6998 u92 92),Z1426,Z1426⟩,(R u113 Z2713 113),(R Z4640 u124 124)⟩,⟨⟨Z1003,(R Z5651 u124 124),Z1003,Z1003⟩,⟨Z1587,Z7230,Z1587,Z1587⟩,(R Z3078 u44 44),(R Z4856 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5003 u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R (R Z5871 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1985,(R Z7527 u92 92),Z1985,Z1985⟩,Z3512⟩,⟨⟨Z382,Z5269,Z382,Z382⟩,⟨Z1320,Z6906,Z1320,Z1320⟩,⟨(R u113 Z2509 113),(R Z7737 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5503 u56 56) u120 120) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1490,Z7032,Z1490,Z1490⟩,(R Z2781 u120 120),(R Z4737 u76 76)⟩,⟨⟨(R Z1039 u92 92),(R Z5705 u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1612,Z7257,Z1612,Z1612⟩,Z3176,(R (R (R Z4898 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨Z173,(R (R (R Z5026 u76 76) u100 100) u124 124),Z173,Z173⟩,⟨Z1189,Z6760,Z1189,Z1189⟩,⟨Z2049,(R Z7589 u92 92),Z2049,Z2049⟩,Z3596⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,Z6942,Z1352,Z1352⟩,⟨(R u49 Z2529 49),Z7787,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z926,Z5570,Z926,Z926⟩,⟨Z1532,Z7116,Z1532,Z1532⟩,(R Z2836 u120 120),(R Z4781 u124 124)⟩,⟨⟨Z1100,(R (R Z5749 u56 56) u120 120),Z1100,Z1100⟩,⟨(R u16 Z1639 16),Z7399,(R u16 Z1639 16),(R u16 Z1639 16)⟩,Z3210,(R (R (R Z4933 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R (R Z5055 u76 76) u124 124),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1238,(R Z6840 u92 92),Z1238,Z1238⟩,⟨(R (R u43 Z2225 43) u44 44),Z7640,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,Z3707⟩,⟨⟨(R Z589 u44 44),Z5362,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1407 u75 75) u92 92),Z6970,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u113 Z2605 113),(R Z4502 u124 124)⟩,⟨⟨Z985,Z5607,Z985,Z985⟩,⟨(R Z1568 u78 78),Z7201,(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R Z2994 u124 124),Z4812⟩,⟨⟨Z1119,(R (R (R Z5783 u56 56) u120 120) u124 124),Z1119,Z1119⟩,⟨Z1731,Z7431,Z1731,Z1731⟩,Z3265,(R Z4955 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4965 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1125,(R (R (R Z5792 u56 56) u100 100) u120 120),Z1125,Z1125⟩,⟨(R (R Z1781 u100 100) u106 106),Z7442,(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,Z3294⟩,⟨⟨Z289,(R Z5199 u100 100),Z289,Z289⟩,⟨(R Z1251 u120 120),Z6851,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2312 45),(R Z7650 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3715⟩,⟨⟨(R u109 Z657 109),(R (R Z5384 u100 100) u106 106),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1414,Z6977,Z1414,Z1414⟩,(R Z2651 u56 56),Z4550⟩,⟨⟨Z991,(R Z5614 u124 124),Z991,Z991⟩,⟨Z1573,Z7214,Z1573,Z1573⟩,(R u43 Z3005 43),Z4827⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4989 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R (R Z5834 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u109 Z1918 109),Z7482,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3454⟩,⟨⟨Z340,Z5246,Z340,Z340⟩,⟨Z1309,Z6890,Z1309,Z1309⟩,⟨(R u109 Z2363 109),(R Z7696 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3823⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5461 u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1431,Z7005,Z1431,Z1431⟩,(R u113 Z2726 113),(R (R (R Z4680 u56 56) u106 106) u120 120)⟩,⟨⟨Z1008,(R Z5669 u124 124),Z1008,Z1008⟩,⟨Z1600,(R Z7238 u92 92),Z1600,Z1600⟩,(R u109 Z3134 109),Z4867⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5010 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1176,Z6589,Z1176,Z1176⟩,⟨Z1994,Z7561,Z1994,Z1994⟩,Z3553⟩,⟨⟨Z391,Z5276,Z391,Z391⟩,⟨Z1325,Z6913,Z1325,Z1325⟩,⟨(R u113 Z2514 113),(R Z7746 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5517 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1514,Z7069,Z1514,Z1514⟩,(R Z2786 u120 120),(R (R Z4745 u76 76) u106 106)⟩,⟨⟨Z1070,Z5715,Z1070,Z1070⟩,⟨Z1617,Z7262,Z1617,Z1617⟩,Z3184,Z4903⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5034 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1206,Z6784,Z1206,Z1206⟩,⟨(R u112 Z2090 112),Z7597,(R u112 Z2090 112),(R u112 Z2090 112)⟩,Z3652⟩,⟨⟨(R u14 Z478 14),Z5312,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1357 u92 92),Z6950,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2552 113),Z7793,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R (R Z4106 u56 56) u76 76) u120 120)⟩,⟨⟨Z933,(R (R Z5583 u56 56) u120 120),Z933,Z933⟩,⟨Z1546,Z7167,Z1546,Z1546⟩,(R u113 Z2937 113),Z4788⟩,⟨⟨Z1105,(R (R (R Z5757 u56 56) u100 100) u120 120),Z1105,Z1105⟩,⟨Z1660,Z7410,Z1660,Z1660⟩,Z3236,(R Z4939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4973 u76 76) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1131,(R Z5800 u100 100),Z1131,Z1131⟩,⟨Z1841,(R Z7448 u92 92),Z1841,Z1841⟩,Z3322⟩,⟨⟨(R Z298 u78 78),(R (R Z5218 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1266,Z6855,Z1266,Z1266⟩,⟨(R u109 Z2325 109),Z7656,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3722⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5404 u56 56) u106 106) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1418,(R Z6982 u92 92),Z1418,Z1418⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨Z995,(R (R Z5628 u56 56) u120 120),Z995,Z995⟩,⟨Z1578,Z7218,Z1578,Z1578⟩,Z3065,Z4836⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4994 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1150,(R (R Z5848 u56 56) u120 120),Z1150,Z1150⟩,⟨Z1943,Z7488,Z1943,Z1943⟩,Z3489⟩,⟨⟨Z349,Z5258,Z349,Z349⟩,⟨Z1313,Z6896,Z1313,Z1313⟩,⟨(R u112 (R u108 Z2478 108) 112),Z7703,(R u112 (R u108 Z2478 108) 112),(R u112 (R u108 Z2478 108) 112)⟩,Z3860⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R Z5484 u56 56) u120 120),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1437,Z7013,Z1437,Z1437⟩,(R Z2756 u56 56),(R (R Z4714 u56 56) u120 120)⟩,⟨⟨Z1019,(R (R Z5683 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1604,(R Z7248 u92 92),Z1604,Z1604⟩,(R u109 Z3143 109),(R (R Z4879 u56 56) u120 120)⟩⟩,⟨⟨⟨Z150,(R Z5014 u76 76),Z150,Z150⟩,⟨Z1180,(R Z6721 u92 92),Z1180,Z1180⟩,⟨Z2018,Z7573,Z2018,Z2018⟩,Z3575⟩,⟨⟨(R Z400 u80 80),(R (R Z5288 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1333,Z6933,Z1333,Z1333⟩,⟨(R u113 Z2518 113),(R Z7765 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3883⟩,⟨⟨Z904,(R (R Z5547 u56 56) u120 120),Z904,Z904⟩,⟨Z1524,Z7091,Z1524,Z1524⟩,Z2827,(R Z4750 u76 76)⟩,⟨⟨Z1093,Z5731,Z1093,Z1093⟩,⟨Z1624,Z7270,Z1624,Z1624⟩,Z3200,(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z5043 u56 56) u76 76) u106 106) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1225 u56 56),Z6797,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z2176 u44 44),Z7623,(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z3671⟩,⟨⟨(R u43 Z519 43),(R (R Z5336 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1365,Z6957,Z1365,Z1365⟩,⟨(R u113 Z2556 113),Z7812,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z957,(R (R Z5594 u56 56) u120 120),Z957,Z957⟩,⟨Z1552,Z7190,Z1552,Z1552⟩,Z2958,Z4797⟩,⟨⟨Z1109,(R Z5765 u124 124),Z1109,Z1109⟩,⟨(R (R Z1674 u80 80) u92 92),Z7418,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,Z3252,(R (R Z4946 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4978 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,(R (R (R Z5813 u56 56) u100 100) u120 120),Z1135,Z1135⟩,⟨Z1856,Z7456,Z1856,Z1856⟩,Z3359⟩,⟨⟨Z309,Z5225,Z309,Z309⟩,⟨Z1293,Z6877,Z1293,Z1293⟩,⟨(R u45 Z2334 45),Z7683,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3741⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R Z5427 u56 56) u120 120),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1422,(R Z6995 u92 92),Z1422,Z1422⟩,(R u49 Z2682 49),(R (R (R Z4608 u56 56) u100 100) u120 120)⟩,⟨⟨Z999,(R (R Z5648 u56 56) u120 120),Z999,Z999⟩,⟨Z1584,Z7227,Z1584,Z1584⟩,(R Z3075 u44 44),Z4848⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5000 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1156,(R (R (R Z5859 u56 56) u106 106) u120 120),Z1156,Z1156⟩,⟨Z1968,(R Z7522 u92 92),Z1968,Z1968⟩,Z3500⟩,⟨⟨(R u16 Z367 16),Z5266,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1317,Z6902,Z1317,Z1317⟩,⟨(R u113 Z2506 113),Z7711,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3866⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z5492,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1477,Z7029,Z1477,Z1477⟩,Z2777,(R Z4734 u76 76)⟩,⟨⟨Z1034,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1034,Z1034⟩,⟨Z1608,(R Z7254 u92 92),Z1608,Z1608⟩,Z3169,(R Z4886 u124 124)⟩⟩,⟨⟨⟨Z160,(R Z5019 u76 76),Z160,Z160⟩,⟨Z1185,Z6751,Z1185,Z1185⟩,⟨(R (R Z2043 u99 99) u111 111),Z7579,(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,Z3585⟩,⟨⟨(R Z405 u80 80),(R (R (R Z5299 u56 56) u106 106) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1341,Z6937,Z1341,Z1341⟩,⟨(R u49 Z2524 49),Z7781,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4008⟩,⟨⟨Z920,Z5564,Z920,Z920⟩,⟨Z1528,Z7107,Z1528,Z1528⟩,Z2833,Z4773⟩,⟨⟨Z1097,(R (R Z5740 u106 106) u124 124),Z1097,Z1097⟩,⟨(R u16 Z1633 16),Z7288,(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z3207,(R (R Z4928 u76 76) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5052 u56 56) u76 76) u120 120),Z247,Z247⟩,⟨Z1232,(R Z6819 u92 92),Z1232,Z1232⟩,⟨(R u43 Z2217 43),Z7629,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3682⟩,⟨⟨(R u16 Z576 16),(R (R Z5359 u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1383,Z6962,Z1383,Z1383⟩,⟨(R u49 Z2579 49),Z7851,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z4456 u56 56) u120 120)⟩,⟨⟨Z970,(R (R Z5604 u56 56) u120 120),Z970,Z970⟩,⟨Z1560,Z7198,Z1560,Z1560⟩,Z2979,(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z1113,(R (R Z5776 u106 106) u124 124),Z1113,Z1113⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7425,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z3262 u111 111) u123 123),(R Z4951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4982 u76 76) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1142,Z5821,Z1142,Z1142⟩,⟨Z1890,Z7466,Z1890,Z1890⟩,Z3434⟩,⟨⟨Z331,(R Z5241 u106 106),Z331,Z331⟩,⟨Z1305,Z6886,Z1305,Z1305⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7688 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3773⟩,⟨⟨Z750,(R (R Z5450 u56 56) u120 120),Z750,Z750⟩,⟨Z1427,(R Z6999 u92 92),Z1427,Z1427⟩,(R u113 Z2714 113),Z4648⟩,⟨⟨Z1004,Z5652,Z1004,Z1004⟩,⟨Z1588,Z7234,Z1588,Z1588⟩,Z3105,Z4858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5004 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,(R Z5872 u124 124),Z1164,Z1164⟩,⟨Z1990,(R Z7530 u92 92),Z1990,Z1990⟩,Z3531⟩,⟨⟨Z383,Z5270,Z383,Z383⟩,⟨Z1321,(R Z6907 u92 92),Z1321,Z1321⟩,⟨(R u113 Z2510 113),(R Z7738 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5504 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1494,Z7033,Z1494,Z1494⟩,(R Z2782 u120 120),(R Z4738 u76 76)⟩,⟨⟨(R Z1040 u92 92),(R Z5706 u124 124),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1613,Z7258,Z1613,Z1613⟩,Z3180,(R (R Z4899 u56 56) u120 120)⟩⟩,⟨⟨⟨Z179,(R (R Z5027 u76 76) u100 100),Z179,Z179⟩,⟨Z1190,Z6761,Z1190,Z1190⟩,⟨Z2050,(R Z7592 u92 92),Z2050,Z2050⟩,Z3613⟩,⟨⟨Z459,(R (R Z5308 u56 56) u120 120),Z459,Z459⟩,⟨Z1353,Z6943,Z1353,Z1353⟩,⟨(R u49 Z2530 49),Z7788,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z4076 u76 76)⟩,⟨⟨Z929,(R (R (R Z5573 u56 56) u106 106) u120 120),Z929,Z929⟩,⟨(R u14 Z1535 14),Z7117,(R u14 Z1535 14),(R u14 Z1535 14)⟩,(R Z2837 u120 120),Z4782⟩,⟨⟨Z1101,(R Z5750 u124 124),Z1101,Z1101⟩,⟨(R u16 Z1642 16),(R Z7401 u92 92),(R u16 Z1642 16),(R u16 Z1642 16)⟩,Z3211,(R (R Z4934 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5056 u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1239,(R Z6843 u92 92),Z1239,Z1239⟩,⟨(R u45 Z2297 45),(R Z7643 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3708⟩,⟨⟨Z618,(R Z5370 u124 124),Z618,Z618⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),Z6971,(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,(R u113 Z2614 113),(R Z4504 u124 124)⟩,⟨⟨Z986,(R Z5608 u100 100),Z986,Z986⟩,⟨(R Z1569 u78 78),Z7203,(R Z1569 u78 78),(R Z1569 u78 78)⟩,(R (R Z2995 u106 106) u124 124),Z4813⟩,⟨⟨Z1121,(R (R Z5784 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1742,Z7433,Z1742,Z1742⟩,Z3268,(R Z4958 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4966 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1126,(R Z5794 u100 100),Z1126,Z1126⟩,⟨(R Z1782 u106 106),Z7443,(R Z1782 u106 106),(R Z1782 u106 106)⟩,(R u112 Z3300 112)⟩,⟨⟨(R Z294 u78 78),(R (R Z5204 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1253 u120 120),Z6852,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2315 109),(R Z7651 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3716⟩,⟨⟨(R u109 Z659 109),(R (R Z5393 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1415,Z6978,Z1415,Z1415⟩,(R Z2653 u56 56),Z4560⟩,⟨⟨Z992,Z5615,Z992,Z992⟩,⟨Z1574,Z7215,Z1574,Z1574⟩,(R u43 Z3009 43),Z4828⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4990 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,Z5837,Z1147,Z1147⟩,⟨(R u109 Z1925 109),Z7484,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z3458⟩,⟨⟨Z343,Z5248,Z343,Z343⟩,⟨Z1310,(R Z6891 u92 92),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7697,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3830⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),Z5463,(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨Z1432,Z7006,Z1432,Z1432⟩,Z2734,(R Z4688 u106 106)⟩,⟨⟨Z1009,Z5670,Z1009,Z1009⟩,⟨Z1601,Z7244,Z1601,Z1601⟩,(R u109 Z3137 109),(R (R Z4870 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5011 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1177,Z6705,Z1177,Z1177⟩,⟨Z1995,Z7565,Z1995,Z1995⟩,Z3569⟩,⟨⟨Z392,(R (R (R Z5281 u56 56) u100 100) u120 120),Z392,Z392⟩,⟨Z1326,Z6914,Z1326,Z1326⟩,⟨(R u113 Z2515 113),(R Z7747 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5518 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1519,Z7070,Z1519,Z1519⟩,Z2787,(R (R (R Z4747 u56 56) u76 76) u120 120)⟩,⟨⟨Z1089,(R (R (R Z5721 u56 56) u100 100) u120 120),Z1089,Z1089⟩,⟨Z1618,Z7263,Z1618,Z1618⟩,Z3195,(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5035 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1207,Z6788,Z1207,Z1207⟩,⟨(R (R Z2098 u100 100) u120 120),Z7600,(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,Z3653⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5323 u56 56) u120 120),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1359 u92 92),Z6951,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2553 113),Z7795,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R (R Z4108 u56 56) u76 76) u120 120)⟩,⟨⟨Z934,(R Z5584 u124 124),Z934,Z934⟩,⟨Z1547,Z7171,Z1547,Z1547⟩,(R (R Z2942 u105 105) u123 123),(R Z4793 u106 106)⟩,⟨⟨Z1106,(R (R Z5758 u100 100) u124 124),Z1106,Z1106⟩,⟨Z1666,Z7411,Z1666,Z1666⟩,Z3237,(R Z4940 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4975 u56 56) u76 76) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1132,(R (R (R (R Z5803 u56 56) u100 100) u106 106) u120 120),Z1132,Z1132⟩,⟨Z1847,(R Z7449 u92 92),Z1847,Z1847⟩,Z3325⟩,⟨⟨(R Z299 u78 78),Z5220,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1267,Z6862,Z1267,Z1267⟩,⟨(R u109 Z2326 109),Z7659,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3733⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1419,Z6989,Z1419,Z1419⟩,(R (R Z2677 u100 100) u120 120),(R Z4580 u124 124)⟩,⟨⟨Z996,(R (R Z5634 u56 56) u120 120),Z996,Z996⟩,⟨Z1579,Z7219,Z1579,Z1579⟩,Z3067,Z4837⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4996 u76 76) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1153,(R (R Z5849 u56 56) u120 120),Z1153,Z1153⟩,⟨Z1955,(R Z7502 u92 92),Z1955,Z1955⟩,Z3493⟩,⟨⟨Z350,(R Z5262 u106 106),Z350,Z350⟩,⟨Z1314,Z6897,Z1314,Z1314⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z7704,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,Z3861⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z5486,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1438,Z7019,Z1438,Z1438⟩,Z2768,(R (R Z4716 u56 56) u120 120)⟩,⟨⟨Z1021,Z5685,Z1021,Z1021⟩,⟨Z1605,(R Z7249 u92 92),Z1605,Z1605⟩,(R u109 Z3145 109),(R Z4880 u124 124)⟩⟩,⟨⟨⟨Z156,(R (R Z5015 u76 76) u106 106),Z156,Z156⟩,⟨Z1182,Z6722,Z1182,Z1182⟩,⟨Z2021,Z7574,Z2021,Z2021⟩,Z3579⟩,⟨⟨(R Z401 u80 80),(R Z5289 u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1338,Z6934,Z1338,Z1338⟩,⟨(R u113 Z2519 113),Z7773,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3884⟩,⟨⟨Z906,(R (R (R Z5555 u56 56) u100 100) u120 120),Z906,Z906⟩,⟨(R u14 Z1525 14),Z7094,(R u14 Z1525 14),(R u14 Z1525 14)⟩,Z2828,Z4768⟩,⟨⟨Z1094,(R (R Z5734 u56 56) u120 120),Z1094,Z1094⟩,⟨Z1625,Z7271,Z1625,Z1625⟩,Z3202,(R Z4925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5045 u76 76) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1227 u56 56),Z6801,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2177 u44 44),Z7625,(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z3672⟩,⟨⟨(R u43 Z522 43),(R (R Z5348 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1371,Z6958,Z1371,Z1371⟩,⟨(R u113 Z2557 113),Z7844,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z958,(R Z5595 u124 124),Z958,Z958⟩,⟨Z1554,(R Z7192 u92 92),Z1554,Z1554⟩,Z2959,Z4798⟩,⟨⟨Z1110,Z5766,Z1110,Z1110⟩,⟨(R Z1675 u80 80),Z7419,(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R (R Z3258 u111 111) u123 123),(R (R (R Z4948 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4979 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1136,(R (R Z5814 u100 100) u124 124),Z1136,Z1136⟩,⟨(R Z1858 u44 44),Z7457,(R Z1858 u44 44),(R Z1858 u44 44)⟩,Z3397⟩,⟨⟨Z310,(R (R Z5231 u56 56) u120 120),Z310,Z310⟩,⟨Z1301,Z6879,Z1301,Z1301⟩,⟨(R u45 Z2335 45),Z7684,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3756⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z5432,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1423,(R Z6996 u92 92),Z1423,Z1423⟩,(R u113 Z2708 113),(R Z4616 u100 100)⟩,⟨⟨Z1000,(R (R Z5649 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1585,(R Z7228 u92 92),Z1585,Z1585⟩,(R Z3076 u44 44),Z4849⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5001 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1157,(R (R (R Z5869 u56 56) u120 120) u124 124),Z1157,Z1157⟩,⟨Z1972,(R Z7523 u92 92),Z1972,Z1972⟩,Z3501⟩,⟨⟨Z376,Z5267,Z376,Z376⟩,⟨Z1318,Z6903,Z1318,Z1318⟩,⟨(R u113 Z2507 113),(R Z7733 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3868⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z5493,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1487,Z7030,Z1487,Z1487⟩,Z2778,(R Z4735 u76 76)⟩,⟨⟨(R Z1036 u92 92),(R (R Z5703 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1610,(R Z7255 u92 92),Z1610,Z1610⟩,Z3171,(R (R (R Z4890 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5023 u76 76) u100 100) u106 106),Z161,Z161⟩,⟨Z1186,Z6755,Z1186,Z1186⟩,⟨(R (R Z2044 u99 99) u111 111),Z7586,(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,Z3591⟩,⟨⟨(R u1 Z414 1),(R (R Z5300 u106 106) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,Z6938,Z1350,Z1350⟩,⟨(R u49 Z2525 49),Z7783,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z4033 u56 56) u120 120)⟩,⟨⟨Z923,(R (R Z5568 u56 56) u120 120),Z923,Z923⟩,⟨(R u14 Z1529 14),(R Z7108 u92 92),(R u14 Z1529 14),(R u14 Z1529 14)⟩,(R Z2834 u120 120),Z4774⟩,⟨⟨Z1098,(R (R (R Z5747 u56 56) u120 120) u124 124),Z1098,Z1098⟩,⟨(R u16 Z1635 16),Z7291,(R u16 Z1635 16),(R u16 Z1635 16)⟩,Z3208,(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R (R Z5053 u56 56) u76 76) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1233,Z6824,Z1233,Z1233⟩,⟨(R u43 Z2222 43),(R Z7633 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3683⟩,⟨⟨(R u16 Z577 16),(R Z5360 u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1385,Z6966,Z1385,Z1385⟩,(R u49 Z2588 49),Z4476⟩,⟨⟨Z983,(R Z5605 u124 124),Z983,Z983⟩,⟨Z1563,Z7199,Z1563,Z1563⟩,Z2990,(R Z4810 u124 124)⟩,⟨⟨Z1114,(R Z5777 u106 106),Z1114,Z1114⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7429,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z3263 u111 111) u123 123),(R Z4953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4983 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1143,(R (R (R Z5824 u56 56) u106 106) u120 120),Z1143,Z1143⟩,⟨(R u45 Z1892 45),Z7467,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3439⟩,⟨⟨Z334,(R (R Z5243 u56 56) u120 120),Z334,Z334⟩,⟨Z1306,Z6887,Z1306,Z1306⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7689 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3797⟩,⟨⟨Z764,Z5453,Z764,Z764⟩,⟨Z1428,(R Z7000 u92 92),Z1428,Z1428⟩,(R u113 Z2719 113),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨Z1005,(R Z5660 u124 124),Z1005,Z1005⟩,⟨Z1590,Z7235,Z1590,Z1590⟩,(R u45 Z3108 45),(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5006 u76 76) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1166,Z6089,Z1166,Z1166⟩,⟨Z1991,Z7532,Z1991,Z1991⟩,Z3545⟩,⟨⟨Z385,(R (R Z5273 u56 56) u120 120),Z385,Z385⟩,⟨Z1322,Z6908,Z1322,Z1322⟩,⟨(R u113 Z2511 113),(R Z7739 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5505 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1506,Z7036,Z1506,Z1506⟩,(R Z2783 u120 120),(R Z4740 u76 76)⟩,⟨⟨(R Z1041 u92 92),Z5707,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1614,Z7259,Z1614,Z1614⟩,Z3181,(R (R Z4900 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5028 u76 76) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1192,Z6763,Z1192,Z1192⟩,⟨Z2056,(R Z7593 u92 92),Z2056,Z2056⟩,Z3619⟩,⟨⟨(R u14 Z471 14),(R (R Z5309 u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1354 u92 92),Z6945,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2531 49),Z7789,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z4082 u76 76)⟩,⟨⟨Z930,(R Z5575 u106 106),Z930,Z930⟩,⟨(R u14 Z1536 14),Z7119,(R u14 Z1536 14),(R u14 Z1536 14)⟩,(R Z2838 u120 120),Z4783⟩,⟨⟨Z1102,(R Z5751 u124 124),Z1102,Z1102⟩,⟨Z1647,Z7402,Z1647,Z1647⟩,Z3232,(R Z4935 u76 76)⟩⟩,⟨⟨⟨Z276,Z5194,Z276,Z276⟩,⟨Z1241,(R Z6844 u92 92),Z1241,Z1241⟩,⟨(R u45 Z2300 45),(R Z7644 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3710⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5371,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R Z6972 u92 92),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,(R (R Z2626 u99 99) u123 123),Z4508⟩,⟨⟨Z988,Z5610,Z988,Z988⟩,⟨(R Z1570 u78 78),(R Z7205 u92 92),(R Z1570 u78 78),(R Z1570 u78 78)⟩,(R (R Z2996 u106 106) u124 124),Z4814⟩,⟨⟨Z1122,(R (R Z5785 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1754,(R Z7434 u92 92),Z1754,Z1754⟩,Z3271,(R (R Z4960 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4967 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R (R (R Z5798 u56 56) u100 100) u120 120),Z1129,Z1129⟩,⟨(R u43 Z1789 43),(R Z7444 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u112 Z3306 112)⟩,⟨⟨Z296,Z5209,Z296,Z296⟩,⟨Z1254,Z6853,Z1254,Z1254⟩,⟨(R u109 Z2316 109),Z7652,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3718⟩,⟨⟨(R u109 Z660 109),Z5395,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1416,Z6979,Z1416,Z1416⟩,(R Z2654 u56 56),(R Z4568 u106 106)⟩,⟨⟨Z993,Z5616,Z993,Z993⟩,⟨Z1575,Z7216,Z1575,Z1575⟩,(R u43 Z3018 43),(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4991 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R (R (R Z5839 u56 56) u106 106) u120 120),Z1148,Z1148⟩,⟨(R u109 Z1930 109),Z7485,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z3464⟩,⟨⟨Z346,(R (R Z5254 u56 56) u120 120),Z346,Z346⟩,⟨Z1311,Z6892,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7701,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3858⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R Z5469 u56 56) u120 120),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨Z1433,Z7007,Z1433,Z1433⟩,Z2742,(R (R (R Z4710 u56 56) u120 120) u124 124)⟩,⟨⟨Z1014,Z5671,Z1014,Z1014⟩,⟨Z1602,Z7246,Z1602,Z1602⟩,(R u109 Z3139 109),(R (R (R Z4872 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R (R Z5012 u76 76) u100 100),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1178,Z6713,Z1178,Z1178⟩,⟨Z1999,(R Z7568 u92 92),Z1999,Z1999⟩,Z3570⟩,⟨⟨Z395,(R (R Z5282 u100 100) u124 124),Z395,Z395⟩,⟨Z1327,Z6916,Z1327,Z1327⟩,⟨(R u113 Z2516 113),(R Z7759 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3881⟩,⟨⟨Z883,Z5530,Z883,Z883⟩,⟨(R u14 Z1522 14),Z7073,(R u14 Z1522 14),(R u14 Z1522 14)⟩,Z2804,(R (R Z4748 u76 76) u124 124)⟩,⟨⟨Z1090,(R (R Z5722 u100 100) u124 124),Z1090,Z1090⟩,⟨Z1620,Z7264,Z1620,Z1620⟩,Z3197,(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5038 u56 56) u76 76) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1222,Z6794,Z1222,Z1222⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7601,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3654⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z5327,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1360,Z6955,Z1360,Z1360⟩,⟨(R u113 Z2554 113),Z7796,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4116 u76 76)⟩,⟨⟨Z936,Z5587,Z936,Z936⟩,⟨Z1549,Z7188,Z1549,Z1549⟩,Z2946,(R (R Z4795 u56 56) u120 120)⟩,⟨⟨Z1107,Z5761,Z1107,Z1107⟩,⟨(R (R Z1672 u80 80) u92 92),(R Z7413 u92 92),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,Z3239,(R Z4941 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4976 u76 76) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,(R (R (R (R Z5811 u56 56) u100 100) u120 120) u124 124),Z1133,Z1133⟩,⟨Z1850,(R Z7451 u92 92),Z1850,Z1850⟩,Z3328⟩,⟨⟨Z300,Z5221,Z300,Z300⟩,⟨Z1278,Z6864,Z1278,Z1278⟩,⟨(R u109 Z2327 109),Z7680,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3735⟩,⟨⟨(R u14 Z676 14),(R (R Z5413 u56 56) u120 120),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1420,(R Z6992 u92 92),Z1420,Z1420⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),Z4584⟩,⟨⟨Z997,(R (R (R Z5639 u56 56) u106 106) u120 120),Z997,Z997⟩,⟨Z1581,Z7223,Z1581,Z1581⟩,Z3070,(R (R Z4845 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4998 u56 56) u76 76) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,(R (R (R (R Z5857 u56 56) u106 106) u120 120) u124 124),Z1154,Z1154⟩,⟨Z1964,Z7507,Z1964,Z1964⟩,Z3496⟩,⟨⟨Z351,(R (R Z5264 u56 56) u120 120),Z351,Z351⟩,⟨Z1315,Z6898,Z1315,Z1315⟩,⟨(R u49 Z2490 49),Z7708,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3862⟩,⟨⟨(R u16 Z782 16),Z5487,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1466,Z7027,Z1466,Z1466⟩,Z2769,(R (R Z4720 u56 56) u120 120)⟩,⟨⟨Z1027,(R (R Z5689 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1606,(R Z7252 u92 92),Z1606,Z1606⟩,(R u109 Z3147 109),Z4882⟩⟩,⟨⟨⟨Z158,(R (R (R Z5017 u56 56) u76 76) u120 120),Z158,Z158⟩,⟨Z1183,Z6724,Z1183,Z1183⟩,⟨Z2022,Z7577,Z2022,Z2022⟩,Z3581⟩,⟨⟨(R Z403 u80 80),Z5290,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1339,Z6935,Z1339,Z1339⟩,⟨(R u113 Z2520 113),Z7775,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3885⟩,⟨⟨Z907,(R Z5557 u100 100),Z907,Z907⟩,⟨Z1526,Z7098,Z1526,Z1526⟩,Z2830,Z4770⟩,⟨⟨Z1095,(R Z5735 u124 124),Z1095,Z1095⟩,⟨(R u16 Z1628 16),Z7276,(R u16 Z1628 16),(R u16 Z1628 16)⟩,Z3205,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5046 u76 76) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1228,Z6802,Z1228,Z1228⟩,⟨(R Z2178 u44 44),Z7626,(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z3675⟩,⟨⟨(R u43 Z531 43),(R Z5349 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1381,Z6959,Z1381,Z1381⟩,⟨(R u113 Z2558 113),Z7845,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z959,Z5596,Z959,Z959⟩,⟨Z1556,Z7193,Z1556,Z1556⟩,Z2962,Z4800⟩,⟨⟨Z1111,(R (R Z5770 u56 56) u120 120),Z1111,Z1111⟩,⟨(R (R Z1676 u80 80) u92 92),Z7422,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,(R (R Z3260 u111 111) u123 123),(R (R Z4949 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4980 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,(R (R Z5815 u100 100) u124 124),Z1137,Z1137⟩,⟨(R Z1859 u44 44),Z7459,(R Z1859 u44 44),(R Z1859 u44 44)⟩,Z3432⟩,⟨⟨Z320,(R Z5232 u124 124),Z320,Z320⟩,⟨Z1302,Z6880,Z1302,Z1302⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7685,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3763⟩,⟨⟨(R u14 Z696 14),(R Z5437 u106 106),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1425,(R Z6997 u92 92),Z1425,Z1425⟩,(R u113 Z2712 113),(R (R Z4636 u56 56) u120 120)⟩,⟨⟨Z1002,(R Z5650 u124 124),Z1002,Z1002⟩,⟨Z1586,Z7229,Z1586,Z1586⟩,(R Z3077 u44 44),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5002 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,(R (R (R Z5870 u56 56) u120 120) u124 124),Z1158,Z1158⟩,⟨Z1979,(R Z7526 u92 92),Z1979,Z1979⟩,Z3506⟩,⟨⟨Z380,(R Z5268 u100 100),Z380,Z380⟩,⟨Z1319,Z6905,Z1319,Z1319⟩,⟨(R u113 Z2508 113),(R Z7736 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3873⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R (R Z5495 u56 56) u106 106) u120 120),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1489,Z7031,Z1489,Z1489⟩,Z2780,(R Z4736 u76 76)⟩,⟨⟨(R Z1037 u92 92),(R (R Z5704 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1611,(R Z7256 u92 92),Z1611,Z1611⟩,Z3173,(R (R Z4891 u106 106) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z5025 u56 56) u76 76) u100 100) u120 120),Z164,Z164⟩,⟨Z1187,Z6759,Z1187,Z1187⟩,⟨(R (R Z2048 u99 99) u111 111),(R Z7588 u92 92),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,Z3593⟩,⟨⟨(R u65 Z437 65),(R Z5301 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,Z6941,Z1351,Z1351⟩,⟨(R u49 Z2528 49),Z7784,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z4035 u56 56) u120 120)⟩,⟨⟨Z924,(R Z5569 u124 124),Z924,Z924⟩,⟨(R u14 Z1531 14),Z7114,(R u14 Z1531 14),(R u14 Z1531 14)⟩,(R Z2835 u120 120),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z1099,(R (R Z5748 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u16 Z1637 16),Z7292,(R u16 Z1637 16),(R u16 Z1637 16)⟩,Z3209,(R (R Z4931 u76 76) u106 106)⟩⟩,⟨⟨⟨Z263,(R (R Z5054 u76 76) u124 124),Z263,Z263⟩,⟨Z1235,(R Z6839 u92 92),Z1235,Z1235⟩,⟨(R u43 Z2224 43),Z7639,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3684⟩,⟨⟨(R u16 Z582 16),Z5361,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1397,Z6967,Z1397,Z1397⟩,(R u113 Z2602 113),(R Z4492 u106 106)⟩,⟨⟨Z984,Z5606,Z984,Z984⟩,⟨(R Z1566 u78 78),Z7200,(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R (R Z2993 u106 106) u124 124),Z4811⟩,⟨⟨Z1115,(R Z5778 u106 106),Z1115,Z1115⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7430,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z3264,(R Z4954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4987 u56 56) u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1144,(R (R (R Z5832 u56 56) u120 120) u124 124),Z1144,Z1144⟩,⟨(R u45 Z1904 45),Z7479,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z3451⟩,⟨⟨Z335,(R Z5244 u124 124),Z335,Z335⟩,⟨Z1307,Z6888,Z1307,Z1307⟩,⟨(R u112 (R u109 Z2357 109) 112),(R Z7693 u92 92),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3800⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R Z5458 u106 106),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,⟨Z1429,Z7002,Z1429,Z1429⟩,(R u113 Z2720 113),(R (R (R Z4677 u56 56) u106 106) u120 120)⟩,⟨⟨Z1006,Z5664,Z1006,Z1006⟩,⟨Z1591,Z7236,Z1591,Z1591⟩,(R u45 Z3115 45),(R Z4865 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5008 u56 56) u76 76) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z6457,Z1167,Z1167⟩,⟨Z1992,Z7537,Z1992,Z1992⟩,Z3546⟩,⟨⟨Z386,(R Z5274 u124 124),Z386,Z386⟩,⟨Z1323,Z6909,Z1323,Z1323⟩,⟨(R u113 Z2512 113),(R Z7740 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3877⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5507 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1507,Z7041,Z1507,Z1507⟩,(R Z2784 u120 120),(R Z4741 u76 76)⟩,⟨⟨Z1042,(R (R Z5713 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1615,Z7260,Z1615,Z1615⟩,Z3182,(R Z4901 u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z5032 u56 56) u76 76) u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1193,Z6779,Z1193,Z1193⟩,⟨(R u112 Z2077 112),(R Z7595 u92 92),(R u112 Z2077 112),(R u112 Z2077 112)⟩,Z3620⟩,⟨⟨(R u14 Z472 14),(R Z5310 u124 124),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1355 u92 92),Z6947,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2549 113),Z7790,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z4084 u76 76)⟩,⟨⟨Z931,(R (R (R Z5581 u56 56) u120 120) u124 124),Z931,Z931⟩,⟨(R u14 Z1538 14),Z7141,(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R u49 Z2902 49),Z4785⟩,⟨⟨Z1103,Z5752,Z1103,Z1103⟩,⟨Z1653,Z7406,Z1653,Z1653⟩,Z3234,(R Z4936 u76 76)⟩⟩,⟨⟨⟨Z285,Z5195,Z285,Z285⟩,⟨Z1244,(R Z6845 u92 92),Z1244,Z1244⟩,⟨(R u45 Z2310 45),(R Z7647 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3712⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5378 u56 56) u120 120),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),Z6973,(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,Z2628,Z4512⟩,⟨⟨Z989,(R Z5611 u106 106),Z989,Z989⟩,⟨(R Z1571 u78 78),Z7206,(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R Z2997 u106 106),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨Z1123,(R Z5786 u124 124),Z1123,Z1123⟩,⟨(R (R Z1778 u100 100) u106 106),Z7435,(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,Z3277,(R (R (R Z4962 u56 56) u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18624 ok18624)
