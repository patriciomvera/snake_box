import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s35418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 963864889532268588) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 126458199310422) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 7305703377987562766374) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 774704907143184412) (lf 352267) (lf 352267)) (node (lf 1044928033423917192) (lf 15436415076) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12175202411205714526218) (lf 8781370829800298774536) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826572574799) (lf 8781623064364780814404) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027071633) (lf 963870384875814966) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 1080990366486626356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353681) (lf 8191020978444014092300) (lf 132506252353681) (lf 132506252353681)) (lf 17114783927)) (node (node (lf 10404224882845061103626) (lf 1053965467436007520) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 20938407988) (lf 1035951072483213376) (lf 20938407988) (lf 20938407988)) (node (lf 1777879) (lf 8781505945485701529622) (lf 1777879) (lf 1777879)) (lf 3293473))) (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 100066833006646) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 131956831289444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 7969930279830390702118) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046286980976582794) (lf 1053928084040663068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695816810634) (lf 1008900880974020652) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12248998395249496195084) (lf 7674611221371986198536) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411994831) (lf 8560289168072744091736) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 1008911876090232839) (lf 1220629) (lf 1220629)) (node (lf 7084346957107568115856) (lf 8265096208204882935862) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1728707) (lf 7674611223571009454092) (lf 1728707) (lf 1728707)) (lf 140204310388959)) (node (node (lf 720662262378037388) (lf 963862689703706652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 1053958868151468104) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794653) (lf 7010483408616565243930) (lf 794653) (lf 794653)) (lf 3326251))) (node (node (node (lf 2483134469) (lf 3391851) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 963875884648546368) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 7231790284410349322248) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 7231979457584931782704) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 123156577386507) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 1080990365949755436) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 7453376393276635529224) (lf 6375989323) (lf 6375989323)) (lf 1657386792259289136)) (node (node (lf 117110136283269) (lf 123154362794056) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 7822284280641524072506) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 8560009907512451268628) (lf 48934106488855) (lf 48934106488855)) (lf 3211529)) (node (node (lf 10805829787) (lf 8855256896282189807644) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405471) (lf 8265096220299510841420) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114603743) (lf 7969786161343779700768) (lf 17114603743) (lf 17114603743)) (lf 3522869))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 1008918477992099916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 8559964864919107715080) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630361895557480490) (lf 8781541996272953114686) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473613) (lf 126455380279307) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1035940076561465396) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8781623031379431981064) (lf 1712209) (lf 1712209)) (lf 2023635)) (node (node (lf 10134659209) (lf 1008922874092453972) (lf 10134659209) (lf 10134659209)) (node (lf 7986405415) (lf 954868679756546112) (lf 7986405415) (lf 7986405415)) (node (lf 8191327264458147414166) (lf 7674584207470803320854) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211543)) (node (node (lf 10625756967207516225552) (lf 1035944472997429276) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9371810785588483047582) (lf 1035951073825390676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332689952801) (lf 7674593222366639472676) (lf 53332689952801) (lf 53332689952801)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1053936882079842348) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 9371999949413457674326) (lf 15235326147) (lf 15235326147)) (node (lf 1053968771877191842) (lf 7969849215037097885734) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1400971) (lf 864776894657298443) (lf 1400971) (lf 1400971)) (node (lf 32438747504683) (lf 8264952087519248678956) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893214411) (lf 8560027915313891016712) (lf 13893214411) (lf 13893214411)) (node (lf 13503521126143666798638) (lf 7969930297422576746566) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1543675923) (lf 100064618643510) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783081) (lf 864791188845625398) (lf 106114751783081) (lf 106114751783081)) (node (lf 8855446076609906966672) (lf 7305586270103599759372) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16577798361)) (node (node (lf 12550660251) (lf 15435857931) (lf 12550660251) (lf 12550660251)) (node (lf 34638576050203) (lf 126456722915392) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843417) (lf 8191237156723686408214) (lf 1843417) (lf 1843417)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1008906383364194358) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 954875284410613892) (lf 5460866824533992112136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526567) (lf 8781623047872106397734) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 94569274638347) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1035940076024594476) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980293) (lf 7969786148149640167432) (lf 13758980293) (lf 13758980293)) (lf 9372026984762366017710)) (node (node (lf 12147925139) (lf 126456723202112) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497287824) (lf 8855392018564662329398) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12544182333624451366932) (lf 7969849200743446724620) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 140204243271902)) (node (node (lf 87971467526284) (lf 7822194192156302082076) (lf 87971467526284) (lf 87971467526284)) (node (lf 69823350956091) (lf 126458199195720) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 7969930273233320935450) (lf 1826911) (lf 1826911)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 1324087980348203014) (lf 1080969474960392256) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 963883583311200390) (lf 5903633718300100444168) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 197919610052680) (lf 7969876242132420296752) (lf 197919610052680) (lf 197919610052680))) (node (node (lf 1433739) (lf 128654135877738) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 8264961099116549947444) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 8560181037701221892104) (lf 7449862223) (lf 7449862223)) (lf 132507191877809)) (node (node (lf 10256777031044682629126) (lf 139647037456456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 1008908577555415098) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 8781505944386189901844) (lf 119311441748167) (lf 119311441748167)) (lf 3326217)) (node (node (lf 10671579287) (lf 918820090991411228) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117047) (lf 8855392030659290234956) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587351) (lf 8560145022098342395936) (lf 17114587351) (lf 17114587351)) (lf 3277113))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 116559507652692) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 6272586614173472079880) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207851638955) (lf 8781587032269226901566) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 126455917895732) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 8855392017465150701620) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 5682263784414951669772) (lf 53331750395977) (lf 53331750395977)) (lf 1728691)) (node (node (lf 14563860617) (lf 1053958870097805396) (lf 14563860617) (lf 14563860617)) (node (lf 100617327796375) (lf 7822338327135587500096) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 7969741119849947774998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326231)) (node (node (lf 12953329823) (lf 1008892085149630492) (lf 12953329823) (lf 12953329823)) (node (lf 4362592289) (lf 1053958868151599188) (lf 4362592289) (lf 4362592289)) (node (lf 123710025179345) (lf 8191147092427720228900) (lf 123710025179345) (lf 123710025179345)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 963869287578779700) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1080987063388242016) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 7305793449980110340134) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 80999653353768227677749252) (lf 954848891969896476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8264961094718503436332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 7305658325498614562824) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090855) (lf 8191327255104513048646) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 1144014369970962486) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 1008906378532159542) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 7453205258689818394636) (lf 5839167571) (lf 5839167571)) (lf 16510681304)) (node (node (lf 18143888236565) (lf 131956831289355) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 954875276826345544) (lf 105015911276715) (lf 105015911276715)) (node (lf 14161633435) (lf 8560181045397803286550) (lf 14161633435) (lf 14161633435)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 1144014372185554998) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924366468) (lf 6124949611188743929864) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407143297191) (lf 8560145027595900534826) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647179) (lf 102265856147467) (lf 647179) (lf 647179)) (node (lf 1351106279510458404) (lf 8634031084182186917932) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13758931085) (lf 8781505937789120135176) (lf 13758931085) (lf 13758931085)) (lf 9372022478413690945710)) (node (node (lf 10537312389) (lf 1144019867529101376) (lf 10537312389) (lf 10537312389)) (node (lf 3959857203) (lf 1008906378800791606) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708356) (lf 8560172032700990390284) (lf 118761551708356) (lf 118761551708356)) (lf 1148553160883421374)) (node (node (lf 4228128799) (lf 8264952078723155656732) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 1144037459110920264) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 8560027928508030550048) (lf 69825498701855) (lf 69825498701855)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774371) (lf 117659019165768) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489704943750) (lf 6493929528659879837704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 7453367415764194721854) (lf 15638257833) (lf 15638257833))) (node (node (lf 1695879) (lf 139649252122750) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8264979113515059462196) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 8560199052099731406856) (lf 16040730831) (lf 16040730831)) (lf 132506789224625)) (node (node (lf 12282159251) (lf 1008918476045942860) (lf 12282159251) (lf 12282159251)) (node (lf 12148162724) (lf 954865382295502906) (lf 12148162724) (lf 12148162724)) (node (lf 119311441649815) (lf 7969930269934786052116) (lf 119311441649815) (lf 119311441649815)) (lf 3162383)) (node (node (lf 14966579351) (lf 126454306766876) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866551) (lf 9371954907919625748556) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699579599) (lf 7674737335355692335136) (lf 140202699579599) (lf 140202699579599)) (lf 3440955))) (node (node (node (lf 1188989884648439812) (lf 3359103) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 128104984289447) (lf 1144030864859971668) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 6051252706886319079432) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925293) (lf 7674737355146901635140) (lf 1925293) (lf 1925293))) (node (node (lf 9731940489) (lf 1144013269854748683) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 8855401024664405458996) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 6272559594774731063308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523800631)) (node (node (lf 14563942537) (lf 1144030862041055243) (lf 14563942537) (lf 14563942537)) (node (lf 135801968320663) (lf 8265096213702441074752) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 7010555464011580047382) (lf 53332287348809) (lf 53332287348809)) (lf 3277083)) (node (node (lf 12953329821) (lf 9371954881531346681884) (lf 12953329821) (lf 12953329821)) (node (lf 106115691323553) (lf 1080990368634110036) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958062288) (lf 7969876235535350530084) (lf 123709958062288) (lf 123709958062288)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1080962877890625588) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 1144040764222718048) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 7674737338654227218470) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479093893) (lf 85768618082315) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082649251) (lf 7822284272944942678060) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 8560036922513145774088) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058031) (lf 8781695123058330501190) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 1053944576715079738) (lf 14161207443) (lf 14161207443)) (node (lf 106114751733905) (lf 8265060179407863906358) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916691) (lf 7969732107153134878732) (lf 14295916691) (lf 14295916691)) (lf 1720444884563640414)) (node (node (lf 18143888187405) (lf 837761900137103388) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454634) (lf 1080976068271767624) (lf 104466155454634) (lf 104466155454634)) (node (lf 14094516378) (lf 8560226081394077073430) (lf 14094516378) (lf 14094516378)) (lf 3195179))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 774711505958748292) (lf 1053944578661236794) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98530627489893313900199942) (lf 7674476113383164837896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 7674737340853250474026) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 11275427912) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1035951071141036076) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 7969876220142187741192) (lf 5436465223) (lf 5436465223)) (lf 62129856716849)) (node (node (lf 14295408773) (lf 116557561364552) (lf 14295408773) (lf 14295408773)) (node (lf 12148170915) (lf 126456051826742) (lf 12148170915) (lf 12148170915)) (node (lf 118761551593620) (lf 8560226075896518934540) (lf 118761551593620) (lf 118761551593620)) (lf 3318163)) (node (node (lf 6375596059) (lf 7084369465202851627036) (lf 6375596059) (lf 6375596059)) (node (lf 96114251527134608588390430) (lf 139653412798536) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424395685918) (lf 8560036935707285307424) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375413))) (node (node (node (lf 73735) (lf 3441009) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 128654135607368) (lf 127005338427555) (lf 127005338427555)) (node (lf 40136939708425) (lf 7453160220494521352200) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 8781532989073698357310) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 954857688331354156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 98962757976116) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8560226073697495678984) (lf 14966972615) (lf 14966972615)) (lf 811059)) (node (node (lf 100615985488019) (lf 1080976070084001868) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 1008908577824047162) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 7674566193072293806102) (lf 122609976533143) (lf 122609976533143)) (lf 3293455)) (node (node (lf 53330676293661) (lf 1035940074950852636) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084410014100092207262) (lf 1080990368097239116) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338129) (lf 7969930276531855818784) (lf 6510338129) (lf 6510338129)) (lf 3244351))) (node (node (node (lf 756683911430455428) (lf 3506559) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447385737) (lf 126458870956128) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 7305631303900850290696) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957100478636) (lf 8191291225207982391364) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 10805715081) (lf 918834388602028086) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 8855446060660679245876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 7305577262904345001996) (lf 123709085573325) (lf 123709085573325)) (lf 2023639)) (node (node (lf 118757994446984) (lf 123154362826848) (lf 118757994446984) (lf 118757994446984)) (node (lf 1107986125593821334) (lf 9371900858127027437632) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564384981) (lf 7674701301061115166742) (lf 14564384981) (lf 14564384981)) (lf 3178785)) (node (node (lf 12953329809) (lf 819749701456150572) (lf 12953329809) (lf 12953329809)) (node (lf 12953452704) (lf 9372026969911710318676) (lf 12953452704) (lf 12953452704)) (node (lf 123709555343520) (lf 8560226089090658467876) (lf 123709555343520) (lf 123709555343520)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1008900885806055468) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1053968771004055638) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7231979452087373643814) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 810733698323546123) (lf 614411) (lf 614411)) (node (lf 1044931881915957384) (lf 128658296864874) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99740291179273090748661770) (lf 6125057697579801018376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574767) (lf 7969903275824812474438) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14027202705) (lf 1008906381149601846) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333661712) (lf 1144040761269927988) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1080987069898670284) (lf 8559955859918876213260) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16577781975)) (node (node (lf 10671595675) (lf 1080987064931844192) (lf 10671595675) (lf 10671595675)) (node (lf 20938489910) (lf 8634085138372831739968) (lf 20938489910) (lf 20938489910)) (node (lf 15101272277) (lf 7305793441184017317910) (lf 15101272277) (lf 15101272277)) (lf 3326241))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 918834390816620598) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 139653412798564) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288167) (lf 8191291208715307974694) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046286980775231620) (lf 1080949679992307723) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 126455380508716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 8560054936911655288840) (lf 114912724082885) (lf 114912724082885)) (lf 140203773485263)) (node (node (lf 46732801187861) (lf 1008911876090232843) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320616) (lf 954863183272247350) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1728659) (lf 7969759128750899150860) (lf 1728659) (lf 1728659)) (lf 140204310388927)) (node (node (lf 87971467575444) (lf 1008898685977493532) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564735) (lf 1080980466318344264) (lf 1564735) (lf 1564735)) (node (lf 696397) (lf 7969849208440028119066) (lf 696397) (lf 696397)) (lf 3375405))) (node (node (node (lf 4630814725) (lf 3441003) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 1008911880922333248) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007486173379) (lf 7305577260705321746440) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 7305766433879904206896) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433745) (lf 15436415111) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 1144040760733057068) (lf 11879686309) (lf 11879686309)) (node (lf 7449731147) (lf 7674737322161552801800) (lf 7449731147) (lf 7449731147)) (lf 16175194289)) (node (node (lf 7822230220957683957892) (lf 123151745351691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 8265006138411358617658) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 7969786154746709934100) (lf 52232641372183) (lf 52232641372183)) (lf 3227913)) (node (node (lf 10805829783) (lf 864776895194464284) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117051) (lf 954875277900152908) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101321375) (lf 8191147090228696973344) (lf 15101321375) (lf 15101321375)) (lf 3178809))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 8486322021408760414342) (lf 112161461141580) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 8781325793804024987656) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 8560199081786545356862) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 126455381057580) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 8265096207105371308084) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 8560289124092278980616) (lf 53331750412361) (lf 53331750412361)) (lf 2023603)) (node (node (lf 14563860629) (lf 116557561495636) (lf 14563860629) (lf 14563860629)) (node (lf 34638307581975) (lf 1008911876090298432) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 7231871356900223533078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227927)) (node (node (lf 10625756967207516209168) (lf 8634031075386093895708) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9371806279240076607646) (lf 8634085149367948017748) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510223393) (lf 7969759141945038684196) (lf 6510223393) (lf 6510223393)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3293521) (lf 286731) (lf 286731)) (node (lf 6644129827) (lf 864790095776448564) (lf 6644129827) (lf 6644129827)) (node (lf 13624729795) (lf 9372026971011221946454) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 8191210143922015158310) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 85770967253020) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 810742497637990444) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980291) (lf 6494001586253917896712) (lf 13758980291) (lf 13758980291)) (node (lf 110621361578709332567638062) (lf 8191291226307494019142) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812111379) (lf 126456051449863) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 864791190724673590) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670224) (lf 7010456379322219577356) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16510681304)) (node (node (lf 12550627475) (lf 131950455947364) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371814629418) (lf 1053968769527660608) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967005387) (lf 7674737329858134196246) (lf 14967005387) (lf 14967005387)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 95119098552483) (lf 126456052383798) (lf 95119098552483) (lf 95119098552483)) (node (lf 112163408068740) (lf 5534653800828964536328) (lf 112163408068740) (lf 112163408068740)) (node (lf 127008828350631) (lf 7969786166841337839658) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 98967321214987) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 8265096202707324796972) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7231979435594699227144) (lf 112713566560397) (lf 112713566560397)) (lf 8855513644349823500462)) (node (node (lf 14295408787) (lf 126456722620427) (lf 14295408787) (lf 14295408787)) (node (lf 8855301943827363070096) (lf 9371900852629469298742) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 119311307530437) (lf 8781505939988143390732) (lf 119311307530437) (lf 119311307530437)) (lf 140204243271870)) (node (node (lf 1302559) (lf 1035922482764546076) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 126458870366280) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 7305649331493499338784) (lf 69825498701911) (lf 69825498701911)) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 1144019869743693888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 6051207670890045292552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621357445551784008) (lf 7969885249331675054128) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1695883) (lf 131952670539783) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 819754094939258932) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8781541966586139164680) (lf 14027448523) (lf 14027448523)) (lf 16175145169)) (node (node (lf 10256777044238822162438) (lf 954875280517398604) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557072917) (lf 7822338323837052616762) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 7305793440084505690132) (lf 122610110881991) (lf 122610110881991)) (lf 3195149)) (node (node (lf 12819095707) (lf 954848888547246108) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117039) (lf 1008918473428697164) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967038111) (lf 7305793446681575456800) (lf 14967038111) (lf 14967038111)) (lf 3309881))) (node (node (node (lf 1188959098322862084) (lf 3187075) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92919941079177) (lf 126458065649748) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 7305604282303086018568) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 8191327250706466537534) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 126455917215755) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 9371900851529957670964) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 5903624713299868942348) (lf 62127843418185) (lf 62127843418185)) (lf 135255098540210)) (node (node (lf 10805747849) (lf 1053958870366240852) (lf 10805747849) (lf 10805747849)) (node (lf 105015642742935) (lf 8265060184905422045248) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 8191102048734865047574) (lf 1777753) (lf 1777753)) (lf 3162395)) (node (node (lf 15100813471) (lf 1035951070067294236) (lf 15100813471) (lf 15100813471)) (node (lf 35738356162593) (lf 1080980466318475348) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 7969849213937586257956) (lf 123710025179297) (lf 123710025179297)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1008905283852566580) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1144037459110953056) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727093284) (lf 7674728331454972461094) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81000833945388945089052676) (lf 954848892238331932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 1035927981396508716) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772246211) (lf 7453232278088559411208) (lf 15772246211) (lf 15772246211)) (node (lf 140203907735787) (lf 8560262136579375169606) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161191059) (lf 1144014369366392843) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 100062269603894) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 7674566187574735667212) (lf 14430150867) (lf 14430150867)) (lf 1900760)) (node (node (lf 18143888236557) (lf 139653412872318) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 1008918473160097864) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899888330) (lf 7969903249436533407766) (lf 14899888330) (lf 14899888330)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 864793394311331898) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 7231754255613330292744) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 8781505956480817807402) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385031) (lf 105564391661632) (lf 385031) (lf 385031)) (node (lf 1351106279510458380) (lf 8855392013067104190508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936861435992506508) (lf 7305793433487435923464) (lf 936861435992506508) (lf 936861435992506508)) (lf 1974385)) (node (node (lf 12147990677) (lf 1144019866924613643) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 1035951071812124726) (lf 3959873587) (lf 3959873587)) (node (lf 118761551708308) (lf 7674737324360576057356) (lf 118761551708308) (lf 118761551708308)) (lf 3187075)) (node (node (lf 6375612447) (lf 1035926880811122716) (lf 6375612447) (lf 6375612447)) (node (lf 69823216672799) (lf 139646433263688) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364418639) (lf 7231871362397781671968) (lf 69825364418639) (lf 69825364418639)) (lf 3260721))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 123156577386568) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 7010438362724686807048) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145129) (lf 7674728344649111994430) (lf 16175145129) (lf 16175145129))) (node (node (lf 1433759) (lf 139649252048907) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1035933479491600436) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 8781559980984648679432) (lf 13893198023) (lf 13893198023)) (lf 1085498367650955440)) (node (node (lf 12282224791) (lf 126457528025099) (lf 12282224791) (lf 12282224791)) (node (lf 12148162708) (lf 1035944475010695226) (lf 12148162708) (lf 12148162708)) (node (lf 122609976631495) (lf 7305604289999667413014) (lf 122609976631495) (lf 122609976631495)) (lf 3211535)) (node (node (lf 14966841503) (lf 7822338307344378200092) (lf 14966841503) (lf 14966841503)) (node (lf 140200551866543) (lf 126457528221772) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699579551) (lf 7969885240535582031904) (lf 140202699579551) (lf 140202699579551)) (lf 3473723))) (node (node (node (lf 1188989885118226438) (lf 3383707) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 128104447402121) (lf 126458199867478) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333810761) (lf 6125039683181291503624) (lf 57730333810761) (lf 57730333810761)) (node (lf 1974477) (lf 7969885260326791331908) (lf 1974477) (lf 1974477))) (node (node (lf 10805715085) (lf 864791193073483830) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 1008905279289163828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 6493920523659648335884) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7986667575)) (node (node (lf 87970997764232) (lf 1144030862913814612) (lf 87970997764232) (lf 87970997764232)) (node (lf 855784546461073558) (lf 1035944475413348416) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332425) (lf 7305703369191469744150) (lf 53332287332425) (lf 53332287332425)) (lf 3326235)) (node (node (lf 15100813469) (lf 126454306996252) (lf 15100813469) (lf 15100813469)) (node (lf 106115624206496) (lf 1144040763417411668) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709958062240) (lf 8560181053094384680996) (lf 123709958062240) (lf 123709958062240)) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1144013272673927220) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 8855491120846208843872) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726957799) (lf 7969885243834116915238) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 6346382602072256233604) (lf 126454307282972) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 8265006130714777223212) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 7231889363602151653384) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735759) (lf 8191327260602071187536) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 105562176553024) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607913) (lf 918834386253217846) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761491) (lf 7231871351402665394188) (lf 1761491) (lf 1761491)) (lf 1720444884563640382)) (node (node (lf 10477894764999764770828) (lf 864783497901375516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 104466155454618) (lf 1008922871206674504) (lf 104466155454618) (lf 104466155454618)) (node (lf 122059885199514) (lf 8781587010278994346006) (lf 122059885199514) (lf 122059885199514)) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 810740302977712260) (lf 1144016571208810554) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12027628456416746422278) (lf 7969624018563054534664) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076843046387410583718) (lf 7969885246033140170794) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 116559507939412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 8634085127377715462188) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 8191237149027105013768) (lf 6376005711) (lf 6376005711)) (lf 62129454063665)) (node (node (lf 14295670933) (lf 117656804573256) (lf 14295670933) (lf 14295670933)) (node (lf 12148170899) (lf 1053968768856571958) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 8781623033578455236620) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 4228112407) (lf 7822239228152575868956) (lf 4228112407) (lf 4228112407)) (node (lf 96114251522628260181950494) (lf 1080992560946430024) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382309134366) (lf 8781397864592202580000) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3391797))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 131952670539848) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 7674521149379438624776) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 7674737351848366751806) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 963864887586111532) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 126455917379636) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 8781587002582412951560) (lf 16040714439) (lf 16040714439)) (lf 679987)) (node (node (lf 118209782145171) (lf 963886877550231636) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309031) (lf 1035951072080560186) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068439) (lf 8191075027137100775446) (lf 135804653068439) (lf 135804653068439)) (lf 3326223)) (node (node (lf 10625612834976808796176) (lf 9371864809538799108124) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9371810785588751548590) (lf 1035945576267169876) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6510338081) (lf 8560226086891635212320) (lf 6510338081) (lf 6510338081)) (lf 3277119))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 128104984289417) (lf 1053965469382164576) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 7453205256490795139080) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 8560226106682844512324) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 918834384642424843) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678124) (lf 9371954894725486215220) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353741) (lf 7453151215494289850380) (lf 132506252353741) (lf 132506252353741)) (lf 2023607)) (node (node (lf 118757994430600) (lf 126458870685792) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107989974220062870) (lf 8265105220901695832128) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384981) (lf 7969849206241004863510) (lf 14564384981) (lf 14564384981)) (lf 3211553)) (node (node (lf 15100813457) (lf 864785697729937452) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 1008923970986836054) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 7010528451209908797478) (lf 1859683) (lf 1859683)) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 94569275097132) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1080990368768327766) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7305766428382346068006) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 819740897712504843) (lf 1155211) (lf 1155211)) (node (lf 1044931881915941000) (lf 131956831748208) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12175328513094859710474) (lf 7305649318299359805448) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 69826438324303) (lf 8560199086184591867974) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638256168252833928) (lf 1008906378532012043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318524526761) (lf 1035930181090885686) (lf 97318524526761) (lf 97318524526761)) (node (lf 1008921229322190992) (lf 8781316788803793485836) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577781943)) (node (node (lf 10537361555) (lf 1144037459110920203) (lf 10537361555) (lf 10537361555)) (node (lf 20938489908) (lf 8855446067257749012544) (lf 20938489908) (lf 20938489908)) (node (lf 15101272277) (lf 7674728322658879438870) (lf 15101272277) (lf 15101272277)) (lf 3195173))) (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 954863187835650102) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289221) (lf 1080992568865325162) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608413863) (lf 8560226090190170095654) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 139275) (lf 1144000075715018763) (lf 139275) (lf 139275)) (node (lf 8633913991695749628042) (lf 7822338316140471222316) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027432139) (lf 7305703361494888349704) (lf 14027432139) (lf 14027432139)) (lf 140203773452495)) (node (node (lf 46732801122309) (lf 105562176782400) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855234388183685070992) (lf 1035944474742259766) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1744981) (lf 7674638245168773726220) (lf 1744981) (lf 1744981)) (lf 140204310257855)) (node (node (lf 87971467575436) (lf 1080956280015552540) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244535) (lf 1144030862041055304) (lf 35738356244535) (lf 35738356244535)) (node (lf 696349) (lf 7674737332057157451802) (lf 696349) (lf 696349)) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3457387) (lf 9463472261) (lf 9463472261)) (node (lf 1324083581831888902) (lf 105564391374912) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 127008023044291) (lf 7674512142180183867400) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621357445551784008) (lf 7969849220534656024624) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1695889) (lf 15436415115) (lf 1695889) (lf 1695889)) (node (lf 11611185293) (lf 7084369478396991160372) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 7969885227341442498568) (lf 6375989319) (lf 6375989319)) (lf 132507192074449)) (node (node (lf 1237015) (lf 15436144712) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 1035933479894253626) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 7231979442191768993812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681)) (node (node (lf 12819112095) (lf 7822284264148849655836) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372719) (lf 1035944476218654796) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162959) (lf 7305766425083811184672) (lf 123710025162959) (lf 123710025162959)) (lf 3211577))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 963886879764824148) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 57729259986953) (lf 5903651732698609958920) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411962027) (lf 8781560010671462629438) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 98965106786356) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1035944474608042036) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 8781695088973470040072) (lf 62127843434569) (lf 62127843434569)) (lf 1859795)) (node (node (lf 10805764233) (lf 126458065379412) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841255) (lf 105559827742784) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 7305658333195195957270) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 10805829789) (lf 8855392004271011168284) (lf 10805829789) (lf 10805829789)) (node (lf 1581121) (lf 8855446078252865290324) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 7674638258362913259556) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 98967321378868) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 126458870399072) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 8560145025396877279270) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1155085) (lf 85766739034123) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8855247897879028072492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772262603) (lf 7010510420318724866056) (lf 15772262603) (lf 15772262603)) (node (lf 13503584177088541343790) (lf 8560226107782356140102) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1812127763) (lf 126456052113462) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766697) (lf 1035933479625818166) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898653840) (lf 7010483400919983849484) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2015464)) (node (node (lf 6862900449933387776138) (lf 128658296356875) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629402) (lf 1080990367291932736) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967005339) (lf 7969885235038023893014) (lf 14967005339) (lf 14967005339)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 1053942379637981238) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561454579844) (lf 5682227753418909384712) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805726941383) (lf 7231979454286396899370) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 100066833522742) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 954857685714108460) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 7305766411889671651336) (lf 13758980237) (lf 13758980237)) (lf 9372026984762365821102)) (node (node (lf 99516339626131) (lf 1080969471201902599) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 1035945574253903926) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 7674728317161321299980) (lf 117112149942421) (lf 117112149942421)) (lf 140204243140798)) (node (node (lf 2214846491) (lf 7527082315773431414812) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956063) (lf 1053965465221333064) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690001951) (lf 7674584212968361459744) (lf 53332690001951) (lf 53332690001951)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3260783) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196643) (lf 112161460944968) (lf 96218610196643) (lf 96218610196643)) (node (lf 1035945575395639430) (lf 6124994647185017716744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 7969930285327948841008) (lf 16175145191) (lf 16175145191))) (node (node (lf 1302663) (lf 131952670728304) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 1035927981933379636) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 7674755336560062316552) (lf 14027448519) (lf 14027448519)) (lf 16175145137)) (node (node (lf 10256777044239291965446) (lf 963882479772155980) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387137825643986964) (lf 8265060181606887161914) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881943) (lf 7969876226739257507860) (lf 122610110881943) (lf 122610110881943)) (lf 3244301)) (node (node (lf 14966579355) (lf 1008892084880998428) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117023) (lf 1035951073288519756) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587343) (lf 7674728328156437577760) (lf 17114587343) (lf 17114587343)) (lf 3326265))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447402149) (lf 1053958872312397908) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 7453178234893030866952) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974507) (lf 8781623061066245931070) (lf 1974507) (lf 1974507))) (node (node (lf 5436088337) (lf 126455917928500) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8265105214304626065460) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 6051198665889813790732) (lf 62128917192777) (lf 62128917192777)) (lf 2023543)) (node (node (lf 14563942549) (lf 1080980467862077524) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322663) (lf 918839883811356736) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 8560036930209727168534) (lf 53332287348821) (lf 53332287348821)) (lf 3195163)) (node (node (lf 123708011454623) (lf 8634085118581622439964) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362477601) (lf 1144030862041186388) (lf 4362477601) (lf 4362477601)) (node (lf 123710025113761) (lf 8781505953182282924068) (lf 123710025113761) (lf 123710025113761)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 98967321608244) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1053968771675144288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777123) (lf 7969876236634862157862) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293082253) (lf 1008892084880637963) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 8855256905078282829868) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 7674593206973476683784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735783) (lf 8781623065464292442182) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 954865384912748602) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 126456051597366) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 7231862344203410636812) (lf 1745107) (lf 1745107)) (lf 2089087)) (node (node (lf 2214830107) (lf 810740302372831260) (lf 2214830107) (lf 2214830107)) (node (lf 105015911211163) (lf 112156897542216) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899888282) (lf 7969930271034297679894) (lf 14899888282) (lf 14899888282)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 954865386858905658) (lf 99517413499013) (lf 99517413499013)) (node (lf 47833655337027) (lf 7305541231908302716936) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394310) (lf 7674728333653995716650) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 105564391079947) (lf 385055) (lf 385055)) (node (lf 1351104630041640972) (lf 1035945573582815276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 7453367386077380771848) (lf 1695823) (lf 1695823)) (lf 62129856913489)) (node (node (lf 14295474325) (lf 112155286896647) (lf 14295474325) (lf 14295474325)) (node (lf 12282405043) (lf 8634085132875273601078) (lf 12282405043) (lf 12282405043)) (node (lf 972894631594852500) (lf 7969885229540465754124) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227907)) (node (node (lf 2080595991) (lf 8633886960198017777692) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 128658296356936) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393488019486) (lf 7305658338692754096160) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 11275108424) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964805) (lf 7231799291609604079624) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033582760) (lf 7969876249829001691198) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1695903) (lf 810742494416699403) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 954862082686779444) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 7969930263337716285448) (lf 14966972619) (lf 14966972619)) (lf 974947)) (node (node (lf 14429708439) (lf 1053954470104891403) (lf 14429708439) (lf 14429708439)) (node (lf 99517749035156) (lf 8855392020763685584954) (lf 99517749035156) (lf 99517749035156)) (node (lf 118211661586583) (lf 6493974572352735019030) (lf 118211661586583) (lf 118211661586583)) (lf 3244303)) (node (node (lf 1318945) (lf 8265060165114212745244) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 1053954470105088076) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918370892693662) (lf 8560181050895361425440) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522875))) (node (node (node (lf 11342520453) (lf 3408255) (lf 11342520453) (lf 11342520453)) (node (lf 97318121808009) (lf 1144031964371599446) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933703852041) (lf 6272613635771236352008) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974445) (lf 8560181070686570725444) (lf 1974445) (lf 1974445))) (node (node (lf 11879456909) (lf 864791188308672523) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1035951071677906996) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 7010429357724455305228) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2089207)) (node (node (lf 118757994446996) (lf 1008923973335646294) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107989974220161190) (lf 8634031095177303195712) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054346977352) (lf 7231979443291280621590) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3375389)) (node (node (lf 106113677893777) (lf 1053968767111741468) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953567408) (lf 8855491114249139077204) (lf 12953567408) (lf 12953567408)) (node (lf 123709957996704) (lf 7969930278730879074340) (lf 123709957996704) (lf 123709957996704)) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 837769597523804214) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 9371999954911015813216) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 8191246172719034187814) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7526974222789667537028) (lf 126454306406411) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 1035933478954729516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 7305676339897124077576) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 8560262142076933308496) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 918839882200645643) (lf 14161240211) (lf 14161240211)) (node (lf 132503030800529) (lf 1035940076695683126) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430134467) (lf 7231889365801174908940) (lf 14430134467) (lf 14430134467)) (lf 1720444884563509310)) (node (node (lf 88521223397525) (lf 92369446305820) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 116554944118856) (lf 104466155389082) (lf 104466155389082)) (node (lf 794709) (lf 8191327228716233981974) (lf 794709) (lf 794709)) (lf 3260715))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 105564391145536) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027664485213765386246) (lf 8559919828922833928200) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266164902) (lf 8560181056392919564330) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 116559507521547) (lf 1187979) (lf 1187979)) (node (lf 11879686315) (lf 8855446056262632734764) (lf 11879686315) (lf 11879686315)) (node (lf 7449747535) (lf 8560172030501967134728) (lf 7449747535) (lf 7449747535)) (lf 1657386792662138960)) (node (node (lf 99516339626117) (lf 117657073008712) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 1080990366620844086) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 7010456383720266088468) (lf 52232775721031) (lf 52232775721031)) (lf 3482023)) (node (node (lf 6375596055) (lf 819740900799725596) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405495) (lf 1144042956669141064) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321431) (lf 8781415878990712094752) (lf 15101321431) (lf 15101321431)) (lf 3424565))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 139649252048968) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 7969669054559328321544) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098538) (lf 7969885257028256448574) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 1008900883859898412) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 7822338320538517733428) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 8191327221019652587528) (lf 16040845519) (lf 16040845519)) (lf 1666396739890462770)) (node (node (lf 7896026205551422750854) (lf 963886877818667092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309015) (lf 8855446063959214129210) (lf 4228309015) (lf 4228309015)) (node (lf 135804116066455) (lf 8560009908611962896406) (lf 135804116066455) (lf 135804116066455)) (lf 3227925)) (node (node (lf 10625756950164884652048) (lf 8265096193911231774748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9371810785588751548574) (lf 8634040113371674230868) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 53332690018385) (lf 8560262115688654241824) (lf 53332690018385) (lf 53332690018385)) (lf 3309887))) (node (node (node (lf 106507) (lf 15436144651) (lf 106507) (lf 106507)) (node (lf 792726454291169416) (lf 1080987067146436704) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485861384) (lf 7674566185375712411656) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574827) (lf 8191327254005001420868) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940553) (lf 954863185621057590) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 126455917609012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 7674512144379207122956) (lf 123709085556881) (lf 123709085556881)) (lf 17114783975)) (node (node (lf 1269787) (lf 126458870366219) (lf 1269787) (lf 1269787)) (node (lf 4362526773) (lf 1035945574924992576) (lf 4362526773) (lf 4362526773)) (node (lf 15101272279) (lf 8191210135125922136086) (lf 15101272279) (lf 15101272279)) (lf 3244321)) (node (node (lf 15101075617) (lf 94569274867756) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 8634085150467459645526) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 7010555472807673069606) (lf 7181475939) (lf 7181475939)) (lf 3260747))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 126455381295148) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1144040763551629398) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 7674701309857208188966) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 837755301926486044) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 7822230229749414133804) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 7674584199774221926408) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503584177088541573166) (lf 8781560015069509140550) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1204243) (lf 1008906381418037302) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 8633913996089433210934) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360118928) (lf 7231799293808627335180) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16577650871)) (node (node (lf 12550643867) (lf 15436144740) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 9371954901322555981888) (lf 1531963) (lf 1531963)) (node (lf 1777877) (lf 7969876227838769135638) (lf 1777877) (lf 1777877)) (lf 3227941))) (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 963870387090407478) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 116561924366530) (lf 1144046262183510128) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407143526599) (lf 8191327237512327004198) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 1144000076588236828) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 7674638242969750470664) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762366017742)) (node (node (lf 10182836931262867980292) (lf 126456722620423) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8855301943827497320592) (lf 8634031089679745056822) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704818709) (lf 7969786150348663422988) (lf 5704818709) (lf 5704818709)) (lf 140203773386943)) (node (node (lf 86321998758028) (lf 1144006674798854172) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356244511) (lf 1008923970718318664) (lf 35738356244511) (lf 35738356244511)) (node (lf 630813) (lf 7969885237237047148570) (lf 630813) (lf 630813)) (lf 3440941))) (node (node (node (lf 10000343173) (lf 3539307) (lf 10000343173) (lf 10000343173)) (node (lf 1324087979878400006) (lf 126456723472448) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 127008023109831) (lf 5682272789415183171592) (lf 127008023109831) (lf 127008023109831)) (node (lf 197919140249672) (lf 8781505959779352690736) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1302667) (lf 128654135844970) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 7822239241346715402292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 8191246156226359771144) (lf 7449731143) (lf 7449731143)) (lf 132507192074417)) (node (node (lf 10256632915856606773254) (lf 15435628555) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6863008549520194945170) (lf 954865381221662778) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 7969849205141493235732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449)) (node (node (lf 14966595743) (lf 7896071240443822080028) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372703) (lf 8634031101774372962380) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967038159) (lf 7969849211738563002400) (lf 14967038159) (lf 14967038159)) (lf 3227961))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1008922876038611028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 6125012661583527231496) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 7969930293024530235454) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 963869285364187188) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 8634031088580233429044) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 5534689831825006821388) (lf 62128917192783) (lf 62128917192783)) (lf 1859763)) (node (node (lf 14563942551) (lf 126458064961547) (lf 14563942551) (lf 14563942551)) (node (lf 105015642841239) (lf 126456722686016) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 7674593214670058078230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293463)) (node (node (lf 106113677910173) (lf 1035945572509073436) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592305) (lf 126458065092692) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738332016672) (lf 7969786163542802956324) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 954862088324022324) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1053965465221365856) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339044) (lf 8781505954281794551846) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 42334217805837) (lf 918820090991050763) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 7822239236948668891180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198019) (lf 7231871349203642138632) (lf 13893198019) (lf 13893198019)) (node (lf 13503584176538449985582) (lf 8781587036667273412678) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10134659219) (lf 1080963975187660854) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 954863182198407222) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728595) (lf 7305631306099873546252) (lf 1728595) (lf 1728595)) (lf 2015448)) (node (node (lf 1286173) (lf 131956831477872) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 1144040762075234368) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14966939803) (lf 8191246163922941165590) (lf 14966939803) (lf 14966939803)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1080963977402253366) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 5903588682303826657288) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 7969849217236121141290) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 100066832859147) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 1035944474071171116) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432133) (lf 7969849198544423469064) (lf 14027432133) (lf 14027432133)) (lf 9372026984762097385646)) (node (node (lf 117110136283283) (lf 1080969472745799744) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 8855401025763917086774) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 7969876222341210996748) (lf 119311307415701) (lf 119311307415701)) (lf 140203706269886)) (node (node (lf 2214846487) (lf 7822230220953321111580) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 1080987063388209224) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701903) (lf 8191093047033168429088) (lf 69825498701903) (lf 69825498701903)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707747) (lf 116559507521608) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575865442438) (lf 6272568599774962565128) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789404841) (lf 7305793463174249873470) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1433735) (lf 131952670539787) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 7822257255745224917044) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 7969903241739952013320) (lf 14966989007) (lf 14966989007)) (lf 16174948529)) (node (node (lf 84023517546408279781031942) (lf 1008918473160097803) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 8265096210403906191418) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 7674755343157132083220) (lf 135804250415303) (lf 135804250415303)) (lf 3293453)) (node (node (lf 12819095703) (lf 85768618442780) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 8634085144969901506636) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114587295) (lf 7969876233336327274528) (lf 17114587295) (lf 17114587295)) (lf 3359035))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318121824393) (lf 1080980470076670036) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166948361) (lf 7674539163777948139528) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925325) (lf 8781695118660283990078) (lf 1925325) (lf 1925325))) (node (node (lf 5436219409) (lf 1144013270459334708) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1035945574119686196) (lf 16040452263) (lf 16040452263)) (node (lf 62127843385361) (lf 6124985642184786214924) (lf 62127843385361) (lf 62127843385361)) (lf 8523800663)) (node (node (lf 14563844233) (lf 1144030862645379156) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322647) (lf 1035940077366771776) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603593) (lf 7010528442413815775254) (lf 48934106603593) (lf 48934106603593)) (lf 3244315)) (node (node (lf 10805813393) (lf 8855446047466539712540) (lf 10805813393) (lf 10805813393)) (node (lf 1441187619047604256) (lf 1053968770869837908) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709622460577) (lf 7674728330355460833316) (lf 123709622460577) (lf 123709622460577)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 126455918166068) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1080990369439416416) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 8191237165519779430438) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479126669) (lf 1008892087766876188) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 864785691287486508) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 7969741112153366380552) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 8560289158177139441734) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 1008908580441292858) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 7822338321638029361206) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 7453223273088327909388) (lf 14295916739) (lf 14295916739)) (lf 69826438225983)) (node (node (lf 15944730714125) (lf 819747501627588636) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1053954470104891464) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899822746) (lf 8191291199919214952470) (lf 14899822746) (lf 14899822746)) (lf 3162411))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 810742502202319010) (lf 1008908582387449914) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 47834058006599) (lf 7453115184498247565320) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 7969876238833885413418) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 11275395144) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 1008900881242652716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 7674728314962298044424) (lf 5436465227) (lf 5436465227)) (lf 62129856913457)) (node (node (lf 12147925125) (lf 116557292929096) (lf 12147925125) (lf 12147925125)) (node (lf 12550840499) (lf 9371954895824997842998) (lf 12550840499) (lf 12550840499)) (node (lf 117112082825364) (lf 7969930265536739541004) (lf 117112082825364) (lf 117112082825364)) (lf 3252619)) (node (node (lf 4228112411) (lf 9371756723147742019612) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608856891422) (lf 131956831289416) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 12913288357932668928030) (lf 7674593220167616217120) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326257))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 15436415048) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 7305586267904576503816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 8560172060188781084734) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 819749693805658123) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1008905279020531764) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8191291192222633558024) (lf 16040714443) (lf 16040714443)) (lf 811091)) (node (node (lf 14429905047) (lf 1080976068271767563) (lf 14429905047) (lf 14429905047)) (node (lf 12148048020) (lf 8265105217603160948794) (lf 12148048020) (lf 12148048020)) (node (lf 135804653068487) (lf 7305631311597431685142) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 53328528777233) (lf 918820092602056732) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551833759) (lf 1144026463994675276) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 8781541979780278698016) (lf 1843297) (lf 1843297)) (lf 3162431))) (node (node (node (lf 11342585993) (lf 3473791) (lf 11342585993) (lf 11342585993)) (node (lf 128104984289445) (lf 123156577419360) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 7231844327605877866504) (lf 57729796874249) (lf 57729796874249)) (node (lf 1679533) (lf 7969930296323065118788) (lf 1679533) (lf 1679533))) (node (node (lf 14026940557) (lf 100064618414134) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 8634085131775761973300) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 7231790286609372577804) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023655)) (node (node (lf 118757323341960) (lf 126458199597142) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220161174) (lf 8855392024062220468288) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509781) (lf 7305766419586253045782) (lf 123709622509781) (lf 123709622509781)) (lf 3473693)) (node (node (lf 123708011454621) (lf 810742502201393196) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953567392) (lf 9371999948313946046548) (lf 12953567392) (lf 12953567392)) (node (lf 1013431976446263456) (lf 8191291207615796346916) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3244383) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 864791195288076342) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 128658296356964) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 8560181054193896308774) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 1053928081825431563) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 954857684640268332) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 7453250292487068925960) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485287) (lf 8781623070961850581072) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7748434236364146507923) (lf 963875882433953856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 8855355989767643299894) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134419) (lf 7453250294686092181516) (lf 14430134419) (lf 14430134419)) (lf 1720444884026638398)) (node (node (lf 86322065875085) (lf 954855490448949276) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816283967642) (lf 126458064961608) (lf 102816283967642) (lf 102816283967642)) (node (lf 794701) (lf 8781623039076013375510) (lf 794701) (lf 794701)) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3359083) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202318980) (lf 954868685393788992) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027664488512367419398) (lf 8781280757807751200776) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9076870067985174806694) (lf 7969930282029413957674) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 123156577706080) (lf 1187975) (lf 1187975)) (node (lf 11611234469) (lf 1053968768185483308) (lf 11611234469) (lf 11611234469)) (node (lf 5302214727) (lf 8781532959386884407304) (lf 5302214727) (lf 5302214727)) (lf 1657386792662138928)) (node (node (lf 117110136348821) (lf 123151745351687) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 1144040761404145718) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 7010483405318030360596) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 6375858207) (lf 1035927980322766876) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405487) (lf 1144046255204073544) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 7305703374689027883040) (lf 15101321423) (lf 15101321423)) (lf 3473717))) (node (node (node (lf 581639) (lf 3506545) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 954875282463555660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 8191029983444245594120) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545428901930) (lf 8191246185913173721150) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 126455381024812) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8265060178308352278580) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 8560262102494514708488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023651)) (node (node (lf 10805764245) (lf 1008922873824018516) (lf 10805764245) (lf 10805764245)) (node (lf 3691307031) (lf 1144040761672581178) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 7305649325995941199894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162391)) (node (node (lf 10625756967207516225564) (lf 954848889621086236) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9371810785588751483038) (lf 1008922871475208276) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690018337) (lf 7305658340891777351716) (lf 53332690018337) (lf 53332690018337)) (lf 3350935))) (node (node (node (lf 221195) (lf 92369445945355) (lf 221195) (lf 221195)) (node (lf 1044931881915957412) (lf 1144037461929738336) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1663051) (lf 8560009900915381501960) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 8560262135479863541828) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879587985) (lf 954863185889493046) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 1053968768722354228) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178579089) (lf 7969660049559096819724) (lf 132505178579089) (lf 132505178579089)) (lf 17114783959)) (node (node (lf 10404098780955983101962) (lf 1053965467167572064) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 171528109342772) (lf 1008911876358930496) (lf 171528109342772) (lf 171528109342772)) (node (lf 15101272279) (lf 8560145016600784257046) (lf 15101272279) (lf 15101272279)) (lf 3277089)) (node (node (lf 123708011454609) (lf 954857690277511212) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 9371954913417183887446) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 7231916401692590342182) (lf 15772475619) (lf 15772475619)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p35418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70c06c501f89ba3fca80ec20d0471406e36880fb04de0b841fb83288eaf175c0f040bb8eae02ea7c4c4b71f11406607d8023003a403a80bc103202b133406c50138206404626780d8a01f09ec03c500d80b23ca2805c45f20131ae4279500787d6076a802c7e70e7d3e860328fa09fb713dc7eac59f09e53e8e7d181e08fd710047ea475581761d5443387eb0ea221ac39f845f1fb63f8a801c059200501ce02c8072a0071cfc039424380b201ac00282429eb73d6c05d500185a63cba7ffc5e103c13ff60818ff89ff71fa43fcc86d0ff13fe604482df01b101be02c80bb0ea221ac39f806f000a3f1a18bc31701b116ee38b85ba9fef01647fb4f5d81763d740a44ff780da001c21c4ff586d60f8a7f9c06505c203627f8c0731f1a07827f4c1b700fe3fa27f7c0591fb53fb62eb84f69fd70d8c3c94fe9821a3f9e1b18f8a9fcb175c2dc4fd381ce12fc7e94fe1896e01642008fe09fc701647f0c45f08753f767ee80ba9fbf20142794fdd8eaa1d0c0374fdb800e01b23adc75b01753f6638b83ba9faf01640a44fd58cb2121a75fc5e11d7d3f4e232873780b21cda7e8c2a905f13f3e3a880ba9f9b02ec3a8886b1f971eb47e4c3ed06013f1e798824490c721bc43186dc9f8b039c3c94a1d875228727e1c059007601aa7e0c38907693efe3a187b09f7b039416687929f77016401e847100d93ee61f583009f6f178427b4f3d8356030406987170d1a0ee435983e506511e4e02c8f6b10461e4c121800f000a3cf27b5c0590e8e1d9c7b54f5b9eb609227dac71707711f6e42787da9f671b441924f3f81763cfc0f04fb1854e0c823cfc8230f3d1fc63ef87f09f5f1b1c19447538ea602ea75fc0bb09ee3afc3a84fad9f1a076a7d5c0c106413ea63a1874c828f04340a3428d87120a3242dc06510b53e9e040828c9f4b016407281af03b6051c7d1cf610ef91e76427879c9f4318942274f7f810a03d41608f7e9f3f07f42fc47398e7220327cec2e104bd216e170885a8eb31d6405d4819903220a443c4ee986620e323cbc7971dd20be27cdcb270b3a2cd27ccc6ef0b561c727cbc1cb07c53e5626880d88f1703c43c54f9390d61e5a7c8c3e506013e3e433878e9f1b1df43a1c8670e853e2e02d80bb1eba053a7c4c0ef01751f3e43987ce9f0f03541f14f858f323da417e474b90da1d2a7c1cf2b05f93e06755882a9eff013c04d4f6f810201741048f6f051e1e347bec86d0f313d6e7ad878e9ef707dc1fc4f5780ba3dba3c5c085008a026a39dc9ab1366088c4f9473981761cec3ad47338f161e4c39987390e7e1fbc7ab4f798eaa02ea39bc0bb0ea21d5439987370e7e1fac7abcf5700dd3dde1fe8f75817610ec3aa8f7390ce1faa7b8c79310461fba7b7c20904893db6200854308813d6602d8f588ec7016c07380bb0ea21d5439987370e7e1d8c7b5c06b0006051a761c0491d853da643687ae9ecf04347ac4f658116132c06c4f639eba02ea7accf5901753d8643387629ebf03ac1f68f2c9ebb1d8c7adc8670ea93d663ab8ee1028d1ed639c87b49eaf001c21d475f90d61d7a7aac05b00760394794c06b01763ca439f4f53909e1dc27a8c1f107f13ce679c878a9e9f06d40a34f4d87da0be27a5c86b0f151db6436876c8fcf21ac3f34f4987e20f7a7a3c7330ef207727a2c05d07da090c0ed878b10d61de27a1c1db1e8302ec79fcf290ef11d963b2884f0f213cf60a3806b1e771d7c79cc86b0e7d08fe044823e9e6f016c0a34f358e721e4a420c87510de2102799c0ed03b53cc63c980bb0e721d6211fc2e9054108de11b801d047d3cbe10482429e5b0be4795c0bb0f5a3ca643587509e4f0194176885b841a097a286c50d0e351cf639e885a9e4b05c41fc43dd80963ad21edc3dd01a60f6a791c1fd07f13c8634a872a8af315e43874f1f842e08643754f1d8dea3c6e2c3870e9e33055c1bc4f1783de06a23ddc86f0f753c560998f13866a0d4a788c6fb0e1d3c3e10880329e1b1be42c0870e9e13144c2bc8f089e1704cc7834f09827e14ca783c33706a515ee289857b1e0b04d42994f03866e3c0609d835290cb219436e4eff8dea1caa77ec64d1df71bdc386470b8c9a1c2a40ac87310291ef61cd839d06860a7a18fc8690f790c2e18f830b01b13be610e82eb053d3bde0fa809703493bd6174829c90e30b9c14f48558e32143635e887110e62152281c503018a1432779c39b073e3bc6044820f05d20a7a6ecc5590aa6047a6e9cef11ba611746ec4ef188e611846e84eef9dde335422e8cc49ddf3b9c66c846119853bb617e8eeb8f163ba643587ac8faf21ac3eb4ee788e6116c6644ee580ce112c38184489dc71fb4770c84f0ec93b7e2258edd8c2e18843754edb866e0d4276cc0cb01a200ca108c21104261baa2b0c7030ac2019c269844a9daf019c26984489dab137406c4ed38dee1c4240ec86b10393b4637a870e9d9f17b4766c4cf0a153b2e06982009d931954763c6f70e1d3b1603080fb04ea01e2761c06104f201e2760c7e71d7f21ac4024ebd825208bc01945678ace1b842b04ebb899a3ae6033840308953ade266850a9d6b018407e80789d670184266844a9d6313342244eaf842a0a72416c86f10593ab63188ea49d5721cc43845198a2e14640194ea985ee1b02753c333074a0e2a752c21505ce099a751c2f70561) (ReplayFast.packedGroup 6 0x1a7634e80d8a1c30bdc1594315862a0fe286fc2970731437619b8398a1b7083c14f50d98cde26344c490d7810602048684661810601f4040859f0b4216744a9889d12ce19dc33788e1131a26242fe8661108e1eac15a8221044623ac09f8356a1ab0c341fa50d3810602043368989131a43462fe8660a19f135c3554f9785d20e547cb50cd80ba1fbc7b98f351ef2432e0058244a193020c2618828a18f3bdc06c80850349419e0ed906701210276028809ca18b0e241dd5071820241c2692c0e901ba039c69250c38802119485a50c1838e040480850bf80b6150c4348ee3029d42f616783eb076942ee01e80e708e201b285cc2cf07d61d643ee83b4a16f00f422c90b5887642ce802806c9a2342cc63d80dd1a2142ce07280df186d42c617286c909a21aaa857c1c9022a0632856c0c50186410c2ff86aca1571ad43444fb384ee3eca854c35d1e6d429e08d83370319422e07d804b211542960dd83631e6d428e28d85bd0b2542860ae854d02f5427e08881c1033a063284ec23704720ce41a9509b88e6192284cc18d023a164a7c2c2a9040e3e12818c53b0b71181e30390308c5b189c31686eaa12f0b8c1935095881e103437550938fe210e2848cf390489051e1b181470eca092a847c81b0b714236266844aa11709ec03c50898d361ca2843c3e91f5942161028fc31e72092a841c4db0895420619a8350a0ff018c0e780d8a0fb3d2c83a507b8e92203427b5079803201e283bc2e50d8e0c9283ac35b200140860319020a0e7035c28250718bda0802837c3c101b141b617181d320253b560e98ed4a0d71f7c3ca410f821e0572834c03900d540ce0e780632065419e3a5877aa0cb012403c50639f8e10b2830c245002610ea82ac4dd20a9417e2018448a0b30b3435b86889dab0bc476a475d89b24162093c091024e1d743a6505d86be3d3c82dc765049141662ac844ea0af13642245017a02e400282ac7272085414e1af8f4ea0a30cc41c5504f8d661952826c5590891412e201854b08914126018842aa08f11d40394eed859a1adc7768244a08b150c0a74fdf90523f7a821c2f10d5d40ee81d83d8a0831d0c036503f89b63ae281ecf6f0f3540ee1788728a0730ff421d50178f221f241bf4f8585963e14147500f8e4e0bc41f0500b86be40043b28f4e9fe31d7c7a74fe981e201e27f1c38707ca0f627ebc74300e53f4e201842c9f9f12e4414479781020aa410387969f8f102420386ea9f7b01ac79d8f4e9f730b1404d4f45859a3d127dbcf350e8e01aa7b8c1010a093dbe7c7900086e70dcc371837a9edb3dc421d4f3d89923cf27a2c0eb1e893d6e02c8ff08f2f0b2c3cb4f5580ba3f1a797c05d1eb53b7e0338ede9ddf03bc805424381ca090a773c0831fa51cce02f87328ac706bc7aa45618ac2158a75ec1371d790a36040828c90e712ec7db486f859e3ee23f5c0830fd516ee26485ba90db0b647f4486b80be3cba434c4c11ed9219e3208eee90cb019c807486180ce405a42ec1af1fad214e0d78fbc90a312e47f1484f85a63dba424c4751dcd01ae02c806a80e30164038406d80b201b2147c081051d05fe03f817e830301fc0c0443d80be10f221dc05f0875024603e80908907020c241443980be10e2220c05f088110fe02f843e848f0174123424b80ba092a122c05d0489092602e8248829f016c0a7414980b605220a5c05b0295053602d814c8903020c240448581061212049c07d01250a460408290890f020c243484590d22192417c869105d1e9643787a4802b219c00a483990ce20e23e3c8670f8d1e1e43387868ebb219c3ae482990d63f3a3fbc86b10911f8e43587f68fc31f8c3f047d58fc61f523e0c7e30f811eae3f187aa904f20a441348139052204a3fac8290fe920fe42e88449063217441846dd90e61b7241ec873107d1f7e3ef885290771f7c41e48258fbe2092406c7df1019208e41188509043208c41d47cb90461f2a3c4c8230f11206e42788208fcb213c40d47c9909e1f223bfc84f0efd1e1643687e48e6b21b43c246dd90c21b7200ac73500293eb607280591f5940de1c481b705aa0ed2800c05d20013d3e086805b1e9d3e862668fa09f3b01947ce45798df215e277cc0891df121c604488709deb022477a4eb180ce3ac275bc0fd1d6d3b3e0808ece81470214051409f810a027a756c0651d59097e032825e892b022c24a426780ca099a131c06504c50986032826084cb019413242a581120a9214ec08905390a7e044829e854302241504eaf81123aba151c0890545112e033844a82bb018c0ae409d810a027204dc0850135028604280a0831b021c0c6444d80ce1132227c067089d112603384488e171bdc3854ed788163b5a81ac0fd1d853a960328ea4a0670bc47ca47978f2e0a3a7d6cfad00d53fc62f284751fe140c630280328f5321743d4502f859e03ac1f582f89ed30d6c3c747999ed21e620a3c1b700ba0d8c0a3502d804200bc225477180fe1dc2815c5ef0a15114603384508ee306043b88290a05317543cec51b0b311dc63ce87709f83040428347dd90461f723c7c2d900ba06dc7e0878f1e5d3e260da8f4786be1e4a3c7c78f10ce1f62400c7df10011dae435876a8ea303ac0418f890bca3d1c3a85027810e07348095025805e006c216407980c201e2811c11100653b160248ec4a043)) (q (ReplayFast.packedGroup 6 0x19b41924ff585da3fd28bfc0c501861c9c3584f4383620fa47a1517d8e021caa8bdcf1f04bd45c61f383009fb306fc16e8fd8a2d706d4086814ea2cb016c0de8758821306ec08490a8a123147420986ea9e4302fc05e840500aa00ca6fdc055085535be08c855502b9346e0dd814e9a1b4594344497389ae198c209849492d70194130802901b1257634a894d8dfa1ca249ec7070dd5245e20e89158bfa1832483c70107921cb247fc1c5222523760d281a3009a027a250c5fd0942196a46cc5fd105620f432d4859905e2162443c08501120c3411882c6811f023c46e891721ea221c2d288d891c7424403648dd8b3a23668618914914305ac1fc488183fa0fda047c8ff011e43d4450888111ba1c3a440c8810b06169446c48dd8dee238a453cd8106be383a450c8dd21ea343406480c70112241c4b588a10516162438786f507c6229c1d8893c920f2534483828b12ba25ae8b980cb0192022c04486df0dee1bd48b3495da18616944b5494d8762430c8b085a512e5241e46e8d0d0192031c0448907127b37ec1af8d6e920f45841f148978dfa3c82449ce1306be3612047d1692186023c8b58896811f224c47f88dd1a1a021401580190f3a241c46d895d0e1a24f48bc894d011e10642148d0706be346a705c08b010e165a449d16911252376064802904ce237477d49639afa0d7c70549398d8a142a46ec0c90052097c3288266912714ec8618907112623742ce88d891271c348bc80cb017a021401580190a0a10a48b8889312c2252c49c808f09d234b420d8962a2e316748b85179819602f404580850056006421684b322ef1b2c28551718b4a225a483c0cb018e022c04386e10dea17542cd48ffa2e2241c86188fea2eb1bd48b9c5890e1d15f62be9102a2e3032c06480c70116021c85191610b2e16641f186e10e1e45141fb516f86363c8a8b6c3b1132145ae2ce889291ff167447f5169810a021c8aa51678cd619b4357515f90621efa87ac085010e457a2bbc57721e945964118758a2c717f430751618116021c2e08596a2bf07dc0d250c38116021c28a85989b4300dc03546158c2a1baa69fc83f0fa5066625f90c2832306440cc4d0d818e009c3ce815c8323064469f81971a1906660cc8da0a2bb1f2c3a3515b85860c928accec507f1455e6d18dc7032634a23cec08b010e1e728aac1f1034934f60f883f69a17021404381f30349066669e81991a1506460c8819319e9454e173821504c1454679d8f36a29f0b84106826904c11b5e5348a5f0836293a2a2c6d50dae151210ec21b043a1baa8a6c6eb043a0e7a8a5c08105961d628a4c20d04da09828a3c4bf080211047fd8486a28b17ac2ea5143898610042205141821a3d7289fc083098220a289ec2d9037e3de289dc205044d44e609b8356a26f17742dc513583960e540c6513381fe44c60e280d8a25f03fc0e380d8a25b136c227512b8da21334283512985be0ae4107829ca24f146c87451258bfa1842891c05720c5448688980d9010e0e7a88fc49b093233da88ed0b30871446e08080f319f9446625c845f216610fa88bc6591f09445623a846b1b0d3ea6318826681233ea4048468b8cb21a2a889c08905d20362888c109021a33a27aec05b1eb9443e15582091f4d443602b8032a213031406187270d591e6616582f90f323e9a883c2cb040e0aa41475105898e10ea87ec0d7018a0984870c01d00f1436635c8300a1af072408a815ca1a7152c7bdc4d9089d21f6269887c9ec706bc7b1814c9ad3072c1ca82e907b1345e1ca8ef4865703d404f43238656030c1914991851619f47194989877a0cf41cc497d85c60f8a4a9c95307f1259e2c48712900707f44014953a0da17e24a3c35d1ad124ae2c485f291d704cc1a948e18dc60d4a44ec51b0b291986088818c863f19f438d407b863e22742d285a100f510c617483e0863f262418f867712a619842d1807b92fa259c2c1807a863f23844a38121086243644a986610b4625f44b385830a2a04fc29888eb082e0c7a218c431132201f404088470f560acc870866105ea24ac7bd897c8863251c03e80810cea434c33988e11312211c4a987ab0b460ad42188966928f251c330897c928f26344b39105128d26362c190fe90fb102c22548038bf217cc1fc906d07ed01ee4a3807b220e14b6880853089431834417884280f7128403d867711c101ee2509109128e441c02a8417024221f403d842313120c7c475812f00660ce4296807d01020ad411083508a5b1e8c41e90d8863f01f40408223056a1e9c18f882f069a1b6430844a1882e44244a3895321fa14b42d3889d027e128447088eb00aa020c03e89890856088c0188405047a16640cf8d168943020c03e86750ce226244c8898d09d6435c40184a08863088c09f88ea884f109c00f8430a21703dc04f5109928e43fc883c967220b168c4a986730cde43644c8898d108626242fe882f0c86107430651038df21c3a880c6e10e1d43fe28a8532a1fb259c2d18952a1f70cdc1cf50e180fa020487050f9866e0d5287bc7070ad114d619a90ee8a27144c29a50f58a2614ca879c33506a943c641e87a2891b12342cc50ef8e0e055c1bb465f8cfa197a876c1f707ed43ae2468592900720f440150e9830e1652873c31b07f1439617483dea1c708c484043178a2a164a183c307062d) (ReplayFast.packedGroup 6 0x46528efc3fd007a0d7c038873f0fce3d2c21d80b904913ede7db824891ef0d7c47b51dd9e7601b28edc6e906f1476619b839a90b709a442d51d787fa10f28eac10f02f5474e07b80a0a3a30aa481751cf89ae0bac33386aaa32b17ec8ca51cd88be338a8e5cbb911fb19f45da486791fa219a4bac39f05723bca424c8fd19b2212466f48fd92ea23f28e4c41f083a2932048c0370121471e30988590d7d471605c80b72387092c8e0c765029946fe10282d9049546f613b82b92377083c11c51b98a2a16528dbc1cd0cc146d63018032a367100c75851b187fe126424051af873e0f8a8d6c61d210521c610a8870a3570b641ad8f2e81230374048806aa3530394035442184e2187c1324043808611a43058420a34b03fc8d0c3210cea0ca28c8c03901ce01aa843c1b1210d45760e783e08d53083413346a78d4e035c35451418dbe1b941388f1f05c2098285bc051013542d600f8448a0cf114c66b4fb9840a465a012c025002e12a42154e97835e03ac7ae4e9186b235a270ec0df20cd373677184409b9714ec42e4d9d837a365e2a181489a97128c87f842899c7338c23584711d19338e73884771ce931de63b8c7d08a631e2633c06700c2317e62f8cb3198611a46644c5f91ca32f42298cd891cb11744724c4386c6214a39cc73909e93106102824a93170a2c753498381ce0b344148f5d0e7e000c035497588c6117c2328e9c92db08247aa495f85a63d5a4a0c011088124de7c78244922f333424e8c38921f061c8c849039b96117c6e648fd91fa11d423b8e9291fb3a2423c8e8c91f31fb47b98ee11ef200240a448e588ae32da461c7f90f1918f616c8fea8c7318f436f8638916f06bc673488b801a1102418c75f1e6d20560da91409023088c30945458ce619b424a437b8a8a2054328897b1186161c1bd88110a8a205432988b6902b230c2c38e229023387446145fb8026001485a45458bf6151446180d1019e03340328063101e469c1f0894911ee246c1d585810baa258a407c6f50e19151646185870a8917ee1bd870d1b2e338a2a2c37b0a8a1c3437b8d9719c625122a2c5450bf616744b68653117517ee4c1864d12f515161bd88c31116048438486410ad6019c03288e51282257c4bc8581083a25d428885291022203c4188815122e18344bf85fb0a8a25ec31f845f0d3e23e2472c4ed1b39222e445837b004a005c8d2842d131522de276896d0b3a260a445c3e506f6018c03088b702e607c444591a506f6019c032845f08d6363c708488b807203a40338063004a005c03587450f920e141c1835f085a222c22f846b1b05222e49b8123111522de46180cd00c6018445b89370b0205cc0f8888b02462394484835306ae1b9c85388fd017e0194030801718ce065c7dc8c3091fb23dc461870901a20334033806500c601841af835b18be314c2ea87270c7e251247cc0d1019a018401280170baa10b465d48b791860dec06880cd00ca018c0308d8f0b0222dc65d8c55191e17541af91a1120613a427688f90ce6243a45bc37b01a20334033806500c601842298cc718ae32441af85d5234222dc47e498b80ce262c22f846b1a95262e03380611886114c620490f80c601844b6890f131610741af8c549b3b167449b4d8f804a005c2164ce380ce01846718e9708ee331a671c45f08ba338a66ec6f90e19230e461837b00ce0194031806122ba33746ce8e271d220d7c22f8f1111ed230e1bd915d0e1e018c03385670dee1bec6c788c308ea25126c7c9011276116c6c749098df62422745c3fd216d365e06880cd0df23a2a461c06700c6018466e8c5f0a82331a1bdc37b0e1e0dec8ae80d1017e1bdc37d87131186194c2858d971219457606880cd0e1e440c745c6f50ba939e61258765029d261e06880bf0a1622b6339850486f746a4384837b01a2033c06680bf00ce01940318061004a005c2c385810baa261c6c4850b19ae3a2c456837306f20cf421683df1cf20f9401e8459070645740384d898ca61934461498781a202fc0328063004a005c6cb850b0c9a25144b28987085a107470b835f1b11365e03280631b2d46a62c3870d0dee468a70ec5872349363e033806500c6363c1af8e1ca34f1bec3865177830e068a49cc2b9064124260328063066a0de245bc41d12110dee37a806700c2009400b85870e1a0dec394893919ae3a2c2168e7908b246921bdc6f50e1a034405f91770dea1c34033806500c60dec45b88ad06f21b9c31f91a2a34b24dc2ce8940a34725ec2ce896492b716744ad4e23917e167445d48b78dea1c34033806500c2009400b91a31c3232548d28e23116d46960328061192a019c70c8025002e19442168e1308b225128d1c06700c60184012801706be316c6c5842d1b0a11646bcc8b70ca22512456c90d0ca222b21bdc6f50e1a0194031872706f635e48d186511219468e6bc88ac9c4711642168e129af301946bc835d06be381a6bcc06500c6359c1ad8d789b2f388c1af8d969273034405f8938a343019403183c906e5467e00e825e9fef1d143f6845f1fed467633386690c6942f60d890bca3373cec0a651998c521baa8cbc2cd1ea946563998244a3270a948c8c33d0735463e1fe845508714636102918b85b609128c4c4f12083410440451879db2112a8c2c5ff0cd5460e3129148a3030b9c10a82bd10e2))) (q (q (ReplayFast.packedGroup 6 0x1afa948c3d1249d2b762ce859f15b92b7e57185a315bd1ef61e187bca51f135424a5255841e4952946c1a3034e03cc04f4429803a00c4214528b9722167c5cd52898b92449a943c34307314a1606389e8972f2e5c941c4d50ba94a06011821f0532036293fc4490c7149f6031806102ed49ee043802913ad49e609a92778b0e43fa93ac4d509ae4822939c39b073a02241a25271810e02241ce434586860d140195265810e02140d347bd873a0e6c04486e30f7949861e183f6a4ab0b7c14f47bd87861ef41ce82eb0e5548061e1872ca3ef101424a4f678b0e1c4a5fbc05b1ecd2f46268850a964f136c22449e981a6074c3de4969867a27a2397d1f7172e25a43978bd10b3a2c9a5eec6511da52f3e19e83d107352c9e5ba818721d21ba41cd83d1164d2ac619e83d1073125a68fb8bcf0b3a2ac45fb8be90446480410d896915622e5c5fa8187224e4804244859517ba0a1c374839b07463e6404b887522261e941e08ea316e92f3e5cb91f717c649542d18bcea4ab30544f6c6f7030e449c900848b09121654438920f0dca487a4f1c9ed0b3a16844f149ed97c616944f6524f867a1bec4f451fb9022216475451f7972e47dc2548678a3ef145492151f5877a0fda6fdc16d07ed2f465c1925324392f1e3708f1a8e5f1cbc8fd4b9788222e5c2c185f10996493c24a8515080a14c25cbcefd082219cc8fb8b970b3e16844ec4b97979a169c4f549f18446280a36cc6d9069927a68fa839893bf1c1430186ea93bb0f843de404d809a276e07a809a93a71b9437089d293af0e7c1cd82e9053d274e12d863e938b11cc23684611ce126ee28a89ba900716144014139827200ca4ddc53121fe26c62028dfa935f16142f849ad882e048429b49a99352167c2d089d693532f2c2d389e890cf219c5e885a713e1219e2cf85a113b520f641e8adf0b4e26c241ec59f0b4226b232dc33d0df61baa308c22313f5104e20f841d172d1046339841110ce19cc33a9265178e26bc33a867324ca219c92a867313a6104c4e2859f24de2772209c47f13be19d44d4822324c217f433989d31396106c308882b107a196c1be89e10cf6104c4dd526b8a86340292ac9af10ce169c339926b16d249bc92a526b8ce6297c90d8b16935f19d4339926510ce2b742d389ae90cf19cc93584118dea484c4338729092a25cc208859507261baa8fdc3c323f549ae2d1926aa4df1624902526d90421fba935c6750ce649942d28efd0ce627621bac33d13120ef437d887106e949a600e8f9ca4cf16ac38c526584364802931c6fb06e9104e33992510cea18e420988711311104e382867324a219d431a86390826097412b8495018a132c19086d2a4c319344f0525f86360fd292ec25306e5496e3828378a4b316443754097812e07bc0d2430b86160fe290dc6fb0f0d47d643891f4a4131bd439452078ca6203a58bc37d162d47b641791ed0c1d48160fe85f2a3ff1b8c38647878ca61c32247c7050c69089e3c382268437481490391ff10e2022c9048187034a035c06a848f1db216540d387bd04361b840af81f12435495e3708594a40b00b4017920493ab275492a89d30b3e277292ac5a10b4e2f024eac5a30b3a16944ea4bc7978e169c4f1515fa2be0d32929c3d10e021cb2928c40b09a612528fdd1fb0e59493e251852ca49b1bfc375524b8dee18fa924c4cb0be1491e06a83e0a047022c2988533080a408a922c843105e2452921c5870a6149060e583dea47f05f40d2523d8a3a00ca91dc1d5034948e637883ab0e3548de0f280d8a46b0f4438087308aff15fc2af52338202142a397c3c30e5d48c60818328a45f1bdc31a4a4994920df4517522d86fa28c25dbc67d176d48ae33e8c16a45319f45f852278cfa2c02912c033068a488e28f86ea90cf1bd4844484990ce212287bc51f02b643da593c37d164d48860778fde977747540bc48fd91fa2eea90fc4490c7d48761be8b34a4370de41f05219907e21dc38d4f6380b63d8a90bc21505ce0a92397c72f0e5a1bf48e7521581860304152802d0319484e37a872ca4230704100520f85d61ab28c4c0e92311483602b842aa14307448504f5b81d23d6a8efc45923bd3fde0748ff6a2f3430c8bc5171859e45c286cc0ef21b144f602e913ca26f12ec89b511981d244627a6c0eb1e9942fe0de90bea18b0b5486250ab898e42aa0a3c2d9028d3f161668fc49ddf12f477751cd89c24732472c46511c946f60dc8180925707cc495513b807644ea895c103225544ce1719132a28b071c8a24fb382063eca854c1bb21510a3616a828c90e703b4439486f81d621ba3f5c4bf0fd516ee0df85ba90d70b5c435486980be21a28d8c0572379450625b91b088430b842104ff5839e3fd27d4c2ef1f51403e0e9900ea0e3071c838486581f621927f4c61922813be60228fe89d5f199477c4e3985ce3aba71ace391c6a116465051ffa3fe481c04f520b8c9e112a904c4950062104487482a2a40f007400f9205853e035c24a5203830e165a900c1870b2a1ba41cf51ff8186031414f8031092947f626e82eb01b1412e26c904aa3f71b8c1cc51f984460ad28fbc187237147d619e8374a3e747bc03d51f18dc21c428f7c6511df547b6320870ca2fb0f248be51eb85c209928f4c02d003608ea8f3c20d04c547962fd8246a3c71b9c31d51e181ce) (ReplayFast.packedGroup 6 0x20525b8ca3f0b3a290a5b5ca250b3a28a25b4c28b1521292e527859d14a528ee3828a1b0dd528c657588ea943b28c451d83a5149527a64f48a1d143d2cde8508172966b39146f582a91c5d2cae1bc8b1982321baa576c707244504b6096803295d70ce419d803294370cfc50d4abb83a205e250dc341006527b6267850493d30eac1d88a3293bb0bbc130498380ba260a0f2c18303ca068a4e9c13306ad26ee1f383e91b8126060e385d483df07bc91b497f943648b4525497986fa28a2423c3bf20dd210e33e8854908321d4416891490331c0c31b47e19b0a315422f8d828f7b435c0d147a5818603041f047a38dc61c3a3c1c40308991cbe1ea83508e3f2de4575837d16550e762fe8223065e0e72379c5890bf11b7635d8f828b971c0c37585c78c0246d22a3c60304a218ea256c1870735107e0188238882320642a343ef901a1e0a1eac22d046600ca1e9c7071e310dd62568ea2856749148a6421b865e104204cc41f083a2e6204bc099030e025c94b85c6812f0f4c04b80991e1a061c3de8ef712f20f5437086e50dd20e6c1cf83c110e2444c244920309b2137431f8c0c813302641ba9291043502661e9809716fe2adc3398c1105ee303c0c3809917f60dd4948833d249e304c1cf83a30cfa1bbc143871b10ea21ec3d287e105660fbc046923a86eb025c1e98b3116fe4a7c1be8af2812f4a7c04b83750b8f061c3de86791e1a2102287cc1523de29ea1bacf0d06ea0f4c04b81870f7a3bdc4bf898107aa1b94374839b073e0f0443891130912480c76a84d92496305204bc3d306ea2e0c94f8af7012e143c10d409787a60dd404c8bfd030e2e0c55d929f15ee088c4bf867318360bdc2e38c1d07aa1bbc374839f07360a1c17483a3012e0ac41be87a3166a3aac1e7871d224216a45b445c787a60dd494f8af70a1f4a4490e421b8132086a208c5fd0a221b7441587b9224a149c1a6439d8dba20ac8b141a78dea069c0d2816d0e1d0dd678683748133449c2d4837b0a36061c37c872f067a171c94485cb20521e744ee80c3224e171c28d81870df21cbc3ce85810132494424a8565003e4a3404f89ec8133061c245809886eb061c2fe83d3073a0dd43de9297108226ec33c850f0dca1ba477b927b07360e7c4eb83a307820efc14388710046036424492030b52137426c924b108a1c7c8a68b3717fe2bec3798842873b49e40c383d3073a26ec10d86e50dd219cc93d839b073e275c77983a3050e21c41748097082227749408489240616a426e84d913a6211438f8c18908b48ac60c4411830e26ec374839f10e20a1c93d821b0ce6104429086e50dc20f4c06a81e513d244040d28597011a11fc86888470f5647e455c439d87a61044948839d108a168c5b5837d16312116590837d16e1104693c818707a610444dd821b0dd219cc1cd839f07460a1c7858afb15da2be4377867d243110461e98f0b073a2b7a1e9cf0d108a3c2c20883d3030e26ec42086e50dd2145433c927b07363bcc1cf89d71dee0f0443892810912480c26e84d9249643a2422d2b1244e0d2420883d3030e26ec37286e90a2a49ec1cd8ef3073e275c1e088710b3a210433c88451dee4a04244920309ba13649258bee9083061c4dd86e907360f045cb8673240621042ea4845830e0e7c438828707360f041d189d71de649ec33c8ef72502122490185a909ba136438f924b24511bce19786f310894ac620883d313761b8437286e90a2a4ac438681f125671b341fc52b1830e275c011839f10e20e6c1e086791dee444c244920309ba1364925859d17e5489e20892b11e160f4c0c389bb0dca1ba428a927b07360e7c4eb8023244e19cc56e522790e20a1c1e083a3030e19e477b91130912480c2d48ed509b2492c2ce8ae7244e1c7a958c3d3253e26ec28a92af8b3a2baa7c0cf8122c521060f880c511b91c7e8a688410e3d4a9e136870ca50b04d42c38532a43348648a6c5fd0cb94406907921e895b12b48b1441187a6061c208821b0df21e74893851b0b96171c2cc872f24a2125419e801f13ba4a34061809f0b0206940af85648437061c4dd86e10dd2275c1cf801d10e24a3410d92850baa10c4062809f06f227b60af81a48823061c20886f90f3a449c28d85a90b320dec245872f013302641a2472fa29a275a208c18707a60f5437086e9073e21c42089285086244041bc816702c6068a208c18707a60f5437489d70a2a3c2c04b839b073e0a1c0118597082227b424488ff034a023439790e9030e165c23f859d21a2211c3d58ae523f22aba874c59d17cd1cbe3978afe8437061c10d85969377061c8748599250a4a0a256c7ab106902660988099034d0f560c3859921d2122494285d487a726ec1cec18725560f5437492a70b3243a41ce808b095a16a42e783d3034a0dec0f780d8a55b216436052a786860e4495343d5a55649ec4eb839f0736008c17483d5012e0362955c5cd16d312242cb4b1787a63bfc17590dc937726ec0c387bc9377167c2ce92ad16d2061c4dd9291162d2da69558b68a55b3c2c56e92ab830e26ee28a85990b0e26ea954d09508a14a9e77f82eb053d4a961be8a42a5471bcc2a352a1818a175294fc187252d4a7606a8504a5370bdc51f524d8a3a493294cc51d0dd54a5e19b8ef31db54a562d48568a47319f491c4431873e10c41cd529385ee)) (q (ReplayFast.packedGroup 6 0x1844522536588be114c65e536388d23a229b0c01d006210b29afc5a50b4e2f129aec13f24c92586099926492974d744b0859f12954d762ce85a312a1382e0658e0a910f43ec443808ea30b022c0449184a6b71b8c373863499c719042328ce2a6b31bec38853578192031c04783d8a3c71b8c8f153558e2605bc470c8e10e194d4e676860b19ed4d4604580870dc2166283cc0bd20f1459e06580c9011602248b3534f8116021c32085990dc21c329a6cf73087543ee044808721f54c9e37e85ff264d4d2e17b8ca4a69308c44e95347805e1484972c59925ca164a244c4890b7e164a1cbc3970dd51836321860ca68b3b6c783805305353e367c681e28f170d7c7d142bb85761e2a9a1c5e1036607829a0c675011d3efe7df8300a67f081412349f193e229da253c4a701ee132c283533d83ee17ca99dc73f00d54ce68028070a66f1d2c0494f2b81de3caa99ac33105160e3a7c0cf81063d0a6e14b829b04714cce76b924aa66318fc99683650dd50dd61458374a65f152c76b532d85da45ea995c3c307e94ca628a8533236f16648db8592a64f1a7c31a5049803a41226f7c4eb1bdd286e50d8032a64b0f24483917d07ee0fd4911c4dd24454ab695686129a33073468c52f180b2016c02f8c568e3b06d40d68c488adb4bc47e144118dde104438e40f18a221bbc7cc85ab0ada1042022c04501e1442e027910aa6470af4191532180aa14c298fc3b106660e2a98ed259073d4c6e26e92fca6330d6c98a531781120bac91d531585b209225a2cb8f168a0ec4586531385da097a988c4c723294c3e35386ab09ba1cb2986c2eb05494c2e266844ea613194c38953078b061c42971c26f25c54c0e2639302a60b33dc6778cf9098e0814981c3fd08aa3db2980c0d90052097a97fc03b00d94bf617886aca5f71dfc3d952f9843a0a7297bc61f04c14bd63da82f8a5e70aac16582f8a5e33efc17c4f8d9f1a01aa976c4af25d94bbe3bf81e0a5db1b3c0818506a5d7030406a8506a5d304640ae51f7899647da96fc01b25bd4b9e199838ca5cb07340c652e386d60fca795c2d11e5643623ccc20705521e62970ccf319da1e5c67852df805e10aa96ec0fb07f13e8e0d78fa31e6d457e8af8810a5b70b2c18052d9840a091296bc04101254b56251859892770d7c49d52d380a212c404f421f9efe0aec10f52d1842a0b9c12f52cf81f64b361708328a597134c2058450a59308dc80e833500a60d4a963d18d0f2a20ec32252c5a19a10ec961c00d00263d52340c4c90d1d16be34085af0e314b061778264a49316fc9248592a57f12dc27952bd80ae08f295dd1ff06a14ae612a80d890b32bac019812906a51836275841b0d7a216430652b5a56a27aa95bc13b06ad4ad68f789a2878f07a41e383f2a563124c2c9529f80ae370294ec06324e6045401951e1859a478294cc1c10319402607790089e9307147a44fdd80b23f7294bc6251d71010e24c8042a4870d7c800520f897215048c7501181fa01840e99010a08b022417380d89c0b12fc20084389b8706d40a44d8f837a41126aac0fd0bd227b24b7c667241d256e6e18dbf0a86355245dc7270b29005e45f80171da2161c2ce880f117619444b2493181ce01b200bc931117e005c2c3895a9263005c45f837b0b0e247e2d5896e91df16ac1bd48e7806e3ef200bc70f06f6005c48f88bf11de1bd437d86f925320df447348ef917e16ac00b891f0dea1bec477837d1221247e45f837b0dea1be449885ab123d319e26382051ed922462ce85a1112125be2ce896e930f195c355493b86ba3812012c0e503b63e340364017804a1be41bd86f5002e1c2445f806700c224ec4c38d8f18ce338c8e688e51293116473d40178df6033403180610042005c94b8bba927724ec2d58948804b1be437086f501a203342ea8593004a490a94cc9010b5624426b5c35d06b635aa94bc17703e2050a4bdc06500c61b9c36f8378917f22fc8f7897aa523150c40a528d85ea0fd2945c2eb043a464a944c63113b94a0e789823aa1b30b4486c50c5836e43127e2c35f1f8949fe37d91729e7b0b7479e50b9836242e247cc05b11f149ee1ad91bea49f0b3c3ac87b522e13db67b6918aa23b11ac01e806c9fef1e443a2806b000a091240acff708be3b8442e801100064472348c07f102913ee27d869109293c3e0248f0ea4271bd439482f1242549161188350a47704047ca469d8b0a14ca34dc69b0d3948de1188edaa45b12242c9522ba132165a913d21d0e561cb41fb83f524470b94897521d879a0f2c06c52058b0a481290cc0c3018a1ab2814c0870116166250dca1b15d9382e043808b018e40a470552038dc21b8c08f40f181e2027a8dac171035126ee4dd8e4507da371a893c6e70dbe0dda890c62f0dd53c5e945859d0b462e4a383c707253138ae0ce8de7a3b2071421842b185160ac26f1c08701120e7a6e0c08b1b81348e0998f169a33074c1cd42af855e38ac69382ad1bcd0abe68c82a9055e348a68ccd190556378a54dca990b3a2a6a880c4cf0ba924f628d893c9033206493f4f1981ae3c62868c2df053941be060929c9f57034c7d54f19818a0c8277bc20f0545370620280329b0b035c14e4c1d82920024414428f8cb20a3a5ffc13f0a6e1ba41a94a9785522a5a5fed2830b312fee17886b0972f13642254b7f8a86) (q (ReplayFast.packedGroup 6 0x1dfc7a381db19ce063c9d2835b19ea4eac040807f19e233a408a9134a75720a47aa873f000a46a29d4c081010633c467d84cb22254e961248f2f1e96000499d483785b6131c33d8241086640d4681863900f620dc2308cff02e205a46758ce701d606bc1af8f2e906f40d468186b7098e192441b87e71e964ea29c9c6b901de131c9d29393098e3dcc7c793a988764e9e009918aa74b42ac68193a318520b6c22d8ec319fe03e40b48ceb19ce0fb41af90d91dd609229d1c0ef05b64e8622f9310a3ef128c8fb42a181d606cc150539f8552213a9cec4cf00c203f417887271daa4d3c68186c50a0e4e5633786aca72312fc25c8cfb19fa022c8084f71894633da04ac4d9012a0a8407780eb19fa33ac2f693911d6719cc7b840958d6e0b3404a8ce9035a06d475952f982ca339a04ac09519e2257c3ca87df0d1219647c8c58f19f5025626c81d300c20ba4889839501f2163467581af19ce156485790d706de025497c4687814e257c3ca87df0d0e19649ca8cfa9d673acc67346878d6e4d3c16690590d0e131c25e84c90e2a33e467e8d0100ce074c9cf8005041233c417490c1202233ac614939d00da09243a383590f6a3e441f0539f8d6e0b341228795107619229cecf8f0f623f22150c6b7059a275c040807f001633c46748eed048a0e5417482a70f2a0a843ef86570d11275e166805d1eaa1d647c182030412208c1538cf10d12345c77a86570722275a9b7c8e326dd4e560d580b7272a138440f911b24a333ac0d681b32731207e20584d300ce1adc33d934f059a444c678820912be3bb43c887951e960aa477087df0e7e33b4344865724a2128c67b90bb18523ac440f8ee50a76146c6738f0f06be041c0a553958d6e02dc0d582cd19fa42ac67c806709a6102c9cd8cf5272a444c678895f0f2a20343ef90090d12125c32b8494a73706fc0db9399a0d634029caccfd215633e426980670c821adc166939519d206b40da81b919d6339c68085592596059c7695395816e163c68081bd0366339c6758115272a44d4678895f0f2a20343ef84f70b621a329cac0c3269e07ba471c0010016238a8b8c1c709b2019c318861d19de340c166934f22e2430406c8cfd01f230a423b9397272a33ea9cbc083096e01ba9cac4d9038e019c30e8d03269e45c406c80f9185218c46778ed70ab23f167e28ce6a2e31874681863119de0bc4175869919ea33c44af8f8f0f623b3c67e86bb22e14e460778ecf19f93fae7f58ce6a2bb06b4835c58f19d1212e25c915d10961fdc7b98805087640241fd801307fa125c8358cf6a2bb1354045806503560b4435c84b90d1a1c542c78ce9036e06b40da8cf519d6339c176836b01b207e48ae506b89aa022c16886b909724a3c2c7865719d248340db81ad036a33b467a8ceb19ce4e44677868920d609129c8c063035642ac68186b901de0bb41b580d901f230a49ca8f8525a233c27efc00d05a21ae407784b900be1d6c7ef880d272142ae22e86b901de12e4855843b1ee64e4a855c6b901de117425c90ab272720249c950ab87fa33dc00980070d720b44077939705fa0a9c22e84b90e863e3c0368245185233bc025939919da0aa467888710cae42ac3fb880527254e66135901ca72f117416886b901de12e43d887ad0f6e3dcc3fb880d220a10fc855868d201213dc1fd84010b56195c24b8cfb251e340295eccf305a21ae425c80ef08be4e5c7f787b505fa0a9c180917107da33d467581c525793fbe3f787471fde441295ed31119de0bb41f2820d10461a3438a8e8b07be33dc78392bca72f33cc9ca806905094e5616880ef08be4c4467786b9097209b4676803b00da1d244069393a0124e462cf84f6a71f0c041f68ceaa5ab05f40e7806325aa30a40b48cff08b611542308cfd19ee340c07e83dd099e444c1398cf112be33ba96ac06908c6116422f8cff19ee33f40b390a1003600bc08c92d5085542b625c84c719fa341476a872712e613fc856538d9f8e00ca963c209231544de16e84bd089214ec2ac85511a0233fc38b81bf0d1a44dc40d884c903f3414758853b0ab215446808cff0992207c67a82dd0e2e06fc346884d103616e42ef8eb382ca33aa40fcd051d62156468084c90aa233fc759853b099a03f403181cf222633c416b92c70c4a33bc104816519d606cc2ef85b5126e207a963cd05039e03f42668063222633c416b8eb10ab23404264855119fe3acc2aa8ee51a064d3c06c82ed19de206410485ff048a1e543ef86890cb233ec44e9251022a128c7878cf719da4d4c23692c6a7174d3c35a86b719fa33cc1718860a4170ff426384409fcb14ec2ac920b1a02142c2648717037e3f9230dc4bd01d21ae483d80728c2b186c30a4095812a06a25afcb5f1972117c73b4b5f88a6116466a4b45968a2d7c1d28b3e960b2d141d583a916094e262a785490dd54e1e2a985571e3d353e6a78264a70b03940ed4d4f8d520a1224ed3831a9e127467e5383893e126467d504181d2410495f538189b64a24318803108a14dfe0d7937d8a8205329bdc4b90bca116c27b5379803e112a9bbc4c910514dd67a593738e7e3f0a9b8c499257e196440387f909054afe24c92bea6df0b6c0374d6b809601e2345c2d70d15258e6b58962a6db0e7c0e58398a6d71b9c33291aea6d316742d0899ea6cf046c0c646119416) (ReplayFast.packedGroup 6 0x12fc26284c719f63404682808b0e4e3b542ea85e927f91e3e0ab8165280233f43c78cf506ce0dbca018cf9098e50168e282f11a09500e84a8eb0a803055ca0053fd82ae4ff40bd80fd19fa500625c84b719f24ffe76b8cfaa7fb02ac05b911b01fe12e425b84bb097a33cc67c8cfb1a0234148b892ca8f1f1e3c9fdc0fd02f51e3e3c7817aa7f302ac05c84b508c612fc2638cfb1a0a022c06c82eb19e2082412593f79e7201ca3c7cceb02ae054c0318359096a0fa49fa8cf9097e13142638cfb1a02341404580d905de0bac6778cf10f1e41aa9faceb12616007c5ee8078a7e7102c758510d9f8e44329f4c0651f8601ac6768035041a00f40198fc719ed3f2602f84b7010603b49f4845308b633dc67f908b19e64bdc9f888290ef21eb49f184ed1f914fc60d793eb82d2339a9f4c0ed0802017c25b808300c24fac67992f727d21fec4048f79036206cc0d781ad19ea34046738ce927e24dec9ef53f1810e12dc35986b91a0a3b548848657090d4fbe1b58ceea7db1fe48a053eb89c211fc84584b3223e09ec52653e1a7c234029f4c4b7269b10049a653e781061174681845319ee422c67992f7277233ac07684b900be06cc41493e6a5ef0b2416582cd05a233c46778d05042a09cc97b53e7a77233ac2f081b308a633dc22e8d03211633cc07693e4a78f0b3425c805f01de137426b8d0119f6020c9e38ceb0366178441493e58ef24f8e1f681e0a7c3150c29e8ce727bf05a467f53c7810612e402f93b9278e3dcc7bc81bd25f14f5e9dc805f19e603bc01d806d0e7e1f9c7a593d719de0b3410293a3049634141ac84dd09ae340467d913f1c0a06f40dc853b19ce435c67453d7a77233cc077803b00da1d24406873f0fce4f5a9eec53d19ce4f6e0b38cfea7b333cc07782d1257a1ae48a982fd055233c29ebc4b501de3f8467d84d71a0a1ae42d6c5ad09ed4f562a19146a7a700ec0cc53cf82ba339a9e6c20d19da4e448704a0599e233b467982c7055228129c8c01d0062086410b9391042a088406280f901fa03ec67982c7042a33c41548cff19fa33ac2f2803108924e1c2fb8a02a7234e2422480c500f149ae76a926aa6ff08341358260a38b13149c88d008f974714677937f0f9602a405a80b9029a3b843a28fc31852352c67e845b087d4dfe3f687f11dc21d248b5937f029605346748ceb0006029c0dd81bd010e01ac67a8d0118520bb450090111a063d5e9de8cfc8f97471467787cb1852039c2318fc30e7e1d7c0a5814d002202dc21c47cb8f9612e422d80ef087200347b18ceb14023d5c68147cb99fa352c05b84c7098a05346828d010ece0bbc9c887cb241f33d41f383829a9715ac8c78cf700960f741398d0308c2381421c8cfb07f6352a8e2c2cd06be4f3c1028c411a0a47143c887951e963b843f8873f22d64dfc0a5814d19d233ac0088003014e06ec0de8087087201ac67a8d01277230a4178901119f943be5008cef01f205c46b58cff19ee0b341af90ef19da40d467e920f0fda1fbc7708f3527994f2e007824aa1df0d7c1028c41238a1e543f8918e94030bd49c18d0501f2018421982ef0c3e09cc8a9826104ca45240b88cf100520cfc67682c719fe05941548ce70a8228042b38ed521dd4e0e9e2816519ce4f2c67993cf19de09cc9e2816519ce4f2c67993cf19de05c467f84c701f235ac67b8455231e1fb47b98ee110124e0c1ac835d19ea0bb48cf53d1870e0f8a9c1c0610296053488881ab037606f40438cf51a020bb480880d919fa13549c19008a79f0b44263835f04921e443ca8ee10fe225040a553cba78a131c8458cf702e233fc22a918f0fda1fbc7b98ee11e6a20249e58cef05b60d7c9e6c24b001e052a9e5d08b19ee09ec07c93cb06b249a29e5c0f922d6053467481ab014e06ec0de80871fe633d468083f109aa133c9678cfb19fa1acc95f53c99fe64c129e3ce05278b4be42a093b6a78703e4030902101b2339c0e3926aa78303a403653bf859e33d29ded3b71eaf4efc7ab93b909724ef29dfd3b9097234149df93bda77a10fa9dfc6b50fde208484d53bd8a824be27abd34f01f24ee403084b90fda1fbc7b98ee11e6a20249de93bf19e63d5c9dd53bf81f201841729223226603648108d0119ea0704673911106ba363a9dec7ed0fca4ee426e8d010a7a17742ba53bb81de1aec27b4f578bba34040e380d905920bac1778cf11eae33ba9dcc45f08b630a49dbc17119fd3f7e33391cf0cea21c2425c2a905f91e861f392da8b5b117c26388511fc210fc7ef8cfb0b5a212c68042ff8cb20b2c040910705521e847be87df0f5e1d4c34583ad05fd467e8cf8078a76b33dc9a98457220a49b4322526984de49a403c53b3880219643f591470ff6150c29e8f7319ce33fc882846502d230a29d8c45d27573b5c67c50899e9e33a22c8c35907e233ac2c881af22223cda78cd3af19e202249d58c2907ca0fb467982e301f64224674807f1e5e3d541af820519ce33b483f827505723c62844c0fb05c64ebc67880610482021c0e580d9072a35a492083590e023cbc041807b19f61a9426984d50c72422413d8328a75f02044b653ab80ba4eac9d693a5010201fc1f2835919e235a4674538d80ae06ac0d981b1035e06b46808cf519ce33a426785e90a9a018c04381150baa435c392858d06ce08449c653ad9fee))))) (q (q (q (ReplayFast.packedGroup 6 0x452c41186890d1a196438b8cfb13da34029cfc1bb00b60d8c73c8f791f163e3c9e54e798012002c73c5137888a44da686c0810412465a4f6c4450aca341429d80810592030c2ac85bd0b1e339c674805b036a50fc679939f13da4a3c67e86570d7203bc686539f8b1e33a4a1f8cf305924e7c2528cfca87f0b2417082e319de33d4104836324414e7e0778690a443092c3b2916aa3871ae491045659a0a030c25e84c7099233f467c8d010a9616f43858ecc812b339c0de8d01036a33a405b853b041233fc8e18cf505c633cc1788d050e06035c06780c90aca11142c78cfb0cb24e7c67682110066046c76f8d03012a1a1c23c8c28a3870b240dd836323854b6667f82c90096015c6148ced01d211d497f873f1e9650fc67882e725b233baa1fcced050e50dc67782e104aa33cca1ec2c7055227f2a1dc6b30d723e0e2858cfc904306bc0d8875799ce0dac67a4645810218c467c805f0c3e340c06d80c50182030c05e8645185203f407c941519fa33ac67984b90d760b2c1548f8305fa1edc40693f126f633fa322c207044218c467c861f1a06036c062803b08ca01b40cc873f0e821d1c67d8f930c8a1cd43da8cf305960aa4883822905fa195c9a986bb080a33f425184948c8b040c67e8645097212f467c86311a09191607f8ceb020633f406d80c501821d7c3f3803b0102191467c845f223221449e0853b00221d143bf8821016a0b5416b8cf51a0a18a43178b1919ce150c79b8d0106b21c9c80785d507ca1d5a58cc36b02ba045c58c482180b2158c4148ce7035a06c46748cf506d6435a322c0ff19d6040c67e80db018a00ec02c80810c6218946828d0305ae11dc2b188292782339c0d9942904421cfc3a38f4b104250dc67786310c4a341468184770d6a191482f9352a86f081c1698244a3373ce40364fed81f630a401d80ff19d6040c67e80db018606bca1b8cef1fda12dc25c943919f633e413392cb06b214ec8cd806a9fdb036c07d8c2901fe33aca1b8cef035e00ec04080c501863fb467c943b04ce0d6403585630e7e0b543af8cf5029a0d941b6853b25513fb607f8ceb01f630a40d7808100b2040c67e80db018a030422f88150a864bfc29d8d010e7e1d243a18829101a4ff416b8cf51a0a415439386b31fda1752a1dc031018a112aa1cc4b7097212ec67d8cf91a024e1c9655437835e0b4c7a34fe385960aa42b68fe31f4d4f3e29d8543279d50d60de81b319ce33ac0b293d7185143de176802d023643dc3758aed0e06099a87bc02f005a021c17680650c52099c84190f722ff3b5482a866d22fd50ce3f3875f285e0d641b59431829a339aa17cead1d4a33e430f843f285b1194681542ba2d6339aa14c5591a013afe25d8ebea84f12f467e54238cce16623a8c3950b1a019c0e984d92226036c3a88cf301f630a4a1194259e8e33baa11ce39061e4b448a9870506ca18ac37547519f22508c1ca858d09b2074c88980db05d2016c04184b70eb620043a88cff2096152c67b911f08920ffc2418031242b195c152475181b6016c25b808301761dfc1ca80890bca1d440f0818f07ca44d490a8d69003600bc2ff8a3aa847016c43e8b9721a633ec0178cff226a063c3a8542182e233dc259911f19fe507e2338a4ca83b14eca0e87911dc20d7c0a6541d85b60d7c124541b8022004c0a48765048950663f687ef1dc23cd40a4800f0489307640488051ec23072a0bc62521fa112aa0ac06101f60362a09c35906d63d3c67343b78e2a0d641c383d119ea0fa41db541188be118c67e85e919fd009603f80af000233a41da8025281f0e1ca06c18f0319502e06d8072a81301a407f817302ae040c67e80db018a450482f8cf91fc2117c8025141820633f406d8cf7223a1cfc3f19140a7f3176c0f0525983620b3c414519399e60754034810502f6036c06191a91f8600d40028ced271a465c677820d04da4a0c12f503788ca10ec802d00500e53f7e1b58cf505de0da41b8824302a2054c03183590116135c06c80db27f233fc0b38ceb206e33c410a86671fbe464c3149258a06f0fa40d8808105aa02ec7a187db031e40dc1da8ce9070e06329fec08105aa3de29fcc0db011601a42b5817b01fe33cc9fbc3e727d21d149d5c7c9070545c632b92e08487054c0318359096a1e3c614824319fe4ff48b88cf9097e131c9fc8cfb1a0a33bc04582ef01b145c60ab84b5089e018c0ab878f048605ec8b88cfd19fe30a4055815306b24fdc68284c3099233ec680808b2756430412e8ceea7ef4c5c318861d19e233bc681900108f24fda8b8c0ab016e12e425b84bb097a33e467d8d011a0a022c965922322e233ca121c78f185202ac05c84b502ae0d641218cfd097212dc25e8cf919f6341482f92cb19ee18c488e8cef28031cfc7a5824884871e3c61480ab017212d40ab815300c63edc67c9401098a12fc2638d0119f634142f482430116175467787010b160da417786eb01b225cc331862909fe4c3a7dbc35920be4c2c2248cf70e0a425401e83691f6e33ba3c7c1690f1d4eae0ab94091a024eac121c069016e02e425a84e102ae054c1ac940119ea502c675817b07d217a42ea871507721f643a18f8f0485502e031816722364fe467f5409898a4eaaa03c35927493ff616682d319e63ff4678540389a21c9c2f485d4a803055c0a98063096a) (ReplayFast.packedGroup 6 0x12c67b804926a6007c673822919d6208413782e1269e0d640ba8a5508d2115c67e8cf90c622184758862b1a0a14ec2a59389029a34041b2876719ea1f744118f3ca0330dac1149019203633f280cd08b19ee0dc41b48fe90dd608a4675836b19ea0fa4410835901da4064312902108a633e280cc26f05c2406413050218c4a187c67c8d0500be12e41fe82dd08761fb47b987db1ef20ee403f871719d216346804fdb81fe40820eec4b9007611dc9e08749101a03a40ee8d050d6a3f6a0eec4b9007611dc9e0873f0fce135c26e8cfb1a02381429e854319fe339c01d847727821d143bf80e902ce33ac0d985e103ba169c8c451cf82fe169c24051a181d24d0a7ffc4e104e609c4136861f185233cc6928ced0076468467c845f09724f0439f87451f261f8c3bf91cf27ae13746758d0103660fb47ff51cf99e60bbc3558657220e33c48e78cfb0802121a8d0c03b0c3e138426d8eb9234233dc32b846b27821cfc7c987e3220e33c48e78cfb093a12dc1ff8482a3af1ad435c8d0304e233ca8d0c2ef09b61aaa87eccf707fa4ed2877c26f04e633cc8558d029e3308141148ceb01da06bc03082470f223b84877814d1e6e3c641f6854322220b6c6798d01010e341407d8ed49b9b051c67a822919d606bc03080fd1b9a33bc99f87910f2a3b843ef814d1e6e14ec2a191111a0207349ce85e9099e3b342ea8d051ffa43ce359909b8e2a1a326e6c22919d606bc176859104de09cc6798d0301d60fb49a790111a02150c0a68f610efa4fe22c8c2ed045233ac0d7907907ba404467b8d0107fa150c6e6814c86433fa41b683650dd6422c67b83fd06b20bb48e280fb045233ac83c81af00c23f242298cfb08761fb4770814d1e6e16442a19111259e0c8468081cd09aa0c1a0a3c14719fa407e02f822919d606bc25c80ed20b633bc1ae83e921de407c7b0877d2135407e1148ceb035e017c0a68f370a8600248888d010176021c0e682cf05ba33cc68280fb203d43be1148ceb01da06bc3bf909b8bc6078282dc35d040a0b641258faf8f223e3c7708f79140b002479b414786ba08a467583e9035e182c677820505b2092c0a3879119d23b843ed814d077214ec2a187151a0207342f491008c1708a467583a30c1633dc1ee826f04e633cc1f98a051ebf03ac1f481af054e40bc3d9877f1eaf07842d081da940b340c1ae83e9140a2c2c584864310de2a761c187c90f6528161f483a3028a095c3088cf11c720cf437d83768c230aa454e460b81fa0d741148ceb07d20e8c11081af140a43cc3058273203633cc1f982cf19e6282c45a822100be18445228223058e3d7c8a984c70c3e3412305c22919d60fa41d18d0308ae182c52a8b6504de0fca502c22924d20fcc50f8b0904e6115c68147cb86ba339a324c5410f9510868328cec85f74d4c502422982e21c4c3248cf9270608a46828cf505f633cc845817119ee33fc22a842119de0d6c0b28ce70a8206ec9be87690fe2475a210cf110841192607c864919de09cca0b801f00f1236e9d587908c9303e47618ced0c92236c67a927b0f221f2413d8cf307ce28061ad83828c93236c67a824101f205c46b5807919fe33dc0b2801f19ce0dcc8d6836303763414510846719fa507475842fb940233bc17d93c51f5d08a69c18d050c9233bc7ab827b19e608a426893c719f93d5e9c18d05278a03e47ab8cf31f5f43bc97c4f5785e20fc47d7464981f2426c03c82ed038a03e4030826f04e633cc681934f20b6036467c864909a23d5a324d34f00c234149de86b719fa43040b884cb1a0233fc67d84610a7a38149368648a1370bb40e28061003201240258cf7213609bc1398cf31a06416c67c83fd277a33f491d8d050d6e4ed284dc01d05da098484d8d030c4a187c67c93831a09426e0258cf70092416c9a98cf908ae295282dc06101f207149a782ed01b2133467e84db1a0a1ad426c8d01096a416c67980ef276e11cc2ee84f7101220e484d505b81f20bb41f8826f234127f682d814c91b743f4114473590fa33ea2b0c4710a27112c2018cf685f703e47618ced24f63e3c3d8879110363b8413d8cf307ce0d6c16c93831a0a0bec678808905d6144c06a81c103864f0ca158ce88a270bac04480f900c24c5c67e93c701b10bee9c18d0501f23b0c67682a905f60be435980a7015603bc9e28cfd09a2142c76785d70b6a3402114c0f91d8633b4102824100c2071447f8cf105a608a413d8cf3058e5104154824b0f1a1e447be8ee11f4e0e1c2898cf92706341417880d9278a021c9ab88db19d2055ca15451380c203e447f8cf11d8633b4114827b19e60b4c1028241038a5104125878d1efa441ca218d050cb233ec76b851b0a76102c0b28ce7244233a42c781710ac108a603080f911fe33c416981c51d8633b4102824102e235ac03c816519fe33dc00c801f006a339c06c913306be0bc467982c704963414154878d260a27f439a84490452144c20e89fea1fb508467782730c4a43f2a10c4d319f6133467e84d9096a018407c81c528863414a228cf3211609eca10544585b603e47618cfb0106340467e80ef19da081412081652882339c1258f3522c9510e17891ad09b600ac06c544199de0d7c97c543f9ee2141a89bc389030127b668286b9097a03bc16480d70a7644dc673805b03764e7c67782e719e2)) (q (ReplayFast.packedGroup 6 0x3cf62c8875f02a60434069822904e609ac6758d0319da0f5c682860b19e208547568cf900be365c67a902f054e0a7c3338cfb010612fc92c4d978356073c0e581d319ce44446cb8d008b23054c08681ab0e7e1de43d683cf185208a4137826b19d633cc67683ed01d607842eb85911d4a33c4305c2cb05523d322c8c10d04e6340c1378cf3045233ac1f680eb07ae341406982510c6218bc67c848f10de0c0c96d8cf5054e33c40e781d3053e46746738d010cae4f5467d448f81aa030435986bb1f050f5e16893bc879f04341e78d0304e209b46798ced01ce3f0a1e7c10d079e33cc1348ced007616448d4807119d611940e18cf919ce18c40528d04879f054c08680d501a6039c85d80731f8633dc23c846519da33fc67c86a90c62417c6828551014a339a0a9c10d04ae054c61483cf04d209b46798d0301ce0f5c39f90bb00e633dc23b8465091e33f21e7c1531852043412b8ced00760f3c67982711a0616441eb873e8b2301ac03880e908e2119467e8cf7091f3aec67c43d782a60d643af819519d64ed43054195838607040ca43cf82a630a401d83590356039c035873f0fae1d7c1e7815919e90f3e0e781cb032b4224673415981ce0f9c167856d076a0a9c154819482a7043412b8359035608a4137826b02a633ac6768ce7014a34140ba81590ece3d3c0a68ce90a76072c8968cf5028e33e20acc10d014a341467983ed01d633b412b824f06b21f743da815919ea3d7c85e91d1032b33c41c38e3882b333cc06a83d7079e410c5fd86b30cae0c0c97082a71de9043608681591852054c8cf415982b204340e18ceb01ca01640e88d01039233a40e78cf503560304069806b0e7e1d1c3a18f930f6a065412f92d1040608346788ced23a24ff41468cf3099212ec15383251a0a1b2467e419582a604320acc10d01a60334063803b007a33b467b820d04c2097c382836902b24432086c10d0b22065479e8cf8832b340c8cf8359045233ac0ca8d0519ce06ac9e6901b19e603ac16886b7091e0fb40a683010f6a1d9a79ec591233e0d641148ceb032a341467381ab098e3cf480d8cf301d60b442478f629e7b03048704591a33e06546828ce71e7a164467c4f3d81a64f344ccc62504c106560ca80c1003a01e4086cce7185204349da8ce6821b33ac0e28cf5038e34040e08ce901a6266412f819506b234147a784c905ba1d9c08687dd1046039c79e499999d6071467a81c119d2035406980cd018e085c10a8cf107420e240f581ef146e16844cc50b5807633b2247c1d5028a05d48cf81450a76030406990b519f2150c68081d319ea449c0a38ced041a4dfc7618195091d42d606a80c1216a01e28cfc0c101a6467a305c15319cd164626380c11ad633dc1ac822919d64a2467e903519da16443058cf4a513131c1fe80ed08a6508421d8cf50fda072c0e98ee12222363c680419581a6098430f9289032a33e2a23c1d1038e0f1e67381a1a76a33aa0cac0d304be054c67394470a8634040e681c719d2068467593b5203633cc1e383ed032a266aa23c0d304be054c6738d0306b206ac0a687691dc21fc43a294471852119403880070879511e069825f02a6340c0608229203633ac67983c707da35ac51e845719ed511640d87eca78b131c26484c319f24df6680932f19f53cf679e8cf28623150c21f40a5814a07149be8cea814b06ac67a82dd014a08a4139826f19d6340c67983eb0d6e03ac1ae83010f621eb47b087d71e9e0ee467487172789029667a8c290622000400480a500d6510e39f875f21510c466148cf505ba4ed467581c1038e33a468084c9062200ec6768269021a039c6794311838e340438b84c90382444467482dd00b606ac06a80c11e52039c0748cf319fa09c4681835d21521d9c77087dd0e8a43147ec807119e20e1c23c821521a233fc188902aa6fb072c0e98ce91a0201fc9be9441899209cc1378d0319e60b4435b80eb07da45943da8300a6fb074c68084c9039633a403f81ab01aa30a4072938316fe4df467c542b86ba33d2a10c1ab05ba131c7b185431a020734674911127f301fc7ac4f6391f2222c7b153c5839a34029e1c2b906494ef635b8300a76f2bb422453b583aa4eae0a28172821b043403f81ab06ba3d629c1c0d50182033416b82dd19e233d447f81cf02e54df603f8691201a14ec01e933ba0be33da82cc05905b6207e7aa8829000a4cea343c067269e036488982c905da0b8c6788cef19e60204104824501ce465c3ca86870fbe11dc82c8cfd0cb2207c67d45b185b612d426c84cd09a61a346808cfd19f611dc07493970b6213da9a1c465267210fa935c21519e20834676802900464d0c318864524d633e29a1c21519e20834676853b006200a4011931719f2150c2a08d0119fe137476a872703a63fb48a2940302094be610a8cf1041a33b429d80310052008c16b8d0525f23b54680854319f218c498bc4db08a14be616b8d05059633cc3228feca59f3b54680526d839e057291dd34f244233c405c80a9059219040818ff310c2132c67c8cfb080248ec81b8c28a47709bc8d392d0a4430b2c16b8cf31a0a040c2688ff2a043340c22e934f0972339c1ac9021185203a40b980ff00e61cfc3f3875f1e9e33a40e08ff31fc210fc67d854309aa3402810c26f01f6438480dc0fb04de0b8413080791a06) (q (ReplayFast.packedGroup 6 0x33f40a9885d03560b641b18f2e90bb065467e815302aa33e40528cef01aa020c03f80af19f633a420581c90396339c67a939f102b14ec224406f832a33f40a980a519de01bc03f8001001233a40e481cb19ce33d48ee90a480df065467e8153014a33bc0d5806f05b233d40e781cb19ce33a4039873f0ebe414a3b5c19519fa054c0528cef035608a40e181c50ed630a20a9c0e901da054a3d9c22919d5070610782b9053d05560528cef0382339c0e78cf505b2065467e81c319d603b40aa8c290f17117c25c919482ab07046738169032a33f40e08ce7038633ac0e88d010bc233fc2fb845b0a7a05545d341c1832a33f425c80a519de06ac0e08ceb01da1e2c2a18d0103a6073467a8ce922220b641b193f88f17065467e81c119d603b425c878b19ea072c6748691014a33bc1668cf30f1633d40ca8cfd038233ac25c80ed102a30a40528cef1d8a33b41af8f188f17065467e81c119d612e407680a519de0b649cf41c1832a33f425c80a519de08a40e081c7038a30a46748d0119ea03a42a1886c8c4f3b146764347845205140ba4195868e1e2c6798195185202946778ec519da49ec1028cf5039e339c1af8246868f0654614822919d6029467781ab01aa1e4477087c90fb61ecc673862720a60d7c6808ce91e6e05340e581070a76150c67a837319f20b641f483b5089e3ac41dc837f070e00c4206871706920d1c3168d048f67073c67a87910f920654614822919d60294677835b07d20e0a3c5c195185208a467580eb014a33bc0d580d501821ecc28585d70f1633d41f581e10efa1f1c500478b8bae08a467580eb014a33bc0e781cb19ce44441f6878a8f671acc0ca8c29045233ac07580a519de0b340d583ed06021ec43d98f611f1e1dfc0f086271a02177c67f816919ce0d7c9e58f368c4f074c7b18cf4891f13146cb8cf8832b0294677819519ea073c0e58ce719d2123c7709052891f123c681819519ea074c68081cb038a33ac072885d19f2365c674807f014a33bc02e81ab0e8a3f0c67686270175365e26484c1130734146cb8cfa8c4f029467780d305a60b34313485d832a33d40e58ce900fe071467580e503a634040e78ce72222123c68180a519de06ac06984c50a8636744c18b7f1dc233cc169874519e23f0c2bb8cec832b123c68180a519de06ac06a80c105b2065467381c903a2070c6748d0119d601fc072885d19e61b441f48dc30ef207842eb850a9b870294677805d035644fc4148cfb099213146828cf91b2f102c8d6485d832a339c0e18ceb01ca0724674807f03a234042478d030356035406083eb10ba07842eb850b014a33bc16c805d03561acc362886f1a0a4ddc3d6485d832a339c0e18ceb01ca029467782d90d931dfc7fb4195814a33bc1b182d903561b240ca8ceb01ca3d1a364c7671e6a02946778363091e340c0d580d30c7a46fc80080e719da189e6788cf30aef0ae47d9448f814a33bc24780e519d6070c0e28ce719ea0d8c0ca87671e6a4c5227dc6c90a15123e24780a519de06ac27d8cf908ca4b1416c8cf51b2e3cec03944fb89f633ec04180a519de2174680848f0356035406680c720b234142bb8cff1b863eec7e1806b19ee33b401a800520be100c75d87030a92189c3758f55232e0d141698cf3225233c26e1c083014a33bc39f87430ebe44f467a81cf0396339c8298ce88aef0294677885d1a0211e4039873f0e861d7c89e8cf5039e072c6738ce90a7e44446e144fb88160294677885d0c820354069887d1dae3b9427d8cf7007a11c4036873f1e96257c6788577113a146c0c48591843a0a922bbc5ff0cce18da27dced7094641bc2bb8426891f035406080ab0b22341442e8d01098a130467c8cfb0816123c238887d19ee128c83784fb0a0d123e2c88d050156217468084c519f2123c801485d814a33bc0d581d103a61dae673863d19e9164605580b9014a33bc0d584c91a0207440e98feb19e9123e7a5876b0ebe02e40528cef12be09141248cf10406003c2478ce706c633d40e281d319d6340442e84c10a764ffa247c1ab01a607240e88ce91a02130467d8667079f0a941c38180821b11c42328cf719f218c475d40a5821a06ac2c8875f091e33cc1378c29014a511c02c83cf19ea34043a287430efe3d7c67580e507d207849da91a10bae339c67e81c919d201fc7e886c91a0a4e0c2648f789fa30354060850a9ebf070c3e58194891f123c79ec0eb01ce054e6758229185102962c8875f02a604340d581cf0396365c673911119f202940a48d0524d63ea2247c48f07da0f9c67581c519e9123e2c8875f021a06ac79e87b10f661d0c3bf83cf185208a41358ceb19da07847af848f19f13d7e6cb8cf51ec63d7c6804f838d66142a7b1c1d1039a339c88890a89ebf08a467585df19fe051c9f5448f8bae04341398d030b221fdc0a98f5f0c62123c68280a519ce073c0e88cf51a021c5c26482d10d193d7e06a80d304ce00c42254f3d85ea054c0868f3d1ebe33e47b18ced050a18947528cf105963f427b1c20d04da3ea468183d71a093d7e79e8c29079e1d0c02c85910ebe04340d58d9719ea0b3c17c8f5f04da340ca238d01098a3de400690369ebf0a9c1678c2905ea16443fb87d702a604340d580d319da0a140ac82a906ba33c467382151d4a0a7c0e8861f0cae340468287170d01) (ReplayFast.packedGroup 6 0x10e16680eb035e0814122878d0f223cd43c2881b0086340425d91650bc2020c67d8d971dad010e26d854b21a64cbc82584490c3a33ec67b83fb0086340a230ccef040a33e48c587910f2a3e3c79a8ee10fe211849f08cef19f208148c587911dc23e3c26382db00ba08a467581ab19fa054c6aa8cff02d24fc46738f7906be28126aac15319de33e4102918b0f2a20341148ceb260a4dec35c86b519e6422c6814461898e0b6c02e822919d6482c220843f19ee0034008804b08c234040d58cfd02a6116c3ac93f119fd11861148ceb036636747bc8ce701b603ac0b4807919e633fc13d84611a052e661148ceb020609ec0d58d01036601bc0309079172e34142648079003e422c67b903519da1b445cc8cef040a0b6c6aa8cf910c2133475b844905c6175c29d824519ea1e4438b908e9aab06ac6809303231633fc3ca81690fe2339c2a1920a973301bc030810304f641e45cb8d05035634042648079003e40d4676862324d2505c1ac901919f21c3c6e68ce6972f0b947ca4a978f2a3d2c3f8873f0876001c0384a4d84f609bc31c4a0188be054c263805f05ae020450081bf037a06e40d98cf519ce33a467582e310da021c7ed91a5262233bc13882691a0607746764a0181020b5c263805f02a61d5249ac15300be08a48458ceb19ee06cc2298f7690db0f940a983f119d606cc7a091a08ed70b84138832509aa33ec7f087e90ff21dac42ec7eb19e11dae26a8cfb1fc21fc43a4845f02a60ae497f8cec8ea333c4101828f85ae0a3a1a3c2d900c6073667381bb1e8d06ae26780fd035633fc2f4850b0ce635520d5c0fd099e055467c822919d6018403781ab1a064d3c23080d9039a33cc0758347273a0bbc1758cf519de33c40d883eb12be1e447c7877f0f62078496d85d71f050d1e6798d0301fa33e468286b7068e0f7483290fc868f340c679806101fa01bc9a780d9068e4114135825519e20b1c67682a915450d1e67c8d0519e633bc41b827e839b018426780fd00de340c9a780d9045233ac7f9906d05ca33d431c8a5706120fa45b341ab81fa133c0aa8cf900c201bc81a8ced035633cc13d908b20f233dc06c8ff307fa11541728cef18ce34120d5d03519da03f4267822919d603ac97b81ab07ba09cc67783ed039a34149ce86c519ea142c0d8927b0bae4bbc3c841cd845233ac1f6820501d60184037918b0f223e3c3bf87b10c160c04678943b2226175c67a81b103c106ae17a903519da03f4267815519f208a4675806100de33dc22a81ab19f6022c06c83ed039a3414982827305da0fcc51e41cd845233ac1f682f519da4e7417583f319e20b1c54b41ab82aa33e467b845525ee08a467580eb05ea40d467680fd099e018403781ab208a09cca1e8cf0835733e425f808300be08a46758cef260a34149ce8cf503623cc493d4155845205540e68d0309c603f40d5834702e9138e00f886519e608a467580eb081633ec041840319ee33f424e84b709c633fc2f2846709e24fb440344e3a5ee08a467580eb21a64fc430e86251a0a33bc35c805d1f9907360aa840b19f6020c2018cf7005613641148ceb00c201bc0e68cfd096612740a984b708d2138c9f8875101f63fcca0a8ff919de0b249d78cf08ea324d467e81530c82018467986bb249e2e645268cf50da601dc76a44e399fa11a41148ceb19fe17942fc8b92839b03f40d581cd19ce0d1e2ac93f4839b0d1c0d5c5e91aaa19cc75b415589b208a4675806100de2e5c224853b0a96156467f8ce702aa33bc31886251a0a340c9a782fb035633f407e92b9039906ae25e81aa85f701bc16482d109c50736681934f00c201bc07e83dd20ca41147f982fa835706bc02d81530bca1ad42398c1d09ed05565cb822919d6055467e81ab0ea2340c30e8d0505b607323a8c1ab02aa33f426c822919d601bc9a781cd05920b34271d41519e5073626c84490a76156467381af032a33d40a993af0d2233c43a88ce8835708a467584d90892156467381af0a7602e41af89fc832b0d8c8e0931482ab08a467584d90892156467381af0a76018403780fd014a34148d6939d1a0633d49a7836301b20534175876719e23cd480040a5845233ac67381af283901be0d580a519de065467e815300de0554614822919d6217468081d103a607346738cf519d2444416c836300fe3d64271876a90bb065467e8155185208a467585e10976054c0528cef00ba06ac42e8ce7039e072467a8ce905b201fc05d877f140121760ca8cfd097621740e5886d19e921760528cef02aa30a442e82cd19e63b14676820519d20d7c82987671e6a091a6cbc53b0b692176674807f2222065467e84bb02a6029467781ab06be3d620aac06f032a33f40a9815519f2029467780d508ea11ac23b8cff19ee340c75c905f2096187429d85511a023414673848f05b64e7c3488cf5039633a2037c19519fa01bc25b8cfb097634040aa8cf910ba4cbc67f485d814a33bc0ca8cfd00de12ec68081d319ea07446738363038e33ac0e6911102a617943b5c3e91f4501be0ca8cfd02a61dac675806f1852217467a81cf19ce074c68085e10396444467480a519de0d7c8298fa30ece0fb479a8cf31d8a4cfc676485d832a33f40a9885d0ed633ac0528cef00ba06ac16c80bb0efe21b467381d11a021784500c3e903c121b60528cef032a)))) (q (q (ReplayFast.packedGroup 6 0x30a479b87610eda1dcc26d84d91a0a340416b91bd19e20e546744773802a00bc01382fb1a0a18c422546b18042009c07e9014852f10bc00a836b068200bc013806f052e33f46b784cd19e20e5408f851f08910a5e05a842f002a0dac6738359020e3cdc77087451e0e0db41a0802f052e34143189082852f0c1c00a801b005a0b5c1688cf119e60a5c798823d216910be23f8307002a0b24017801b0042009c016806f04ce097c7d485ff0c4a18cc682866b0cde19c468182dd05a20a7467a8cf3068a4e2c430885b04de1bac67e8ced1852146423b803b208210bc67b4307802a0c1c68282d719e20b446798645857a21c2301c6b1029d0c1e00a82c9020e00b418384d109b6137426b8cfd19f2340467d860304ce0d6430a864519ce150c6c786b19dc63812322c02d002a0b243018267022a04641b8836b19ea4a2c7ca461588be4f9c6144603860e136c67c84d719f6100426e8d0109a233f400a80b9020e00bc00d8021004e187c681845d08761fa43b68603070e0d148de80af023a33a2301c3070d4a135c67d84dd1a02136c67c80150592041c016806f054a33c416a8cf507c63fd41ac90bf19cd0c1e00a80b901520b24017801b0042009c016806f01b20c1c1528cf105960b546798cf5282a30a418e861f0c5218c43228d0319f233b442d835914760dac81b811d19ce001c7de8ce8863b1aac18e8260860f009c164802100de036400a802f003600b41a28523015e099c35582610d620c741e893bf19e502be3149120802b0b24017801b0042009c016806f19de0b6c16c82cd05a6341467a8cf319e23d6c67e801522660364a0a8ceb185202bc1a283950c060a7c4ba830719da442435686ab0076340439185e10a4602e405486eb0c5a185467c8d0308be06648c48cfb092e25ca301ccef05a633c416c8cf5015e0e5416d8d050167148ca1140af99de0b34679806f004e0b2400a941518520b6467a8021226633ac06c8f5b19fa0b4c67882db1a0a02e4054802f005a0a9477a866506260f64872834115da1c9c301869f1a02046498b8ce7252233e200ac02119de3d6c67e82d319e20b3467982d919ea0b6c68280a90592041c016806f09ba34043d9801507c63d241ef82a506b20d0467583e50cca1784595836f1f46339a00ac2db1a0a135c67d84db19f2100426e8d0100423d6c67e82d319e20b3467982d919ea02e405980af020e00bc00d8027070e0d141ca8ce9237a1dbc3b98f731002121c32b897519da081400a803b18524f9c21d47b385b6341426b8cfb09b633e420084dd1a0200847ad8cfd05a633c41668cf305b233d405c80b5016602bc1648107005a1c54351829f054a0ae41c3839519da33a410291bd0ede1dcc00a8825007616dc61485e10f653d6e16d8d0500de13447fe4d6fa4420b4c67746038e46199437542198c064e1c680821704324e2467f8215006200742258d0519e203142698cfb0cd619646b78c2904e601e26b7c5dd08ea428c5d64603806211322d8c2db048a1e5440687df0b61084633d820300620074301821106b20cfc4ef870504b6155431b8cef10ca0b6c1258c291e961cfc7588cfd02a63f0c67682770892035c06286cd22b50846301867b005a00a4037881902ba35bc67e853b088e1564381810310c2340410e82111e3e18dc17184c919e233b467786d119ea142c0df87170bae50dc2dc88250f292066301867b006200b400e806f02a63d6c673815d1ade111c381821d04223c7c40c8cf119da33bc4328c2926ea50da7adc4bd02a600c402d8f5b1eee33bc170821504a21894319917b19e2340c04082d70d6a1d644148823100a1a2432b865919f6134c24a851b092e4ec42794f779eb6054c101802900de0b6c7bb8081010633c467d82df041e134c676941518524dd41224f7785b6016c25e815304063de47c78f6386be092a7adc029004606f40d781bb1a0233ac67a84d9226538e602d805d27de339a1dbc4bd098e130c67e8cf919f6022c430410d99d6036c6798069020a06bc1ac82ef00de0fb47b587dd076e38e479b8ee10e8a01cc7e1810d19da340c30f91489c7306bc0838003222250347d643c78076054c034806f04e2340c9a784771ec601b47f9873f0e8a03fc18783190fae20743bf83c719d6054c034806f1eee33d40d883e923423d6c0f08d0119fe175c2a685d50e2a1c847c18359076e0ee471c8f9585aa33c27c1c2ef214200b408b81192332099a7bbc2ef00de0dac80787a51a021c5439184bb036617842dc853b1632086431482669ec7136c0ee8cf89ebf1d143bf81bb07d2421c78cc5a103c100460dd805b02a63c64798873f0e861f9c3af814d1e6e14ec00480111d6e34149c0885119f13d068a98cf09e63054c88e8cf71f8e01b422f847708ea33e46818cff1fd218949c4844c9e3306ec02d81530002001c001803b1e6e33b43b48f61229e1fc44288cf90c62341475bc4bd05ba3de26e1c05d02a60d6c8008f8f27fa06c40dd8ceb19ce059c6cbd04719fd15de16f8576893b054c2708cfb093a12dc2784b93845233ac67f85e509c2281467985a9036617dc25d81531726102c43e91ad0c62340c677847312863ee25c9c4e109b633ec6cb8cef0c62112c2018cf70966447c2338b929b2f020c25d81531f71281626d806f05ca505400c934f10ca340a3c2d34f1a05) (ReplayFast.packedGroup 6 0xe6e32b85ff090e4c5c2008cf886df1c8c1b791ae82a3045408c815119f21364269859a82a3140467e829719de13fc0a88cf1096a017408a8ce900fe0054083839b1a0a137426b8d0119f606e420080bb0eb63d4c40091ce8737082425a811519d200548c58795275e1fc40dc839b1a02100426a8cfa8a0313fc0a88cf1096a0a5c677811519d200542678d0103724eba27fc1150232054c67e84cf0996166a0a8c4b5052e33bc08a8ce9002a05440dc81ad1a0233ac26c84cf045233e467e828798524ee48ca4151896a0a5c677805d022a33a403f801501761d647bc875b1ea63cd47b98801050e34140a884d3099633e467e93a7073712d421d885108b64f7c6144151822a33a403f8015096a0a5c677805d01763d4c7bc8f730eb23cd40bf8cf5020e00b467d839b054a0e1c8de8d0109b233e4200843b02a24b521cdccfb096a01fc00a805d0eb6200432b84b5005e006c243848507fe125c2158cf6850f12d4083802d09b6137426b8cf91a0233ec8de84010d4105fe1438f5302fe045467483a30232045c01684ff073633c227fc1b7020e44da1cdd42307350ea61d48d01098a33e444e9316875301bc2db8cf9097233f41d484bf19f50ea61d484ff0a024a3c4b986930dd6156c2ea45b78ab24c5a143c02f022e04640bf811519d206dc03f8015052e33bc02e81d701761e441d1802d050e33e425f8cfb12be33c4333839a87531aac35786630e421baa143c62d2105075e010802700de036c0a980d909a233f20bfc11519d206dc1d18117002a041c0108027005a01bc682828701b6054c06c8cfd099a133c2658cf91a0233ec38b83a90a7a33fc0bf884d0ffa1a043f58657073633c20bfc15319fa133c68080ab1ea6206c0bf85b703ae059c67543a9a28651142dd42879a0a0a1c14b8cef022a33a403f81b72356045c08a84c9098e130c6808cf919f6376496542879a0a0a5c677805d022a00bc4ba86df0e061bf43828287075212f42638cfd1d6233e21d4c6571a0a33a40db83a300fe0054017801b004200b43ac80bb10463d4c3bf868f0e2e34041d484d50cd619c4939829c875306dc0838021004e01bc06c85d50bae07ec0c08ceb07520782143c11519d20e8c14b8cef022e0054016839b19e20d6c14349759a0a045467481b707460a5c677805d00fe046408b8015020e00b437585ff073633c41c487b30cd319a405d47b3822e045401784c9097a131c6808cfd19f2376475846699ea606021cdc39b05490a1e0db83a300ba01fc143838920020e8458387911f1e1f6c7bc868521890a5e0a882968c57131c8778c2908be1cda14bc119022e00b4133829719f20c1e31586330dd50a5e08c8117005a099c0578d0504be0454674801508660a5c2468c290f660c1c0dc8d0109aa133c67d8cfd0cd24af23d9c4c7020e00b40a980e719fa33cc26584cf04e233ec6808d030802119421d93b30fd233c43b687f9237a1a86243838724290c1e057848d18523414263805f00fe0c1a246cd05098e017c219807f045229341398ceb19e6340c0d683ed01d61d643da83d6852f046408b802d04ce02bc682825f0042009c03780d9052e30a487780fd19f90a5e013802100de036406d8119022e00b413380af1a0a131c02f825f022a33a403f8015052e0c1e39b8f2908ca00ec68182d584da33b214bc027004201bc06c81b9035a3404675911b225e4af200ac02d0592005416a8d050f66099c14b8ce7022e04640574297804e0b24010806f060e0b54682802d002a1ecc13386a101b21a7c12f829719f202d4083848d00ee162e0378d9d0292340429d85410baa33fc2f593aa891b009c164802100de0c1c16a8d05005a00543d982670d42036430f8d03052e33e405c80a9005e006c3b48ee10fe21d14412845d08760c4420083fd1a0233ec67b858b0b1e1234215482599fa03f4614846500e51ece16a8d05002a0d043d98523015d1ece1a0835905aa341414b8cf9060e195c00a80b9016a02a41648107005e006c0108027005a09843d98cf305960b3c6788cf50cca199c1b5836d0dd633ec6738519023a10046748825185209ac67694130c921d8467f87f91b9a10b4241911f19f9209679b8fbd1dc200ec3a28ced00e64524a1647b380de453c137827119da30a468183c7247633f216ac29719f20c1c00a80b901520b24016867b05ba0b5c1688cf519e233cc16a8cfb080219a41de826104de09c46148773a06e340a1dec2570cda19c499183bd053919a667c826704be216c526827119da30a49e98d0285ab0b4467982d719e20b7467a867b052e33e418380150592009c016806f05aa099c12f885b149a09c46768c291a064c9c8ce923b07c23e5c9018cfd0632077483f42d5860e0b5c678866905ba33d400a834106da148c3754297860e005414b8cfb085e341416e82d519e910be017802d1f5218c433183410ee50b5601382c9004201bc14b8cfb09a603641838015005e006c01682d705a20bec6788cf30cd244cc16a826704be18cc187829d244a2c640b942d5852e33ec269830705ae33c4334802f06824eda14bc307002a00b4217834105aa33d41b582970f66341416b8cf10ce23bd23d9c02f0c624c5c28f90f7023d0b561a08307002a00bc16e82d51a0a33c431886650ee72bb498b4297870e10bc1ac8015016a041c1b58ce7052e)) (q (ReplayFast.packedGroup 6 0xbc010802700de0a5c06c82f10aca34147589426852f03f40aa8cfd097634020a4c513015602dc25a836f0166339c00a8107005e01cc224853b02923b847fb8cef0c6218946828d03278a0a5a289c02f096a041c05b80b319ce1cfc3af8815029114060598ce70042009c037850086df00bc1b7844a8a0341b40818cf51fe60d8c67744ff8d661ae482a8d04890f00f48208f90879f0e54678436f82960d640598ce7005a035c133831d86be33ba0a5c14b09b234040598ce7096a06f42668cfd02a6041c00a84d319f6020c7ac414b8166339c00a802f003601bc224844b0a760c7467e814b185208a435880fd19d601e40d7825513fa33ba0a5c36f19e600bc224851f0a76112c0598ce7020e052c2a58d01037a053c7708f3d0166339c00a8ff719de0c1c318811b1a0a33a4264869082970dbc6798f3d005e112c224801519fe052c77087451fee33bc3128d0308f201ca1b7c31d19fa00bc22584490042009c037836f020621845cb8564863b00bc224801502a6121c680854b19fe055461484ff029611d467987671dc20c7479a874519de0f3c03644ff805e11242438d010a9633fc0a58ee108ea1d141db448782a600bc22584490a3e14ec0598ce7002a041c0de84bb1f1601fc73c8ce919de046c18343b79e7a01ca18ec027005a01bc1b782e11fe621841db831d19f910be49883cf800a092a0a5c0b319ce041c29d814a8777238c797436f8166339c083802f06de0b8417182df19de33d467884490a76346c1d4c76520010dbe0598ce7002a041c0178021004e01bc06c8861282a036c07f8cfd185233ac0d78f371eb23b8403f80010e8a33a4036811b023a11dc76f8d0282ff02040598ce7002a041c013802d00de06ec0bf8cf306de33bc170886119fa0ea47f983b51eb20edc18ec4b71a0a33ec318842f06390ed605987ca875302cc67381bb0102016c00a84b509b2134c26d87591a0233ec68288230cb21c5c347436f8166339c1b1820902fe33cc0dd808100b600547b7879b0fb23de414883bb0d0a34145028793185105fe0598ce70376020402d801502fe33a41b78cfb075233bc1b18f6f0fb23de41da90bd096e13041f28ceb19fa34040c29070875305fc674811d023602cc67381bb00b600b418383a901ae12d426c84db04ce452c6808d0506b21f747ec43a982fe33a408d811d060e40b21b7c17f19d2047408d802f09a60dbc677830708950dbe0bf8ce90166339c0dd808100b6005408383631ede1f647bc83bb0b1e400468087910b663b8468d417f8166339c0dd8107030202cc67381bb0102016c00a802f0ede3d4c7b080bb096a0464677817f08960bbc25a802f0aca11220bfc4b50166339c083802f0042009c016806f01b205443188d05097a33f488d86b119d611246e58c2882a3099c22883590a7645aa08cc76f1f1e08241b1824a816702cc08c8d0505de33bc1788cf505d633c483a80b30232341408a8ce905e233d41758cf107120544083815b82b61e3208cc0b3023233cc17182df05c233d46788cef02fe1e3483a417f822a33a4059811919e60b8c67a82df19e20e240a8810702b71db40c041198166035c08c8117005e00b40bf8cef06de33e41d4830708a2056c13143a986de33e40bf8cef0166035c017825508950dbe083811519d202cc0bf8cef05da33d41738cf10712054479e807f002a0dbc6148059098e19a21b7c11519d202cc0bf8cef05da33d41738cf10712045c1d08cf5045233ac1f58f3d05ea1e64676826b07e628ca0bfc15101660454674807f002a05fc68084c91e7a4ebc67882e9235633d214bc47919fd06de01e851282ff00bc0bf84bd098e33f41e78cf882ff017479e815101660454674807f002a1d6479a817f19ea054408a8ce900fe46aa0bfc2e9258e33c20a8c0b301ae030c08a8ce90232045c00a802f0042009c05380b7037206b40db8d0119d633d476a822905da34146148cef02a233e4988846327b5054603786870ab2340c76e845081670454674802f02a20dbc67c80b30372413468040b3804e0084037815101b20ea4675911b016634147ed8cf30d7212f406d817f19ea0a5c677811519d201fc4eb43a9816634143d983a8879f156475843a9822a33a40d680b31a0a009c010806f02a2036406d829719de017403f8015020e00b405d87591ea6208c1d493af0d1e33c432b83ce8753045467481ad0e2a0a5c677805d022a33a403f8015004e0084037815101b2036c05d8f5302fe33d40838f2f07370d641cd436f81663414013802100de054406c80db02fe33d414b8cef022a33a408c8015098e0dbc67581ad0a0216521cdd3d103010dbe06d822922360a1e9dc9311185102ce013802100de054406c817f19ea0a5c67781150232045c017848709fe151467d828701660ea4375866526d633c41ac815b20021e343fc839a816701bc08a811702fe33d427f80b306dd0a1e0378115022e04640bf8cf509fe151467d84870c5a0a1c67c45458cc6199c1b786ea89ff121c0a8817f19ea046408b802f17f61ab43168cf9050e151467d4287804e0084037815101b2036c0bf8cf5052e33bc08a8ce9002a041c25f84ff1a0214040d68ceb04520a1c88d450180ba01fc7978759258a0d6479a92d489ff017403f81b91e5e02ec1ac8f5307c60e1c8de448782fe33d408a81191175) (q (ReplayFast.packedGroup 6 0x9c01683a9073606bc0dd8ceb19ea163c67d83b51a0a12342a2818b1e924f5c95e885923d233b22a2cd0502fe34041b1811919d2047408d814919f202cc01687250dd615141338261257a09c48104545829233e4200817f1a02075c30c8772891b14ec0a48cf90166339c2a08cff076a341408c8ce9023a046c0108027005a44bc8a28cf3257a1c9485582610dd6186468143b589ba1c9c8a243a982fe340408c834119d10e6e02d875486c705fc68081d7023233a40a48cf90166339c02d8015005e0084013806f19fa43042678ceb01b206bc07e8c290b1e33ec04184010ea640343fc803d0076120467b8ced092e48321a0c0831f21075e010802700de036c0a980d9099e33f20bfc14919f202cc673802d0a86075c677834105da05fc1ac825f06c63cf4679885b04e209bc6768d03185200ec9a14363823233a42d4834102fe0d6401681d719de0bb4133811d023602bc14b8cf1010202cc67381bd029233e42a18015020e3d7214bc94d1f2d05fe0eb8cef06820bb40598ce7037a052467c8543002a041c6c787690fe205fc14b434183ae33bc67a83b506823cf467982e102fd0d0667a814919f2041c0598ce7076a363c3b487f1037a150c00a829791163e2a0ebc55b03ae33cc0a48cf9052e02cc67381bd0a860054083817f1cf23e2a14bc14919f202cc673810705be0b8c6788cf506c60ea46c74181823233a40168081010633c40c08cfa83af3cf40598ce7037a052467c8543002a056a0c0c66703160a920add0cd2586110208cc14919f202cc673801500fe075c6798f3d023234040a5c4c516fd04660c08cf5004e075c6798119004201bc79e848d01b20a5c0ad8d05029633bc059817d2406052467c8ce7005e006c393839b097e12e48e28cfb19fa446c61490ad19d618ec42986c506b225bc1a0439b82b634140c08cf50e4e075c679811900de3cf40598ce7036a01fc02d8015020e1d4c3b6839b03ae33cc79e85b28303075c679814b19de02cc67383630301075e0ad8d05029633bc0598ce7036a0054013806f05ca075c24694151e8e30a2246c15b1a0a02cc67381b500fe052467c805b002a12d426b84dd09a21d6c67d8d0119fa1fc420085430c2a10e214bc0b319ce052c677835f052d0d061f18345235d0a5e6798119029633bc0a48cf90166339c010802700de060467a8297096a12e48e280d9223630a44298cea852f33cc0c08cf51e7a056c68280b319ce06d403f814919f200540838021004e3e2c2a1917f1a01060608c8f3d029633bc2d9814919f202cc6738021004e01bc25a84b901b233f407e911b1852310c675411982b634140a58cef0166339c0da8015020e0bc41758cf519e20e2408c818082b7052c67780b319ce06d40a48cf9002a131c14b815b19e63cf42db83630a8a33d20adc297029233e40a58cef0166339c0da810705be0b8c6788cf507120d8c0ad886a852f052c67780b319ce0a5c1af817e852f02cc673814b19de0d7c2db417f829233e40598ce7020e0084013806f01b6054c06c8cfd099e132c14b8d008297052467c80b319ce041c0108027005a01bc0a5817f01b6054c79e8cfd19e60b847f9901304ce132c3164297a17e33ea0bfc17d02960d040598ce7052e0bb40bf8cf4852f02cc0be814b005a0a5a1a0c14919f202cc01684c71a0a0bbc14bc34104cd052e0be80b3005a0a5c176814b04be0d061a08523023d052e0be829705da18cc0598ce7036a01fc0a48cf900b600542c58d0502961234263826d185220a49b98cec8b1718ac67e817d052e0bb431980b319ce06d403f814919f2016c00a81070042009c037861f09a2340c06c882501fa1cfc3af8829098a162c3938d008c57095c31a8cf302fa0a5c17686330166339c0da807f029233e402d8015097218ac3ac875b1a0a1ed43f8861f1a06117435d8311060234041f2900e8c6b05f414b82ed0c6602cc67381b500fe052467c8015005a18d467e86651f3a216c315826f19da34141e38c288ccb01fc0598ce7036a00540be829705da18cc0a48cf90c6a33f425c81070cc70d647ac463582fa0a5c176863300fe052467c80b319ce0054010802700de040c83680d91a0212d45bf4633829233e40598ce7020e0084013802d00de036c0a98f3d03ae036467e8cf30296133c26582711f3a18b66808cfb06b242fa14bc0b302fa480c01682971a0618b479e8cf304e23e741a083768c5b33d414b8d030c3e34141da85b7829233e426385b38166339c03f81b506df041c00a8f58852f33d40be814919f202cc6738021004e01bc320814b05de0a5c25a84b901b233f488d80fd03410a5e059814902fa19040a582ef03ae339c0bfc1b500fe016c00a810701763b841da8f368297480c9ad86350dca047a0a4c14b02920ed467a41498166339c02d814906de0a5c67785b319d206d400a807f0c4a340c3188d0502fe0954319814b06b200bc00d8021004e01bc9c585b7068a148c18345b787c61c54394868d09b21f7c06c80db0eb516ce08d811d060d156e059835f19cd05fe0a580b319ce05fc18e454585c60ba46798cf10a273cf49d7417f82920dbc0a583590166339c02d802d0c6218947ce92d104be34146818cf319e20bb435b8f3d19ea06ec0bf914b074a1ed496d42978166339c1af814a8293052c0598ce72856052461484b506de) (ReplayFast.packedGroup 6 0x56614384e122364fea086ccf319d60fb40618f3d0c3e452435786ab19da195c7e192e10e7e3a943eb8359104204340ac8756850f33cc36284d100de0a1c67f836f24fa03640448cf1062233bc30f839a862333fc79e895f1e960d8c39f83ed19d608a4188439b9da21aba1b1c2cd1e7a0d8a1b7cf3d05920bc417582ef19ea33c4677835b07ce40041b1cf8f1e961ec439f82f9055233b481a8311985201cc237846319ee33e420191ac850f1b14268850b19e617a42f78d0119d6123c0d983ed06220a1c67743419f8a30a2188ccf31e7a01bc03282ef0c3e25ac822826d22e21aaa143c3ed1e7a01bc02e82cd1a1a4eb46788c2901120bac03080d88423340c36284d1020608445cc861f0c3a30a46778cf90a0e142c1438cff0bd217bc6808ceb091e03947458305a5da33da143c463050e33dc2518cfb097e100421d8a970fe2257c3a48cf100e215dc85a4287807a0ff403791df00e2339c39f80630fce02bc010843a8423340c268810321621b140ebc66f0a0d0616138896a829f0d64368827106d648c4055ccf507ca3ed2002c06301ca33ac0348f3d19e6054c67e80ab015201bc9a7814910c2404c0a78cf91a021fbc79a8181268600d4002803b048a33b4677820d04d24a0c42d41818a7a4f6a0bfd34f1e7a33cc0a98cfd00de01a40a4886119f2119405580a919ce05fc2a18d0120260194677835f152e09220bfcce7269e3cf4679815319fa01bc034814910c233e423280ab014e02a40bf8d0120260194677941b283210ea0bfcce7269e3cf4679815319fa01bc034814910c233e423280ab062211943f687f11dc21d246ce800300e105266148f3d19e602ac17082df19de33c44af814919f2119454b414998523cf467982e119de0b9468282df19e2257c7a5873f0f2a20ec3c887c905c633d40728ceb02a633f40c0816719fe0d6c0a484790702191c0388349044a00d401e8ced047605fc67b418199ce3cf467982e119de0b7c678895f1e961cfc3c88ee105c633d40a98cfd014e0654854853b000601c423891b319ed052661480e519d619040a4828119de0d6c9a78f3d19e6054c67e80ab01b601bc0318b971a0a4c643c887951e961f243f8873f029e0c140b38cff08f201c41c08a97006a00f41a48cf919ee08f40bfc2111d75053e03780db02a633f49a78f3d19e62e5c682886101b233e42658107080233ea0a4d34f1e7a33cc0a98cfd01b601bc03282e104d209bc7f98b9710c233b461484cb1a0a33e401d8cfb08ca100499c8106823b0f9c1eb411b9f2619ec03782ed023a33c432c811b19f218948c18ced220e33cc1388261005208644308cfc823b0bb42618215023a33cc13892d122a60ef4322411d842a022417680831e7a0474752836b1c72339c41481b519d20e5468b86710549047617680650fce020c03786250c32188c67c805f08021104414843b0a762c646738869035e340467593b9218233f208dc7e30fd5046620084c30fce10ea083c465220902ce0378065208a33c43a387b50e7e1fdc02c934f01b23fcc17782ed19e6341467a8f3d0d6e130c86483d7075a1a2a057c103172d008600a8029003200ac045934f19f6340c25f8cf90c3a461a00ac14919f204646748015098a12fc7c88d00802b046467480b319ce00540838021004e01bc0bf8d01023a046c0a78d050302137406c80af19fa446c8138ceb1d2e33ca057c11b02fe34040a78d050302075c08e80b319ce005408380af030a33aa057c14919f202bc67793b9004e00840a78d0502fe34049118cf3045247846144185835e3d720a7c11b02fe3404010811919d2053c679902719fa052467c80af19de075c08e80b319ce00540ad81af19d608a4143414f829233e40578cef02fe340408d81d7023a02cc67380150042009c0ad81af19d608a48608c29274633f208dc11d015e33bc0bf8d01023233a40598ce7002a041c2c78cfb0106046c0a78d0505e233d40dd8fe6829f046c08c8ce902fe34042c78cfb023a02bc677814919f202cc6738015273e451c67a865905d233c208dc0d7023a05fc68080b319ce041c05381531e7a33f4679850105ca0b7c0a78d0519e21d843fc811a823b02bc677817f1a0204740a98f3d03ae33f467980d70a020b9416f8d0519e24004461811a823b052467c80b319ce150467f853b015e33bc0bf8d01023233a400a8021004e04740d781bb19d633d411483b5185234140c290c119fa4ee498841858bd6030c06b914507960614908411d8166339c0578cef06be05fc680811919d20d04059836f19cd02be0bf8d01015e0b9c67882ef1a0a020400a82e119e63cf40598ce700b60bb467a81bb0eb6200408dc11919d2052467c858f0fd633ea057c17f1a020464674811d023602cc6738015020e0084013802d00de075c1cd83631a0a02bc0c084dd04ce03641ac8f8b035e06ec6758cf50e4e43dc2ea818b03fe0f7a1b1c39b06c605fc68081d7029233e41d48c2908be10fc3f887490292123667c845f00e50e6e1b1817f1a02075c08c8ce9023a046c0598ce7002a041c016839b185208a467581af0752341405781810cc6099a1d4c11919d204740a48cf9016600bc00d8021004e00b4877825f04c228ec30c8d03203642ac679439b829233e40598ce70a8233fc29d836302fe34040eb811919d20054017801b0042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ac67d8fc919f2154430a8cfe887316a42f48cf3211633dc114827b20f21794270862d00de18cc68284390aa233fc2fb846714a510e625d85a90bd233cc8458cf70bca054c270862d0a7608a467c845307fa10e43f68f73103620242dc84f70d0624d40b485f7128518ce26b82e5282918b6114816919fe18b43198cf919fa179422d86351a0217dc29e8ba68c6b0054037815d0c6633f4114862d19f233ac7e48cfb24a217a4679901919de422c67b808b02a61e3c26a85b7282a0b2486646338c5a33e400a806f02ba1e3c0b48cff0c8208a46759035021a33b468281ab1a0206cc2ef853d0c6633cc79e83ed03c211843be8f731a9518ce320810d1a0a40d4676908b20324c12316c16919fe08a467581551dae34040d9861519fa03f49fa461599f613842f48cf304f6422c67b84b3223e507a2f4c5e525ee0bd41148ceb02a6138400a806f0bd233e41f6816902aa078468085f70ef212ec30a8ed702ba33ec89f8e3907e6248230ac22919d60fb40f08779103a055468092f705ea14ec0ab855d0aaa16e438a8615105201744908cef07e609cc9964615810201fc4918cf119d23e5c1f945e98bd2116c9ef45e9845233ac1f684b900be179497b81530bd2003479f45e5845233ac2f293de8bd308a467583ed1f9233ec00a861519ee01840258dc1040612e497b806f0c5a3dcc7c784390a7605741ac85e9049633ba316c1530efa078230ac45309724bdc0a98615258a33ba30ac4530bd308a467583ed05ea09cc1fc8a3c864343bc21983211ee617a467986150c5716dc67b46159ad6031418545b7897216da2f4c4b9211633dc2dbc45320710c860b48ce721de08a46758fc919f616dc67980fb1d8a49a46768147064233d22dbc77d045233ac0b48ce7035e12e402f815305a24f8c7bc85e100fe4e62185ccf9045233ac1858cef272633b48c68f8f0f6216da185d0ab1a0608a46758fc919f6022c35c82d100c212e402f815300de43bc2f487b502d2339c0d783ed0eb2233c18588b48bd308a42f445b3845233ac25c84d709ba33ec6808fc927ce17849dd8d028b1733e467785b319da08142c58d052746462c6148f8f04521ec42f4cceb0b6f0fb486c45b3859a054c25a93931a0a135c26e8cfb1a02185496281b3037a33ac6738229030230a48028e048b170b3417a84d719f6137468086150106054c25a93c7185200ec9eb8fdd0a0306cc675445185ea341426b8cfb09ba340430a84010106017c0a984b5041a08546768cf1059650d47ba43b799e61aec27086411e7a136c2698d050da633ec1db820d042a33b488b8cf0876f134c67d808309b2340426d8d050d7612d479e801504ce09841888185185208a4675944107da339c79592e31259061623b8184862306f40df8756830b016404182d1096a470c7ee911f006a100c76c414d82a2340425d8153229e33b401d818509b6134c6828cfb0622340c23b86b500da410439f874919ee1d7c406840309ee177467f844d0a7615442a4854f19ce3c7c0de826706b20532188c271043226620c2c30f00de06120a8c06f09b20544170830f030b156c0c2878482a3434c67f847509b2019402c806f19e60c44228853b0ab24e1c67383b70e7e1d0c3af858b04ce05441ac8ce9029a021c0dd80d919ea140427f8d03090e4a5c67b458b82a60bb417382ef19ea33c468281bb01023ada188c40319ee00f42058cfb21a633fc23a84d902a601b482086b91a0a0bbc188455b80de0c3c7f94545870e42f21e3ccf30112093c12983ed06b20f1c67a82cf0a8a0a741538a9d1e99151641083591e7a00541c3833d217a1f643ee87431ed64fa41b88ce6878f0754034836b02e50c3e8a78ced007603fc675810319fa01a406d8015061e47ac7528271078e33c40358d031a0a3fb43a4847723ae339c406887321423402187d14f19da00ec07f8ceb020633f402c80db018620841878d0300d609c43a1826122a650e467893fd1fda1d5a187c10319fa03fc675882106b2453c676805901b60054037847700e61cfc3a187d7061e339c1b58cf507d2009475b8d0504860f1c9fe8f40861f036c0818cfd08ee453c67680730e7e1d7c07f8ceb06b200ec7f68f4f19e233a47af9153042a33d41878d168a0333cca0587450f921904034856b0186353c1ac838307ce33d41b58176891f085c1b48266877b0054037853b0a82339c1b5815c875b3cf47eb43a988063cf49dd84f71a061ae48d68d048737340c30e8d0486c733dc01e847509fe410439a43118e92203439f87e3096e3ae467b911f007a41041ff900909061acc4c38d04814b0294677428780760b4479e931100da33bc39f80651f2601bc1689107262233c48228cee842333c489a8ce882b3040436284d1205504361088cf31a061b1426884e100de0a1c05e80bf223603f46758c29021a33bc0ac831119ce0d8c678836f073606cc0d88d0119ea1534a01439b87da3cf41cd8cf7007a46a47d687450efe3c621cdc2cd1e7a0d648428ced041e005402b8dc1006633ec2018cf9097e4e921b7ccf319d630a4677831119ce0054037836e86c7084467984e11a060a1c88d8ceb01fa30a426886c5021a33bc1888ce702b20054037836306b20dbe2c0815c86c7084467982cd07da3cf480090850f223d2c676877f0e7e01ac01e8cf7271a3d5a188c35f10a5) (ReplayFast.packedGroup 6 0x341467a8cf103624ebc25e84c90bd233f2021c05b1a064d3c1148ceb00c201bc79e804319fa03f405884cd01b20b240ca8d0504fe09ac677805d07da18540aa83d71a021ec43da84c91f1e432c3ac427f80b6340c0ca8d05269e01840218cfd01fa01bc05884cd01b20bd41148ceb19da09fc677904505da09541f98cf1058e0fb4308427f80b6340c35b82c91e7a08a46758205048a3bb47c782a90f6233c443782e919e906561148ceb00b6340c9a78061008633f407e806f0162133406c82f119ea06c41f582ef19de0bac6788209059200541ad8f6904963d146748791031e1f6c0a3c545031902c60218cfd01fa3cf402d8d03269e08a4675806100de33e40588d0509a2036417782eb05e233bc6788cf5010208241f581b1232e12fc2628cfb1a02163c7b48ce8816302c40218cfd00b6340c1148ceb0d6e0b440d58d0103660a5c97d86348163175c67c80b119ce010c67e80fd00b6340c9a7806100de06540a38081010601ec6788cfb0996036482282eb0c71065626285e8828f08a4675814719ea0fac167805f01fa3cf402d8d0324b21eb414b83d70d662f44682414780be03f479e805b1a064d3c1148ceb00c201bc9d490331a0a1adc16884c7052e1ebc3d687f9105206cc0d68d0119d2133c2c7911310ba33ea058cf3d05ea08a467583ed016233d41f9835d032a09ac67681470c9233fa0caccf506ba08a467581af028a33bc1b988f52356065421b8b08816308a467581af008633f407e8f3d05ea016c030806f275202c4677827f1eb60d7c41b94051e5d02c6037806101fa4ea402d8d03269e08a467582ed2022036468084d128823412021cf3d00b6340c9a7822919d601840218cef04d633b41f6830b19ce06bc0588cf92156407c1908d0519ea178403b92ce8163016c68186bb1e7a08a467580b103c21df43c08f610f6a4b6c437830307ae33c467a82a71a0a08547568d17282633a2058c22919d61784058432188ba12e40f083ef27750c2e2f2822919d6010c67783ed04d633b402d8d030d763cf40b48cff08e60c2c67c937b1012202c3e388390f6a0e14325822306050c2e02d8d0319fe11cc270822919d6055468085f7097606cc5c98943127e3cac682404380b6340c35d822919d6005403782cd0086339c2f280a519f20a5c3db880d02d233fc23993bb10e634042ac878f02b90a5e79e8229271d029616684b908ba4eec4048f731f1e4182021c2cd1e7a016c681822919d606bc0218cf9097211749624043814a08a467581af059a017402d8d030d763cf4021829719fe3f3425b84bb26f90a5e021822919d606bc166805d00b6340c35d8f3d08e63afc058c1551a01010e166805b1a0602c4005804319fe11cc9dd89371011010e0418cfb09a6102c03f8ce9010233c4058822919d606bc1668f3d00b6340c9a78061002a4cbc76b887d1dca14ec2a48f0f1cf24e7c676835919ea010c14b40a5845233ac2f08d01014a020c03f906b19f502961148ceb0bc234040d782cd00ba016c68186bb1e7a0fb40aa830119f23f3c3d6405b845233ac21c8ce700b606bc0528cfd02a60c2c13d827304f233cc6778ced25ee0fb41af8c410f223e3c79a8ee10efe1ec479b86350602002427387588617029467e8153045233ac21c8ce7035e016c2198cf325ee0c2c682832119f218748d6887d09c633ec680913f0bc24f92190c0a519fa08a46758fc919f610e467383210a8634042ba807f20d515d62198cf325ee10e4673805b045233ac0d780a519fa054c25c8f791ec220a43bc83210a86340429d830b1a0a3f2467d84d700de4f8c2eb85d50b1e1c9c88890a919e90c861148ceb0872339c0528cfd02a610cc67992f7097206bc47c832112823a5a190c43319e64bdc21c8ce7014a33f425c822919d606bc0a988f911150c2e2198cf325ee029467e8153045233ac21c8ce7035e016c25e86b90aea33e41858cff26f6150460e430b99f2029467e83210b160c2a2bac0a519fa10cc679822919d610e467381af07da055468085e10c6a1e043da90d8886708a46759079014a33f40a9843919ce06bc02d80fb0aea341425e8ec500f233b400f8175086633e4a0b8cef06be0b6c7d78c408867029467e8433064211822bac0a519fa08a4675806f140a18cc67c8fc919f5029621c822902ea10e467381ab1a020294679863b19f2150c13d8b990b0229ca052c641021a341421c8ce7045233ac07e81ab1a02132481a8ced035e016c030806f1e7a4bdc2ba80a504e633bc1af8c4120b63e3c67a93a91ef10296320810d1a0a10e407e8079003e3ac4a0b80a48aeb4bdc79e8641021a341421c8ce7045233ac0d58d01099206bc67c86270a86012c47c8cf707fa110221cd3df0c8210e467e810d1a0a18b407e81ab1a02132430a903519da14ec1148ceb00c201bc2ef8575099a18ec67986350f021de43da881d0c1616e46788717222633d231dc4cd17324de44324575845233ac316843919fa06ac68085df0c82043468284c90a7633e4313804b19ee463c22a87ed0fca15d231acf3d27c5189e320810d1a0a40d467680fd00f209cc2304615845233ac0d985e98356340221cc62d045233ac21c81b31a02156467c8fc922ba33ea21cc62d00de17a4679827b211603ec83c86150c6610e46828d010a9a13542ac8cff2792189a30ac62d0452)) (q (ReplayFast.packedGroup 6 0x2a616d934f008630a403780d7096a00140528cf910c213642698cfd1a0233ec35a8477272e16c40dc81bf041233a467a8cf1072a44a41028cec814b11948ca4005808630a4002817e80bb4d3c0218c2900de02bc1728cfd00ba036202dccfb1fc21fc43a4805a80bb135c67d84db19f23f843f8874908ee054c02dc04300e630a2025c3f119d5010e037806100b6340c9a7805d1a0a0554025804319e60b940ca869701b1010e0548cf90086016c68180a5016233f2052c04b015233e402e8d0500b6340c9a7806100de12e422e86bb04ea0bbc06c84d70b6633ec9a688088097055402e8d05014a33bc317862900b6340c07d8cf301fa33f435d80a919f2117425c822919d601bc0258ce70bca4eec404880b1ee61ed421f886f0a76017e58c8cf480970294677805b1a0603ec67980fd19fa1aec0548cf908ba12e406d805f045233ac0308015035e09ac9dd8809101620147b987b5087616dc21f886f001a100467b8cf5105233ec02592f91b8109ae0aa805d1a0a0294677862901fa33f407d8cf301b603140548cf90086016c681822919d601bc2eb85e11a0209ac16582cf19e233d4968872706ca24f42ea426b835e117425c805f04d61f9c414800d087509ae35d8fca814b02a467c805b1a0603f467e845d097203ec67980db045233ac166827f014905560548cf900b6340c1148ceb02aa33bc13580db01f603f46798cfd014a0b3425c845d04ff179445b92c484d702a467c805b1a06055402e8d05269e08a4675806100de09ac13a8cf3015e0b943198cfd01b233ec25c845d09ba1004680843b1d8221ca13accef01520174682805b1a064d3c030806f04ea0364268858b19f909d602e8d05045233ac17582f119e233d44af8eeb10dd09ae02d8d0300ba3414021934f045233ac030806f0d66065467986bb19fa134406c82f119ea0fac1f98a46832b02a467c805d1a0a010c02d8d03269e08a4675806100de02bc1728633065233f406c8cfb07ca054c25c845d09ba1004680843b0366178497787ec82ab01746828043045233ac17792c122a627749bf882119e200746768079010202a467c805f00b6340c06d80fb01fa33cc67e82cb055212e436e40a980ba341402180a902aa09ac676819519de4e444ee419580b6340c02e8d05140a33cc05480fd19fa1aec1358ced045233ac0ca880b0f6a21bc67a88091f1e05540618f3d09b601bc166820510960c0417e824b19e20f9415383591d5e1e941ec844f08960e44926426b82aa016c681805d1a0a281467980a901fa33f435d80c326fe33bc166819510161ed414b419582aa016c681805d1a0a281467980a901fa33f435d8f3d09b6065422541aba852339a0aac05b1a0601746828a0519e602a407e8cfd0d763cf49a78061002a18c467782cd02aa1ec43db8f8f101a0914101820519da012401981958806102c67b8cfb08d24afa0aac05d1a0a2814679805b1a0618c467782cd015203f467e86bb052d02a602e8d05140a33cc26d804300b6340c9a7822919d6018403780d905920bbc17582f119de33c467a8209048a3e3c3d891d1084101760548cfd00b6340c02e8cf9008602c61ee8cf708ae010c1ee80fd00b6340c832935314a902a602e8cf900b6340c8558cf301f61ad40218ec51ad643f202ec04300b6340c02e80c5099a134c67e8cfb015233cc7628d6b19ee12cc88f935308d22e52054c05d09a633ec041822919d6136468081b3099a33f42f0805b1a061ad40a984b5018a19ec02182f505a21b4c46587391ad6447a02ec05b1a064d3c037805d19de02a467980fb1fe502a6021805d19de4f341148ceb015234040588cf503620fac0d58cfd097a016c68186b705ea19ec0218cfd0da6233c4658f2a8163016c68186b705ea19ec021934f045233ac176901104be33f436988211c7212f405840a980b6340c35b82f5269e0bec33d8043045233ac030806f099206cc0548cf505da036412f80fd1c7233f436980b1919e0fb479540a989921c5c437868d0fee1eb202ec05b1a064d3c17d822919d6055468081b3015233d40588cf31e7a1adc02e886e8163055468080a919ea1c5c1148ceb0366132402d8d03269e0bec030806f01f63fe4678895f275e1e443ca815310361f7c67e868d0d021acc32c850b19f6175c81893f28153132402d8d03269e08a4675806f054233cc171941480bb017402d8d03269e018400a87b10f5a3e3c8648245231a33ec1018ced08160124019404380b6340c9a7822919d60184037804319e609d41378ced19de02c405480a702a633f40578d05231a1e443ed819510c20b8c67a835b07d20ee438b85e8832b010c679827519da09bc037805b1a064d3c03080b102a633f405784611a0902c60218cf304ea33b41378cef040a016c681934f045233ac030801500de02c4a0a84b5032a02d47ad82db19fa3414502863309ba33e467d8d0108ba10042f0843b0fda1fbc40d8f35048e0d649e785b4832b016c681934f00de010c67980b1282a12d41378cef045233ac03081951a0a02bc50284dd19fa33e4680845d03664b120cac05b1a064d3c037804319e602c4a0a84b504de33bc02e827519da08a4675918d1f1e06547bc81b31a02133c9f884d919fa355467f41958cf6020c03d8cfb09a618e2058c04319e609bc677822919d60b2417282e305be) (ReplayFast.packedGroup 6 0x1bc0388ced01a233c44af878d1e963df439f8153015233ec04580d905ca0b8c6828cf5097a370a054c07119da03446788cf312be1e347be8f4b0e7e054c054804b19fa008c03380051a06010c614806f08fe12dc6e18cf505c6036446286170c3a19ac68286591191054e10482d3010202a40258cfd19e6008c0218c2900b2035c25a84d909a6136c6e18d0119f6341467a828f10da3ec2068c0a9009633f4679802300ce00146818043185201bc7fc817f2362134c3598cf719f600f4235904080e3012c67e8cf30046019c03780708153012c67e8cf30046019c0028d0300de09dc1388ced19de01c6038873f1e9650dc8c68cf11a0a136c7fc4071808630a40a98fc2809733cc0118067000a340c0218c2900de043436884cd1a0a3fe42858cf105ae02a46778209009609dc1228ced1e9600ec39f91a919d617bc67f807108de0c12025c06f000a340c01184cd015233bc02580671ff233c410486d1021a3414194832305c60a9c67a895f0f1a1e447be881b051e0a3467d8ce91dae14ec682858f0b763402054c27105c218944b5404b800a340c3688023099a06540868d0500de019c7fc8cf105ae44ac24b820900960c941718cf5094a12bc67d8cf7098619641ff84830ff61ffc7c7879f1046400414883b10d1d012e10483e5008630a403782770612091467688611e9600ec043873f19d246a47b4804a804700146818043185233e40688023021a1b4468280a919de0b6c2838195033206dc7d98ced007608140aa824501f63d2c675873f235106de24b84c7008630a416f8cf1094a12bc67d8cf70cb211642418ffb0875066620083fd287e33ea0cac6770a0d02a605480050046043468280d11a06010c037806504e20b844b593011fe63fe48c28989010e022c6788ce919f6196448c838919ea0dac1f881728153001468180230da202a46778271259902a60028d0300461b440688cf9008630a40548cfb030233dc22c8cf9000a340c06880230da202a467d818119ee0ff408681551a0906062518506815333e40028023021a341468186d101a2010c61484010152039467580fb02ab131c7b68c67041233b42bb8cf081f7010c61484630a1617bc67f40a981060014011810d1a0a0b6c67c84c71a061b44068804318520054037919508c6142c67f94110bde340467581b31e5e056c1ac93ce804733e467e802319f6010c6148fe10fe21d2422f815300e5008e67c8cfd0972010c614845f02a60344037808b1fe633bc0aa80230152060467840a9808630a403782df1ff20c9c03182b919ce33b41af80a880470344037808b1fe633bc67c8153008630a407d8d0505ca0364011819519e2199c4b782a507860d1c67a41958972010c614845f02a60606169919482ff0b7c9e1415581a201bc0458ff319de33f467c80051a061b1c07d8d04829f0b7c49c40fb85b6010c6148153274103460028cf901f6340c0218c2901a233f40a7907709ae33ec7f087f10e9205540a4414f896a33e40218c2901a233f40a9845f0e6617ec00280fb1a0a462c677814f19f613546808a01230233c20a7c4b519f2010c61480d119fa117c0a985fb0e6634148c58cef000a340c23f84df0d9a1daa068c00501f612d406b80d10196340c0218c2900de04343689013099634141928d0119f6053c0aac03b058633b20a7c2a7029e33bc0aa8ced0aee33c432c884e829f05fc39f8f930fae1f9c0c08869029e339a0bfc40102fe11043f487ed1efa3b843ed818106b20c440a7943083033e749688750829f0c440a7836b05ba33d20bfc0431852150c6738181235233aa0aac2a7231a08143c68f7d051e0af467840fb81ae03440658d03008630a4037827704e233b4677803b01f634148c687951e961fc439f91a919d6052467e90130996340467d886927ba450a0a4c45f278103ee0218c2900760054037810d09ba33f468081532232117c9e783590151012e0258cf4816311d42ee907b278102be261846b07fe413c9b840ab8f121d1a02ec06701b200ac2254005800a010c614806719f211944a2800500ce0194031864123c6496c02e40a9a67e00ec8cd405d800a019c0328043185233e42328cef00c623dc673400580ba34149a78641008630a40378005015633bc31c80a91ff20364678814905c602044af8cf51f1e3d2c39f8073008630a4238847919ee33fc82593c5227a3402055c00500ba34149a78641008630a40378ff3096a02bc67c935b08ca02c467e84cb099e48ec67d8d010802041c3f887490156216c676803b00e102ae0218c290802041c3f687db01061194170835904ae0c4439b80e502fe33ac1b580ab234902c60218c2908ca4d3c00a8153016233b442d820d0e0a443467b85b7007a1fc43a493c0815f12d4170934f002a01bc43084d909a6110c67e8d0119f602bc01a8ed904b62062057c083008630a4170934f00de218467e84770d6a054c02c93c120821d243a18cf7101a21cc27b84f319d6177424b842719fe14ac183816719ce06f47ee8eb705ae33d467883f106ca0e441ec4005a69e010c614806f015e33bc2ad82e1229e33b400280b119f221840a68cfc8163010c614803b033233ec26581dd19f902be02e8d05269e010c614806f05b602a47fc80d919e205244af8f4b0e7e02bc67c84c7014902be0218c290ac2010c61481b700d9))) (q (q (ReplayFast.packedGroup 6 0x33ec7b285651dad00860548d01000a008c67782cd1e7a010c6148071039a33d40258cf900ce008476a40a9800a008c67782cd1e7a010c6148071039a33d40258cf900ce01bc25d84c9098233f46828cfb05e23d92038c04b19f2019c0218c29000a008c6778f3d002a01bc121815d0aa2156467f8d01097613242608cfd1a0a33ec08680211eca11e4039903305d61cfc67a907d19e1012e00a806f009602dc03880a90a76090c0ae404b804633bc00282cd008630a479e801500de46542318cff015e012c1ac80b319ce05742a681670a023402059c04b00460c72025c02319de012c67e80431852001416682491e961cfc3ca87df0fe202bc79e80a5021a34148ca845919ee118c67f908500d633b4003938d088233ac29d816719ce06f468084cf1d9e43cc8a240af804633bc00282cd008630a479e801500de01c4054853b280e0572054c07100c602bc25f84c519f602a468040af800a008c67782cd1e7a056a054c04b19fa133c0218c2900de3d94054845928223dc428240a9800a008c67782cd008630a479e93111a0a0bac678895f0f2a3d2c3f8873f087a001c4984071800a008c67780430681012e002802319de0b340218c291e7a1e2a011c00500460b241778d05009633f4054807119f102a60258cfd00460bb467a82e719e20bbc68282c901ae001479e8043185202a494b862519ee21f401e846b19f6034405740a980460bbc6828005009633f435c82ed19ea0b9c67882c91e7a0bd40218c291a061b4c23b8a5b01660954676887d015101c617a804318524af403840b38102016401d82a9040e01b439f87471f261ed48838fa700ba0be41d3867f1051012e01182e719e20bbc68280051e7a010c614804b1a061adc0598ced1f0a017432b86590f6233ec3a191f7217633da059c00500460bbc682804b1a061adc0218c2905da33d41738cf100ca005410680a901f64a7c67b8471016619b452d40fb808630a41768cf505de341479e825510fa33e408e84650f6a3fba059c04318523cf48fb8cf721761d1c3da87a08153083400280431852008c1738cf105de341416480d70192019400a8cfb0cb202cc85d8cf700ae00cc201840919f219ac2328a5904aa2ed2025c02305ce33c404082ed19ea0bbc68282c9000a010c614804b19f218947d0908d10fa103c67d84c30cb202a413691e706b21c1c1b48ce703761d8a054ccf11e7a33b41f387968097008c1738cf101020bb467a82ef1a0a0b240028f3d008630a402c84c70152012c67d91f7080a128c32b842b2736015c3ac8ced0f3e441a025c02305da33d41738cf105de34140028f3d05ea1964025826d07ce4b82025c02305ce33c41778d050cb202a402584c705da33d406b80051e7a0bd40218c2900b2041c67692e105fe0a1c1f586b301f633aa083c20d00ae4a0c8f340a980460bbc68280051e7a010c6148cf7007a11640548cfb02321cfc03640d19e7a010c614826d00da33b43a383e705524bd2054c043185233dc22c803d00460bbc68284c705ce33c404082ed19ea0b240028f3d008630a49cd8fdc8097008c1778d05098e0b9c1768cf50592035c0648065000a3cf40218c290c46186412a825d04b2012c67d805b1d1633da02dc1810cda47da025cd05098e33c404082f5008630a423f86590cd628b452c845919ee012c67682c705522822025cf3d008630a402c801500ae443411d8239066e0a9c51c83e7075e3cb2011c06500de008c67e8f6519f6016c0258cf880b7008c67e806500de133406c802b269e340c312908c8097008c67e806500de012c68084cf208a0364678934f021a341432c805b269e04346828d03099e00140218c290a16504414382d51171016e9a786cb1a05012e0118cfd000a010c614804b08ca118c0868cff1a0a016c0d981bd19d6059c673405b85a2100425f80831e7a010c6148059002a01bc7bc87591ee61f74434844119ce4f3c1b5835919ea0f9c7da404b897e020c0118cfd00ca001479e80431852012c681810d1a0a0b4439b8043185206fc67a811b2005012e20080051e7a010c614806f269e03642688d05200a041a011c065000a3cf417a80431852016403780231a064d3c35d847701b212d402583b719f242ac682845109ba135c1338d0119f60d64188808300b6339c1b5924f19e9016e2a186031c0a000c3f887490291012e0218c291a0611dc00286bb09c23cf417a801500de012c67c863109b2134c2238d050da6340467d8a5b04ae09440ae80a90309012e0218c2908ee001479e90ab1a0a135c02d4023800a0bd40218c29004633e4025861f1a0a4af416880718d7201c479e80431852052401a80070076214467687ef041a1ed411c82a705f901c635c84b9008630a422f8f3d0e7e1d243f3880d0b59012e0118cf9000a0bd40218c2900de4524676803b02921d1c3da93d900960984228896a8097008c67c800505ea45246768043185200ec0a487470f6a4f646828f3d1ffe1acc02e8cf100963a9202ec2cb1095012e032800505ea010c614806f208a0f1c9eb8cea8047001479e804318520164312918302a233b4680803b0976008c682821905a2099c188887d19f6020c79440238c4a01bc26d805c800b010c6148cf3000a340c011804b19fa01c467782e10c4a0532054c1bd19cd01c60258cfd19e6008c03380431852) (ReplayFast.packedGroup 6 0x33ca008c20d2219003600280db008630a402c800719ce06ec7bc8f6106b2005403780ff061e33ac38282571e9e0044674833d281a3d0a005c00704820dca003c005000e03fc0058043002600343f38005000e040c67e800b0a76010c614845f0045004e0bd855119f1003639f8005000e040c67e800b01b6010c614904719fe154424640078016001c67c855119fe33cc0108cef059a010c614800501b6004c23a8cfd0d920032009c00b000e33e42ac8d010aa233fc0218c2919e6001406d83ad0efa20240068cfd0976177427884f707524eec88f86b91306340a006c00b000e33e42ac8d010aa233fc6798005020233ac0d985df0c69001e679802119de0b34005853b000e1cfc3f38f4b001a0914009843c801b001c39f8cf3004233bc166800b0a76010c614846319fe15340068d00800f010c6148021000a036c003807308be118c88d836f19fd001e0218c2919e60084677800b0a76001406d8359000e34042a68cff08c601ca003c2cd008630a400284c5004a06cc675911b27720524217800721261e52012c00501b6056a010ccf30016001406d80c3017e02f40218c29002a055c0128cf90aa215542ae855919fe3c7c68082671f5211143128d050066340c26480350d6e02c401040258016055c00280db0186010c61480250e7e3f0c676820d04be09b4a168072804b1f9c005815719e614ec0218c29004a3404262800d05a20b2c682942f19e1003626287e7000a036c0218c2900b210fc220845f001a446c2808828804b002c29d800500860054850911b2772008e25c843e8017001406d80bd008630a400a806f02ba0d640118cf3001633bc1b5837106d24fdc67a400b804633cc16680431852002c67c801500de05741218359000a036c745919504924e940528cf708be3d2c0568d0322361cfc8c98cea8047002c67c801500de05741218359000a036c0218c29020633f422f802319ea0dac67780730e7e3d2c8f24023801633e400a806f02ba090c1ac802319de001406d804318520b6407f8ceb0362040c67e845f0775008e00280ff19d606c40058cf9008630a40818cfd08be0054037815d06b2036c02c83e9281233eca058fdf0e7e1d0c68287d7004a3ada005c005018a010c614800b02ce417c011810522824ffa011c01500de057400280db018a02fc0218c2902063edc6798eb126163ff416786010e0a017c677400b800a010c0058021a23605ea005c0050086002c0108cf28017002c6828043185233fc23a84e1002a01bc0ae824306b2001406d80c505ea04140fd80730e8a1d243e4880d0046177468085d50e4e483a011d3bb0752340c67b861d25961272005ccff004633cc168800a8047010c002802181fe05ea005c043185211d4270801500de0574121800501b6031417a86b9020a07ec30d80730bba1cfc68087f721361752002c043185200140258cf900b633f4005802109b2136c6808d05036606f46758ce702ce33fc23a85dd0c3500860258cf9004633bc005802119ce06ec67a806f00ce444c67880950e7e3d2c9214021804200140118cef059a0054037815d06b2500404ac02100b633f40258cf9008630a4038933a8043016c67e804b19f2019c0218c29000a008c6778f3d00de02bc67a911319e2257c7a5873f004215446cb4021808630a40118cef00b633f4037804b19f2019c0578cf5222633c4010895f1e961cfc0388cf70016339c0da81bd19d2340404385530a96036496c8094804302bc67a800b00b633f40258cf9008630a4002802119ce06f4680854b19fe3ae41b1402180b633f4010804b19f2001479e8043185215442ac8cff1a0211d42ee887d075a33ec40484f10752447a057c00b009633e40dd81bf0355002e02d8cfd0042012c67c8067000a008c67782cd008630a479e806f01a233c40578cf7007a11ac0388fdd0e7e020c0058f4b19f6092c269911306b633d2057c04b19f2100c0688cf10112016c67e804b19f2019c002806f015e112c88980d9089233d417589ec815f012c67c84d3015d03460108005004633bc166851280e300f423593c080b700840258cf900ce00140118cef059a3cf403784cd00b604349a780d905d633c49d7805b009633e403384cd00de04349a780d905e201c2059c1af19d5016e02d8cfb1a0a012c67c84cd00de019c0598071222633c432c802319de008400282cd12be1e343ca87f90fbe1a243598507092e1212059c05b015f33ec0418021000a008c67782cd008630a479e80a980b2207a038ccf5099a01bc0dd81bf0362339c6808ceb0eba156476785ed112e175202dc02300de012c67c80671eca001417a8d0500b60bcc67a840b011613340108cef059a010c6148f3d002a3b5c772853b273e339c2aa85510ab2087467f8d010e6200cc0df803500e2340c23c936e80e3016c67a804b19f23b5c01080051e7a008c67782cd0a764e7c67385591a021c5c0df840b099a010c61480591e523fdc469881b1fc9016e0258cf9081613340108067008630a4002802319de3cf4037911319e23ac402d895f1a1a33dc7a5803d0e7e24c42378cff0aa24cbc67381bd1a0100860258cf900e233f401080af1a0a130c39a407181523404002802319de0b3479e8043185201c40e68cf5009633e403384bd096e341467d808b1da902be037804b19f2019c0108d050986)) (q (ReplayFast.packedGroup 6 0x51e0808146833319bc0cc420d859a443a104c6ef24cd07d622e936483bb122c9a341cd81c24bca08cc103023106fe393931a837b0d0c94041bb8dee487a0dcc0eb217106de19f89de80a3014420284ab08550606265818083671b848ed402180422d7c231845b08aa32da010c021036611bc2338cc2836739c423a8cb28043008473941ab85da09920d0c58723e24a120ccc677012d065676684cf018217520a4c14915ee167457385a124f226d2046c08d247d06160f986f282b749fc0ae41558b063c440a9d2e9021e14ca0a8c95321d90536113874c82932bfc2c48ec6828f1344002411d8b0a17ca08dc5850bf100860108e888233134427d410986be04243b291be822b03642e686a30b2e164c84c86e10dca480491a87311ad219aa089c3310699043613e810785da099a082c1cb07c103ee3d18350816702cc39640f78442274a079cf13210204dc80e40d1844620b43dd86d90c1d02fe17881d30e4e069406880be813302645d1841b1791034639384dd1e1a49fc00440bf830e0f8a05cc0df01ba31d205bc1af1f5902d630f92c081670fdc1fa92230e5502be65b849b196902a605480af14c502c684a8448815f1b5c054841914a902b602a90628153472436b40a58ca2469a050c0f30141025607391a907da3efa039d03b0e5901c68598e0480df044c91e406d8cba34fc1c5405fa12a113202ec0310cde0a8a02dc02d003608e2025c11506ed0126212853680870cd409b8354804b014c024817680470cd41e9402196be11ac66240158662088c99a828b23f2065c1a6401385164c7a008c30d07f100363de817280171b8c475400983a61752003c0f70135001617891308003001c67380432756000400280ff19e60b3c67a82cb19e20b4468282cd19de02e405a800719ce010c614800919f2002c39f94330a760ef42a18cff076a3402005c0052236010c61480ff19e6002467c845f2815002600082cf19ea0b2c67882d11a0a0b3467780b9016a001406d80c5017a010c61480150c623ab41b2836d255214ec9f494330e7d00060038ce7000a036c0218c29000202dc00580092235002e0038ce700860682004d425001233e40218c29097612f46808d050c620542004c00719ce001402184b922360682000c00719ce0084059802100961d1c3da873f0fce3e4c0038ce7037a34040da8ce9001200046778013001633cc002911b00460d941b6802519f20044676805b001a33c202dc00501b6441c02e86570d661ae48848d048023001488d80bf017a0054008862a804b001488d800719ce06f468081b519d2010c61481510b1a0c1a011c005223600840258749101a1cfc7c9800719ce06d46748009000233bc009800b19e6036c061804318520054037802519e2008c6768f2704da340c35d84771faa4eea012d13503ea35a2011c2071fc50086004800119de004c0058cf3000e339c00280db008630a402c8f29006a000c01e803b1eb233dc67683590045004e040807f19e233a4006c215072a345c33892168003001c673800d19da0814000873f1e963d8a006c009000e339c00280db008630a400683e500021cfc3a280130efe33ac0d78f192709000600280db008630a4035804b00020082009cf4b0ebe001c6738005002a07d49219053042100360068cf30012001c67380050186010c614806f002600840da81bd035e33a46808ceb2236012c39f8f4b004a33e49d18d05201e1c9c1ac83df20020f3a012c005000e339c0d78ceb223606f468081b519d2002405f80bd008630a400a802500b633dc24386bb0d720e6c27f405b80ae100c019820304890096002800719ce06bc675911b037a34040218c2908d611d40128cf6809700140038ce7035e33ac88d81bd1a02036c0218c29223a01cc67b93b908ea33e4012d04b19fd008600280db008602a46144013800e339c00280db008630a4040807f015a33c46748e910f2500360038ce7000a036c0218c2901fe33ac0d78f468017001c673800501fe33ac0d7810319fa036c0628043185201644148f290e7e000c01e80731eba33dc22f853b20be33e2004c00719ce001406d8043185233d40dd8013000e339c0218c29000a003467980ff19d6002c67a80db10b633b401d856300d60024a21400d800a036c0218c29000e339c67a81bb001a004e31e8cee801b002c0038ce719ea06ec0218c2900b2001406d801310521cfc0068cf7004200d401d8ced0047083400280c3017e02f40218c29002a097c0198dc1080633ec1368cf91dce340a010c00719ce33d40dd80431852016400280db00263ca2006c043185200f4006401399ea001c67380010012510c006c00501b6010c0358c28801733d40058cef001a004c67b8015010233c410a808319f6001405f929f19da00241ac800719ce06ec06d804318523cdc79d8fc280270034004800106b2001c67381bb000a036c0218c29002633cc0818cfd08d645440364013801a01fc674800906b2001c67381bb000a010c614801500de004c88d8ceb07d63cdc7d28767031e1f740a3401386b2001c6738831008630a439f8070801b0d640038ce70376001406d8043185201644148f790ef23d84006800719ce06ec00280db008630a402c801500de33f488d810319d633cc7a783eb217233a4a079384801b001c67381bb008630a41ac800d0ec6) (q (ReplayFast.packedGroup 6 0x12ec0828ef289770cdc76d90db07310f061e090dc893b12749b48a66895b338c4728cb308d2330a255c1110861127e4de85a1166101ce0c185c100e512762d2859d13450d0647581330682274a24cc3db21ce45bc0f483e301ae1a641e9448d97d616746084487876a18da033c5c100ce09d48678592864f031419341ef83de06a221bc437179a168c5f044858bea05b42f844618b4a29ba22bc1fd1e460fdc2f983650bf111460608324888f29e42ce8a6a888b29f4221c59d14dd11062ce8a4e887f2ae42ce8aae8403031406a8200887b168c4ec443b8b4a27ca21cc5a513a110de2ce859f178910ce13a859a885f16844e844258062007c11c4421a1d23032204d1b909aa0faa1ffc5a317bd079e0f3818311b90ff60ba8179008e3ad21f7c5851f3d0fae28a91b687bf16742d18a6086ef0304950435582ce0de20a0c3dd06ed04be0a0812e82730d542998531084604e21aac51706aa04e4212853887bb4c8429943d9920e13748be412f825e00ca1ebc59d17d50f562cf859d17850b9e38083d105cd010e1198042879f0d8c1a843218b3a2c3a0ffc1ff06320fe2044c32101110d0619d83ce867f0cfc2d2834087a70c6c75986d2867f0cfc4e543cf83e606a433a86732216011459b85f4868704ec4c641f786862e720a8c1f721ea054499e43c7a12a3b7a18ecf1d06390ef618c830901b10eee987872a85cf0b9c4b443b981863b2a16fc5d101b1095e1f8825680c3018448b8499093e30da122c3c926ae0e9a08ac6f52412484c08a8072836709e400641278dca1ba4122411581aa1aaa067c09b096500961e19271019e009437f80b2804b0f0c9388337062206cc8ec835121ae4cac9308f070572009410782df03d207e40948033053e124c08a4089824e2e4200bc01701110ede00b922684ff005c13f4275802e09d2147c017051d095e00b82568273005c09c4115802e04520a3c017028d054600b81508167005c059406f802e01ba1dac0170b8d0ebe00b85ca875b005c7b243a9802e4432002c01700090e9e00b921c8737005c5184395802e21621c9c0170d3507be00b81ee8713005c423437b802e2baa1a2c01706890dde00b902286e7005c47f4371802e444a1b7c01710050db600b90c686d7005c8604369802e3b521b2c01720d90d8e00b8ebc81b3005c06c4033802e00ca1aac0170a310d1e1e8890e868716944e743418b422e6a190c5a50b46272218ec32106390cfe2d2859d13990c868ba880f0b3a2eac3288a5285d316745d742a5854a4c34174872a863b293c8f78b9e83bf0c340ef825e85a3458c16888348623005c992430f84620c341ab88a105090c2e00b8275256200ca183c0170c0d0c0e09482ff802e1cba173c017045a0f54302827e84b30f2469e420d884614c2096d03d041902be00b813d025901860578c32802f09647868061002d078e22c8e1280c3096445f806103c6161c44841e384b20dec45f8ed105ce247c7638f0d12ed077e0b683f8819f3c1c0b69260814f1bbc7c0406583c6029c0ef406388b23742030c06500c601840f880ce851b0a2c15942598b120194031806103fa05e20d9c33704b1065e1468d7c819f04cc0b940cd866e12b2033c5c10e51019603289090365019617f8d8905fe35e406780cd060e0f841858197061e0eac03286f105fe190418883030ca21bdc22f88cd063a19ec286406580ce01940318304863b019c03280630c7e17fc463867d114d0c4606780cd060e0f84185830f05fe263c32a819707560df4032806300c223a4188827d0462237c17b8d7106be37f2188c65504ee274c44d92b70b4a2592187c30705fe2344328899286170c1c488830b0b02162448088ef117d0c2e38786f712190c1e76885891da20bfc1838651117e16742c38964860f3b442c38ed10b12388a182c93b1aed0c0e032806300c232341af8c5285ff1c4c38686f70b0e16248d14197819e033417f892f12360c144928643234e203c47983e10606065a182c8b30ca224a20d9c0cf019a019403186fb06e606cc4bd865b07be3b442c4806700c6005c94a837a86070194031835d06b635b20cbc06500c6065c70642ff85fe1bdc4944301927635dc1ad8d6485ff1c3432988b285fb0a346bd4015905620d43e787ab0f820052179c31905e50bee02b909c85f307d466c89491d190bce0fc83f885d73c043718f1a85cf04ec78086e90a650846174821085cb035c16341f5a39a07d466442dd9cde398c32c8e3085b3303c1458b5885ab27c450942d18f560ac2163c72907c50af622b936285573b1412183f8854339fc74984531d390a5e03f8bf6818f031c87d83de8523020403e80831a3d0a3e3838a1a829701fc0a5428d851a150c29f8e5c851b397c2a08e6a850f0fa41f68d7084ff1bac13ac5230a4200ca135c4b9097a12dc74341c78bf2071c2f842658df63c6a130c71d18ca06bc623425f84620d5a12ec8451835022604491fc84b7072c1c9936680b3039c02c82d1098e3ca212cc3c30731065e1af8d7e824f169c2d189ca81c31814249866a807f00fc07082ab0216065c09342578e56488c39642558206142a128c53d0a7e35da122c0b10c7d090e07c9064848307140394143805e007c0a1423b80ae3f4a114c0dd1b41089e1d292e684331f0408942118dc61ba42c84117822e49b209cc12b0271) (ReplayFast.packedGroup 6 0x3c4c37486e70676216c2a8823b058641da11dcf7f0dee18fc76b823b09660b0c33c40a7895a0f9400083f1007e04dc094855b0dee1c3c0b1834f09ce0884320812f0692029c05e80c1018a036c0818313076a46ec80e823906f200c42168449037619ec90c81bf004a1304915847f022e0b140a584ed07ad052e0a58159156e2cc416c835f189d0b1646c916282b3323c2298c90829711ac2508a76822f38d408b81e305a60e143e48ff6822f325462d8c6f1986052c66b40a7800204bc171915a807f0d4c08b81728003156c37b870f0442190409783f907ea05b41d183530422000418e8a5b14ba29440538a5480031bdc38783f902da0d4c1fa81f91e0e3c4c37486e70b6213041628000800b107453340018dee1c3c1fc816d06a616dc1fa81f91e0e3c4c37486e70b16139c0ac83e5069219dc2dc861d000a0004045856d00c200fc4a884ed12b116e69988ed70b3116de33b84268b17032c2c545b19e4e1bdc84e808f003e162c00281ba8b1715541db894d09b24cc20f1c1e308d6117c70841e383c638622b6cc331872114c61a455b825e19521aacf11066a1bec1aa4559a396156a141c283020e0fd2268d1ef2616139c26f84d10a06156438780cb09961b8436f82ff095e1052097c12f095b139c19f412f89ce04ba17cc4ad05f10c3e64d8cbf0cb232d2035c3850f921d14035822901d234cc22c8d2c85e70e143e48745235208a42c541e181be0782086c10d07e9000600081df8e8a1f241c2403f994e31bc650803f188904be09791ef07ca0d2426f82f3070a1f143e387c90ff21ec43a281df234e1c4c386830f110e1b8437186df01360bfc1a9816d02de37ec1fc82e30ada3f4498583ad082915b62c8856d1dae317a2c8c2290b2211ac23b8d308b2334e42388d2c83bf0bcc26f91ef0b6a077c2c88f110e1e03ec76888870dc21b7c13b82310d4e0bfc1fa809b07f63bc42d880211dae113c25a85b708de11d41148d2c8b6f01842b3848108ce32d22dac2790b6703ec0b783568b230bcc26f91ef07ca077c788870f01f63b4444386e10dbe09dc11886a705fe026c2c885b18ab24c2c26584148b231644692822900d600f469741df83be13442d8867889a30bcc7e885591d9a1344904815904ee420476d835712fa37ea0accfd10e120fe41fa816d1e0e3c4c0ac45b189be0bcc0ef809b0966022c24582fe839b00f468a41cb985630c48298c2c825f47bc3c1842707ca0d2426f82f30cee0e1404d842d0f8a1f343e387c900620fec20384050ff220343d88745039604bc2b580fb1da209dc13c86a707ea3bc425781cd08c611d41148d32839b159c22d8c35194a073464e456799b6333432c8ca0839719dc8f791a7101e1c4c38686a70dc60d4c0b6816f02c637ec1fc82e3020e0a7c2578497039608a4148c29108ee119469942918ace117c69c41cb852216642c981cb0baa12d42408cd318b2324c6888c9f18f606bc16d896c8b5b190c210459799a2328c32c8ce4825f04bc13c827b1e4a03ea097c427095e0bcc213867709be026c24b91ef0f060f9409780fb1da209dc3538591045234ec69b8d351dde349a2c8ccd519524364670412f89be10b42028407005e1c2409792e48b17344c22f8d0e8aef3124639905318c90006692822920d200022bac4cf0be515b633c89db0965159e74c8e850cb238f2286c67d0a19108e2978049884601222b2c67d180d158e37384148ac33dec89692088abb19f4914856f1809156e5db8bbe89cf3c8c93f858901f63b14273455984aa48cc1fc414b85a6052a2aac0d71f0d154e0e9800901ae0f8a172c16b22b10566766850b02b20b922a8cfd1206a05740b981592466035c266917b0c7d152e47e8bbc88a30fe41fb897d05c611422a2c4050b3114fe33e8b3c856b088415a4539951e167454845378b462a9a295ca870b3a2a2227fc59f16950b2e567859d15a10aa616582a909fd148e2d28a3e809301241a9451b812e2d3a28ccb4105162a62289caaf13162d4a16fc5d305bd141618e8ba485c30b8413343c3889a103429840498dd20122181c33706050d0678a8340848b0f0c12240259e1600921c8c03b23510d9e18e8bb284230e44108411786ce045a280c0e51f1906f601481bc89ff039c2b64499a4e24a7224acb830b3a2dd2204ce771c921ae474043eb87d6125406a866108110ede35283b686d7193c443831b21ce497c24c869512ba0f2c1b586d28027004c59440c78192031a1d7c79d0a360eba27dcbed0b3a304a27bc4b1035113ce17b8a8e89e32c8c2ce8b30825f0cdc83180ad046643e2024c339025e01241bd424184821cb217fc37b05fd00360f8800c83cf03040f343df87be299c2cf8a5e88632bd42ce8ae485ff0e5401682fe80272fd45fc8ab300262d52195c18708610b06160832a86070c0c78344e783fa2204271cbbb039e05e226fc2332271134e269859d0b4a27aa269cbe10b42278221ec4d326be10f226ec1fd02f510ce21989e50b422f92219c59d0b4a27ba0c4c18908650f3e19b83cf1e0d135e5828b4487ff353c14143d587aa0ffc5e544d3a6be2782264c31b050a0a0c35482ed07e913160e983f68983096c0e5866106a504f656e8ade815f04f4119822d015d12fe5c3859d16f104f61a88357027a0dea25dc1d3039e159a057c37b015e0d4a082c3371db6))))) (q (q (q (ReplayFast.packedGroup 6 0x181433c4231975a2ebc5d88b110de23e02108c4ed0bcd07a681f884883c72c3c2828ba122da2d1a0f0cb3116b2303c55b916d1825076e5f4841917a9072e20d841d17810706608825d16ba2af41468c1a80033c34000417f82fe15a20c9d0fb079d05fe0b1855e828f051c122414b81ae0314192405780ae073202acddb08be375201fc03f00aa11e42368473196d00fe02a803f08de119c66c403f997a11d473d4001829600fc00083571d8a3d420a5c133000104fe9ae842317fd049e6ca911518b901269ae813f009103866548e4d08be392a02ac05501c211a42358cde81c333542388e9c807f00040f88133007d02b6339842a80030bac00040a79dae052a035c5590a9500060f1806b015a42041a88edb0672000418d836b0219000603580ad21020d4419c800123de0432000c0ad257602b407d80ad06ae058c0b6806b04e20c3426f831901363b6c1a8833921a24204443837b0dce1ba400083e5069213448f783f704b60844070836901b610540538491063a410a053c005014e0e142b68c77038205fc0f085e106be316a056c0010cda01ac11680ad024e469c8f78282829744b4335412789ce0cfc00084e700d6137c05691a7110e0bfc09387130e1a1b8c1a981631bf605b41fd86df23de09a47bf8231045a0f941a480db0cae0be476b844f225a0e1433584b50f8a1f0c3e387c91a2e1fe43af877d0e8a16442bb80610396098406f848303b6064c63641278cde140a056c06b04ee3c8c136822d09be000426891ef07f20d5444382ff015a036c01781271ef60c2a0a3c147192a11bc709414788ea119c647412780420cfa056c00100d6137c13b83f904da0d5444382ff07ea47bc0b683531e0e1ba410880ad01b719bc21340ad80021814055c493082901ae06d80010cda01ac1a886e30e1a1954035835701f637ec0b683f905c60d44371870d06721b9c76d800101563b5c30e866b0ce20a72055c06b06ae03ec6fd816d06a20ce484093131db61b8c37380010c7e1a7c0a340a3815644ea035c12700023c1c029806b1df619c411c8031089a01ac00084e7149619bc213850305f101ae09383370002195c1f283490caa17fc37b8f07268a1bac02980ad21ba0f041cf898925d21634793866f09ce19c498e85210146140c3358b27149601ac0e080a90295070665d9067198d052e3f08cb327aa32d2035c00500d608ec01b803d06be341a093c12700021c4c386880f234e1b8c1a9816d028f19c422841279d92049c0a380010caa17fc1fa81f902da3c4c1a986e90ce216c20a3c001225203fc0a3816d1d91051e789835310b61b9c33890770cd64ccc32a412787f23b2400083f70e1200fc32a82e300a60d3c2ff86eb0ce20c9480e81c1018a049c34f8450823305ac1ab40559cfe39dc23b8cb8806b01542164001800200d40a581191d8a0aac1728f2307f20fd403b8f131e0e0d4c0f488870dc6051c36982f107260f8a0a3c14707a6035c26782c6829700d495d8001006a23840a5827f21cd00fe01f83f6829700d40a5827f82da1c4a0a5c0350e2600041fc827f006a0c54367829100a619cc2fa90d3039a052a148c001006a0c541fc827f0522014c36786c30c7217d426c823900621122148c053203909fe01a8efb088d06fe7bd8592806b000401a81bf02330d5c023816b21ce046201ac0010ca600d2122c245192d040e98581031d61091670a846b1c4108ee80b837f0f921d141148d1d08d634820f0c2610f861f1c3af877d03c215da01ac001006a0d5c11d80fa842315842aa844e806b139c4f1800109ce00d438786e306a6014c33a8239039a00c4525864d089a1b2c010405b80b60d7c1ad8d7a80b7251c704404f992e386c22f8e20806b000432684e707ca0d24384821100b6070413f8f0706a642749a08ef70dd20bec00f8035009e113414883f907ea07a40fc929905720e4c18e82450e5249d426784b300d602a418742b98aa61652148c6cd000109fe000823b82da4aca108c6750001078e06d85b526a900160f180048003139c00041df94f6167453641cd883e10b20e0cf13066a4b240b18378800300044f141bf84f20aaa0bfc37f202e1f0c6278ff118d1056687d833704fd052e17c8088825f0ae492a4119a5ba01e208bd0951db202c2081c621212900061f2812f01b6000438686e306a20d4c0298efb101e1a9c38984e702da37ec1fc8f7f05c6040c08b8a4b02321e0c0a581c10b2e159c22e8ccb0d6a2a1208cc2f91dae113c062817f0b2e159c234830e822f014c353834914960464778811682971014216411986920ae408bc1170f0610b42028291006e0bca08bc1df0b21040e1718503020619dc19240db855616ca000c12f00021952053c2f3006e00ec0e6400582b23252000c3e500020d5c07d835106721b9c37186e91db64204320812f0692139c09b816d02c637ec1fc82e304b6084499680a70cf6187408c81bf04760c94047845101b60e5418e8545082a045c23f800509da10ca002c14b000a128211dc1bf0626162c97e83b70116166a053c00106ae03ec0b683f906a21ba409786e31bf60b8c09b84e70dce4cc476b8fd3014e0c9408180f509662752053c3510dc61b9c37493311dae0fe4840932d04b63b6c189858b037600ac1d385530b3500062ad86f70e1e04bc2738001014e0fdc6fd80ff06a6) (ReplayFast.packedGroup 6 0x55c9a4815711d60ce437384df0306109c05383390dce2584055839a830749e40abc18302ae002c0d486fb254e06ce37d833506f2058c788418382ae060a0d4c1572102002a0c1cf130015055e8ba8f1d13a9047e9038678818f17ac120404384da4202011c335000214d401181570086031c129802f0252147c08f8303248102ae13a80aa8087010c19a80010a6a008c063824f060e0a3a033d16100cd053676d90fb066a0b9a082c59d16b103865ae859d16a902665a1859d168102262d18b4e80c731dc481846b00c501c6069829f26d901ae86d805d87324db41f0404f8b0e4c22024c1c302a5011655d8bba803f37141f68e42802f184c89286431849002e00b800b0682005c005801f1a1602ba00fc01f23de002c00b857d0a420114024825f06a619e4371848b0e1e164c0bf85eb09ed01260998016808b02240df401f802e23ac8f7800b002e1b9c8b380af003e01249a4813313a607cc027866f03520b0404f804503ed012600b86e30dd20124005404f8266274c0f981b2809340a485185bd015e102c2bf401381ae491a005c0171e16005c07080170016005c00991ff11d5004e04c8017009e19bc33b805d00020f6c082806b0092078402780990cde005c018867700d647bc2038403080a012420b81050c82017400083db0072398400989d3044209e43098cb1105a215c03882310b3a076a038c1c107b62c942cc859321ae060c6c085d506be035c1338e0e8073096c2ce88451829004e00f800107b6101437c90630a76100c33b805d1c663994730814d04ee09e41a78e471962352401c80e700e2105c320866f0cee00041ed805d1c6605341108613105a215c13c8cb10806398400981c188be1af40e0414d892e063c1a48ded040e12c42578d2b1cd2038c0208093055a0532009c00107b619bc33b805d1c66105c3208bf103c608841368bef0026471c707851906c213ca0f1cded096212bc6958e69055a13b4555406b802e2ffc0828099009e19bc33b805d00020f6c03581e1891a07842ce8b5117da2fa44c88aac80d7078c20680170112013c04c867723de041402e849700020fec1ed806b1cb238b472886590986120c3fd8743037e1be484a89d304ee09e41a78e41195646446a2406b83c6103400b808923de06fc00083db020a078c02780990cde005c33b91ef17fe017437c9095047601ac0ed826b069e149c6a4426b93a6005a0edc1db174508ee3378bff0c8219dc000841d13a6088411d916317dd096e5f9922917dd078e00b81e302fe23aa11dc82b0f9e107411d41e3891602620edc1e3153d07062ce81c0820b00048f784d6813347bc082840304d6005c5ff8001011200c4027825b04fe4d241ed82a31e2e076c04c85ad09190266281864317b2026460b84e91ca5076e72b82dd03b6104c5f7427f8002135a12dd1ef04b60412135c017020a100c5ff8651086d096e207801f005e00ac0188671014e440c869830a84772c945f7851316e507de06183fe83131b8436f841482ff1ba42b14105802e4d2433c801f005e00ac018804f002e1814249825b0ce20a7406980d70a420c2c20a85d51e12109a070c961015d013e02784db23de3c3422740898116102c057404f809e19cc027866f23de1a9a005c00b0f0d013e027801709be23ac09986e90dce4a14213841524ca0e6a037c0452369013e00b813311c2005c47586e30f0e022c057865109261a9a00bc00109be0a0c87d9237060602240bf80170806013c33781050186026c25990a323de4c2a027c283066e43ec1818017212a10340bf8089246e0004337810501a608ec2ab8592802f05fc0448497050643ec181802f066e137c000806f0ce6428c0c4815d0a42164c13f8285002e19bc91b8001050a026c2d490fb060614842eb8edb04420fec78183490e262f74387864104f209b413b86df0dda05e420a9071082e07dc035804f01c22fcc2b78c0b0aca3022070c55d17de15bc601404f809e03841358d9505220d7c59f426b84d61ae407784f51012201c3e387f9070212041af8d92852336541af853f167507de14882ab03ee21d438c8bb883ef20b430981f685570aac22d847519950aae66d84631d1d0a4674f8e9519c234ec135845f006e462200bd00f002e0e62142c07703f605e213fc58900dd06260008283011248dc069827e80df05fc044828321f60c0c0189237066e137c000806f031208ee29085930baa035c13f41899a320622037c28321f6137c1818089246e000437c806e82ff022414190fb09160c0a037d0fb1e0e00c403783371f8e05fc3758605020a030c04d86731d9a08ea044c29101120a14389858905210a16141833721f60c0c84a840d0c4216242be9249089d02261488285052202244b342a1854227141558e7b08b639d2044c2831e06109c1488edb21f60c0c13c857d0b121c3c37086df082a022401092eb09963f045dd42a185420af473b845d1ce50aae23384551d190a461418f0313a90a360e284e2850b1624984428385060a1426f85890e1e07749a882fe80272fbc8b1882b0f9e004c7c08bf2850b0a0c1a1843d17ba1624141c4df0506077470582fe85030a14170828085070bac4ea427f8cde041212ec0d7064d029e2278d85014d07b61fa83f7061207b406c425b8c0a19aa122cbfd0b29011e02383568477147484886eb0966)) (q (ReplayFast.packedGroup 6 0x2fe1b48085017d081e0cf8c3883cb07c426c81e483ff1534006c10f001907e618d814c811707c404584d503cb13141de41db810e032c1b68508829b053478681e2829b05348f78ec70b12161c525414d829a076c2c48baa83b7175c2c381f8829b05340ed8b9f24f210ba0edc5d703c9053629d820703de07fc00c8655175649e438786e103fa14c434e83ef240a133c02280fd03b60604861814d2651081e5cf81ef1756054421c41ff9ece259c77d81f983ca2e7a0f7c1ef03f2081c4b38b630b42270c2ce81a116c107e600c81ff06fa081c4b38b1103f22c52103c1ff040e28f43288b66840f00641be8a210ca22c520ffca0d03fe194456d41ff92ce2b5c0ff85870b3a2b520ffced315b507e600c8ed30b0e0c820f7c00b03de294c0f6c58922e607b438941f783a60dc20f7c00b14ae1bdc387800b0b0e11020acc601046a08bc37b815883db1bdc32a41e383c62ea20b8d3090ca6439c0b884c883c747bc52841dd841e08f400591ba83970a2c15890f1229906565eb8b1b07562db2069c0d30329065e1288196832b0304194416793d228720a5c00b25a2017417690dc824b017417190dc81e7052c52240dd818641ca052d33f01ba4cdc3c6408d8b4a293a038c9a70b4a29c200cd27f00e2006453b8071003216741328a6880e300641328071014a3032038c0190b3a02945f34019a4fe3c4400c80710b0e19dc1ef4071811a1bec38783350df603cc038408d811a07741328125003219cc1ef41258032059c4078641063a1c5424e83df00e611140c78347092e06545098a4314ce28dc20e812509de47ea0cac44500e60f7c2ce8a3f146a0dd43378a6c82cf0064786816714a6290c5338a0314fe29f41ef8643083a0bdc8e3867d0cde29ea0b3c323046e01cc2ce8445149e29c4532929b09da16ac6f281951bd1052e51f841d147904562d089c681eb16844d2408d8df600648d38f110c8215ac78d816703e209647a88d3d23ea0f140f186cd07460bd40f88001046e3c340a58255064a002407a81ed039604540d2812102fa07bc20e8aa115ae2d24046811283df184c41588330f9e204c29486db0a220e345ab41cb969e2f945558b9b05a22f8c3378427039637bc5e041ed83e207b42ed85d91b5907b66d785e31bed078e00081dd8df63c6c00c80bd85aa167405e416780321bec78d849c817b283c11189fe811b1efc3dc87a90f9e0adc0468ee8805719f438d86431081006693f8167017a032c90d850b01160214015801904ca10b4259894a802b088c00a4167a4fe059a092c2231022077441a812504310776408882d10ae20d43d5822305ee47ec1ba8ea325260adc25e828901261a3c411874e82cf486c78681dd04ca059c0abc1570cee27520b3c35903ba0f941c187c70efa1f0c7a5826503c247bc0f183e506b216942ce8065234e059c95a81f10cde3d4469e81990d4e08fc01c82711b7640046de41e3a34e19040f181679e220f241ec89070b9e0ef41f981f902ce497406c41e397c22f6c5cf8bf117e613b433785ab0dde096c42a41e1a3de10da0eed21b03ba19dc0f080a503c610740f2c59d1755078e13281dd03c202945f081e50016078c5578b9f16e62b9411184ed1d52215c41691630cde2fba0f2cbf1083a0ba20f0c26503ba07840528677001607942ce81ed0c862eaa0f6c59d03da20d441687ab10ae07bc21884d317022ae4111834705ee2d6c158866f182907be2ce8b8115724a4c337803883db184c2188223157107962ce8c1683c3077413280a50cee002c5f88be103c2078e3218b9e83c32b945b981e109da2e7a0f0d1fb155d008e0118537155507768d3865104ca10da0edc16b026e17e20e0c33d07a2437a0dfc58717b906d620e8ad6836704d487f40d1905a03444d6881081e7002c07941a9a55e2bea063c671018d060e5c2859d16ed05fe107827c82f717349164157861a3d420a6c1ff09120e240f64015802a458a09fcae10b4e26ca09bc0fd0a0d047e28b820c822b49940f74111836a0a5a070c5750bf1031e99490ff0a5a10141f5406f82de01ba057cac90b3a2b1a055cae90b3a2be2053c4dd04f63c8a050c17b02ee070c0ae4073940616744ff407186f2058c78940678142474c2fc404b80164d12021c129026e00ca011c59f0b3a2a9200bc21d0549002e8f78f0d002e3c2c00b800b00961bec76d8233045a0cdc9228f0721f6008c02180a71de601c4088811f04ea122c1d480ab0b25010e93f800b802e3b6c119822d0046002c58b92070dea029c03381991e06134a00bc0431e2a010c09980010016481c01180430cde04542d486771da204fc2b5880f063a158437a926506ae0d4c057822104f21ba4196833b00e60794245815d02fe16640b9841702fa07542108017105620cc3e78827018e033e5b9859d1701031e063859d16b6089c1c78b691f35031e06382111652089c07040c78a362aac590898b17c501ce06380730345010e067814d234e010c0d9414d9e26033e05380230016203c37a80cf03ba45e408f8357026e0bfa08fc22d046609d4304837b0dd5033e8ba800a81570ddc88080ce8097420411990e3066e1c041e88bcf00960532053c66f0047055c785802300163c540ab402382ae4d2408f80a70046055c0998157014e0d4c1ab8339067608cc93285c90615008e011800a814f) (q (ReplayFast.packedGroup 6 0xa2c3e9806d0f5206a4158880f0862194401c400380c6008c15380b9012e000c04c8183004a203c5b8865100c9012e001800b16e2002c0318023054e02e404b806f01b6077c222898b05ee1f4c3d480f705610096037833300c6008c15380b9012e000c25f804b01160092039c00b16d501be00c8b6b23de0064592859d1665019600180ce8097000c24a403980460a9c05e82d50b3a29a2012c28b00d9000e001806f000200e48d3917906221904339866f004a000c0118149015606a433e804b0b3a283c8f7843080970a2c5798ae3036a0aca01cc025070e008c153808f0ce619bc0018001029202ac057833300720094011828b07161f444178003054e01b40d4880f0c8210c48f78a15017a458a01cc02500060e8c1d883f707ea06a437a8256804b000c0318023054e00940528001059500960318023054e079c044813d0032025c0128187019a0cdc1df804b235d000e0318023054e00e41ea80a500ca0cc4001806300460a9c1ea80a500ca19bc039828b0ce6123427d806d07620064278406d8cfa0e2c03687d50daa21ec18f4073981e16745f4400380c6008c1ea82a7014a0194339848d00e60c4427886f50e2a07c438680b307f219041d183cd07960bd41b3808502fa4b9c3e9873d0d7e1b0433d84ed2412000c53b4085a5560db2039c087010a069a01cc0b70046088c1538063014a19bc33980df066201cc2fe828b017e0e8c828806d0fa247b437b86f5007102fe339866f251a02fa06fc0db23de2d4c2ce8b5a81b728dc2ce8a34817f008c11185fd03960ac433d87a71dfe47b437b8038817319bc05bc1e107bd01ce039859d0a1d01ce5f791ef14d901960828b508047008c21f802323de01ca011c67700ca008c0ab83de80df000409e4065803202dc037800b0a56019454d40b780de01ca052c66f012d027e1d781ba81270df4507406f8cee01bc1ef4089812602245a640938b3a13fa045c3b107560262037d1ef0cee10da032c37d0a71018e24e91ef09a5018625181810a06412421392df1e42263202ac1e9007d01060058243023100ee19b8124801f065c17e400d849a085c02e400595b6190c57e400383e20064002827b00063c340224003863207c41fb80bf03a60c6c18481db003245a40f2800504f609c413b800303fe00346e88dd718f236d46d58d5701d20b6c1af9084801b001413d81f1061a0fdc0e9801903fe05cc09a81f906360c2418c81db22d20794001806304e209dc0c7800d08be35646d68db706be109c01d8497014a4b4c689400d800a09ec0f8830d07ee074c00c81ff02e604d48b483bd096a07e418d83090632076c0f280bf0006018c045827104ee063c6408c7b18e231cc6248427080208148c582db092e1e3482e80350ff21d2c63284b10062120c6178d170cb202e496b4005800a0c6c184831903e207e40ed800322d207946e9800d001e119422e8c7c801f374423b8c78800b0c6c184831903e207e40ed800322d207946ea8ddb00aa116c63f8ddd04de3b140b4816f000a36e46d88d5d1a8204246e44003801e000c01bc27b0e25003e0f88003001b0fdc002c1f104f60c34002800d00de05bc8bb858d02f6469c2aa400d83e21c4c0b781a2800b34f40e9820c8007000c8b481e4800734f40e9831b06120c640f881f903b600648b483bd000600340ff857b05be1714010897d0332109a001cd3d03a600648b483bd096a0c641b4831b061207c40fc81db0116063c18683e502e601940d78005016e000c01d8037007a3e941af800f008211dc030821910b6387a030c27704e2377a020cd3325a639c2007c45f08ca003c42d82771c49003e22f821d04e23782002c3e503e2022c0fc831b06120c640ed8d3d003245a41b481d3077a12d40b98065026a001466d8ccd0106003c6438041192a09c417c936123de0a02020c1af040a0b6c7aa905d01be081c637400f99b6006442d8c9506be0b6c46d8248800b0f940f8808b03f20c6c184831903b634f400c916906d2074c1de84b502e601940d792f1031e03b4799877d0ef23d847c7800500821174007806104d209c4644400f86be3cdc007824680c3320c13b8c988083332c6608c8521920b6c42d8c90800b0f940c781f1011607e418d83090632076c69e916906d2074c1de84b502e601940d78f330ef203b409a92f1061a00146658cc121920b6c16b8c91193a09c443880db05f100161f2818f03e2022c0fc831b06120c640ed8d3d22d20da40e983bd096a05cc03281af1e661df47b0877901da04d409892f1061a1174002804100c24552020c00300823cdc61e835f0125001622e8453061a0c6404f80e5010620a425881f5197e09c416d800481cb12c465a409384e230c2030c18f1e661de4076819f00c230dc61e8c3f04e2432416d8c3080c33ccc3bd874b01da024c70e84970936018415684291a2e327a032c18f01ca318c62c8c5b18ae020c076845d18c209dc1388c4b189a081416d918b1eaa1e343c882610e961dfc0cf8065185613a496b40e5831e0394116845f044e00ec1c88fad0a021d040d684e90e96354c049819f1a1108b66cd8d8b08ca366413b82711ac2359c1c882051e72462a113c45f08ee357c13b8d90843b3eb4232803b1bf10866799877d0e8611dc1c88df283b7133c0ed90ed04a9076e0e9836521ea076a106d1690779) (ReplayFast.packedGroup 6 0x23a059c883001621fa041c671014e19dc05980b5012202dc05380830102197c33e883f10ee48e405c85a7113217f4306888c8173253c93f88fa816b19dc05a40b7913e169c4aa40b5816a19d44ab40b5814e19d42d388a2816719dc05380111112169c48e40a7814e49e400140af8032244a053c5891d8e01ea008c0a70b120042053c067002102462d0859f111d023e2d2897080e300644424059926645d4491404d95ca002c535404b866e052a00bc01707a21caa01fc8490f0600fa015c5a90be1009e2d0806c802b009c96f40118e1e1b8400a80710e263b1c008804d0ca6281c389804d0ca6105c02580a70c823b1c7888a2b00562a02026c011082e005402580a70e26190438786ed1d8e3b448818f11009a01646008c211846023c2d584ed0b3e210c5e9866f183d016602c8811122a2afc2cf866f1551016603d882b106620b475587f510ae0244111822515822ad45498ac3154615c47cc820909da11f41d986c100b211ea048c8350f8220cc413882b1d5601ec1a68113065e05344858b2d167e2cf42768f990b5616bc95681b9016901365998c0d157200ae197822322bd004620b80150e1e1bb47638ed122060134984801121aa07541d180b30122306460b8bab005619c460a40918e1e005402693090172440c7688ec7002243541d18091014e1b8405e80b709da35442b88573015d02de5dc80b703c502f660280b7184d02e633b8502816f16747cc85ab10f2209c05b90ff17e102de0ea80b50a662e7a05ac571042102ce6068c011842308c0478f990b5615c443c882704210246026801121aa07141d1830d0e264c2420b80150c821c3c37686e11d8e3b448818f1102d619dc8248671021a088405980b50122067412240b59832305c6068f81182902ce6038c0103c6300c0158c04812326a4309882b1d563e64433404d8e263b1c33a8654802b0054048804d0e1e1b8429881fd07de05e407080ab895e04da048c7130ca6440c048401582a2012c1a4870f0dda3b1c8818f11002a02cc21e85a5015619dc4df89e713ea1cec10d401582a2012c38986411d8e005438786e31bc6115a059cec7087500564f08be716a602ac5f78015155e19dc21e40ab8cde10f2025c0010095013638786e10d3a440c788810f03a249ba025cec7009a012c57288ed06dd0136763800100da01342cf8ae0809b000403680ab1da23b1c58185ab0e1e1bb456d8afd0cde19cc0a4804d160102ae0258ec722062bbc1758bda80970004763804b02a2167403640a78156000c09081fd014e025a057c53317b502460fe8090814f029c38940ab824243fa052cacb024626f2051c1fb09fa046a045d1750115009e01680270272409204cc09914fa03d4051809914fa04d422140a3a4ee026400140258362009204fc01912fd026604f89a5013228641a184608133006404c8a48813f07cc04b409983fa025e78680918b1249fc2fc85f3008a3ad41fe801b03a20572046c091000602340f98f0d011a49fc0c28589012e24ac2c4927f034a3be402240979e1a435c1fe408d933a0234048c5871d8e295a047c091011e2b62048c00b14a9023e00c8b13029a0df45b28a551dfa05c2036caf50dee01b2045c0671da1022600c8a29254a284a043c58d072d021603686f716b501c6298800280db1c3c033c5870005018e37b8651260d013627686431085012e2d289b2807304cc01c804b1da2018c0b38e09009a32bc0b5816100ce016c6bd8997025201b40c680d30cea3eaa036cda322ae402c15d8e2e809b00e40258ed100c6059c704804d1c8a01b44dd899b0276148a026c039009601340af805b132e04ec044404d9da2018c0b380390692012c7048dc7009a34a411487450f9201c402d838080e33b440b380391a5242bc8ab809122060a9c7d5810e809b3dfc0268deb054e028c1c8406d81ce0b340af909f1af63e246d140678072012c0b581611376016c50f40638072437476d8f0700a6018c14d812e80c700e4783833700963b4403189bb02be38ac02d8f030115018e783803923b2012c50f805b0392440c087403980c63b441ed833711d63c0c03880631da20f6c783803902c2073c0af910323a900e676883db00c63b6c0338337010a017417888eb1e06012c04381930ce2022c03681590071021e0318ed107b63c0c19b80851e0e04a402e88eb0f4a3b6c832806703de0bc401d80530026012c11c8425039a084c043866f011601b404f80388117265c044c5a51449021e28380a9024e051c204835f145d019e76883db00c60cdc475808500ba3c0c3d28edb00760e1c025906502f20ee433a867300ce02a42138e371c92361c70a8d2f06be04b2042c0631da20f6c76d87a500260dcc037d06502f100e601c8a8480db38a41af8d9e8077053c01d4065942e291c1be8a2a80c7018c38786f7148d018e031837d0e1e1bdc51540638e1e1bdc50b404b9da2018c3d281ab26260bb41f08ed30c4a007425d80790095018e03180fb00c601949688ed112fe01b459a806f0e1e1c4c37b80b51cda19c401c8675150901b6768816700da4b44943406f93ee27e41be89fa80db3b1c13140659d8e47aa031cec723cd012e00c828c807319f4541402581d6401a011c54f0a920f1a001c0b70ce6018c01182a70172025c037804b00060df416580ab02920ccc1d282f71316)))) (q (q (ReplayFast.packedGroup 6 0x48b986f70b120064045802307b60bac00581ed0ce6109c0548e551956031c05e8e4f2616394a01cc00b007203f401e403980163be401c89d31a46419201cc00b007200f6832804700f100e678680f90116002c01c809706ed00e601c80f905d617dc001403981f20304061935501161c240b7858906ee00e41a9858902de0064005816905d63be4000808b00460f6c37490a722f600ec0c8803d12c60c144d0899f1346269c2a180f0807b006400589968077008c00080190116002c0b3403981160ddc38480c501823b5c05886e9214e166a011c00b066e008c01c803b06a23c1c01e906505d605bc07e80ed0cee015a01ec03d1e0e008c389816312ce010a01ec03b0072008c01e870d094a06244b3833706a23c1c029803b21f6000400c808b072a0d8c107866f00d6437406180f5026100f6257803b8046337401e802300323c1c020803b008605bc389403b9e0e058c01d404385d600e401180010032012c02c805f00de010c6c880b91b3101be71280b91c3d017e01180010032012c64c804318c1016617580010032012c02c805f024632540218c5a80bf00e40008019009632440218c5680b30bac01c80010032012c05a80b71c32362c021c35f00e501060118966807b008c4b3833706a23c1c02980010032022c06e803c8073008c66e833706a23c1c02980230002006402590fb011600e437b844f01ae00f603d805c8073425402f80b1164e035425584868047002c011803d00720bac05486731d9100f601180191e1a00ee783816102be435c046403980463c1c19b8351001600ec01c857d007a3b2433a86cb090a109482b8020807b002c020403980763c1c17580190002008c01c833706a2014c025808b001600f475a8ec3018203143d2870f00020064045800b0df21bdc03985d5089e258c180853d0232034c729403d9e0e43ec19b835101160064000800b00463c2c01e805d041e010c01d81790206080490881010a42008484a8edd0df2113a01ec0c3077201ba01dc2eb066e0d44005807e80471c2401191730b0e01ca011c33706a23c1c384814b00020064025808b0b0245cc2c3816f02c6008c01e803b112602e402c835f06b6360c6ba8013016101666b18e1106ba02c40098e028077000400c804b066e0d4478387090296058c8b98587004605b42c0808b00b202546b18db31c220d74701803b001237fc70b83ed02650256000801901160d7c1ad8d750d9604c201ecc5506be323a011cf0702da058c0b781290b021c2419b835100020064025808b0016008c01e835f06ba02540898c73191a00ec05d8c8a812b1c242c08f07025205bc0b1816d0116006400083370096008c01e835d06be0d440058095002600ec0588e01017636d204ac30100b2381a01ec33706a23c1c02980010032012c079803d0226025418090dd041e045a04ac33706a2000400c804b0116004c01d80b11aae35cc6c58d65059a0254359813081e7000400c800b189231341ad8c530076314405dc3ed01e5008e38481250176053462b8c4d212a008c1ad801318a50536384835f06ba324464690950026008a039c01900e5052e2979122828f15e4012413d9a6a02e461d413b827630d405e8d32827704640638c38826f04dc6d280bd18d504de08c80c718dd04d62df85f08267150c06d41318f4a004c285408788f6021a097c47d010d049e21a8086824b114c043412388ba021a090c4e5010d046622d8086822b13bc043411388b2021a086c455010d04262b88086820b15cc0434039801600e2006c2150019040e0458de68077002c01d404b8116012a006c24f001903ee276808681ef161409c40d381a629d41d58a2681eb022c00988ac81db0a84043403f807e021a02ac055010d03ae25c84b71981005e075801681cf106404340e58b8617ca06fc56f010d0086010808681b7290406989670ca201c2069cb7b0b3a00942c385151e0a0452067c643010d03362758086818f118c04340bf88de021a05ec475010d02960528b22817711ac04340b988be021a05bc477010d02d623280868167074c1f040af883a021a053c35d254502460f9808f828600d2046c4e323b1021e046804f029902164dc81231589020e0078070803f007c1f383e91b7d01c6539801116fa002c577801906fa2cb2012ca3f16e601c45ee401783620b3c012877f002e02ea011c02308910206733835b1c41002600980088077022c1ed87a5007501fe2db80568083010404b407d85d6000a033c58900cd013e027865312ce000a03dc2bf03b901c62c4800280b313340118102802f005c00891f31169005e02c801700e2235400588a880e3005c02c801906fa235a02cc05900e2000c0df807a80e301642c48bdd00f5016602c807103aa076404b88c080e3016403f807d00e216840cd88c10b4a04844c688bc80e301f404087770f520ad40408019115e1dd43e78ea711620df476d88aa80b3029c05980a7002201c444440178116020c00b88f10016234a00bc0a70122005c041801106fa016200bc083015e023c8ba86f5016a02144828bcf15620f4419e81c124a616340438293002e19d49318629077502d62d08083014e22948ba8895012319dc048408f814e020c047808b114901c61be8070811f020c1c380a70b42023c04589850b0619dc063408f811e45d4001408f8106) (ReplayFast.packedGroup 6 0x3f0402e87f3025e01a40bb8143006a361c73e8543010d017641689150b4a43ac4fa4015889e05940e192e921ae057400a80211d9e165201ec063009d003600c8bdd000200340e1803c80ab00fc038403d80ba14ec06f806b02aa012a006c0190e262f749848ed10002015400280bd0232017429d80df0212113c025806b03e607ac8b98285135e1b8437186df0d3a0f74814816b01b2315c164803d001a27042d38b1f0272080c1268c9100ee092c039879101d63b842c78f4f026d01de08c80bd01c603bc09d8ca5043e026a039c2c909ea2c7c40481391f1e080c126824b1921003606c803d019a048408a800d167d00f662b803d06be0bb4648400d98ae01cc03b8047007a0d7c0068c9080ef0364164837d02222c7463581390cc2093433b81bd152609dc9a5406b821201b4035837d16650176786807080ab2f7498492330afa01c4984923322e61b845ee8fc10032000406f8039009500fe06f804a805301f40148b2e8077166425489b0807312bc298403180de00c2015d1031e220004226802f02860282014c37d15e10076014870f0dc20074298867320910076015801d01fa17e40014029805603f401c801d0bf201dc002803b26b200a201dc02b00ee3b22018c093010500ae00c80c1220600745dd4029813203ec03689790055007601880c5003a440c224401d81f2040401d805d00aa00b4014801d014e15e401f83b5245d029e9b080208077017408080f9004200ec018801d015a195202ec10101f20084768803b018a030c018802d0052007437b870b076a4d842158bc7036e45ec9ca924a807702a478e8031018a02a42bc84491e22029c0fd857901f23c440608153018a030c4c081770e1e1b8c02e803a814f029c07c80ff1d4a05fa054c10101f2031401893610042112c77286510e21029e37b86510a8d004600880b280cb004403240a3802204c2042c0110109027e0088194812f004484b40138022004a02ec01100b9025600882008127004426b408d80221e92045c011242102260089070810300445c0407f80222e2a03ec01101b501ee0088926804b0044012407980222dba037c01107b5014e00883e0809f00445c4404d80222e32023c0111619010e0088b0a80570044521402780222e3a011c01104b90026008832b07b50016008806f011600ac0008009013e014c2c381b30002008c1be80051329008e00880190002265c2d085a70112288c33981ec8013022c0378009008e06fc0158019000249e4013837d167d0026027802b00120eac02186410ca200ac1f483e700de022c00c8001009a2b3459e8b390af21b0442b885f104e008c0c29173137e1b842d380d1163a19dc549402380e22ccc01181090bcd010e015800907560fa4027801919ba259c0018587037e0684388803f0dc214cc24f816b1bb6033c59e4009805600040218967000606fc0d0800906fa01ca021c04f0c821944015807906fa01bc00c804d167a15e4021850d167600240c289bf0b4e19bc58e4009802200ac037804d0af201c42c3808b00322ccc01181091d360024733407980de00ac000804d0b0e06cc039c005136501be01580010a4a01bc1be80030b4a06148b986f7136501be00c806f0a4a000c2d28185132d01be8f780190a4a000c2d28185137d014e00c8052809b0064026406380322ce41be8afc8057019c763801100de00640158b0d00e63884031871280e715e400c835b06be399c6ca81cf02a500ae0088025220600aa031c07300de0064752827304da09c471f8cd51bea0aa4726402b802201e4039806f1da2018c00c800115a62c34197807b00563a7c357904305de0202015c01100322c345c680db0a221a0c33e807d1cce0034710835f01e210440158b80801b00441ed800d020d01f602180190e2e0ecc1ae835b0762029c74d8d951c42205c86b81d1021e3a944318da91aa238fc105810b0ee101ee008801901ae004c73384d706ba0d6c6ca8e2121ae123c75283a080f300447688b8e80e70044523406f8022000403786f717ba45cc0448109020a051c06d406f9e1a01bc00880db01be00940848019018e15045c091730236071c37081530a6605ac62d406f8022036c06f802500ae3b4400c806b135e071c0a98d8b161a004400c835f06ba386472d82ed016501ae00881091701018e0088efd00ce4c245234027804e26da02fc345052a0e62020c0d5018a035c267804080af15e43c183c2804f161c7688011000a009c0df809e804f3c74581800580ae19cc00280270022282a002c05f004e001404c405f80be009e013857900c601c4008802700c62b4c0138063160200160358057004e01bc8b986e12052160c8b986e10a62018c00286ef00c216a403940618b0617c4030831680e7160c09c91730dc214c420b869d01461c6442a887510ee1384416873d0bf226bc0e392930d7e05ac2df80d905ea093413e82210456184c545406f83da009a035c67d029219bc02b405f8af2284202ccae1019a2c0202bc13f0dee45cc41e405381262892026cb2506fa0132025c011004a2c941be8ae4808f004400080190e3d010e377807080830eb418b403d98ae0d746564001800201f201dc16d213e495c387402380e22ccc2d58b3e800300ec000400b8016008c65680bf1cb9008e0868113195d002e72a8cab018e393a000c57d0072)) (q (ReplayFast.packedGroup 5 0x141c005857d095e17cc00882ed0192074c5ee86df26161c4c0c485990316003c81a81bd00ea00ca007c00b26123b44001800d000a028c2be84e28007440c0068005001e03f498480031d9a133c8b985070dc200e45ee800b002a26ec000805480070034002800b17ba4c2c00a801f1376000c03885410a7a0a1c6ad4003a6120034002800b0be63f440a98002802b00dc007c00d000a002c984800f1fa22eea007c00b0039001e0058bdd2612000400a800f0e2615f4014801b007e001c4dd827b003b01142f9400780023b449848bdd001e1c4c2be8029003600fc8b986e3002a0034002800b011a004c271850700ea09ec81a86770be607dc0e98009000e0abc546837d1529006e984800f22e61b842be800d000a002c08e853101c202ac022400f80024c2400a800d000a002c5ee8ed101463f4428180030af2015c0a9811f005244045dd8175001e03f403a812b07d20f9c2858ed912b6032c011805f006100569848bdd0099003600c84e100162f7498480010bf200d4006837d166603ec59e400d809a03ec040400b8032002c00a80028017003400a800b084e13e409a400b83e600740008ed117ba1c4c00a857d00e200fc025800d0026006c05780e7001609ec139816500b602940218d4307ce351a005ced1001a004c00a8bdd0056008400584f9013d006e0f9801d00023b445ee8713002a15f4038803f0096003400980d51caa00ec0ae802d003600bc24c80928077353400081771b0e09ec1ae8e4907ce021200ec001002a02440b5870f0dc200345ee930903e600ac0108ecf0996164a00ac00d002a01040024015801a06cc2708135012900363898bdd26123b440008019001a005402b8049003a07cc0f59173050a1b8436f869d0a6205ac030902901120364002803b1b1a00f466280e900a6163c0288da711ce04f2029c0572052036434e812b0a624b94741838700a603dc33b824d053242dc0de8e1b1c7604f413b812d1c95014e2988057013a04f424d8b1c807740a429880610af201c434e816b03e602e425c81270076163c6678053013a016461d849b163a0df403c40538592125c07b8481040609343fd8937192d007600a85791da2260428a91b9062e3c140a0801d011501262bc8048802b3c3400a403d9b1a0d741af8e5d1c360bb40294015802a000a01ac06d01f62c0200acbdd00e2000498487130032012c288803d015e003400a844f03e645cc3768035000a018c0b5827900ba109c02c8d4d069637c2031c00102ee023c010405d8c8219dc33785a513ea26fc4d9839d135500d68b986e103e600049848bdd0e26190400c804b007a02bc00684e11d9e) (q (ReplayFast.packedGroup 3 0x13c02381090b56033c7508e6b06b6389c1398bba8013002c072870f0dda1c4c320800300fa00340028bdd2616001c0058ed1001205148ea815502b609ec012902501be1444013804f00f6003c20880af0b4a21547248dcf1ce6131c00b40098e2619040048273001a001407e870f0dda000c003800b17ba4c247688027008e003c421807f03ae004c2678962801f16a42f9400980162eea001c00f001a00147688003011a004c389903500164c2405185f30afa0044253870f0dc2141c25785310cee2f740fb86e303a6002404b800100aa012c15785a5135500469848ed10006023400680050026028c38786e100de) (ReplayFast.packedGroup 1 0x19c00c800100063b1c03240038032440c0018007001a00140058bdd26123b4403e800901463f448808081004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35418 : (runProg 6 (evenMask 217) (s35418,get4 s35418 0) p35418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h51 h64 h76 h94 h100 h109 h114 h124 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s35418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R Z5064 u20 20),Z808,Z808⟩,⟨(R u1 Z1672 1),(R (R Z5802 u51 51) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z7581,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1020 u92 92),(R (R (R Z5178 u20 20) u51 51) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1893 u45 45),Z6792,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2833,Z7814,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z369 71),Z4334,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),(R Z5409 u51 51),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2076,Z6898,Z2076,Z2076⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z625 u45 45),Z4660,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),(R Z5633 u51 51),(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z7264,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5090 u20 20) u100 100),Z864,Z864⟩,⟨Z1735,(R (R Z5854 u51 51) u114 114),Z1735,Z1735⟩,⟨Z2647,Z7623,Z2647,Z2647⟩⟩,⟨⟨Z297,Z4108,Z297,Z297⟩,⟨Z1073,(R Z5251 u100 100),Z1073,Z1073⟩,⟨(R Z1947 u54 54),Z6824,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2863,Z7849,Z2863,Z2863⟩⟩,⟨⟨Z440,Z4441,Z440,Z440⟩,⟨Z1229,Z5466,Z1229,Z1229⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6977,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3254⟩,⟨⟨(R Z699 u94 94),(R Z4912 u20 20),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1499 u125 125),(R Z5668 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7298,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z5118 u20 20),Z917,Z917⟩,⟨(R Z1791 u51 51),Z6740,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2666,Z7697,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),(R Z4163 u20 20),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R Z5304 u51 51),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z6863,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z486,(R Z4486 u100 100),Z486,Z486⟩,⟨(R u121 Z1277 121),Z5511,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z7080,Z2198,Z2198⟩,Z3352⟩,⟨⟨(R u71 Z733 71),Z4963,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1582,Z5710,Z1582,Z1582⟩,⟨(R u109 Z2430 109),Z7440,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z966,(R Z5141 u20 20),Z966,Z966⟩,⟨Z1826,Z6762,Z1826,Z1826⟩,⟨(R (R Z2744 u54 54) u61 61),Z7781,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4235 u51 51),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5368 u51 51),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6880,Z2030,Z2030⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z574 76),Z4564,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1350 28),(R Z5588 u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2237,Z7210,Z2237,Z2237⟩,Z3424⟩,⟨⟨(R Z783 u12 12),(R Z5016 u51 51),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1604,(R Z5769 u51 51),Z1604,Z1604⟩,⟨Z2463,Z7496,Z2463,Z2463⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5069 u20 20),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5813,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u114 114),Z7601,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4071,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z5201,Z1025,Z1025⟩,⟨(R u109 Z1899 109),Z6804,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2848 u51 51),Z7823,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4346 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1213,(R Z5431 u100 100),Z1213,Z1213⟩,⟨Z2080,Z6910,Z2080,Z2080⟩,(R u124 Z3105 124)⟩,⟨⟨(R u109 Z641 109),(R (R Z4675 u51 51) u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1461,(R (R Z5638 u51 51) u114 114),Z1461,Z1461⟩,⟨(R u124 (R u76 Z2287 76) 124),Z7269,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R Z5095 u20 20),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1760 u100 100),Z6713,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2652,Z7629,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),(R Z4123 u20 20),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5263 u51 51),Z1077,Z1077⟩,⟨(R u118 Z1956 118),Z6835,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2873⟩,⟨⟨(R u76 Z469 76),(R Z4450 u51 51),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1233,Z5470,Z1233,Z1233⟩,⟨(R Z2160 u58 58),Z7005,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4927,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1557,(R (R Z5675 u51 51) u100 100),Z1557,Z1557⟩,⟨Z2401,Z7388,Z2401,Z2401⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z5124 u20 20),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R Z1813 u100 100),Z6749,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2691 u20 20) u51 51) u60 60),Z7708,(R (R (R Z2691 u20 20) u51 51) u60 60),(R (R (R Z2691 u20 20) u51 51) u60 60)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4176 u20 20),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,Z5320,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6867,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2914⟩,⟨⟨(R Z515 u12 12),(R Z4510 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1288,(R Z5525 u100 100),Z1288,Z1288⟩,⟨Z2217,Z7144,Z2217,Z2217⟩,Z3359⟩,⟨⟨(R u71 Z742 71),(R Z4991 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1586,Z5714,Z1586,Z1586⟩,⟨(R u109 Z2439 109),Z7459,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3585⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z997,(R (R Z5151 u20 20) u114 114),Z997,Z997⟩,⟨Z1830,Z6767,Z1830,Z1830⟩,⟨Z2764,Z7790,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),(R Z4294 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z5379,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6885,Z2041,Z2041⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z581 76),Z4574,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1381,Z5598,Z1381,Z1381⟩,⟨Z2241,Z7223,Z2241,Z2241⟩,Z3430⟩,⟨⟨(R u76 Z790 76),(R Z5036 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u28 Z1612 28),(R Z5775 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2485,Z7519,Z2485,Z2485⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5079 u20 20),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5840 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7605,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z268,Z4082,Z268,Z268⟩,⟨Z1049,Z5215,Z1049,Z1049⟩,⟨Z1909,Z6811,Z1909,Z1909⟩,⟨Z2852,Z7827,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z418 65),Z4366,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,(R Z5447 u100 100),Z1221,Z1221⟩,⟨(R u57 Z2086 57),Z6940,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,⟨⟨Z653,(R Z4699 u51 51),Z653,Z653⟩,⟨Z1484,(R Z5653 u100 100),Z1484,Z1484⟩,⟨(R u109 Z2339 109),Z7276,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,(R Z5101 u20 20),Z901,Z901⟩,⟨(R (R Z1764 u100 100) u114 114),Z6718,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2658,Z7658,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z310 7),(R Z4135 u20 20),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5273,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u118 Z1969 118),Z6855,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2877⟩,⟨⟨(R u76 Z477 76),Z4466,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1242 57),(R Z5488 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7014,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z713 7),Z4945,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R Z5692 u100 100),Z1566,Z1566⟩,⟨Z2411,Z7409,Z2411,Z2411⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z947,(R (R Z5129 u20 20) u100 100),Z947,Z947⟩,⟨Z1817,Z6753,Z1817,Z1817⟩,⟨(R u124 Z2701 124),Z7770,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4186 u20 20),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5333,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6872,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2923⟩,⟨⟨(R u76 Z522 76),Z4528,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5545 u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2224,Z7163,Z2224,Z2224⟩,Z3382⟩,⟨⟨(R u71 Z749 71),(R (R Z4997 u51 51) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1592,Z5737,Z1592,Z1592⟩,⟨Z2444,Z7469,Z2444,Z2444⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3880,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1003,(R Z5156 u20 20),Z1003,Z1003⟩,⟨Z1834,Z6779,Z1834,Z1834⟩,⟨(R u126 (R u118 Z2807 118) 126),Z7798,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4311,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5387,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z6889,Z2052,Z2052⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 Z590 76),Z4587,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1387,Z5610,Z1387,Z1387⟩,⟨Z2247,Z7239,Z2247,Z2247⟩,Z3446⟩,⟨⟨(R u76 Z796 76),Z5041,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1640,(R Z5780 u51 51),Z1640,Z1640⟩,⟨(R (R Z2501 u110 110) u128 128),Z7542,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5085 u20 20),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R Z5846 u51 51),Z1723,Z1723⟩,⟨Z2643,Z7613,Z2643,Z2643⟩⟩,⟨⟨Z291,(R Z4099 u114 114),Z291,Z291⟩,⟨Z1060,Z5237,Z1060,Z1060⟩,⟨Z1925,Z6816,Z1925,Z1925⟩,⟨Z2858,Z7832,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),Z4408,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1225,Z5457,Z1225,Z1225⟩,⟨(R u121 Z2119 121),Z6955,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z663,(R Z4907 u20 20),Z663,Z663⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5660 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z7285,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u114 114),(R Z5111 u20 20),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1787,Z6726,Z1787,Z1787⟩,⟨Z2662,Z7668,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4144 u20 20) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z5293 u51 51),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z6859,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2888⟩,⟨⟨(R u76 Z481 76),(R Z4476 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1270 121),(R (R Z5494 u51 51) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7029,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3326⟩,⟨⟨(R u7 Z720 7),Z4953,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1578,(R (R Z5701 u51 51) u100 100),Z1578,Z1578⟩,⟨Z2426,Z7421,Z2426,Z2426⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R (R Z5134 u20 20) u100 100),Z956,Z956⟩,⟨Z1822,Z6758,Z1822,Z1822⟩,⟨Z2735,Z7775,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),Z4216,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R (R Z5357 u100 100) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6876,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z531,Z4544,Z531,Z531⟩,⟨Z1341,(R Z5566 u114 114),Z1341,Z1341⟩,⟨Z2233,Z7197,Z2233,Z2233⟩,Z3388⟩,⟨⟨Z774,(R Z5007 u51 51),Z774,Z774⟩,⟨Z1600,(R Z5744 u51 51),Z1600,Z1600⟩,⟨(R u46 Z2456 46),Z7479,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3609⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3885,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1012,(R (R Z5173 u20 20) u51 51),Z1012,Z1012⟩,⟨Z1838,Z6786,Z1838,Z1838⟩,⟨(R u118 (R Z2821 u114 114) 118),Z7809,(R u118 (R Z2821 u114 114) 118),(R u118 (R Z2821 u114 114) 118)⟩⟩,⟨⟨(R u71 Z365 71),Z4326,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),Z5400,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,Z6894,Z2058,Z2058⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4650 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1391 u92 92),Z5616,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u124 Z2271 124),Z7260,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3469⟩,⟨⟨(R u76 Z801 76),(R Z5058 u20 20),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5787,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7559,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5066 u20 20),Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5807 u51 51),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7597,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4059,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1021 u92 92),(R (R Z5183 u20 20) u51 51),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1894,Z6793,Z1894,Z1894⟩,⟨Z2834,Z7819,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z370 71),Z4342,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1208 u20 20),(R Z5411 u51 51),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2077 u100 100),Z6899,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u109 Z629 109),Z4662,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u60 60),Z5634,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u60 60)⟩,⟨(R u124 Z2280 124),Z7265,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z5091 u20 20),Z882,Z882⟩,⟨Z1743,(R (R Z5856 u51 51) u114 114),Z1743,Z1743⟩,⟨Z2648,Z7624,Z2648,Z2648⟩⟩,⟨⟨Z298,Z4111,Z298,Z298⟩,⟨Z1074,(R (R Z5253 u51 51) u100 100),Z1074,Z1074⟩,⟨Z1951,Z6827,Z1951,Z1951⟩,Z2865⟩,⟨⟨Z459,Z4443,Z459,Z459⟩,⟨Z1230,(R Z5467 u114 114),Z1230,Z1230⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6978,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3255⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4914 u20 20),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1553,(R Z5669 u100 100),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7366,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R Z5120 u20 20),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1803,Z6741,Z1803,Z1803⟩,⟨Z2678,Z7698,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4170 u20 20) u51 51),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u118 Z1115 118),(R Z5306 u51 51),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u7 Z1993 7),Z6864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u118 Z2908 118)⟩,⟨⟨Z491,(R Z4487 u100 100),Z491,Z491⟩,⟨(R u121 Z1279 121),Z5514,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z7124,Z2207,Z2207⟩,Z3353⟩,⟨⟨(R u71 Z736 71),(R Z4979 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1583,(R Z5711 u114 114),Z1583,Z1583⟩,⟨(R u109 Z2431 109),Z7441,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z967,(R (R Z5142 u20 20) u114 114),Z967,Z967⟩,⟨Z1827,Z6763,Z1827,Z1827⟩,⟨Z2757,Z7785,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),(R Z4236 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5375,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z6881,Z2035,Z2035⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z576 76),(R Z4568 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1358,(R Z5591 u100 100),Z1358,Z1358⟩,⟨Z2238,Z7219,Z2238,Z2238⟩,Z3425⟩,⟨⟨(R Z784 u12 12),Z5017,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1605,Z5770,Z1605,Z1605⟩,⟨(R u46 Z2469 46),Z7508,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z830 1),(R Z5075 u20 20),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1698 65),Z5815,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7602,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4074 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z5202 u114 114),Z1032,Z1032⟩,⟨(R u109 Z1902 109),Z6807,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2849,Z7824,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z392 1),(R Z4349 u51 51),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,(R Z5437 u114 114),Z1217,Z1217⟩,⟨(R Z2081 u100 100),Z6923,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩,⟨⟨(R u109 Z644 109),(R Z4682 u114 114),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5643 u51 51),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u109 Z2332 109),Z7273,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z891,(R (R Z5097 u20 20) u51 51),Z891,Z891⟩,⟨(R (R Z1761 u100 100) u114 114),Z6714,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2655,Z7639,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),(R Z4127 u20 20),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5270,Z1079,Z1079⟩,⟨Z1957,Z6848,Z1957,Z1957⟩,Z2874⟩,⟨⟨(R u76 Z470 76),(R Z4451 u51 51),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1234,Z5472,Z1234,Z1234⟩,⟨Z2164,Z7008,Z2164,Z2164⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z705,(R Z4932 u51 51),Z705,Z705⟩,⟨Z1560,(R (R Z5688 u51 51) u100 100),Z1560,Z1560⟩,⟨Z2407,Z7404,Z2407,Z2407⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z943 u51 51),(R Z5126 u20 20),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R Z1814 u100 100),Z6750,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2692 u20 20) u60 60),Z7714,(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4177 u20 20),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z5321 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z6868,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u118 Z2916 118)⟩,⟨⟨(R Z517 u12 12),Z4516,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1302 28),Z5532,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2220,Z7145,Z2220,Z2220⟩,Z3373⟩,⟨⟨(R u71 Z745 71),(R Z4992 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1588,(R Z5732 u114 114),Z1588,Z1588⟩,⟨(R u109 Z2440 109),Z7461,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3586⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3866,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z999,(R (R Z5152 u20 20) u51 51),Z999,Z999⟩,⟨Z1831,Z6772,Z1831,Z1831⟩,⟨(R Z2771 u125 125),Z7791,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4295 u51 51),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5381,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,Z6886,Z2042,Z2042⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u76 Z583 76),Z4576,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1384,Z5601,Z1384,Z1384⟩,⟨Z2242,Z7224,Z2242,Z2242⟩,Z3441⟩,⟨⟨(R u76 Z791 76),(R Z5037 u51 51),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1614,(R Z5776 u114 114),Z1614,Z1614⟩,⟨Z2487,Z7535,Z2487,Z2487⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5081 u20 20),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5842 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7607,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z269,Z4084,Z269,Z269⟩,⟨Z1051,(R Z5217 u51 51),Z1051,Z1051⟩,⟨(R u109 Z1914 109),Z6812,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2853,Z7828,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z422 65),Z4367,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R (R Z5448 u100 100) u114 114),Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z6941,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z654,(R Z4706 u51 51),Z654,Z654⟩,⟨Z1485,(R Z5656 u100 100),Z1485,Z1485⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z7279,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z904,(R Z5102 u20 20),Z904,Z904⟩,⟨Z1765,Z6723,Z1765,Z1765⟩,⟨Z2659,Z7659,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z312 7),(R Z4138 u20 20),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5274,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1972 u110 110),Z6856,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2878⟩,⟨⟨(R u76 Z478 76),Z4467,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1248 57),(R Z5489 u51 51),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7017,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3318⟩,⟨⟨(R u7 Z714 7),(R Z4947 u51 51),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1572,(R (R Z5697 u100 100) u114 114),Z1572,Z1572⟩,⟨Z2418,Z7415,Z2418,Z2418⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z948,(R (R Z5131 u20 20) u100 100),Z948,Z948⟩,⟨Z1819,Z6755,Z1819,Z1819⟩,⟨(R u124 Z2710 124),Z7771,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4187 u20 20),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5347 u51 51),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6873,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u76 Z525 76),(R Z4535 u51 51),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5546 u51 51),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2226,Z7181,Z2226,Z2226⟩,Z3384⟩,⟨⟨(R u71 Z751 71),Z5002,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1594,(R (R Z5738 u51 51) u114 114),Z1594,Z1594⟩,⟨Z2446,Z7470,Z2446,Z2446⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3881,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1006,(R (R Z5160 u20 20) u51 51),Z1006,Z1006⟩,⟨Z1835,Z6780,Z1835,Z1835⟩,⟨(R u126 (R u118 Z2812 118) 126),Z7799,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4318,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,(R Z5397 u114 114),Z1177,Z1177⟩,⟨Z2053,Z6890,Z2053,Z2053⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4588,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1388 u92 92),(R Z5612 u51 51),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2253,Z7241,Z2253,Z2253⟩,Z3449⟩,⟨⟨(R u76 Z797 76),(R (R Z5042 u51 51) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5782 u51 51),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7550,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5087 u20 20),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5847,Z1724,Z1724⟩,⟨Z2644,Z7614,Z2644,Z2644⟩⟩,⟨⟨Z294,(R Z4102 u51 51),Z294,Z294⟩,⟨Z1067,Z5240,Z1067,Z1067⟩,⟨Z1928,Z6821,Z1928,Z1928⟩,⟨Z2859,Z7843,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4422 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1226,(R Z5458 u114 114),Z1226,Z1226⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6963,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z673 u30 30),(R Z4908 u20 20),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5665 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7286,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z914 u114 114),(R Z5114 u20 20),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1788 u51 51),Z6727,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2663,Z7669,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),(R Z4150 u20 20),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z5294,Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6860,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2897⟩,⟨⟨(R u76 Z482 76),(R Z4478 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1271 121),(R Z5499 u51 51),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z7033,Z2189,Z2189⟩,Z3328⟩,⟨⟨(R u7 Z722 7),Z4956,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1579,(R Z5702 u100 100),Z1579,Z1579⟩,⟨(R Z2427 u45 45),Z7422,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R (R Z5135 u20 20) u100 100),Z958,Z958⟩,⟨Z1823,Z6759,Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),Z7777,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4220,Z334,Z334⟩,⟨(R u7 Z1148 7),(R (R Z5358 u51 51) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6877,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z535,Z4554,Z535,Z535⟩,⟨(R u28 Z1346 28),(R Z5567 u51 51),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2234,Z7199,Z2234,Z2234⟩,Z3390⟩,⟨⟨(R Z779 u12 12),Z5011,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1601,(R Z5756 u51 51),Z1601,Z1601⟩,⟨(R u46 Z2458 46),Z7481,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3610⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1015,(R Z5174 u20 20),Z1015,Z1015⟩,⟨Z1839,Z6787,Z1839,Z1839⟩,⟨Z2825,Z7810,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4327,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1204 u20 20),Z5402,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2070,Z6895,Z2070,Z2070⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4654 u51 51),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5618,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2272 76),Z7261,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3470⟩,⟨⟨(R u76 Z802 76),(R Z5060 u20 20),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1659,(R Z5796 u114 114),Z1659,Z1659⟩,⟨Z2507,Z7569,Z2507,Z2507⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z5067 u20 20) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5808 u51 51),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z7598,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4063,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1022 u92 92),(R (R Z5184 u20 20) u51 51),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1895 u45 45),Z6799,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2839,Z7821,Z2839,Z2839⟩⟩,⟨⟨Z386,Z4343,Z386,Z386⟩,⟨Z1209,(R Z5426 u51 51),Z1209,Z1209⟩,⟨(R Z2078 u100 100),Z6900,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u109 Z632 109),Z4671,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60),Z5635,(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60)⟩,⟨(R u76 Z2281 76),Z7267,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R Z5092 u20 20),Z884,Z884⟩,⟨Z1756,(R Z5863 u51 51),Z1756,Z1756⟩,⟨Z2649,Z7625,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z302 7),Z4119,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1075,Z5258,Z1075,Z1075⟩,⟨(R u118 Z1953 118),Z6832,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2868⟩,⟨⟨Z460,(R Z4446 u114 114),Z460,Z460⟩,⟨Z1231,(R Z5468 u51 51),Z1231,Z1231⟩,⟨Z2136,Z6987,Z2136,Z2136⟩,Z3256⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4918 u20 20),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1554,(R Z5671 u100 100),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7378,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z940 u20 20) u51 51),(R (R Z5121 u20 20) u114 114),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1805,Z6743,Z1805,Z1805⟩,⟨(R (R Z2689 u20 20) u51 51),Z7701,(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4172 u20 20) u51 51),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u118 Z1121 118),Z5314,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u7 Z1995 7),Z6865,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2910⟩,⟨⟨Z493,(R (R Z4494 u51 51) u100 100),Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z5516 u51 51),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z7137,Z2210,Z2210⟩,Z3355⟩,⟨⟨(R u71 Z739 71),Z4981,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1584,(R Z5712 u51 51),Z1584,Z1584⟩,⟨Z2432,Z7454,Z2432,Z2432⟩,Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z968,(R Z5148 u20 20),Z968,Z968⟩,⟨Z1828,Z6764,Z1828,Z1828⟩,⟨Z2758,Z7786,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R Z4266 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5377 u51 51),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z6883,Z2036,Z2036⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z577 76),(R Z4570 u51 51),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1378,(R (R Z5592 u100 100) u114 114),Z1378,Z1378⟩,⟨Z2239,Z7220,Z2239,Z2239⟩,Z3427⟩,⟨⟨(R u76 Z785 76),Z5018,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1606,Z5771,Z1606,Z1606⟩,⟨Z2472,Z7517,Z2472,Z2472⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z5076 u20 20) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R (R Z5838 u51 51) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7603,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z247,(R Z4075 u100 100),Z247,Z247⟩,⟨Z1044,Z5205,Z1044,Z1044⟩,⟨(R u109 Z1905 109),Z6809,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2850 u51 51),Z7825,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4350 u51 51),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1219,(R Z5438 u51 51),Z1219,Z1219⟩,⟨(R Z2082 u100 100),Z6937,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z646,(R Z4695 u51 51),Z646,Z646⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5644 u51 51),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u109 Z2334 109),Z7274,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,(R Z5098 u20 20),Z892,Z892⟩,⟨(R (R Z1762 u100 100) u114 114),Z6715,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2656,Z7652,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),(R Z4130 u20 20),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5271 u114 114),Z1082,Z1082⟩,⟨(R u118 Z1960 118),Z6849,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2875⟩,⟨⟨Z472,Z4457,Z472,Z472⟩,⟨Z1235,(R Z5476 u51 51),Z1235,Z1235⟩,⟨Z2171,Z7011,Z2171,Z2171⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z707 7),Z4941,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1563,(R Z5689 u100 100),Z1563,Z1563⟩,⟨Z2408,Z7406,Z2408,Z2408⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3822,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z944,(R (R Z5127 u20 20) u100 100),Z944,Z944⟩,⟨(R Z1815 u100 100),Z6751,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2697 124),Z7723,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4178 u20 20),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5322 u51 51),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z6869,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u118 Z2917 118)⟩,⟨⟨(R Z518 u12 12),Z4520,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5535,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2222,Z7148,Z2222,Z2222⟩,Z3375⟩,⟨⟨(R u71 Z746 71),(R Z4995 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1589,(R Z5733 u51 51),Z1589,Z1589⟩,⟨(R u109 Z2441 109),Z7463,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3587⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1000,(R Z5153 u20 20),Z1000,Z1000⟩,⟨Z1832,Z6773,Z1832,Z1832⟩,⟨(R u126 (R u118 Z2800 118) 126),Z7793,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4296 u51 51),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5383,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z6887,Z2047,Z2047⟩,Z3018⟩,⟨⟨(R u76 Z585 76),Z4578,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1385,(R Z5602 u114 114),Z1385,Z1385⟩,⟨Z2243,Z7225,Z2243,Z2243⟩,Z3443⟩,⟨⟨Z794,Z5038,Z794,Z794⟩,⟨(R u28 Z1623 28),(R Z5778 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2489,Z7538,Z2489,Z2489⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5082 u20 20) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z5843 u51 51),Z1706,Z1706⟩,⟨Z2640,Z7608,Z2640,Z2640⟩⟩,⟨⟨Z287,Z4095,Z287,Z287⟩,⟨Z1054,Z5219,Z1054,Z1054⟩,⟨Z1920,Z6813,Z1920,Z1920⟩,⟨Z2856,Z7829,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z424 65),Z4384,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,(R (R Z5449 u51 51) u100 100),Z1223,Z1223⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6951,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3211⟩,⟨⟨(R u46 Z656 46),(R Z4905 u20 20),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1487,(R (R Z5657 u100 100) u114 114),Z1487,Z1487⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7283,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨Z907,(R Z5105 u20 20),Z907,Z907⟩,⟨Z1767,Z6724,Z1767,Z1767⟩,⟨Z2660,Z7662,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),(R Z4139 u20 20),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5280 u51 51),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,Z6857,Z1977,Z1977⟩,Z2884⟩,⟨⟨(R u76 Z479 76),(R Z4469 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1265 121),Z5490,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2186 u122 122),Z7018,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3321⟩,⟨⟨(R u7 Z716 7),Z4948,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R (R Z5698 u51 51) u100 100),Z1574,Z1574⟩,⟨(R Z2423 u45 45),Z7416,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z950,(R (R (R Z5132 u20 20) u100 100) u114 114),Z950,Z950⟩,⟨Z1820,Z6756,Z1820,Z1820⟩,⟨(R (R Z2715 u100 100) u114 114),Z7772,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z331 71),Z4191,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5353 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6874,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z526 76),Z4539,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5548,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2230,Z7191,Z2230,Z2230⟩,Z3385⟩,⟨⟨Z758,Z5005,Z758,Z758⟩,⟨Z1595,(R Z5739 u114 114),Z1595,Z1595⟩,⟨Z2452,Z7472,Z2452,Z2452⟩,Z3596⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3882,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1008,(R Z5164 u20 20),Z1008,Z1008⟩,⟨Z1836,Z6781,Z1836,Z1836⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7801,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4319,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5398 u51 51),Z1182,Z1182⟩,⟨Z2054,Z6892,Z2054,Z2054⟩,(R u124 (R u121 Z3045 121) 124)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4594,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5613,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2267 u12 12) u60 60),Z7257,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3451⟩,⟨⟨Z798,(R Z5047 u51 51),Z798,Z798⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5783,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7557,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5088 u20 20),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5849,Z1726,Z1726⟩,⟨Z2645,Z7615,Z2645,Z2645⟩⟩,⟨⟨Z295,(R Z4103 u51 51),Z295,Z295⟩,⟨Z1070,(R Z5242 u51 51),Z1070,Z1070⟩,⟨Z1931,Z6822,Z1931,Z1931⟩,⟨Z2860,Z7844,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z431 65),Z4427,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1227,(R Z5459 u51 51),Z1227,Z1227⟩,⟨(R u121 Z2123 121),Z6974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z679,(R (R Z4909 u20 20) u100 100),Z679,Z679⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5666 u100 100) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7287,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u114 114),(R (R Z5115 u20 20) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1789 u51 51),Z6729,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2664,Z7671,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),(R Z4151 u20 20),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u118 Z1106 118),Z5295,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u7 Z1987 7),Z6861,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z483,(R Z4480 u100 100),Z483,Z483⟩,⟨(R u121 Z1274 121),(R Z5500 u51 51),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z7059,Z2194,Z2194⟩,Z3335⟩,⟨⟨(R u7 Z723 7),(R Z4960 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1580,(R Z5704 u100 100),Z1580,Z1580⟩,⟨(R u109 Z2428 109),Z7433,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R (R Z5137 u20 20) u100 100),Z961,Z961⟩,⟨Z1824,Z6760,Z1824,Z1824⟩,⟨(R (R Z2741 u54 54) u61 61),Z7778,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4228,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5363,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6878,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z545,Z4556,Z545,Z545⟩,⟨(R u28 Z1347 28),Z5569,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2235,Z7200,Z2235,Z2235⟩,Z3415⟩,⟨⟨(R Z780 u12 12),Z5014,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1602,Z5757,Z1602,Z1602⟩,⟨Z2459,Z7484,Z2459,Z2459⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3955 u51 51),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5175 u20 20),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1844,Z6788,Z1844,Z1844⟩,⟨Z2827,Z7812,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z367 71),Z4330,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R (R Z5403 u51 51) u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2071,Z6896,Z2071,Z2071⟩,(R u121 Z3055 121)⟩,⟨⟨Z599,(R Z4655 u51 51),Z599,Z599⟩,⟨(R u28 Z1395 28),(R Z5620 u51 51),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u124 Z2274 124),Z7262,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3471⟩,⟨⟨(R u76 Z803 76),(R (R Z5061 u20 20) u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1663 1),Z5798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z7579,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z5068 u20 20) u51 51),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5810 u51 51),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z7600,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4068,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5198,Z1023,Z1023⟩,⟨(R Z1897 u45 45),Z6801,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2847 u51 51),Z7822,(R Z2847 u51 51),(R Z2847 u51 51)⟩⟩,⟨⟨Z387,Z4344,Z387,Z387⟩,⟨Z1212,Z5427,Z1212,Z1212⟩,⟨(R Z2079 u100 100),Z6909,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u109 Z635 109),(R (R Z4674 u51 51) u114 114),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1447,Z5637,Z1447,Z1447⟩,⟨(R u124 (R u76 Z2284 76) 124),Z7268,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z5093 u20 20),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5867 u51 51),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2651,Z7627,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),Z4120,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5261,Z1076,Z1076⟩,⟨Z1954,Z6834,Z1954,Z1954⟩,Z2872⟩,⟨⟨(R Z461 u12 12),(R Z4449 u51 51),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1232,Z5469,Z1232,Z1232⟩,⟨(R u46 Z2154 46),Z6988,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3257⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4920 u20 20),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1556,(R Z5673 u100 100),Z1556,Z1556⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7379,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z941 u20 20) u51 51),(R (R Z5122 u20 20) u51 51),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨Z1808,Z6748,Z1808,Z1808⟩,⟨(R (R (R Z2690 u20 20) u51 51) u60 60),Z7704,(R (R (R Z2690 u20 20) u51 51) u60 60),(R (R (R Z2690 u20 20) u51 51) u60 60)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4174 u20 20),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),Z5317,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),Z6866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2911⟩,⟨⟨(R Z514 u12 12),(R (R Z4495 u51 51) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1282,(R Z5522 u100 100),Z1282,Z1282⟩,⟨Z2212,Z7141,Z2212,Z2212⟩,Z3357⟩,⟨⟨(R u71 Z740 71),Z4982,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1585,Z5713,Z1585,Z1585⟩,⟨(R u109 Z2438 109),Z7457,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5150 u20 20),Z969,Z969⟩,⟨Z1829,Z6766,Z1829,Z1829⟩,⟨Z2761,Z7787,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),Z4278,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5378,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,Z6884,Z2038,Z2038⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z579 76),(R Z4571 u51 51),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1379,(R (R Z5593 u51 51) u100 100),Z1379,Z1379⟩,⟨Z2240,Z7222,Z2240,Z2240⟩,Z3428⟩,⟨⟨Z787,(R Z5024 u51 51),Z787,Z787⟩,⟨(R u28 Z1611 28),(R (R Z5774 u51 51) u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2479 u64 64),Z7518,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5078 u20 20),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5839 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7604,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z4079,Z267,Z267⟩,⟨Z1046,Z5212,Z1046,Z1046⟩,⟨(R u109 Z1908 109),Z6810,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2851 u51 51),Z7826,(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨(R u65 Z415 65),Z4358,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1220,(R Z5444 u100 100),Z1220,Z1220⟩,⟨Z2083,Z6939,Z2083,Z2083⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z652,(R Z4698 u51 51),Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5646 u51 51),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u109 Z2336 109),Z7275,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z5099 u20 20),Z895,Z895⟩,⟨(R Z1763 u114 114),Z6716,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2657,Z7656,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),(R Z4131 u20 20),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R Z5272 u51 51),Z1088,Z1088⟩,⟨(R u118 Z1962 118),Z6852,(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z2876⟩,⟨⟨Z476,Z4458,Z476,Z476⟩,⟨(R u57 Z1239 57),Z5478,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z7012,Z2177,Z2177⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z710 7),Z4942,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1565,(R Z5690 u100 100),Z1565,Z1565⟩,⟨Z2409,Z7408,Z2409,Z2409⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z945,(R (R Z5128 u20 20) u100 100),Z945,Z945⟩,⟨(R Z1816 u100 100),Z6752,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2699,Z7769,Z2699,Z2699⟩⟩,⟨⟨(R u71 Z328 71),(R Z4179 u20 20),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z5330,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z6870,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u118 Z2920 118)⟩,⟨⟨Z519,Z4527,Z519,Z519⟩,⟨Z1322,Z5544,Z1322,Z1322⟩,⟨Z2223,Z7158,Z2223,Z2223⟩,Z3378⟩,⟨⟨(R u71 Z748 71),(R (R Z4996 u100 100) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,Z5734,Z1591,Z1591⟩,⟨(R u109 Z2443 109),Z7464,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3875,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1002,(R Z5154 u20 20),Z1002,Z1002⟩,⟨Z1833,Z6774,Z1833,Z1833⟩,⟨(R u126 (R u118 Z2806 118) 126),Z7796,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4310,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5385 u51 51),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2049,Z6888,Z2049,Z2049⟩,(R u57 Z3030 57)⟩,⟨⟨(R u76 Z587 76),Z4586,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1386,(R Z5603 u51 51),Z1386,Z1386⟩,⟨Z2244,Z7229,Z2244,Z2244⟩,Z3445⟩,⟨⟨(R u76 Z795 76),Z5039,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5779 u51 51),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2498,Z7541,Z2498,Z2498⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z5083 u20 20) u51 51),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5844 u51 51),Z1712,Z1712⟩,⟨Z2642,Z7609,Z2642,Z2642⟩⟩,⟨⟨Z288,Z4096,Z288,Z288⟩,⟨Z1058,(R Z5235 u100 100),Z1058,Z1058⟩,⟨Z1924,Z6814,Z1924,Z1924⟩,⟨Z2857,Z7830,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),Z4396,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z5454,Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z6953,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3231⟩,⟨⟨Z657,(R Z4906 u20 20),Z657,Z657⟩,⟨Z1490,(R Z5659 u100 100),Z1490,Z1490⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7284,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z912 u114 114),(R Z5108 u20 20),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1770,Z6725,Z1770,Z1770⟩,⟨Z2661,Z7663,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4142 u20 20) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5292 u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6858,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2885⟩,⟨⟨(R u76 Z480 76),(R Z4474 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1268 121),Z5493,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7027,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3322⟩,⟨⟨(R u7 Z719 7),Z4951,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1576,(R (R Z5699 u51 51) u100 100),Z1576,Z1576⟩,⟨(R Z2425 u45 45),Z7418,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z952,(R (R (R Z5133 u20 20) u51 51) u100 100),Z952,Z952⟩,⟨Z1821,Z6757,Z1821,Z1821⟩,⟨Z2719,Z7774,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),Z4195,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5356 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6875,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z529 76),Z4543,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5552,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2232,Z7195,Z2232,Z2232⟩,Z3386⟩,⟨⟨Z773,(R Z5006 u114 114),Z773,Z773⟩,⟨Z1598,(R Z5742 u114 114),Z1598,Z1598⟩,⟨Z2454,Z7473,Z2454,Z2454⟩,Z3606⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3884,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1009,(R (R Z5172 u20 20) u114 114),Z1009,Z1009⟩,⟨Z1837,Z6785,Z1837,Z1837⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7808,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4322 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1197,Z5399,Z1197,Z1197⟩,⟨Z2055,Z6893,Z2055,Z2055⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4602 u51 51),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1390 u92 92),Z5614,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2269,Z7258,Z2269,Z2269⟩,Z3455⟩,⟨⟨Z800,(R Z5057 u20 20),Z800,Z800⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5785,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2505 u128 128),Z7558,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5089 u20 20),Z859,Z859⟩,⟨Z1729,(R (R Z5853 u51 51) u114 114),Z1729,Z1729⟩,⟨Z2646,Z7616,Z2646,Z2646⟩⟩,⟨⟨Z296,Z4107,Z296,Z296⟩,⟨Z1072,(R Z5248 u100 100),Z1072,Z1072⟩,⟨Z1937,Z6823,Z1937,Z1937⟩,⟨Z2862,Z7845,Z2862,Z2862⟩⟩,⟨⟨Z436,Z4434,Z436,Z436⟩,⟨Z1228,Z5461,Z1228,Z1228⟩,⟨(R u121 Z2125 121),Z6976,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z683,(R Z4911 u20 20),Z683,Z683⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5667 u51 51) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7289,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z916 u114 114),(R Z5117 u20 20),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1790 u51 51),Z6730,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2665,Z7678,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),(R Z4162 u20 20),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u118 Z1109 118),(R Z5303 u51 51),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u7 Z1990 7),Z6862,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z485,(R Z4485 u100 100),Z485,Z485⟩,⟨(R u121 Z1276 121),(R Z5502 u51 51),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z7073,Z2196,Z2196⟩,Z3351⟩,⟨⟨(R u7 Z725 7),(R Z4961 u51 51),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1581,(R Z5706 u100 100),Z1581,Z1581⟩,⟨(R u109 Z2429 109),Z7437,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3831,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z964,(R Z5138 u20 20),Z964,Z964⟩,⟨Z1825,Z6761,Z1825,Z1825⟩,⟨(R (R Z2743 u54 54) u61 61),Z7779,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4234 u51 51),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5366,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,Z6879,Z2024,Z2024⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z573 76),Z4562,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1349 28),(R Z5580 u51 51),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2236,Z7208,Z2236,Z2236⟩,Z3422⟩,⟨⟨(R Z781 u12 12),(R Z5015 u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1603,(R Z5768 u114 114),Z1603,Z1603⟩,⟨Z2461,Z7494,Z2461,Z2461⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4051 u20 20),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5177 u20 20),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1871,Z6791,Z1871,Z1871⟩,⟨Z2828,Z7813,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z368 71),Z4332,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1206,(R Z5408 u51 51),Z1206,Z1206⟩,⟨Z2072,Z6897,Z2072,Z2072⟩,(R u121 Z3056 121)⟩,⟨⟨(R Z621 u45 45),Z4658,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5632 u114 114),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R u76 Z2275 76),Z7263,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3472⟩,⟨⟨Z804,(R Z5063 u20 20),Z804,Z804⟩,⟨(R u1 Z1666 1),Z5801,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z7580,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35418 ok35418)
