import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s30230 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066027700252) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 1008923970718318664) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 8781442900588476366880) (lf 52232641470535) (lf 52232641470535)) (lf 210014103650366)) (node (node (lf 5435957261) (lf 1053958872312397908) (lf 5435957261) (lf 5435957261)) (node (lf 1107986125593821334) (lf 8855473108646722584676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338127) (lf 8560226095687728234544) (lf 6510338127) (lf 6510338127)) (lf 3162439)) (node (node (lf 120409073885339) (lf 8634103141776224976940) (lf 120409073885339) (lf 120409073885339)) (node (lf 126458200178887) (lf 7674566187574735667212) (lf 126458200178887) (lf 126458200178887)) (lf 61029942616103) (lf 3187075)) (node (node (lf 2885984291) (lf 1080990366486626406) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 7674566193072293806102) (lf 6375989323) (lf 6375989323)) (lf 827437) (lf 116560313385044))) (node (node (node (lf 1122313) (lf 981879288041783340) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 8634031101774372962380) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 8191246169420499304480) (lf 122609976533143) (lf 122609976533143)) (lf 3195149)) (node (node (lf 14027202705) (lf 98967589814316) (lf 14027202705) (lf 14027202705)) (node (lf 516143) (lf 8560145008904202862600) (lf 516143) (lf 516143)) (node (lf 1008928926708908190) (lf 8191291221909447508030) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342673)) (node (node (lf 88521223397517) (lf 954865387664212026) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259970569) (lf 7305793435686459179020) (lf 57729259970569) (lf 57729259970569)) (lf 127008828350631) (lf 128654940913671)) (node (node (lf 1324114368157466630) (lf 1008918478931624012) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1712209) (lf 7969849206241004863510) (lf 1712209) (lf 1712209)) (lf 131407411994799) (lf 128655075508330))) (node (node (node (lf 80999653353768227677749252) (lf 102266796572730) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390276241) (lf 8412679184486756958292) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332287332425) (lf 7969849215037097885734) (lf 53332287332425) (lf 53332287332425)) (lf 3375389)) (node (node (lf 1252047977422446598) (lf 8412553061706957799468) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1663173) (lf 5534689831825006821388) (lf 1663173) (lf 1663173)) (node (lf 123710025113761) (lf 8560262135479863541828) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)) (node (node (lf 4228112407) (lf 963882482523619404) (lf 4228112407) (lf 4228112407)) (node (lf 129206509478091) (lf 7010456383720266088468) (lf 129206509478091) (lf 129206509478091)) (lf 7584161893) (lf 1035953265466703883)) (node (node (lf 128104447402121) (lf 1053967669344944228) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353681) (lf 8560226081394077073430) (lf 132506252353681) (lf 132506252353681)) (lf 13577312605488242360368) (lf 1026937273474383956))) (node (node (node (lf 647179) (lf 119858042454088) (lf 647179) (lf 647179)) (node (lf 102266796671155) (lf 8855419057754612645974) (lf 102266796671155) (lf 102266796671155)) (node (lf 1558297154224275530) (lf 7674701315354766327856) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309867)) (node (node (lf 88520954912905) (lf 8855355984270085161004) (lf 88520954912905) (lf 88520954912905)) (node (lf 14295867589) (lf 5903633720499123699724) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 8560262138778398425162) (lf 1876069) (lf 1876069)) (lf 3162479)) (node (node (lf 6509830173) (lf 1026938374865059926) (lf 6509830173) (lf 6509830173)) (node (lf 44535388872717) (lf 8560081965106489327636) (lf 44535388872717) (lf 44535388872717)) (lf 131407411962027) (lf 117659019706454)) (node (node (lf 102816082665643) (lf 8855401027962940342330) (lf 102816082665643) (lf 102816082665643)) (node (lf 1794259) (lf 8560172040397571784730) (lf 1794259) (lf 1794259)) (lf 2023635) (lf 92369446305820)))) (node (node (node (node (lf 286731) (lf 1026906483658915868) (lf 286731) (lf 286731)) (node (lf 95119165653132) (lf 1008926169741606984) (lf 95119165653132) (lf 95119165653132)) (node (lf 12617969311018801217558) (lf 7969849211738563002400) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3252619)) (node (node (lf 3288604689) (lf 1035945573314510934) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629402) (lf 5903588682303826657288) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376054815) (lf 8781623053369664536624) (lf 6376054815) (lf 6376054815)) (lf 3293511)) (node (node (lf 119859250954395) (lf 12215287880) (lf 119859250954395) (lf 119859250954395)) (node (lf 40136939708425) (lf 8781370831999322030092) (lf 40136939708425) (lf 40136939708425)) (lf 13208364209916567371814) (lf 3383707)) (node (node (lf 10773348923200854310916) (lf 981886985562701882) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449862223) (lf 6494019608349008805910) (lf 7449862223) (lf 7449862223)) (lf 7584211051) (lf 125356406407268))) (node (node (node (lf 1188989884648439812) (lf 12215287976) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16040468655) (lf 8634040108973627719756) (lf 16040468655) (lf 16040468655)) (node (lf 8191327264458147414166) (lf 7969930276531855818784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211535)) (node (node (lf 1220629) (lf 981883686356729900) (lf 1220629) (lf 1220629)) (node (lf 860289795624386718) (lf 8191237149027105013768) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018385) (lf 8560289153779092930622) (lf 53332690018385) (lf 53332690018385)) (lf 3473749)) (node (node (lf 87971467575444) (lf 1053944579466543162) (lf 87971467575444) (lf 87971467575444)) (node (lf 57730333745161) (lf 7969903243938975268876) (lf 57730333745161) (lf 57730333745161)) (lf 135805189808295) (lf 123151745351687)) (node (node (lf 127005875314855) (lf 963886880704348244) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192781) (lf 7674728322658879438870) (lf 62128917192781) (lf 62128917192781)) (lf 1080995317913600174) (lf 116558433779784))) (node (node (node (lf 95118293082253) (lf 117659959361622) (lf 95118293082253) (lf 95118293082253)) (node (lf 797232803100295312) (lf 8412697198885266473044) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709622509781) (lf 7010555475006696325162) (lf 123709622509781) (lf 123709622509781)) (lf 3178785)) (node (node (lf 118209782161559) (lf 1008900880974020652) (lf 118209782161559) (lf 118209782161559)) (node (lf 1728711) (lf 6124985642184786214924) (lf 1728711) (lf 1728711)) (node (lf 15101272225) (lf 8191264204709729747014) (lf 15101272225) (lf 15101272225)) (lf 3440993)) (node (node (lf 10805829783) (lf 1035940076561678412) (lf 10805829783) (lf 10805829783)) (node (lf 14698537163) (lf 7231844334202947633172) (lf 14698537163) (lf 14698537163)) (lf 132506789404901) (lf 100066028355612)) (node (node (lf 128104984289417) (lf 954865381221662778) (lf 128104984289417) (lf 128104984289417)) (node (lf 1080987069898670224) (lf 8781623039076013375510) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16175194321) (lf 1008923974476496982))) (node (node (node (lf 81605370723245044590002182) (lf 128654135607368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 99517749035156) (lf 8486529212276024311894) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245066907) (lf 8781505959779352690736) (lf 122610245066907) (lf 122610245066907)) (lf 3309873)) (node (node (lf 720660063086346376) (lf 8486457131592242069548) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125358554316997) (lf 7453160222693544607756) (lf 125358554316997) (lf 125358554316997)) (node (lf 13134550210374361710628) (lf 8781650092559614853200) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342703)) (node (node (lf 123705863954589) (lf 1026940573888315482) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912724033677) (lf 7674737328758622568468) (lf 114912724033677) (lf 114912724033677)) (lf 130857656139946) (lf 126455112728678)) (node (node (lf 102266259734699) (lf 981896874993221704) (lf 102266259734699) (lf 102266259734699)) (node (lf 1531272257522401300) (lf 8781541976481743814682) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1728691) (lf 100067639001116)))) (node (node (node (node (lf 4630585349) (lf 8855464061865049227292) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 1035953265466703944) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881991) (lf 7305793446681575456800) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 10805715085) (lf 1035953269895905380) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 8191075019440519381000) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 7969876249829001691198) (lf 123710025195679) (lf 123710025195679)) (lf 3162443)) (node (node (lf 18143888236557) (lf 119858982715482) (lf 18143888236557) (lf 18143888236557)) (node (lf 57730333745223) (lf 7231916387398939181068) (lf 57730333745223) (lf 57730333745223)) (lf 128108608643239) (lf 3539327)) (node (node (lf 125906229502117) (lf 117659958689864) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040730831) (lf 7305703369191469744150) (lf 16040730831) (lf 16040730831)) (lf 7449927727) (lf 102266796441658))) (node (node (node (lf 10201727113) (lf 116560313516116) (lf 10201727113) (lf 10201727113)) (node (lf 12819226791) (lf 8855419052257054507084) (lf 12819226791) (lf 12819226791)) (node (lf 9076798001593970114710) (lf 8191327234213792120864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326223)) (node (node (lf 117110136348821) (lf 1053941280394788908) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015575691422) (lf 8191246156226359771144) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457315920) (lf 8560181070686570725444) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424599)) (node (node (lf 1302559) (lf 117659824472136) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 8560226075896518934540) (lf 1663051) (lf 1663051)) (lf 9076843046387410583718) (lf 1080976068271767563)) (node (node (lf 126456052383911) (lf 1053958873251922004) (lf 126456052383911) (lf 126456052383911)) (node (lf 101553901283135817486237712) (lf 7674737329858134196246) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7584211049) (lf 128653061865544))) (node (node (node (lf 94568470151309) (lf 126456052383846) (lf 94568470151309) (lf 94568470151309)) (node (lf 1080961229026295952) (lf 8634085149367948017748) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123159866687700) (lf 7969786166841337839658) (lf 123159866687700) (lf 123159866687700)) (lf 3162407)) (node (node (lf 117659959230615) (lf 1080958476085690412) (lf 117659959230615) (lf 117659959230615)) (node (lf 1017928978064261316) (lf 7231790286609372577804) (lf 1017928978064261316) (lf 1017928978064261316)) (node (lf 6913040483) (lf 8781587036667273412678) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 12819095707) (lf 981901279079645268) (lf 12819095707) (lf 12819095707)) (node (lf 1053962173398221003) (lf 8781370836397368541204) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 131957033582820) (lf 1080949682677350428)) (node (node (lf 1044928033423917192) (lf 1026922976333332538) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6107603027) (lf 7305631313796454940698) (lf 6107603027) (lf 6107603027)) (lf 16175145137) (lf 1053965468308422752))) (node (node (node (lf 1433759) (lf 1026932876501614668) (lf 1433759) (lf 1433759)) (node (lf 100617327796375) (lf 8412724223781565628506) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244826) (lf 7453376415266868084784) (lf 122060489244826) (lf 122060489244826)) (lf 3440955)) (node (node (lf 972865490711134344) (lf 8412679162496524402732) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12027736546106405347334) (lf 7231817308207136849932) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 128108474179749) (lf 3359091)) (node (node (lf 123705863938193) (lf 1026943872423198816) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713499443340) (lf 8560262109091584475156) (lf 112713499443340) (lf 112713499443340)) (lf 925803) (lf 94568201125932)) (node (node (lf 128655344124075) (lf 1053954470104891464) (lf 128655344124075) (lf 128655344124075)) (node (lf 118761551708308) (lf 8781415878990712094752) (lf 118761551708308) (lf 118761551708308)) (lf 16577650871) (lf 963869286773473308)))) (node (node (node (node (lf 73735) (lf 94569274867756) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1080992560946430024) (lf 4228243499) (lf 4228243499)) (node (lf 119311441649815) (lf 8560172043696106668064) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 11879456905) (lf 1080990365681320038) (lf 11879456905) (lf 11879456905)) (node (lf 104466155389082) (lf 7305766411889671651336) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245099679) (lf 8191246185913173721150) (lf 122610245099679) (lf 122610245099679)) (lf 3178833)) (node (node (lf 1279039888305635340) (lf 128655075737706) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729796874309) (lf 8560081960708442816524) (lf 57729796874309) (lf 57729796874309)) (lf 135805324288199) (lf 131952670539787)) (node (node (lf 125356406571173) (lf 126456051843144) (lf 125356406571173) (lf 125356406571173)) (node (lf 14966972615) (lf 8781442895090918227990) (lf 14966972615) (lf 14966972615)) (lf 132507192090799) (lf 117659959230550))) (node (node (node (lf 221195) (lf 125356406538340) (lf 221195) (lf 221195)) (node (lf 11216124826914795126800) (lf 8855464088253328293964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973401685) (lf 8781650066171335786528) (lf 5973401685) (lf 5973401685)) (lf 3277079)) (node (node (lf 116560313417877) (lf 918834391085056044) (lf 116560313417877) (lf 116560313417877)) (node (lf 4228259873) (lf 8560226073697495678984) (lf 4228259873) (lf 4228259873)) (node (lf 123710025179345) (lf 8191291225207982391364) (lf 123710025179345) (lf 123710025179345)) (lf 3440987)) (node (node (lf 6375612447) (lf 126455917625416) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385855918090) (lf 8781623033578455236620) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7047274597) (lf 1053959967663112203)) (node (node (lf 92919941079177) (lf 1053962171786805338) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595533) (lf 7674755344256643710998) (lf 132505178595533) (lf 132505178595533)) (lf 62129856716849) (lf 1053954473192144972))) (node (node (node (lf 139275) (lf 954865386858905658) (lf 139275) (lf 139275)) (node (lf 3959840787) (lf 8634112170965712289876) (lf 3959840787) (lf 3959840787)) (node (lf 123159866687640) (lf 8781541985277836836906) (lf 123159866687640) (lf 123159866687640)) (lf 3309863)) (node (node (lf 119307280507029) (lf 8265060173910305767468) (lf 119307280507029) (lf 119307280507029)) (node (lf 55531042054213) (lf 7969660049559096819724) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 8560289158177139441734) (lf 1876195) (lf 1876195)) (lf 3391851)) (node (node (lf 14966841503) (lf 1053958873117704276) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921869) (lf 7010555462912068419604) (lf 44535388921869) (lf 44535388921869)) (lf 131957033566376) (lf 102265856917562)) (node (node (lf 32438747504683) (lf 8265096210403906191418) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698586323) (lf 7305703371390492999706) (lf 14698586323) (lf 14698586323)) (lf 811091) (lf 1080992563630833770))) (node (node (node (lf 1187857) (lf 963886879764824148) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 8634103167064992415834) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 8560181059691454447664) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 50031738740763) (lf 8634058105779951190060) (lf 50031738740763) (lf 50031738740763)) (node (lf 14430101703) (lf 6493974566855176880140) (lf 14430101703) (lf 14430101703)) (lf 125909249589412) (lf 3424633)) (node (node (lf 1008894837821505680) (lf 1035953270701211748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465223) (lf 6493974572352735019030) (lf 5436465223) (lf 5436465223)) (lf 925797) (lf 1080958478770372652)) (node (node (lf 3020201997) (lf 1026937269984591944) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 7674638256163890004000) (lf 1761367) (lf 1761367)) (lf 7449862207) (lf 1035926880811532316))))) (node (node (node (node (node (lf 155653) (lf 918834390011314204) (lf 155653) (lf 155653)) (node (lf 792728653582860428) (lf 1026938369496236104) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 7231979448788838760480) (lf 52232641372183) (lf 52232641372183)) (lf 1974497)) (node (node (lf 2214731785) (lf 981902377785966678) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220062870) (lf 8855491123045232099428) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338079) (lf 8781587024572645507120) (lf 6510338079) (lf 6510338079)) (lf 3211591)) (node (node (lf 120409073901723) (lf 8855464070661142249516) (lf 120409073901723) (lf 120409073901723)) (node (lf 44535120453701) (lf 7969714092754625363980) (lf 44535120453701) (lf 44535120453701)) (lf 57731273252903) (lf 3219847)) (node (node (lf 2886000675) (lf 1080992565509881962) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 7969714098252183502870) (lf 7449731147) (lf 7449731147)) (lf 630829) (lf 117659825012822))) (node (node (node (lf 1188959098322862084) (lf 1008900885806055468) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879702699) (lf 8855392030659290234956) (lf 11879702699) (lf 11879702699)) (node (lf 135804653068439) (lf 8560181050895361425440) (lf 135804653068439) (lf 135804653068439)) (lf 3244301)) (node (node (lf 7674638256168252833928) (lf 918833291573428268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 516127) (lf 7305793433487435923464) (lf 516127) (lf 516127)) (node (lf 1008928926440472734) (lf 8191327250706466537534) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375445)) (node (node (lf 86322065875085) (lf 963872586918969402) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333810761) (lf 7969876222341210996748) (lf 57730333810761) (lf 57730333810761)) (lf 135805726941383) (lf 128654940913675)) (node (node (lf 1324114368627269638) (lf 1026932877441138764) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 62127843434569) (lf 8781505945485701529622) (lf 62127843434569) (lf 62127843434569)) (lf 1080995317913796814) (lf 131953610391664))) (node (node (node (lf 81000833945388945089052676) (lf 12215189576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833321) (lf 8634040113371674230868) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288981) (lf 8191327237512327004198) (lf 6510288981) (lf 6510288981)) (lf 3391773)) (node (node (lf 10256777031044682629126) (lf 8855274919476792344620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1728709) (lf 5682263784414951669772) (lf 1728709) (lf 1728709)) (node (lf 15101321377) (lf 8781623064364780814404) (lf 15101321377) (lf 15101321377)) (lf 3342687)) (node (node (lf 6375596055) (lf 981896881033134156) (lf 6375596055) (lf 6375596055)) (node (lf 14698520779) (lf 7231817312605183361044) (lf 14698520779) (lf 14698520779)) (lf 7047258185) (lf 1053968763756265483)) (node (node (lf 97318121808009) (lf 1080989267109216356) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080987069898670284) (lf 8781587010278994346006) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175194345) (lf 1053958871238656084))) (node (node (node (lf 385055) (lf 123156577386568) (lf 385055) (lf 385055)) (node (lf 99517816152213) (lf 8412724221582542372950) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275482) (lf 7969849220534656024624) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178801)) (node (node (lf 119307817394325) (lf 8043735273822407524396) (lf 119307817394325) (lf 119307817394325)) (node (lf 15369609413) (lf 6493929530858903093260) (lf 15369609413) (lf 15369609413)) (node (lf 7047258181) (lf 8191327260602071187536) (lf 7047258181) (lf 7047258181)) (lf 3244399)) (node (node (lf 6509830161) (lf 1053959972629332054) (lf 6509830161) (lf 6509830161)) (node (lf 5167947789) (lf 8781442893991406600212) (lf 5167947789) (lf 5167947789)) (lf 131407411765419) (lf 119858042962010)) (node (node (lf 129204361732267) (lf 8486529196882861523002) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 8781532969282489057306) (lf 1744981) (lf 1744981)) (lf 2023603) (lf 810742501396021276)))) (node (node (node (node (lf 286739) (lf 8412670146501176623132) (lf 286739) (lf 286739)) (node (lf 96768634421388) (lf 1026940568519524424) (lf 96768634421388) (lf 96768634421388)) (node (lf 12617996333166656798742) (lf 8191210140623480274976) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3318163)) (node (node (lf 5436088337) (lf 1053962170847281242) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814563866) (lf 5682263782215928414216) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105784551419033653416149022) (lf 8560289146082511536176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342663)) (node (node (lf 119859250970779) (lf 112162401321036) (lf 119859250970779) (lf 119859250970779)) (node (lf 48933703852103) (lf 6494019602851450667020) (lf 48933703852103) (lf 48933703852103)) (lf 13208337187768711561254) (lf 3408255)) (node (node (lf 99517413531813) (lf 1026922981836488762) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027448523) (lf 8781415873493153955862) (lf 14027448523) (lf 14027448523)) (lf 7584211047) (lf 126455918035046))) (node (node (node (lf 1188989885118226438) (lf 102266662355002) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11745452199) (lf 8855401037858544992332) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571222) (lf 8191291205416773091360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244303)) (node (node (lf 99516339658901) (lf 1008905284121002028) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015844192430) (lf 8560172030501967134728) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690018337) (lf 7674737355146901635140) (lf 53332690018337) (lf 53332690018337)) (lf 3490133)) (node (node (lf 87971467575436) (lf 1080966177230815290) (lf 87971467575436) (lf 87971467575436)) (node (lf 99135754527527676485877828) (lf 8191264172823892541452) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9076870068535266394310) (lf 126450682888203)) (node (node (lf 127005875364007) (lf 981901279213862996) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192777) (lf 8191237156723686408214) (lf 62128917192777) (lf 62128917192777)) (lf 1080995317645164718) (lf 117657945423944))) (node (node (node (lf 112710479126669) (lf 119858982617178) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080961229026328744) (lf 8486484175180238897236) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441764505) (lf 7231916403891613597738) (lf 119311441764505) (lf 119311441764505)) (lf 3211553)) (node (node (lf 118209782210711) (lf 1026915279751938092) (lf 118209782210711) (lf 118209782210711)) (node (lf 1859783) (lf 6272559594774731063308) (lf 1859783) (lf 1859783)) (node (lf 15101206689) (lf 7969930297422576746566) (lf 15101206689) (lf 15101206689)) (lf 3490145)) (node (node (lf 12819112095) (lf 1053954475071193164) (lf 12819112095) (lf 12819112095)) (node (lf 15772278987) (lf 7305631310497920057364) (lf 15772278987) (lf 15772278987)) (lf 128108608659625) (lf 963856092365504540)) (node (node (lf 792726454291169416) (lf 963872580610621498) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080987069898653840) (lf 8560289131788860375062) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16175194289) (lf 1026938372986011734))) (node (node (node (lf 1302673) (lf 131952670539848) (lf 1302673) (lf 1302673)) (node (lf 12148048020) (lf 8634103164865969160278) (lf 12148048020) (lf 12148048020)) (node (lf 122610245001371) (lf 7305793455477668479024) (lf 122610245001371) (lf 122610245001371)) (lf 3326257)) (node (node (lf 7969714099905612644488) (lf 8634031084182186917932) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630279) (lf 7674521151578461880332) (lf 1630279) (lf 1630279)) (node (lf 128108474425541) (lf 8560289168072744091736) (lf 128108474425541) (lf 128108474425541)) (lf 3375473)) (node (node (lf 123705863954585) (lf 1035947773143072858) (lf 123705863954585) (lf 123705863954585)) (node (lf 114362968260804) (lf 8781541973183208931348) (lf 114362968260804) (lf 114362968260804)) (lf 130857655943338) (lf 128654135984234)) (node (node (lf 128654538801323) (lf 1008918473160097864) (lf 128654538801323) (lf 128654538801323)) (node (lf 119311307530389) (lf 8191327230915257237530) (lf 119311307530389) (lf 119311307530389)) (lf 135255098540210) (lf 98966516072476)))) (node (node (node (node (lf 1409392645) (lf 98967590600748) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 1053967664244621384) (lf 4228259887) (lf 4228259887)) (node (lf 135804653084887) (lf 7674728328156437577760) (lf 135804653084887) (lf 135804653084887)) (lf 3178761)) (node (node (lf 11879456909) (lf 1053967668405420132) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 8560009900915381501960) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025162959) (lf 8560172060188781084734) (lf 123710025162959) (lf 123710025162959)) (lf 3195211)) (node (node (lf 15944730714125) (lf 123157517598816) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 7305703363693911605260) (lf 48933166964745) (lf 48933166964745)) (lf 135805726957799) (lf 126454038577163)) (node (node (lf 98967590600869) (lf 119858981978184) (lf 98967590600869) (lf 98967590600869)) (node (lf 13893198023) (lf 7674638250666331865110) (lf 13893198023) (lf 13893198023)) (lf 110620845065368920025317422) (lf 12215058504))) (node (node (node (lf 11275468937) (lf 117659825143894) (lf 11275468937) (lf 11275468937)) (node (lf 16040452263) (lf 8634085144969901506636) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 8560262115688654241824) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 98966516727957) (lf 1080962878159061036) (lf 98966516727957) (lf 98966516727957)) (node (lf 860289795624386718) (lf 8560181037701221892104) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315872) (lf 8781541999571487998020) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490135)) (node (node (lf 2214846491) (lf 119858847760456) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 8781587004781436207116) (lf 58829979623499) (lf 58829979623499)) (lf 9076870068535266164902) (lf 1035944469373550603)) (node (node (lf 1035927981531660455) (lf 1008923976489762902) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 101553901350691461298487312) (lf 7969885235038023893014) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7584211025) (lf 954875281389813836))) (node (node (node (lf 112160656195725) (lf 128655075639402) (lf 112160656195725) (lf 112160656195725)) (node (lf 1080961228892078224) (lf 8486529211176512684116) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1008925627905638552) (lf 7969849217236121141290) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211559)) (node (node (lf 117659959279767) (lf 7822338316140471222316) (lf 117659959279767) (lf 117659959279767)) (node (lf 1613893) (lf 7305577262904345001996) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 8191327255104513048646) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 14966579355) (lf 1008922876843917396) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 6494019607249497178132) (lf 1679437) (lf 1679437)) (lf 1080992019110461608) (lf 94569275523116)) (node (node (lf 1044931881915957384) (lf 7896125300132025040954) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6107619411) (lf 7674566195271317061658) (lf 6107619411) (lf 6107619411)) (lf 132506789224625) (lf 1080987066072694880))) (node (node (node (lf 1695903) (lf 1035940075756372044) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 8486511200076538052698) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489179290) (lf 7674737344151785357360) (lf 122060489179290) (lf 122060489179290)) (lf 3522875)) (node (node (lf 972865490711117960) (lf 8634040091381441675308) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12027736550504451858438) (lf 7305604284502109274124) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 127558718603460) (lf 3252619)) (node (node (lf 123705863905425) (lf 1035951071677956192) (lf 123705863905425) (lf 123705863905425)) (node (lf 114362968211596) (lf 5903651740395191353366) (lf 114362968211596) (lf 114362968211596)) (lf 876645) (lf 954857689203769388)) (node (node (lf 1417261) (lf 1080976068271767624) (lf 1417261) (lf 1417261)) (node (lf 972894631594852500) (lf 7010555469509138186272) (lf 972894631594852500) (lf 972894631594852500)) (lf 135805122822326) (lf 981883685282988060)))) (node (node (node (node (lf 188423) (lf 918828893258481708) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 7896161338824648720460) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 8781532972581023940640) (lf 122609976631495) (lf 122609976631495)) (lf 3293449)) (node (node (lf 14026940553) (lf 1080992564704575594) (lf 14026940553) (lf 14026940553)) (node (lf 102816283967642) (lf 7674701293364533772296) (lf 102816283967642) (lf 102816283967642)) (node (lf 1008928926708973774) (lf 8560181067388035842110) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211601)) (node (node (lf 1279038238836817932) (lf 131953610621040) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 8781442889593360089100) (lf 44535120437257) (lf 44535120437257)) (lf 128108608413863) (lf 1035922479140667403)) (node (node (lf 1368103) (lf 128655075131464) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 7231979443291280621590) (lf 16040714439) (lf 16040714439)) (lf 132507192058063) (lf 119858982486106))) (node (node (node (lf 352267) (lf 126455918166118) (lf 352267) (lf 352267)) (node (lf 97318524526761) (lf 8855491109851092566092) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348809) (lf 7969849213937586257956) (lf 53332287348809) (lf 53332287348809)) (lf 3293463)) (node (node (lf 1237015) (lf 1026920782142144556) (lf 1237015) (lf 1237015)) (node (lf 401441) (lf 8191327221019652587528) (lf 401441) (lf 401441)) (node (lf 15101321433) (lf 8560226106682844512324) (lf 15101321433) (lf 15101321433)) (lf 3473755)) (node (node (lf 2080595991) (lf 128654940913736) (lf 2080595991) (lf 2080595991)) (node (lf 12175328519692063694858) (lf 6493929535256949604372) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 7584161895) (lf 1035947767908483083)) (node (node (lf 128104447402149) (lf 1026943872557416544) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353741) (lf 8781559988681230073878) (lf 132506252353741) (lf 132506252353741)) (lf 7584161873) (lf 1080976070956417100))) (node (node (node (lf 385041) (lf 112161460944968) (lf 385041) (lf 385041)) (node (lf 12282405043) (lf 8412697199984778100822) (lf 12282405043) (lf 12282405043)) (node (lf 123159866671256) (lf 8560262121186212380714) (lf 123159866671256) (lf 123159866671256)) (lf 3326247)) (node (node (lf 88520954929289) (lf 8412634126500250615852) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042086981) (lf 8191020978444014092300) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 8781650087062056714310) (lf 15772475619) (lf 15772475619)) (lf 3441003)) (node (node (lf 8191210140627843104918) (lf 1080980470881976404) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336231399437) (lf 7231916391796985692180) (lf 42336231399437) (lf 42336231399437)) (lf 1925227) (lf 11275534408)) (node (node (lf 90067113590792198824411146) (lf 8412670162993851039802) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745107) (lf 7969786158045244817434) (lf 1745107) (lf 1745107)) (lf 679987) (lf 774711505353801756))) (node (node (node (lf 1140957193) (lf 1008922876038611028) (lf 1140957193) (lf 1140957193)) (node (lf 855784546461073558) (lf 8855464095949909688410) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690034775) (lf 8781541988576371720240) (lf 53332690034775) (lf 53332690034775)) (lf 3178821)) (node (node (lf 85232590957989897410068490) (lf 8855419034664868462636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503843527) (lf 7010483400919983849484) (lf 15503843527) (lf 15503843527)) (lf 127558718357668) (lf 3449251)) (node (node (lf 1008894837821472912) (lf 1053967669210726500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6376005711) (lf 7010483406417541988374) (lf 6376005711) (lf 6376005711)) (lf 925773) (lf 12215287960)) (node (node (lf 97318390292645) (lf 1053958868151468104) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 7969786161343779700768) (lf 52232775721031) (lf 52232775721031)) (lf 25636487262) (lf 1053941279321047068))))) (node (node (node (node (node (lf 286725) (lf 1026920781068402716) (lf 286725) (lf 286725)) (node (lf 96768634470564) (lf 1053959967663112264) (lf 96768634470564) (lf 96768634470564)) (node (lf 12617996333166656897094) (lf 7305766425083811184672) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 1966304)) (node (node (lf 3288473609) (lf 1008923975550238806) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 5460866824533992112136) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 8191327243009885143088) (lf 6376087639) (lf 6376087639)) (lf 3227975)) (node (node (lf 102265185861787) (lf 8855491092258906521644) (lf 102265185861787) (lf 102265185861787)) (node (lf 48933166964805) (lf 8191075021639542636556) (lf 48933166964805) (lf 48933166964805)) (lf 61029808136231) (lf 3416479)) (node (node (lf 1351717) (lf 102266795786298) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 8560009908611962896406) (lf 6375989319) (lf 6375989319)) (lf 1957999) (lf 119858848268378))) (node (node (node (lf 9740205138888510980100) (lf 1035922483570327596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 8043744298613848326220) (lf 11879702695) (lf 11879702695)) (node (lf 135804116066455) (lf 8781541979780278698016) (lf 135804116066455) (lf 135804116066455)) (lf 3326221)) (node (node (lf 1543675923) (lf 954862088592457772) (lf 1543675923) (lf 1543675923)) (node (lf 105015911309487) (lf 7674728314962298044424) (lf 105015911309487) (lf 105015911309487)) (node (lf 1004422578034032798) (lf 8560262132181328658494) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391829)) (node (node (lf 88521223348365) (lf 1008908583192756282) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933703852041) (lf 7674737324360576057356) (lf 48933703852041) (lf 48933703852041)) (lf 135805726941351) (lf 126456051843083)) (node (node (lf 100617059377319) (lf 1053954475205410892) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750395977) (lf 7305793441184017317910) (lf 53331750395977) (lf 53331750395977)) (lf 1080995317913796782) (lf 1026922979823222842))) (node (node (node (lf 81000834017446539126980612) (lf 112162401222732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 8855401042256591503444) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385289) (lf 8560262118987189125158) (lf 5973385289) (lf 5973385289)) (lf 3440925)) (node (node (lf 100615985504407) (lf 918828887084433452) (lf 100615985504407) (lf 100615985504407)) (node (lf 1859781) (lf 5903624713299868942348) (lf 1859781) (lf 1859781)) (node (lf 15101272273) (lf 8560289157077627813956) (lf 15101272273) (lf 15101272273)) (lf 3375457)) (node (node (lf 6375858207) (lf 1008918478797406284) (lf 6375858207) (lf 6375858207)) (node (lf 15772262603) (lf 7305604288900155785236) (lf 15772262603) (lf 15772262603)) (lf 7584161865) (lf 1080990361923141643)) (node (node (lf 128104984289445) (lf 1053968768856572006) (lf 128104984289445) (lf 128104984289445)) (node (lf 1008921229322190992) (lf 8191327228716233981974) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507192074449) (lf 1080980469002928212))) (node (node (node (lf 647199) (lf 125355600674888) (lf 647199) (lf 647199)) (node (lf 12148162724) (lf 8486511197877514797142) (lf 12148162724) (lf 12148162724)) (node (lf 1558297154224209946) (lf 8191210149419573297200) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211569)) (node (node (lf 119307280490633) (lf 8265096202707324796972) (lf 119307280490633) (lf 119307280490633)) (node (lf 15369674949) (lf 7231799293808627335180) (lf 15369674949) (lf 15369674949)) (node (lf 57731139018789) (lf 8560262142076933308496) (lf 57731139018789) (lf 57731139018789)) (lf 3285391)) (node (node (lf 10625756950164884652048) (lf 1080981570393604182) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912724082885) (lf 7305793440084505690132) (lf 114912724082885) (lf 114912724082885)) (lf 129207851638955) (lf 123156577845344)) (node (node (lf 129205167038635) (lf 8634103149472806371386) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522516036) (lf 7453376403172240179226) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1859795) (lf 8412490002516081475612)))) (node (node (node (node (lf 872488965) (lf 8634031075386093895708) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1053962166686400584) (lf 1433647) (lf 1433647)) (node (lf 122610110882003) (lf 8560145022098342395936) (lf 122610110882003) (lf 122610110882003)) (lf 3350935)) (node (node (lf 5436219409) (lf 1026943871617892448) (lf 5436219409) (lf 5436219409)) (node (lf 1414162721943142426) (lf 5903624711100845686792) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 7305793463174249873470) (lf 123710025195735) (lf 123710025195735)) (lf 3408201)) (node (node (lf 1286173) (lf 116560447832148) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 8781415867995595816972) (lf 57729796874311) (lf 57729796874311)) (lf 13208364209916567142438) (lf 3441023)) (node (node (lf 125905692598437) (lf 112162400469064) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027448519) (lf 7010555464011580047382) (lf 14027448519) (lf 14027448519)) (lf 7449960551) (lf 128654941290602))) (node (node (node (lf 92919001391241) (lf 12080971848) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226795) (lf 8412697194487219961932) (lf 12819226795) (lf 12819226795)) (node (lf 9076770979996205891734) (lf 8560226086891635212320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260687)) (node (node (lf 117108525703317) (lf 1026919682630516780) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015844192414) (lf 7674737322161552801800) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332689952801) (lf 7969885260326791331908) (lf 53332689952801) (lf 53332689952801)) (lf 3539285)) (node (node (lf 86321998758028) (lf 112162266251336) (lf 86321998758028) (lf 86321998758028)) (node (lf 99135754527523827993837576) (lf 8560199054298754662412) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 9076870068535266394278) (lf 131948912115719)) (node (node (lf 100067236446375) (lf 1008922876978135124) (lf 100067236446375) (lf 100067236446375)) (node (lf 62127843385361) (lf 8781532967083465801750) (lf 62127843385361) (lf 62127843385361)) (lf 1076488969238724782) (lf 123155503644744))) (node (node (node (lf 112711552868493) (lf 123157517500512) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855234388183685070992) (lf 8412724220483030745172) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709622509721) (lf 7305703380186586021930) (lf 123709622509721) (lf 123709622509721)) (lf 3277089)) (node (node (lf 100066162573463) (lf 1035922479140896812) (lf 100066162573463) (lf 100066162573463)) (node (lf 1728715) (lf 6493920523659648335884) (lf 1728715) (lf 1728715)) (node (lf 1013431976446263456) (lf 8191291226307494019142) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3514795)) (node (node (lf 14966595743) (lf 1080976072835465292) (lf 14966595743) (lf 14966595743)) (node (lf 129207314800843) (lf 7674566191972782178324) (lf 129207314800843) (lf 129207314800843)) (lf 132506789404841) (lf 1026906487148806172)) (node (node (lf 1044931881915957412) (lf 981886979388538938) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1728595) (lf 7010483408616565243930) (lf 1728595) (lf 1728595)) (lf 132507191877809) (lf 1080981568514555990))) (node (node (node (lf 1433745) (lf 954875282463555660) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 8855464093750886432854) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 7674728336952530599984) (lf 120410684874907) (lf 120410684874907)) (lf 3359035)) (node (node (lf 972865490711134356) (lf 8855392013067104190508) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 56630687899719) (lf 8781325796003048243212) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425509) (lf 8781650096957661364312) (lf 128108474425509) (lf 128108474425509)) (lf 3457393)) (node (node (lf 88521223381137) (lf 1053962171652587610) (lf 88521223381137) (lf 88521223381137)) (node (lf 936861435992506508) (lf 7674755343157132083220) (lf 936861435992506508) (lf 936861435992506508)) (lf 129207784521898) (lf 98967590469676)) (node (node (lf 1053944579064430763) (lf 1026932871938015304) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 119311307415701) (lf 8191093047033168429088) (lf 119311307415701) (lf 119311307415701)) (lf 16577781975) (lf 918833290499686428)))) (node (node (node (node (lf 4630618117) (lf 100067102228524) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 1080989262411497544) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881943) (lf 7969876233336327274528) (lf 122610110881943) (lf 122610110881943)) (lf 3211529)) (node (node (lf 14026940557) (lf 1080989266169692260) (lf 14026940557) (lf 14026940557)) (node (lf 104466155454634) (lf 7969786148149640167432) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025162911) (lf 7674737351848366751806) (lf 123710025162911) (lf 123710025162911)) (lf 3244363)) (node (node (lf 18143888187405) (lf 125356540854372) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 7674638245168773726220) (lf 57729259986953) (lf 57729259986953)) (lf 131407277777095) (lf 1035913683047514123)) (node (node (lf 125355869667493) (lf 123157516910664) (lf 125355869667493) (lf 125355869667493)) (node (lf 14966972619) (lf 7969786155846221561878) (lf 14966972619) (lf 14966972619)) (lf 132507192090855) (lf 112162401091660))) (node (node (node (lf 11275534473) (lf 119858848399450) (lf 11275534473) (lf 11275534473)) (node (lf 16040583343) (lf 8486529206778466173004) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 8781623044573571514400) (lf 53332287348821) (lf 53332287348821)) (lf 3211543)) (node (node (lf 116558702772373) (lf 837769597792239660) (lf 116558702772373) (lf 116558702772373)) (node (lf 516145) (lf 7969930263337716285448) (lf 516145) (lf 516145)) (node (lf 1585320401457250336) (lf 7969903274725300846660) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067)) (node (node (lf 2214846487) (lf 123157382692936) (lf 2214846487) (lf 2214846487)) (node (lf 12175256455500821782538) (lf 8191327223218675843084) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 9076870067985174806694) (lf 1008923970718318603)) (node (node (lf 126456052433063) (lf 1053959972763549782) (lf 126456052433063) (lf 126456052433063)) (node (lf 101553901350691461298454544) (lf 8191246163922941165590) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 62129856913489) (lf 1008918476918358092))) (node (node (node (lf 112161729937549) (lf 131953610522736) (lf 112161729937549) (lf 112161729937549)) (node (lf 1466419) (lf 8634103163766457532500) (lf 1466419) (lf 1466419)) (node (lf 1008925627905638552) (lf 8560145027595900534826) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227943)) (node (node (lf 88520954929301) (lf 7896125292435443646508) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412161093) (lf 7453151215494289850380) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 8560262136579375169606) (lf 15504023779) (lf 15504023779)) (lf 3228009)) (node (node (lf 12819095703) (lf 1026937275353432148) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921925) (lf 7305676346494193844244) (lf 44535388921925) (lf 44535388921925)) (lf 128108541542568) (lf 12080971928)) (node (node (lf 1044931881915941000) (lf 7896161328929044070458) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5839151123) (lf 6494019610548032061466) (lf 5839151123) (lf 5839151123)) (lf 16174948529) (lf 1035953268822163556))) (node (node (node (lf 1695919) (lf 1053954474265886796) (lf 1695919) (lf 1695919)) (node (lf 135802505322663) (lf 8855446081551400173658) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410617757850) (lf 7969885249331675054128) (lf 120410617757850) (lf 120410617757850)) (lf 3350935)) (node (node (lf 1269787) (lf 8855401020266358947884) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 8781343810401557757964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 127558718603428) (lf 3375481)) (node (node (lf 725166411895472272) (lf 1053965470187470944) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1695823) (lf 7010456384819777716246) (lf 1695823) (lf 1695823)) (lf 876621) (lf 1026915283241828396)) (node (node (lf 26941055131685) (lf 963886874261880904) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112082825364) (lf 7231916398394055458848) (lf 117112082825364) (lf 117112082825364)) (lf 860249) (lf 1008905283047260188)))) (node (node (node (node (lf 319495) (lf 954857690277511212) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 8412670172889455689804) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631447) (lf 7674737335355692335136) (lf 122609976631447) (lf 122609976631447)) (lf 3326217)) (node (node (lf 11879587985) (lf 100067639132204) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 7969849198544423469064) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 7969903271426765963326) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244369)) (node (node (lf 1279039888305586188) (lf 102266661568570) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57730333745221) (lf 7969849200743446724620) (lf 57730333745221) (lf 57730333745221)) (lf 131407143526599) (lf 112162266251271)) (node (node (lf 1324083581831888902) (lf 131953610063944) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 16040845519) (lf 7305766419586253045782) (lf 16040845519) (lf 16040845519)) (lf 132507192058031) (lf 123157517369440))) (node (node (node (lf 614411) (lf 128654941421674) (lf 614411) (lf 614411)) (node (lf 132503030849709) (lf 8043744303011894837332) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 8560145024297365651492) (lf 6510288983) (lf 6510288983)) (lf 3326231)) (node (node (lf 1252017190627065862) (lf 1053942379906416684) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 175926021586976) (lf 8560262102494514708488) (lf 175926021586976) (lf 175926021586976)) (node (lf 123710025179297) (lf 8781587035567761784900) (lf 123710025179297) (lf 123710025179297)) (lf 3490139)) (node (node (lf 4228112411) (lf 131953475846216) (lf 4228112411) (lf 4228112411)) (node (lf 13893214411) (lf 5903651739295679725588) (lf 13893214411) (lf 13893214411)) (lf 62129454243913) (lf 1053962166686400523)) (node (node (lf 97318121824393) (lf 1053965470321688672) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085556881) (lf 7969930271034297679894) (lf 123709085556881) (lf 123709085556881)) (lf 7584161841) (lf 963886878691082324))) (node (node (node (lf 647185) (lf 116559507521608) (lf 647185) (lf 647185)) (node (lf 12550840499) (lf 8486484176279750525014) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 8781623050071129653290) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 119307817394327) (lf 8486421102795223040044) (lf 119307817394327) (lf 119307817394327)) (node (lf 11953868503918762827780) (lf 8559955859918876213260) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1892579) (lf 8191291228506517274698) (lf 1892579) (lf 1892579)) (lf 3457387)) (node (node (lf 1318945) (lf 981902378591273046) (lf 1318945) (lf 1318945)) (node (lf 5167996941) (lf 7305703368091958116372) (lf 5167996941) (lf 5167996941)) (lf 61030076604459) (lf 112161461567564)) (node (node (lf 90068884478223274941366282) (lf 8855392020763685584954) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 7969849208440028119066) (lf 14698602707) (lf 14698602707)) (lf 203416228479026) (lf 98967322066972))) (node (node (node (lf 2214731789) (lf 1026937274548125780) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161190) (lf 8486529217773582450784) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338139) (lf 7969903263730184568880) (lf 6510338139) (lf 6510338139)) (lf 3195205)) (node (node (lf 102815008792731) (lf 8412724198492798189612) (lf 102815008792731) (lf 102815008792731)) (node (lf 15503909063) (lf 7231844329804901122060) (lf 15503909063) (lf 15503909063)) (lf 1892455) (lf 3473785)) (node (node (lf 1008894837687255184) (lf 1080989266974998628) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7449747535) (lf 7231844335302459260950) (lf 7449747535) (lf 7449747535)) (lf 925741) (lf 12080840776)) (node (node (lf 97318390292621) (lf 1080980466318344264) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 8191147090228696973344) (lf 52232775720983) (lf 52232775720983)) (lf 25636487230) (lf 1080962877085319196))))) (node (node (node (node (node (lf 155659) (lf 1053942378832674844) (lf 155659) (lf 155659)) (node (lf 96768634470540) (lf 1080981565829988424) (lf 96768634470540) (lf 96768634470540)) (node (lf 12617996333166656897046) (lf 7674701306558673305632) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3187075)) (node (node (lf 5435957257) (lf 1026938374059753558) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629418) (lf 5682227753418909384712) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909938719) (lf 8560262124484747264048) (lf 52232909938719) (lf 52232909938719)) (lf 3260743)) (node (node (lf 119857371906203) (lf 102266796671034) (lf 119857371906203) (lf 119857371906203)) (node (lf 57729259987013) (lf 8560009903114404757516) (lf 57729259987013) (lf 57729259987013)) (lf 13208364209916567371846) (lf 3359103)) (node (node (lf 1315075282931302404) (lf 954865387798429754) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7449731143) (lf 8781370837496880168982) (lf 7449731143) (lf 7449731143)) (lf 62129856929895) (lf 123157383151712))) (node (node (node (lf 9740205138888510980100) (lf 1080958479844114476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 8486466156383682871372) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061571270) (lf 8560199065293870940192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162383)) (node (node (lf 1812127763) (lf 963869287847215148) (lf 1812127763) (lf 1812127763)) (node (lf 105015911309471) (lf 7969876220142187741192) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 8781623061066245931070) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 720662262378037388) (lf 1026922981702271034) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729796874249) (lf 8781541968785162420236) (lf 57729796874249) (lf 57729796874249)) (lf 131407143297191) (lf 1035930175722176523)) (node (node (lf 127005338443943) (lf 1080976072969683020) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843418185) (lf 7453367393773962166294) (lf 62127843418185) (lf 62127843418185)) (lf 8855513644349823500462) (lf 112160387203144))) (node (node (node (lf 81000834017453136398098442) (lf 116560447733844) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030800529) (lf 8265123246295321624660) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510288969) (lf 8560289140584953397286) (lf 6510288969) (lf 6510288969)) (lf 3522845)) (node (node (lf 118208171548823) (lf 954857684640268332) (lf 118208171548823) (lf 118208171548823)) (node (lf 1663175) (lf 6051198665889813790732) (lf 1663175) (lf 1663175)) (node (lf 123709622460577) (lf 7674755370644922777670) (lf 123709622460577) (lf 123709622460577)) (lf 3408225)) (node (node (lf 10805829787) (lf 1026932877306921036) (lf 10805829787) (lf 10805829787)) (node (lf 129207314784459) (lf 7010483405318030360596) (lf 129207314784459) (lf 129207314784459)) (lf 13282160193960349040712) (lf 98966516727836)) (node (node (lf 128104447385737) (lf 1080992565644099690) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080978823360118928) (lf 8560262110191096102934) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507192074417) (lf 981902376712224854))) (node (node (node (lf 647215) (lf 126455112319048) (lf 647215) (lf 647215)) (node (lf 12148162708) (lf 8855446079352376918102) (lf 12148162708) (lf 12148162708)) (node (lf 1558295504352788506) (lf 8560145030894435418160) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244337)) (node (node (lf 119307817394313) (lf 8412670155297269645356) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377247941) (lf 7305586270103599759372) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 8781623070961850581072) (lf 6778560549) (lf 6778560549)) (lf 3309935)) (node (node (lf 88521357631641) (lf 1008926175378800730) (lf 88521357631641) (lf 88521357631641)) (node (lf 114912724082829) (lf 8560172037099036901396) (lf 114912724082829) (lf 114912724082829)) (lf 130857656139978) (lf 125355601100900)) (node (node (lf 129205167055019) (lf 8855464078357723643962) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531272257522515988) (lf 7674737332057157451802) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1859763) (lf 8855211860285916020764)))) (node (node (node (node (lf 2483101701) (lf 8486529180390187106332) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 1026943867054456904) (lf 3288719403) (lf 3288719403)) (node (lf 119311441748167) (lf 8781505950983259668512) (lf 119311441748167) (lf 119311441748167)) (lf 3482023)) (node (node (lf 9731940489) (lf 1053965469382164576) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276715) (lf 5903651732698609958920) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195727) (lf 7674728344649111994430) (lf 123710025195727) (lf 123710025195727)) (lf 3457353)) (node (node (lf 18143888236565) (lf 117659959459926) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453641) (lf 7010555458514021908492) (lf 44535120453641) (lf 44535120453641)) (lf 131407277777123) (lf 3506559)) (node (node (lf 125906229469349) (lf 116560447045704) (lf 125906229469349) (lf 125906229469349)) (node (lf 14966989007) (lf 7231916392896497319958) (lf 14966989007) (lf 14966989007)) (lf 7449960495) (lf 131953476173936))) (node (node (node (lf 92369178460297) (lf 112162267005004) (lf 92369178460297) (lf 92369178460297)) (node (lf 16040452267) (lf 8634058123372137234508) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061472918) (lf 8781587015776552484896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293455)) (node (node (lf 117110136316053) (lf 1035926881885274156) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015844126878) (lf 7969885227341442498568) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332287299617) (lf 8191246189211708604484) (lf 53332287299617) (lf 53332287299617)) (lf 3359063)) (node (node (lf 87971467526284) (lf 116560312827976) (lf 87971467526284) (lf 87971467526284)) (node (lf 99135754527527676485861384) (lf 8191291194421656813580) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8781695141208057757862) (lf 1035940071326973963)) (node (node (lf 126455515512999) (lf 1026937275487649876) (lf 126455515512999) (lf 126455515512999)) (node (lf 101553310987325458780586000) (lf 7453376400973216923670) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1974385) (lf 125354526933064))) (node (node (node (lf 112711552966797) (lf 125356540756068) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 8486511196778003169364) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709622493337) (lf 7674638261661448142890) (lf 123709622493337) (lf 123709622493337)) (lf 3195173)) (node (node (lf 117658348617879) (lf 1053936877918814252) (lf 117658348617879) (lf 117658348617879)) (node (lf 1859787) (lf 7010429357724455305228) (lf 1859787) (lf 1859787)) (node (lf 1859683) (lf 8560226107782356140102) (lf 1859683) (lf 1859683)) (lf 3539297)) (node (node (lf 10671579287) (lf 963886880570130516) (lf 10671579287) (lf 10671579287)) (node (lf 15772377291) (lf 8560009907512451268628) (lf 15772377291) (lf 15772377291)) (lf 132506789388457) (lf 1053928084913078300)) (node (node (lf 8560081976655523119240) (lf 1008908577555415098) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5839167571) (lf 7231844337501482516506) (lf 5839167571) (lf 5839167571)) (lf 16175145169) (lf 1008926173499752538))) (node (node (node (lf 1695889) (lf 963882481718313036) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 8855491115348650704982) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244874) (lf 7969876242132420296752) (lf 122060489244874) (lf 122060489244874)) (lf 3391803)) (node (node (lf 972861642219094152) (lf 8043744281021662281772) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12027664488512367419398) (lf 7010456379322219577356) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 125909316706469) (lf 8781695132953935151192) (lf 125909316706469) (lf 125909316706469)) (lf 3482023)) (node (node (lf 123705863938201) (lf 1080983769416859738) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362968260748) (lf 8781587009179482718228) (lf 114362968260748) (lf 114362968260748)) (lf 1071985919098699946) (lf 100067102097452)) (node (node (lf 128655344107691) (lf 1035940071326974024) (lf 128655344107691) (lf 128655344107691)) (node (lf 118761551708356) (lf 6494019613846566944800) (lf 118761551708356) (lf 118761551708356)) (lf 16577781943) (lf 954862087518715932)))) (node (node (node (node (lf 4630814725) (lf 837764099965665324) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1080990361923141704) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415303) (lf 8191237162221244547104) (lf 135804250415303) (lf 135804250415303)) (lf 3227913)) (node (node (lf 10805715081) (lf 1053968767917047910) (lf 10805715081) (lf 10805715081)) (node (lf 104466155454618) (lf 7231979435594699227144) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245099727) (lf 7969885257028256448574) (lf 122610245099727) (lf 122610245099727)) (lf 3293515)) (node (node (lf 1279039888305635348) (lf 126456052482150) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933703852101) (lf 7969786150348663422988) (lf 48933703852101) (lf 48933703852101)) (lf 131407277777063) (lf 126455112318987)) (node (node (lf 125356406538405) (lf 125356540198984) (lf 125356406538405) (lf 125356406538405)) (node (lf 16040714443) (lf 8560081966206000955414) (lf 16040714443) (lf 16040714443)) (lf 132507192090831) (lf 116560447602772))) (node (node (node (lf 106507) (lf 123157383282784) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 8634103159368411021388) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 8560289137286418513952) (lf 48934106603593) (lf 48934106603593)) (lf 3227927)) (node (node (lf 116560313385109) (lf 100067101442092) (lf 116560313385109) (lf 116560313385109)) (node (lf 516129) (lf 8191291192222633558024) (lf 516129) (lf 516129)) (node (lf 1585320401054597152) (lf 7969930296323065118788) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391835)) (node (node (lf 4228128799) (lf 125356405981256) (lf 4228128799) (lf 4228128799)) (node (lf 12175328513094859710474) (lf 8560262104693537964044) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1908841) (lf 1035945568885194763)) (node (node (lf 97318121824421) (lf 1026940574022533210) (lf 97318121824421) (lf 97318121824421)) (node (lf 123709085573325) (lf 8781541974282720559126) (lf 123709085573325) (lf 123709085573325)) (lf 62129856913457) (lf 1026932875427872844))) (node (node (node (lf 112161730035853) (lf 102265856262202) (lf 112161730035853) (lf 112161730035853)) (node (lf 3959840803) (lf 8855464092651374805076) (lf 3959840803) (lf 3959840803)) (node (lf 119311374647448) (lf 7674737340853250474026) (lf 119311374647448) (lf 119311374647448)) (lf 3260711)) (node (node (lf 84122774184073) (lf 8043699245025388494892) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505183301) (lf 7674512144379207122956) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 8781623065464292442182) (lf 15772459235) (lf 15772459235)) (lf 3309929)) (node (node (lf 14966579351) (lf 1035944474608189524) (lf 14966579351) (lf 14966579351)) (node (lf 5436448843) (lf 8781415872393642328084) (lf 5436448843) (lf 5436448843)) (lf 131957033582760) (lf 12215189656)) (node (node (lf 1400875) (lf 8043735281518988918842) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 7305676349792728727578) (lf 14430150867) (lf 14430150867)) (lf 1085498367650955440) (lf 1080989265095950436))) (node (node (node (lf 113261375897744) (lf 1080976072030158924) (lf 113261375897744) (lf 113261375897744)) (node (lf 135802505322647) (lf 8486529214475047567450) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 8191246178216592326704) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408193)) (node (node (lf 50031738724379) (lf 8412697176895033917484) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736550504854511622) (lf 6272613637970259607564) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1044961022799544484) (lf 3408249)) (node (node (lf 1008894837821505688) (lf 1080987067951743072) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5436465227) (lf 7674539171474529533974) (lf 5436465227) (lf 5436465227)) (lf 876589) (lf 1053936881006100524)) (node (node (lf 26941055131661) (lf 1008922871206674504) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761551593620) (lf 7305703374689027883040) (lf 118761551593620) (lf 118761551593620)) (lf 25233784920) (lf 1026919681556774940)))) (node (node (node (node (lf 581639) (lf 963864889532268588) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 8486457149184428113996) (lf 7449468967) (lf 7449468967)) (node (lf 118211661586583) (lf 7969885240535582031904) (lf 118211661586583) (lf 118211661586583)) (lf 3178765)) (node (node (lf 14027071633) (lf 837768498280611884) (lf 14027071633) (lf 14027071633)) (node (lf 516155) (lf 8191210127429340741640) (lf 516155) (lf 516155)) (node (lf 1008928926708973726) (lf 7969930293024530235454) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260753)) (node (node (lf 88521223397525) (lf 918836590645182522) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166948361) (lf 8560145011103226118156) (lf 48933166948361) (lf 48933166948361)) (lf 131407143526567) (lf 126455917625355)) (node (node (lf 10847144907794593103878) (lf 954875283403079756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092566125297862) (lf 7674701301061115166742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 131407411994831) (lf 125356540624996))) (node (node (node (lf 1155085) (lf 131953476305008) (lf 1155085) (lf 1155085)) (node (lf 132503030849705) (lf 8265105231896812109908) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973401673) (lf 7969786164642314584102) (lf 5973401673) (lf 5973401673)) (lf 3244315)) (node (node (lf 10256777031044682629126) (lf 1080963977670688812) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1630405) (lf 8781623031379431981064) (lf 1630405) (lf 1630405)) (node (lf 15101321425) (lf 8191327254005001420868) (lf 15101321425) (lf 15101321425)) (lf 3539291)) (node (node (lf 6375596059) (lf 954875283268862028) (lf 6375596059) (lf 6375596059)) (node (lf 120410416455883) (lf 6493947549655459119124) (lf 120410416455883) (lf 120410416455883)) (lf 7047274569) (lf 1035951066443415563)) (node (node (lf 128104984289447) (lf 1035953270835429476) (lf 128104984289447) (lf 128104984289447)) (node (lf 132505178579089) (lf 8191291199919214952470) (lf 132505178579089) (lf 132505178579089)) (lf 62129454063665) (lf 1008922874964869204))) (node (node (node (lf 253963) (lf 117659019165768) (lf 253963) (lf 253963)) (node (lf 12550856883) (lf 8634058128869695373398) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 7305766433879904206896) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 119307280507017) (lf 8633995055385167888428) (lf 119307280507017) (lf 119307280507017)) (node (lf 11953940561512800755716) (lf 8781316788803793485836) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925347) (lf 8191327257303536304202) (lf 1925347) (lf 1925347)) (lf 3506539)) (node (node (lf 6509830175) (lf 1008923976355545174) (lf 6509830175) (lf 6509830175)) (node (lf 5436448837) (lf 7674638249566820237332) (lf 5436448837) (lf 5436448837)) (lf 13355938164155175485482) (lf 116559508078676)) (node (node (lf 90068884532267569981440010) (lf 8412679170193105797178) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761491) (lf 8560145018799807512602) (lf 1761491) (lf 1761491)) (lf 2023651) (lf 100066833694748))) (node (node (node (lf 3288473613) (lf 1035944473802883156) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161174) (lf 8634103170363527299168) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338135) (lf 7969930285327948841008) (lf 6510338135) (lf 6510338135)) (lf 3227973)) (node (node (lf 120407194837147) (lf 8634085127377715462188) (lf 120407194837147) (lf 120407194837147)) (node (lf 127008023109831) (lf 7305631306099873546252) (lf 127008023109831) (lf 127008023109831)) (lf 61029942616135) (lf 3506553)) (node (node (lf 2617548835) (lf 1053968768722354278) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 7305631311597431685142) (lf 5302214727) (lf 5302214727)) (lf 827469) (lf 112162266873932)) (node (node (lf 95119232770189) (lf 981902372551442504) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 8560081971703559094304) (lf 48934106488855) (lf 48934106488855)) (lf 25636356158) (lf 837769596718497820))))))
set_option maxRecDepth 524288 in
private def p30230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35d630581a29ae300dc6cb4d6d803a35b2690c01d1b01182e00f860a9a3704d46b8470986f635d219dc03d06751c1610e8de48e070e046c64701806e370237dc5371a411bce09a8e008de304d46ea46ef826a3732374c3791bb51b9e01b8dde8dcb085c6c746e1864a346a011c019004500a600c8028804b0064012402b803200aa0cec01d0339011601b804483bb00ec0ee40fb807203ea179c01f05e50bc600f82f0808300dc0204337807a0cda177c01f05dd0bde00f82f685eb007c17a41a1803a06820cfc01d033d068e00e81a2817f006c05f40c18036030205ec01b01790cd601e8334867300f419c4043806e010a023c037008d077e01d81de8d631bec35846438e0a190a36ac6f30da91b363808dd08d231c0437046798e021a42339c6790ce5191e33c86468d971b3436546bd8d9a1af2359c6cd0d651aae36686aa8dbb1bbc36e46d38dde1b4a347c6ef0d1d177638485dc8ceb19d437446c38cea1b0a350c6750d411b0636086e68daf1b0436b464d8dca193233ec7030cf9193e381864e8bbb1bc42ee4d6b803a35aa6bdc0a7003635ea686c09f1a19384e04d8d069c23023c0184e0f829203540664e0d89ae15b26dec13d003a36f2705c4a1094638261ee84749c0f027c1e34e05810a1962701c13b0cb123be23f88ee9c03029405e4dff845e16b2316c097006101a631680689bfb11340184dfb814237e61c680769bef02846fac38f00ed37ce2018a249b2f365c0224df1839200ca6f7c5b9076137b634086129b0336040344d6b842e35aa6f5c0a10c4d1a4e38186928c4f088c03b4027803201a431387010c26009c0028d6c8d0b091403b462b80d218ac379868505dd37a644c858d1135379e11280769bcb04f401c8de09bc7129c1da4de1814e030a6efc00d008937761bb8ddb80320c3c1784dd79bae01a26ecc6990761375e3158617004d18c631880689bab006405f433b8aba0cea24fc4ad093d374e00c8d929ba3189c0344d6d9ada067a420c29f1081373e00c800f0045373604182110cb1362e00c8011064200926bac4ad0769196600c8d8b0d8219640ce800b000a35d26c5c0190c3618ec6c54d819b02068a6e5c5d3049937260f982488c7f361431f46618d8219826e3c1571b8b1054067467f8de619fa345c6750d15365e6cb80689b8707fc0c946298c5201a224fc069076a127c3134dc1803201ec02080251b7f185c3114dbd814e02f26ddc3d308f6118a6dcc227055d076e01d81da9b6f1c2c337c7050cdd36d6049820100a136ce222893a8c1b18343504db180d600ba308c6110d5536be11281ac9b5b1c2c35bc7050d6d1be637d86f88c5f18bc0344dab8d661b3438746a58e0a1a926d4c1550501369e23f85fe9b4b054415947078e121c1c2ff4da3872201da6d0c39d0941360e04780509aef01ac028465f83ba01a46bb865e8cbb1c0432e46558de6195230bc6f30c2d030e00d80691b06030a336c7090cd9367e04f84c702f5367616083728ccb197c33282388c431c0c31046638cc608e26c7c03b003a060c6c781dd0ca6366e381865e9b03360432a4d99803a363a6cbc6270e02187a306c0690c1a18c2305c6590c161a241784d958c5601a26c9c06905e218ac6c8c6f30d09363e0c1819e9b1b100c17b4637814e35fa304c01b010a181e03486270c56181c30486130c6e362e01180030179199638186649b130e2c03b4d879b0601a26bfcd7f00d1361637986369b0718dc6c0c6f30c5535fe3168d17017919a630586689afb163445746338e0218ca6b8c01b001e020c6b4c02300d235a430946519ae219426bdc13b017935e638086508d031c043404d778e0618a231cc6390dca195a6bac0bd004635ce3198d718e02184a6b7c60b0cb11b6638286d89adb1964034860b0c5d35ae0c1819c8cc701a43318d698e02189a6b3c23103591bb611881ae8c1f183c3764d658bfa33ee67d85f6855b063c13242ab855a01c41554d63888e0eac2a28d2c8c23184437f4d6181920a026afc53f0bed357607b81169ab702ac6aa4d59813e05e26abc2ed0809355612d82669aa7056415780750945352e6a584b29aa302c41f84d4f84ba099a6a6c4b11a971a9438286c69a9305b405681289a8f0f5c22580ad07e1351612e8d43815e099a353c6fb0d4d1ad635a87090c8135063518d3f8e121ad269ec6b50e121bd269dc4050d461abe38486ae9a73012c0b8812a9a6f08bc0f54d35845a07a2699c22b03d534c6173836a9a5f0d1c1b54d2d8bee12c41e5c6f90df61b221e1c3c300de0f2a695c4371a530f3c1f24d27852e0a6c692c22d03d5348e6918c1f061a30a2691c32306223072690cd21156a0c345574d219a362ae41888aac9a3f08e432887010cc53476035806f0941346e191830b156534663438d178dca18e268ac25d04c905f604f817c9a270e7403b4d1185860b1405c82630bd512d623e84b49a1f025c0bec0e7006105de0be806b02ed3436260838f0791342e03881789a1302640e180329a0f071c019449f8e021a62217c2290b5510a621785e10851126e24f80730935341604d80329a07026c0184d018dee1b4638286d099ff17a42f0814f02a209fa67ec52719e933ee37a8cf98e121c1a67bc18d032220fa67ac22b036933ce23d83d308c126ce6798991088e26ca679c43d087e2652678c2ed0655) (ReplayFast.packedGroup 6 0x1ccc1af843307e20f5c395843f0e6d19b623e84b289c70f641f8448f8cda0d7e38b874106be1bdc271435f8e2e1d0435b87450b021c6c1af873b091e15fc3978643007a00dc301873f0e563a142a18715009e0dbc2e78b2c86bf00e401e835f0c061cfa3a2c7170e8215e43a24e9b8bb20f92134c25d04d13a560278e948e3f135c1a3846f1d36159a38bc71700b21c7a756c0c91d5717c42184ea784b61ab2750c5f104fd3a761eb83f29d37161423c85fa9a7f17943a1c2c309e51c961eb83f08e3f1c7c392818f04b609a2393c1010e270d1c23a44e39d4e17da08dc2e709f101660548039006e016408d871509c61c7a02cc0590e3d1ab62f88641819209fa02cc6410072016439d803d1a7e119c39980af0e2519b6222872a89c702ac389406183ca0a6a02cc0590e7e02a401c803700c20f341ec83dd0e661cdc21c83e70d461ab43558cf90cda191c37f811b0bee1c5474d87271d3a17f42d8874280c3016439f80a900c211bc27187438c061d12271c57b0ae23a82247c5730afe3a82030c47909c61c2c2ff8061053e1c9a030c47909c61c2c2ff829d0bf61614247849100c20a5c23582951d561c6c0f281e10e8601dc2ba85710e5e1d141dd804d06dd3aae2c085770e821d0c752c4d70acd3a8639783470e853a7614e810100c20a5a271c48f092200e401b86430cde046c38a8e9b0e4e04042714e9b807200ec69cc29f0515138e0308297053608b403b8e8f1a7204ac39780490b061c6a030c25d0e3d01660548039006e00ec02c8e9d0e66110c74d873b1d423a9436386c90d8a190c33786a50df233e41f383e90bee176c169853709c6046c14680610e821c54393847909e604042ff85e7053a0a5a754c34708dd018601c80370076046c14680610e293a9674e873308860164258847901523a8474d8ea50e753a9e2a1872a9d4b11bc1a783430e8615d43974ea3859e17aa750ce9b0e760f341ee83e70e6e3a7e352847f0d8e12c274ec713015e1c7a57bc5f10192112c2154465820211c202cc059088e1caa02cc0590e66119439d8af708f23a741ec82c108dd3a7632283eb08de1cac1d283430e5d2bde02c87331d3e1c5474e86410c8e33e43678af69d3f02c438f4e9d815200e401b811a88cb00e401e847d08ca1af435b870f0d8e2bde57b84b28c8b0f6c1f7435f88fa119202cc3a1015200f401d84431d361cec02c86c70d921a9436c86f907ce0fa42fb85d905a614dc1af872f1a5e1d0c2af85770ae616242c2871b0e821d1427d85d704020dca02cc0a908863a6c39d8039006e016425686450e2a3a741f48e9f0bee1bdc321811a9d3f0c643954e9d8d4633e457b4e9b807200f423383d11d271ae435383e68c8b02a43228727095a110c749870b15ed3a4e01c803b0cde1a941f385db05191916256815d088602a4080812b15ee1c2c35283e707d20f34322847495ef0adc2ff464586be1cbc1a3804f0e8615dc38d4059888602a401c8037007612cc23c847d08fe1cec39b83dd00b21bdc321866f0d4a046c1f387150bb60a34030ce9308e1016622180a900b200040308039006e17dc322811b0e2a11c408080ff0246394401b803b15ee1c9c14f8afb0cfb08b415746458c8a1a9c1f485bb06be138c18c83b105be19f434d4e998316391a74bc44307ce0f9405482d31d2b04bc1b9815d074212da749c1010e4d3a461ec846e8d0b08f43424e8f82e205a403b4e8d89ae13d2745c25d05293a26058826a9d0f1be436d4e85807200dc741c16102310f061c783c100ed119e1e884669b4b08b41488da49d0300743448d911ade3654004819e9cff00f41c186cc9cfb024403b4e7b9b3a0d4271dc09f1c7539e631086829cbb0c547324b0f842a0884587441b8732051c20d8e5d08d205c424e4e77829a027c6fa4e758036100c3818d19017d39c6009801b00fa39c43798e738c66187a738c115008139be008808506420092736c4db0acd39ae03f835b002a0112734c07f06b600546b84e6780220c24732c2f11cc737b40124e61892e0f742374e5f829e041272ec469020d372e0e28dca9cb7092412785c703a1192e020864b02c937c604c8df09cb313640cc4e57828202f272ac3dd091a11ba729c0cd01a610540794e51828e047c0824e4f810200541b08044999333241bd8385198d332666e83791991147628e85230bd536f616582c90bd518e66de8639033939361c885aa9c970f5c1f74e4982960aba723c25b04c93916006831b06c200946df80429c87187435083b49c83055c0664e3f89ae13ca71ec075078938ee26081789c730ac412f829a9c6f089c0ac8df69a2705646894e358b2e01da719c099006138c60b280430c9718843254e2f873a386a716c27704de17aa689c2351a25389e1cc8e269c5718e40d14e29871e128a713c4210601154e2d785529c4b0d840214e23895e0592710c38d0789387e192802a9a3f084428085b71a3e067a70ec403017d37663668dd89c3708d42d54e198c2e009270bc1550199385611a8e01873601da332c20f0cca07726f2c235055d377e6b586391af5376e04780329bab029c09986231b0a02f2154c2850551374604a836900a9363e0488d8e9b9b0b1416185ea9b83008c6b98d7a9b2f08d41584d8f899605e26c6c09701c200ba6c0c09f07890a0e06785f104f909ee13d85e30505)) (q (ReplayFast.packedGroup 6 0x101a7efc54b04a119c63388711831a20f2338c92912b23f244c1829f0ce219cc37c87111fba25fc26a84f50a6e24ec22285f69fbb162c2fe4fdb828e01da7ecc53f14f9361e00d8d869faf256c2b889589fab174427a4fd3845e175a08bc161022d3f4611581f09f9f25542b989589f9b16344c04e879d0e17da7e5c22f0b513f2669c89289f8f1be42fb4fc59f8625ec2b8897c9f8715e42b989829f37051c0bc469787061a5a325c07d0c95394e0ab8e529c6301f47184ee5803a3b92764c0871d913bce2258ef29ceb050c73a4639843a18e2702c2111c093d9e1d08f9a8c1b0c543064f659eca3d9a0c3c00f030d3ba61c38ee8942f14e450b4e258102389276cc0a11db13b7e1138ede897b053425e4dcb8142372a722c0811c891c26045870886770dfc19d4703803e1c0a380c00d0e013f060dc8192866b0ddc19a446b82a611aa7bcc1531ef13e0e0498f829ee3004c7b84f2782923c9a763c2331d8d3efe0ac8d969c77053471d46f380361bca234c15308d134de2b08d369f7b08ac0f44fbb85820fd27dcc5051e793ede08084729f6b040423885e905353ece03681ea9f630e7439ec22f00ed1ce601e873919e61cf27c7c1011f1d3ebe12f827c836708940d9462b8c5600047314e659cca06827d6c5e70a613eae0d1865100453ea62f482809f4f097414b4daf836e36ba7d2c397045e158c2d34f3d9cca3cf27d1c17f03393e861ce815909413e7e35283e69f3b028404e84cc9d6336f42f885ef1d613e6e1878f729f3317bc26a852a9ec714ec43346fb9eb61bea370cf5b15721b8455e4f5b9ec63d6a769c54510c928467698a10808300340204f9782fe08740ce4f95811e014a7c9c0d701693e460e281fb09e206527c7c3d908e13e360a9810499f733ec2fd433586aa0cd2020c07b0082008a7c5c08300453e2600b831909ca0b7a235c39508d612827c3c4df068a159a799c2c11e52096c79945a582aa0ac22d1c5a300ea16927c2c1e5040918fe0df8225035d03ee31f80fa9f0707f40284f358a0a3cd27c0c303156d3dfe1e883e49efb1bdc1e88f769c63004c7184f7b8dee1a946954f7988d6041a7bbc6a507c93dd60a18e1c9ee73dcc18d8321199d3dce655832719613dc608a807d008538c608a8e309eaf17941fa460d861a3d5a1d9c60d07653dbe2c585069edb18442fb4f6b8bc610c2061c08504221b3406186130006008a7b4c311063a2a8a7b3cf67195a0ca46584f67863e0c8466a4f6586120c541898cc09ec70c4c187831519c93d860c18d6c9b33085c6cc4ef38be23bca7afcab3060a2aaa7aecc2b061e30827adcf5b064a0c9c66a4f5b99960ca46674f598d0e364468b8d95000e02fa7abc30715493d5626a84f49ea717942ef842c9ea315642ab8f4f89aa13e2299c21d0cb114be29985df0a5d3d365628f4b826a2b02579caf317a2044c57f4af3822a043c5794f498c6602f26f0c3470acd2a3e10e8d86951b013c1b94a8b853e17fa544c13b1bc12a1e5438a8d150a04445454a87950e2a240898a8e950f04540878a869ccb00147324f4782ba03a27a2c1fb04910d7e0c8835f04c93d0e26a85309e831a1c18782ee8acb158c2b2852a9e7f08446b64f3d8c16067a79dc1f104be0a5a79cc30505dd3cde0bf8f35843e067a799c3ef016d386670c869c9e6319fc34a4f2f8a363bba2d6c06f00da16b2234c46902151a5e19b85930d821a5a796c01b028618ba795c141014a02f2794c3df1d453c9e06a80ce9e4b085c0cf4f23867e398235ac10b0255046623186b502313c861eb8f1f8be217aa78ec0c90be23c6e1ee846f1e330b1c2184f1782963b1278ac34706e13c4e16084f29e2317c42134f0f86e613141f74f0d88fa1182785c04f040d3c2635186af080d3c1e7838aeb06aa2b92783c35906b62ea2782c6f70bed3c0e2f382649e0311243924efd8a6e13d272ec3d107cd2d1e00680228a1f143c2f54afb86fe3972577caef1dfa2d1c0898afa95df2bbc5e64eff88fa118a6dfcbdd1812044458e46e7801a00946df86e695df2d0408a8aee9dfb043c0888ace9df708ac0d74ef99ae602f277bc225036e06ba77ac5d908093bce06483d7085a0afc1f74ef199e610f423d86b70d8e12ca777c1bb035d12f625e84a29ddb0e0c775c50505ed3ba628282f49dcf00f41c086cc9dcb08740a28d94830f05fc0c34ee39dc612a42578c169dc732fc2568c149dc3054414881049dbf02740a580769dbb02740a680769db70e6c1804ed98ba60e341e34ed7844607ec0f44ed59d820f6c05a4a178a86150450b4ed38a7614fc29c8a148e0f1c1c37a4ed187ba11926a8c44907ae3542767c35906aa2b42766c4d109a62702731ce6305dd36b66d684629d97027c0488ad69d930de41878e6305e93b1e29381b4808336fc0204ec5845a01da761c0a5014e2b0a760c4dd1d7f17bc2f54ebd80de01b42d44ebb841e06040fa81dc9d730e1c27f82f09d6f01bc0194eb5829e034a759c4111d630e641804d87826a361c0604eaf852234d2129c09300a9092e129806d04953a16027812e965b0f3c21a83e68e770f3c39d474588fe369c3a0c4b30e7f1b2c387473b886a369c1f387378d4e1c32399c0ab04cd1cbe1ee84708e570a746d3471b845a0ac238bc3d907dd1c56027820a891f025402a435f8bce13e202cc059091e) (ReplayFast.packedGroup 6 0x365c15880b900da08f40bc8205040e175c0c685371bb63fc40698ff49fe3109c21989110bee1bdc35b900512253a1e25a81191fee0d0c14a82990bce041c74380b9029e0b0427c8373031a376c7fa4e39820e38e225ac60309693f3e0a3814b05311fd612f82a7052912d625a81191f9e0a9c3fa4fcf852a097c3fa44b582320d0c163900f05320a6c2f185e704be3fdc6cb82b100da08f41188179040a175c29a81970a6e071c7e784b51fe215cc801500f8686041a7fccff912a1400614d829502a2041a7fbc3670baa081a7f9c57312a93fa637b86b719e53bc629f88908fd31fa40278fc905820f6c1fa80ad1e1e11643f4804f05820f6c78786050fe3013c1ed81e1058e0b04546838b077e01dc07e8ef102551fa61ed87e905ce0fbc3f8844f1eb91fc63f487f10c091fa63f486031f891fa61ed87e89faf15042a1893c9f930f6c74947e986861fa47498fc9066215cc7fb87f68fd30d0c3f44fc988963d760598fba9d2f01cc158474f82c21d3a3f4c9750ff625b44bd847d02c21fa422385431d2b12cc1e5c3cb0bed3a4e16083ee9d0f051c0834a5b88fe296a3f8c2e7059e1fc23f4cf5d12751b7601881d28d7701cc0664673818e10a208cc34302321aec339804f0dba042c096812b016e05bc30246dd80e207c235fc151055d19ce3398fcf0dbe153c41846738686046435d804f0c061afc1988673125615cc4b886df0a9e20da339c1d7066219cc36e86de8d7f013c19886bf1fe61fa4039810a8d7704641a186ba998b0b0454647fd89e613e40c685568fd31fa409546d982ce01da35dc1e1058e075c19887fd12d6404466286bb1fd215c436c4cc5809e0cc44b6895913060f4435f8cc5151a0edc1de84cb00ee03f40954cc585a624ec22285451eda0f924b5c2e3009e331416784f28d7f25b435f895892671bdc37f86a50d963a5a3fec04f06623f3c33987fd0ae63f14495860312e124ae1e890050d721adc35386c71d2d1ff63398fc50662180c35f47e982de1e3235fc9752002110c8028e9305a61adc05486c71d2919ce4b6857312d119c611781f0823304641a186730fd23f5c1a181190ce61fa436f8fd1058e075c19887fd0ce21aec35f84d50a9607c411785350bde15c442a46718ffa24a44b680f70ce11fa636f82cf05821fa236fc2cf1e251b7629b8549126625ac2228e870abd1afe2b889811256157c07b86df0d7a119a35dc57112dd19ce7e881d706623f3c7e48573124e25a43fb80f708ce1aec35f86dd0ce6157c145828d12f20a7412a89150bde09f27e4c92912da1fec80780f70d7e19cc7e4500f925225b43fd80f708cd3cee22684269b670a846b84119823236cc7eb47fd8ffa15c43fd4db3866204641a1901303c240441638db30ae23cea7a7c5450bed3cee0eb896f0db30f4479d8cf71236403c37b86a50db20f942af82d31e9e2602807c5f70a6e3e644c08d5f12793cee222893c9b670cc40f09011058e260c4b68f3b0bc6177c6d9900f053a40644bf883d1232152c7cc500f852e03d441e8467031a1ae427a86f90a6e17da79dc1e1058e403c79d829d107a40644bf84d50a9614aa80cc58b0a76359279dc91904be3cec13f9017829e041a807c439201e0f7c4b15015813e0f22809c1191f8940461cb85a8a01f10cc21c842712c53a4e80283d108863a4a806c1610239402e2c585faa01302841285007854e09fa51ec47d08fe28f27e6c5891f99046619e811893eb10f422389f4a00b0f44786500392d225e423e8443152134f61e88f0d088634f42fb46fb87ca101418184b08dc31bec370500192da25d41e884431ed73c346a083e49ebb15cc49b4a65890a29925f6c58d088e33ea548c58d19f512d64b687fb12ea24ec23e81611eba2a4208cc119058212d208cc2c1059e04643f8c4f30fd313e40ff8cc482330d0c08c82c1059a0b1c5f681ff0fd23bc41988ff302ba1fc2778cef103c201dc78b81491ed60a5a3f4c1ff05823bc47f982c120023fcc7f881e100ee0b3c166833120060a3c15387e90bd5400e0f08f3b0fe540064ac896d0ff625d44bd83d102c2110c1b983a1096e24ec3638f7785b23dda778c3bf06e52fb61a18119059a078416383310416013403b860317da057478b8149052e178c21887f097db0cc41a182cd059e0b0408c820b03c2013403b86031de20a3c1538bed0bd63fc43f4c7e91fee05842b985ed12d237fc4bc847d1873163461c4bed92da1fec4ba897b08fa05845f684e7182d3bc60f08f3b0feb24643f9c57312291fc680087f11fee1fd23f8d0011fee1fcc77887f0a00325b44ba8ef112c53ffe0468dd8896b07f42ea837282330d0c08c84b49ffb13cc662c5cf06e512d67f9829301ea0b0416782cd066212d41b98cc51ff7173c2794cc58bd6173c7fd87f30fea1fdc3f5847d0a86331416c87ee9ff73fdc2b985f112293fde2b9896912e23fdc4b04ff98fde254c4a78ff782c23bc27fac0e90ea912d67f982c1066225644b687fb12ea119c35b86c709693fce1dd8e7a896b05841b983a1096904661a180f505820b3c01f81ff09f2180c7f98fcf0ae625a43fb811912e13fce4ac896d0ff625d408cc3d102c211f408c4ff18ae625c27f7c44307d13fb606980f09fd70f2c25b4fe98ae2256a7f3c43f1ac93f9617685068abf134c2c6855e9fc70b646954fe18176))) (q (q (ReplayFast.packedGroup 6 0x1e1c21e87829b7720fc2a2882c9b67260c2a2893a9a97352c22c86449a9702b46a4c3db07e934c621e84470f5528a63d6843f0f911aee35d8430940b04a4096809102f52546056812d1a9201523dcc22303d51ec669385e712a20d0c38ec71d0aea15dc2b888e08e7330e43d8847d0bf612c42ff84b304420df4151808b0e721ee42c183a5119d1ee63dc8d4714511ce61fc83d31b761ce42038637803618da3d8c447140a351c3d84cb98aee15c445f4c3991f2160c5174a839a620dc42e784f30bca179c8218d2694773f1c2794a3787220f22482ccf912d5240623f843d19f5141e12f850691bf10d46a5471d8e3a15ec2be88de8e3b28ec2c189048d9f1b3c2be857912011b3e54185811209191e08f8106859f14dc279403f8c0600fc367894b207a1c7401f86cf129625d4323896d05820b3c1a8838b00de0b1c27c893b031a00cc51b4ab7819a10c251bc3a508fa1fa665c8ccd06122ada38ec6cf007e296451b46cf8c8e00fc08c8c3912f6160445887e90d9e00fc38e88b08e5733e43954c39807e04643238fe905ce296454687e90d9f3f9448c46478c0600fc4ba803f02323e3c3fd83d908e203d46d986470d9e30e4743c447127530e60b084b3123211fc8194a5b8ba2082a502c43d088e28123fcc47d14b51fc601980f08e3b3fdc6624507a05a0a52200c09300a100fe301803f05820b3408c840107ea02b42ba877e88031c74163803f06a20e2c1cb807300de05e42ba8e8712861fb44a2902902c211f461c8948807f04643018fb507b600fc0278fc905820dcc1fa8ff7015a1fc422c403f82321c747da86030fd215cc01f8fe5122900fe7fb83db05ce3f3c7f5837307de0fd401f843301523f941678f5d09e6112c29b85f30bee17ac37b86fd0dea095432186d308021fe48068972880333e4269858d12d6177428384011065410e09183f4a0830e94258503584be3c8280dc323063a0c446554a63890a298a807c5e705293a4e1ec8e929ff7153c27d471d86861c72741c4d50a9213ca38ec71d02323e3c2ba87ec8e3b04641ec8f8f08e2180c1638ffb01ea1c726d9c11701523eea38ec5750aee407c4a2871d088e24b238ec71d1216403c6d985f70a6e20bc0c6901a9b67058437b86f50dfe190c67c86cb1d06045c2fd85fd096e004c6d9500f8b0a16348078948a04717b42f54db386f6120c0408db29ff70d0c74344b584be0a9414a4119823212d44ac4ff38bc614c27f4c2c1059e3fea7e7c4d50a920b8c27944b582323f3c81184b50aee22927e7c1191fe511b67f485f68233180c236811914b240d2388c581116104662368119059e0b0438884f8823311b44bd81191f9d24ae22082d907c911b6301892b08da296281fc2b7096525ae2c685fa88db24ac2368331096a0b3c78985370a9e20dc69e8575128512d64b584b4a03b06a480e492ba0563a1c08cc46d066212d408c804f1e16090c41a892b106d40f62bf897aa077110c4dd5025812201427f2c25f05361fd40834e39820e38e27daca59205538e671c82989a4b11fc2fd46fb8dfa1b4c283455f89a616347f2446d88da157c452857712b11ace223892e8d571b2c35986ab079e11fc37d446d88da157c81281011f6a11c42f48d25052d40963f185770ff53f1e2f38d2688db180c81e855f1f8e15dc4ba891902c211b44ba903f1276110c4bf82c71abe1bfc36584b308fe258c1ee8f1088db13542f7825f1a4e11b42f54fc7a07a40942af88ab0886058444e8fc707420d942e784b7114213cc36484d50df2357c4574fc78abe22ac221810d207e41040bb903b11420b1c453847f0966334c67186c9061a3f1a820c25f1862349c23f846d114e40e43b6503f88b63c74228503d8abe40da81dc3dd207317c4064842aa06f40ac81ac8b10b0225ea819c96320633c743c6502f848e08fc03b502d9a663eba815c5730aee22b2812c55f204a1fba751c2cd1d4540a62a490110a5e175c7cc8daea04f10e42218a62a04b157c80fc5770aea228a7f8ca370ae63fc280ec5ef1f5d28de51b85810afe237a51bc9010b0628da7f8c5770aea236a52cc2cf0582254627c84f30a9e064a3f7c8b10b06252a2afc55f12b21fbc811855f8c0625442af8ff11fd620da4a8c7ef1fe240742af89511fe229647f587dc94b3157c3f78a589fd7090c0c6820494b30b1c2ba84431216097c14d829508da0a747f5870f1b4e29627f5c1610d9612cc23f8a598efe3ab44a049fb812a014a36dc427203e10c22afc7ef1fe2157c30189510db6408c510880d14a229640b089fb088e0e947f58d5ea04715d449f455f9fe21fbc2af901ca0433aac788901f8192116a80ec951107a06342a7901b8486404e0ea8f950415404626a854909e9157e7f887ef03ae180c2ba855ea01f15247cc455f86622514221855f12921b6e26a85491e25157e2af86db0df2357c4965005928e15d44bd4d4b88fe352c596500392f6150c49d4ff98bda14aa7fac25f1d813fc63f78e8712f63f3e2bf894a9d0f15d42b9894692a3040416684708fdf04647da84b5896a046474387ef00d63f3c0aa82cf058202e427c818d00663fd23f7ce87053a180c1a182c706623fc44a98ff912a21fbc0b0847d0bfe1c2c38786b70d96118425983cd08663c444864ff19d0e12d430181191fee0d0c1638331201e0a6c2f485e304be) (ReplayFast.packedGroup 6 0x1b660b686d881c704b407180b687530ea40c88dba81c704ac071812c875310bc2b187f51dae07fc26b81e30752167c38084f3057e0b8c1618a5f0b0a064466e8525035a3734138826d05ca2ffc23784790c0a39540c88cfb1fce31e4640830b10592ffe5ff8eab085a11e42198cfa97ff2ffc252814d02a604aa5ffcbff08a227d46d4cca5056a321a5ffce8f099a10cc6b282b7056a2ffa66ec2bf0a6217bc4144a5f99ba0f0c25f846e808f0cdc52f80468e03064427885170a2614543804cdd87860f1c035905a8e030b442f488290dd709f46d482ae875310bc0ff87f50322158c0f1810d09ae07cc2d581af00de01cc1c8839d073619f41d484f305860b94019846f02161bac66e90531d5a114438086e11ec73d8c435470188a227d43708abd0e022cda1d4c073032213c41688a8d0bc217a41ed83e107be1bac13e83a899bb01cc03780b702f6049a1d4c8371fbe352c1d48b2f19ba0d7448546eb82161ad4096816f016d10be26b856d1e26135c2b683970dd608142e3842e8dd71bac27890571d06181282bc4d70ada0e5c82b85c30b55415e37585990c09415614f8fdca0a30e948284fdf92de25dc49e895b1a9a2532375c4d70ada3c4c26b856d072e180c21787f5031a3f7c82a85850a6e415c2d585ef0a2a0d3c0c6819119ee0b3482d90591fce1bac41783a710593f9e15a88331fce20b282dce8f00ee012435a5059892a032c218505789ae15b41cb8603085e06342d085568dd706440c68cf70b821bac67c85fd053e20aa7efc04f1e160d1c114825100d605c435a442f841213d4102804904523f7c2175055831a414e0c88828a0a30b542208cb69cf70d142b647f589ae07942b4856d072e0b0416684f909e606340c887f51051365e14d829501fa365a3fac1e504be1fd47608295054a386c03b85c70092081a3b9c36f067a39ea3b8c773088a1dc23dec4450f79413e0f58e8a9c8310b47208426a09b180c367504b9d6a04a2824c10108e940f60b4811f0e3540ae1878f3c9f1f01b403582b09b5b150c2a0886a94f31b3c506c6030231235e24283d31b5a17ea3e1c06f09491c461de83b700ed046638887c3023228323e1c1190e221f0c4bd8fb502321c443e18a55138240f453c86b912f51f0e38881190f86235c38881190aee1dd46ad902a91af1c4408c89151f1e0464388891502321c4446b9048a04f409c21e8a40a09326bc35c89b68f87097c12e89148e231c4412f857304ba2462388c7110ae61f0c4ba504592be10fc49a502d85c20fd2811cdab080d3c162f68dcc88c7176c23148f99a8e2562388c8f90ae61c4277fc0bb04f535062c088a891f33e3c47588d70d7215cc2c088f8996b17c46b04bed87be2c8e26e902294c30f7c7604a5f8cf2187a519c08d0b72085433148eb8b0215cc4754a2f8d5e1bd2510c2eb0a55283653f857711f927be1e984851b5a17fa4b5c4790e831d042ff46cf8d9e15c42bb8573120523fe23e847f14c123be23e88ee8f8f11f423f87c691c7025c09748d78202349a447c2d5196e32d41ac8b228d7b01bc251411982321af40809048911701cc1e24821831e34523e1c7330fa113de0c784f68e730f7c2f546bd8e721af430287c3208e153c44747c38e721af430290470a9e15dc411473982321ce4410888b1362356c3e1488b90421af439c888b0aee238a445c6050e7211f482385370a9215dc4638bed11d1208635e86050232208435c90470a9e222a410c1190d7a181435c8577208e153c41046b988fa0f4412e84430d4e1ae43868a330bfe03d414e8fa68d4f1a9c4b546bd91fe1ce451086bd0a6e046412e88d708863c1435b8eff14651af639c8a210232097469380f51a7e1af422189ef145e283481683a51d3e136452f8f1f137127be1e88d4104ba25ae82283e68d7b235c08c825d1a4e03d41e8847d14661ae435e86b70df21a9c38786c712d627bc22083e509620c642fb49ef9a7e15d44f78c391319412612e8d26a08f0b8c5414d4d88fa353274fc4411d3e34aa822c0a904cd353616a83a5088235347bf500b88fe402a38dc29b0e360a5a821c14b0fe140f6080825f1a4d40ce1118294a03f0b546954f6b8dfa1b4c284433387a20ccc22082d51ed5288651085830aea23aa510ca210aee234a08cc1190fdd3bfe07a8d268fdf407c3f74ebf825204b40488054883b10742f54d419a8228ca61cc4d51d7d235e61c85750aee235a519c3d11dfd23fe47f85750aee236247fca330b0623fa43fc87f0a7e2172816ca2f05aa2832814c2e309f1396622184450f59046630282e302311ace72c84430d65396649a844512a529664d68445132928ee370877c8233046451d85cf14b20daa08cc739020203f408c84a108d60e3c1b5411982320dac2e784f31cb213ea19fc38f067e0daa383c7070bed27de1ca84a293eb27dc22189f4a01b339461984ad19d53fa669889f79fd227da7fbc1291d6a03b24fbca3f087e27da7f4c439088a28021d4c3a9075624b239cc2e50e713f962c188a08f6310f449847398e720f6408083f508ea02c43d84fc78a6214ac0d385a89f6b09747c7c0b104cd352e23f847d12b92a0e26c84f28e7318146a583d707ea02c46a38a830f0e1364279853707ae0fd405883ef086617dc37f86cb0dea1abc67c86f70d6e407c39c4a8387ea02c452c8a829ebb)) (q (ReplayFast.packedGroup 6 0x97c14d8121024603cc3aa49cb82ce13c468a85370c060b4c414825f1b9a17c4277c9f520dd059e301816703e63744277854919de419c2eb859d0586135436d873318721d5a36dc5e304b61b6a0b3c1671396374427785491bb6206415f86e099df064c80849cb89de152480882010092013c40b859b078a07fc26a842f1bb60afc370902a82cf0b940b348178a92175c1e28075071a14bc7cc81ac82cf13bc26a8549202211442f681670402024c124859d044a14b20b3c4ef08a217b426a854908b640440b381911ab637442eb859d0db706b415f853082cf13bc808819309de11442f684d50a92116c21982d3009234fc15f852b0a6216142ce859b035a01dc36d815302ce11e409480a9106217ec39bc73707d11dc614f898489df1dc40f990670ee207cc6e889cb20c20b0427790711c1a205a415cfdf10560a7c6b248178bae16b440b49cb89e233bc16089caa0e307bc698d0651d4928a66988a28a0df17dc37b86a510620f941e788329393111c4e4506d8bee1bd467c8da7106541a6036806b055d272e171877103e6015403681e91c1a07cc3f7477193961dc4833c093102f0b8c02a477185821dc44e58dd10c06175c2c290670b5a015417388171046207440c8825053e110c29f8d649e073c0c27a506789ae41962b6859903d1418626c84f4918f232422188c69d3f135c0c984f48ee30b04278877119df391c4e687568ee30b8c677853713960154036806b00de0244157860305ca1dc26bec46f02151dc641b8829058606bc3b886db08de23bc5fe4771905211e42518cf10ee233ec6be88b099df170c75249cb8582272a217c42f0ad1272e4e5820109e207fc0c88049009e376c706860314760b9441b82d31a7e11444fa82bf18f241842eb83a1078a01d403982af205633bc4448e9f10fd33be6778ca50bf233aa830d02b0dc20e441e2502b90d215d442d4a3b9a7e20a451d82e50db717c415f86da9477415c2eb82e520ae20a46ed82bf2056116c51d5057871e0f12815cfd51a2633c2444c85f0a7e22227eac233035d36de3d484430f5931e624d847501fe28f6251839d071e175a061c01d0185272e16082e5139528161d284b693973f54830905709b213d42e8860308b60b0c15f8ddb040a075c77d81f10b9e01c403a820d045a272c4fa84a3205611bc3e349cb88b6272c09180b71c16391c83249cb940a09ac63c80f5139611e46db47cf947a1f3a832c0cd08513f56832820509b23f52832d06120ca01d40f84db790560a2e14f85ff1b6e0a2a832d065015a0f6c1f8844f20ca02b46ed83db07e2351c77d906708de012463c9069025203a4835c0c5021541a606e8f1704f5419e24d905f0945419677d81fd20c2013c82b80491bb60afc16181f100e208341168603078a419423a846f0246128c6788c78a0cb12844e6882918163ab44fa902b20c7352c41b502b99da321466f8cd318862aec67183830a0a02148155061a0ae0b04752505f81fe059c0945057a0ae19c42e58204a0af135c2e184f499530f4c2428d5694bf322c65482b9186d0ea6425847d1099011e1d484d7008e170c071c2e509e5011e1d486030b2e1654217856303c61fd426b855b03e6297c27984f51a7e06340c881ff035e038c35982bf1dae16bc08680471fbf20ec29f882c9ef704bc09681670215011e6228b37190e3354670801d042200dc03f837f008e0d6467283c500d6027c33e8c330cc604dc65240e3857e1144071810b02a6275c4144a5f8b860ea2491c3df20710ea6217856303c6135c1d4818d09ea152c2d5839d124626261f0846e924b013c1b74923885e1fd40f183a909ae063427a854b0b5601cc33e839b073a0e4429b84f90b0a248c0fe81bf05ca0b4c0858a5f1ef6249482e80cf04f626243c9843f0f3124964fa898913ea391c67d8d651a960a7c4924f7b8852272c066905d139a1acc4c44cf1819209ea4e6c0ab04d5272e78885f10bd209f2491c42f0fea078c1d484d7031a13d42a585ab00e619f41cd839d072214dc27c8585139a33d41728e4705a6042c16189cb1e22248c4fa905d0efa275621f878293970b4c2198c0b099204a467884571ab6248e67d85f71aca0a7c4e589231ef62752678c5f1089a415a605c45b1d5a11424e6c4f50a6e302c27c49cb939a12144e54c0b80de0b4c1728c0b19e23f7c302905d82de13327efc433131317dc4c48d64981701cc085806f181633c601881ca98cb0e9c6784c0b839609ec06b80db0251291e15a82b717f528fe14f82868f9f28fc2428a468f8f1f1c3e784850f912ff65fe82b50576302a5fecc65056e2ff2315c01f0c552ffe2f985ea87530ea45ff8829190302ac3ab43a9990210bc2b183a909ae13d429b84f90b0a155c5ff85131fbe0b9482bc0b720a7096c6e64fdf8c0a39546ad80ad058611bc23c8cfb106210e44194c8189ae0ea427c8bff09ea10bc0f185570a26145c2cf85370b0a1fd41728dcd04b602dc3028e8f20b601ac062803304f603c414e84331ac92ffe26b83a909ea10bc0f185570a2e167c5ff804919023f7c3024fe781fe11d24ebc0cb1d55180614f82871b6e18024eac9d5090a275a7efc0771d1e04a466ec151029e09ea5ffc1e317fd32061d48c7984d620a24c4c6f7053e1a944c38f7f13112ffe0978e8f0c09297e09584c90c091c06037807302f5) (ReplayFast.packedGroup 6 0x1dc01680a28243031c07840478242059c02381911a2a06443b5442fa0a2081a023c0470eaa0d36056909e808f011c2a4882902ce3a0c0908d3f057e3fd47cc90510b96081a023c047208e04840b385d1041613b42788ffc86670b8c1b840478eaa20a40b381f302420434199820704163bec4e786030d66011c0f8876500da01c403a822d045e173c278803319e211442518762808f04840b38755139e0ccc1038efb0c06082c41481e3069a011c75285c31a7e10bc23a86bf19e10d3619981670242081c77d89cf03c6135c3aa86031052082c08682c716723c4c66185cf09e20d3436c812b0d7e09ec1a7906a869b1144359883700de0d3401986ea939f059c0908333040e3bec3aa88290c061ce43598831105a3f7c851906e8dd7352c4e743339052059c0908245047a0ccc3b586031a123bdc2e885d519ba13cc2f385df0dd533764148755057e429c36c807719ba04aa853c755105201cc1578cf108a2423e370882c8667059c30187f5106e174469f86df209220c44168835107a0ccc41750518b2a16740f84f7b8baa0dba722c1470215330e81085e920ed2ce61ca846b0db204aa52dc25f0e011d9676b81f100da01d41178a5a885f34fc26b842f1e263b5c0238c7908dd1d8e3b2876294b70f142eb476b94b613d426b86da8ecb273c66185f9163a327c7228a9c8ec72afc0208b388eb30f7c168473984be32d2380c5f10e711b6e104820b047a07c2023c0471d490fd61728e8282cf059c8508167024242a417386db07ea02b43aa46db85ce17947fe416782ce33bc3018e8309aa152478982bf1112046436d82670e6602a43ac87650ebe429c14f873b0ec11b6e2f186db0b3a14aa0b3c121211e059c38090751ab61dac2bb87528e0304840b3860309ae1c044e58f130b9e170c3b18d5b1c8e116c3ae87650eb61d7c27890508ec71d5c6408f7a8e03135c12e87330eae1d943af90710e021ae43b1508f89b20b8c7fe47019aaa096c0808fa702560a6c1538f270e023bec25182810bc2119269ec11f1f4e052c38d416782ce180c35941678c06048485490ab02ce20c441b908f06620d1c7ef8d3d106942ae8548831106e20a4090811904be423c1638341068e425c85583cd079e408441950ab92663f7c2fb50a99026160c41750a78bda13542a48d3f05fa3fe4298859d035a429612d8ec08e5f1234397508fa11e3a7a851c2d5105d4286058909f85ca352284ec5950ad1426e7de908a9987330c64850998b5a175a7bdc0ab1ef5425e250846b212b056414b48b5853e22d2849c29f051142467048e2908e5423e75285c506dd4236055817a998732fc2fc8cc2a1170b1c2974f1f87ba3c7a124c0750491422626b85d10b96421e7898ea4911701ac4455085829e033a841c0fd024d21fe43f8443088a218a124c06f0491389600a8e24a103053c06649d982a2042a4e7cb35157632fc7228ce2939327244e7844513b1272622189c8a0ff0b0427c4cc980ea07a219ec3811991077611681f0824b15740ee41218242049419e907d816241e61fa8dc38bd2099a19ec12502420cf4414906d04be370c14d81231a910cf6301833ca0cf0a0413e890582aa033a19ec12502423a0c41b833d09f2179426b83f5015a241219ec1211b8641e441b812502423a0c48280ad067924163be844702cd0cf609281211a91049609081250c060cf412e8a830a6e34541af82670e6613b408c81231f4e170c83389f507be24143ab5067853a1ccc1af8f8700aa3e3c8388c810bee1bd467c87c70bfd296652c844720cd41c61ef8904867b049430181211d0641c43fa8a83067a41b626c84f8867b20a412f86b3106e14dc0ff8295053a0a94777833d196a41b283dc5e90bce0b42838c60320e20462092c60302491f0e03587c2a0f3135c2b485c309e541c626b84f909e6370c8385077819232d43768ea0a0e7100c5444d31886610a44fa49cb89ae34c2092c9cb02423a0c26c84f909e6064c09285cf0b8632047f9805500da01ac83481af20e641d640a857710a541ce6ad825b05053fce1a1836a99030d3c75241259396048426c84f9032613cc7418ff3024a27d41ef8c811b2f211c2229066990327d4482c25b1e3d04960c98537024a0a741558d5b067b35943b4858d0ed50496839833d0326320429b81250bee1bd442883a9120a214a092cd5b1aaa116c09285cf0ba20dac6cb82c7059a3c443e34c819902128219ec3b9067a0daa640c07102ae054c0a681af025209ec640507383260154036806b20d206bc0858ebf0156098c3ab8283850609ea7f9c9cb024213642798ff300aa01b40f490718b8615a27f9c4d9068a34c26cbcc3119460ae46424a3b860e2aba4e5c60309b2048427c81ff085e064474186b302cd20ae24c881781fe11c20b3c82b107a163441d412185ca059c30182c10242404440b81ff023222262ca8ea4902f13542a490110582180c7068119009e01241008d3f102e0afc7fa859d1b2e06b47f941218582059c301812102323a944e5825d0b86099c39980a90246049422d8fa7053a0b0408c8ea51ba2376c15f82e305863734370805520923e3c7d085f113ea28ec444885d0e76218a833c98f0886265251dd00d10c5272e0b38603024204641608ea50b863a7a090c1670c06376c027804909b2272c27a819103fe080451d882908a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2b0236ac5b9042a02348c1823909fe0de436a86e321c91b562dc8215011a460c11c84ff061a1b542c08546a30b06e40ca5183861a199c6c88eb8a3032b3410a85b9011a0c3c8c08add2306461c334823903e60ad415d8acf158a052c8c251878d123ae28c2cfb9159208c427f86d70a8e13841578d4f0331460e5669181004207528c0c215011a0c3c7dc8ac90b720de40dd8ac7001e009430d861d0cd21a8411c85831bdd45fe56e917d9be245ee15d8acca2f310541c791778972128a8bac2bb158945ce2fc8acea2e31084721c5f915b5144e1be80870b72390c015450f8a26143a72cc049025d36de6db8aa7061e32da6dbc30306122ad23dfcdb71cb2111c3df516f816a35523dbc5830f6d44ee121913a90b30a7c42c49db853e276a8b6c29f1315103e20b840f0bd5438e26890e2a2d7032c2f8842a96db149c76d435ba2d62db41ad8ad6a2d70d841aa8ad4a2d3084c6eb4e19810e386486a5167826a0ffc060516586f212bc18583b4a2c702946bf516181921142373c07b0dcd457e1aa90d50aba1a6c3498336a1ab0d5486a515d82063e9a867c595219d456e14d8151052945660b584cca2af044432548c58afe23128aac30f06062aaa8a9c3191995454678982e89abb05846ae514f831e43321f3c3cf08720f9a8a6c5e30bce14aa7b9c1a903a52d1629b83151ee52bce5798b449f5b178c7d644e5958e1394568514b822205928a4c1a90a62179c13e514787ba11da8a2c18b13993d5e1738f570235450e1f09110a28307947c2913f841244f60498052a277062c1025139a232345289bc535058e159a89ac1fd1b0544ce1cb8e1a9a03340427451318682159a897c5350aa144b64b08543126144ae0bf81a0a2530d9c04a838b078d449e30980228cf71a0433d512586d2014a891c1070e35448611f81a503a5447e7cd8296a23b111442f511b89b615a288cc1e50329445e120820aa22b14d46b3826d0bd5444e1ec911188ea3e367c6846e9eab06447aa510f831a13d2886c2e707dd3b761ce8edca2170d1c7db509582a64252884c3d7220f17c4064842ca20b11f42fd5023a04617fa881c3cf1b4e11fc21a902287ef113c1fb4f31866e3cc416f4af787ae2bda69dcd29079e34ea7bcc0c901dd0a660f28299052a179c7bc856ca13b136c84e51018b8e3e9287fc5951cd941ae117906aa1fb17b486d50fb837209cc6b34fb9870e3ee25e7c38d06012bc62a78e8c82272bc4089810f15f92bc65788115179d2d165698b4b02222d12448d0fb112a14ec44850fb8a72150444c50f9801e00925b8c313062a2dc25bac13716e943de05083c6a1eb15f42bc88caa1e701ac03983c6a1e30df41c38b24a1df13cc0cb4e238116388a115c22b035936c66d880cca1db089412850eb80d600c2874ca7d0886294a873ce8105e11d2e0b0874aa1cb15f42bb8592a19b135486650e38a72142a870ce110395437e06480f0a1bb02bc13548dd91ba228a86ac3770761237640d853721aa237429c8cc311b5435686a881b031e404447085451189436e26e82fd0a6143661e784391eda0f9a86bc25b20ed435646d85431189434e0588d54a1a317a42f1842aa19f136c29650cd8a9613d2865c18f1c8d43261a7846ea18f33d40e650c583ce078408c4def811a37ba6ebc0191bad430e0c98d4f1a693ce61bc83ff1e71430604d81591be942fe11580769ee30dfc1774e739ee239cc37950bd813612e482b4fcb8ac63f2a85dc4d70ad11a36352868c801b01ec0068dc087ab02941ea8406a1730e1c0bf860aa16f0cc42b350b58ab6169a859c309197542c623c8706a15f16146b250ad8bce177c14050ab8d4a34a2854c5271fa9429e6aa8196867b11e419e4a478a9a291a851c04f06e13d662b186709e670b347994a8f803a2a3a6bfc01b1afd396e1148e5a9e83006c7ac460b8a0a182c79a4e63863600440124a899e820c3c68b86f10006398a39fc039151112c6258873f0bfd4226121818b03a9420e0c58264a0d7027c6d14ffd8a9e13d27fcc44f07e13c160c58d149dbb08a476e4d4d82c212ca07fc07100e616a2023c0470a9e03fc661c18f1e0528ee7b28aa714762af207fc0470a9e2a0c17180fe98f3032481c85e91d412ff617f859b1ff1291e11f859d0bad238e17384f281ff011c2a780ff031a4182047c08f00a903fe07f87ee81c7136407142619a1e04ba07fc04701fe153c26b80e2824301ac02a40ff808e153c69f81211d06404426a89cf1e26222430182bf023209847828d4d08ea11bc07f8c79094606dc2cd852e84f3291c63182bb18110486301812082cf0afc27941218fde330c023854f1a7e135c59c84f309ea3c4c752856d057e165c2cc812121123ff463c825f1f6e37340b3877d016e09e42478d81024e1f1c1488bfc84f31b840188e1111c5059e36c816701e209e40e941218242296c7feccf503a61dec0b3c02d00aa0f140b34121848e189c0e185cd0dc21df436c81209987330c3f74d4d921a244c48889091a9a242a661c45108b6011c2a784d716723c4c752856d0b2e16648448cc314b633d2661c6d903a6330c0168055210601da7ccc5e70bbe09fa66ec5250bd5330e07281d28f230a7c3c84b3989ae3c4c4e549cf8a9e13540d482bf0dd51dae0ac82ae8ec711bc23a8e6102a601da375c5ef0a61059e36c812b01fa) (ReplayFast.packedGroup 6 0x468456b51d1812e00cc0e091a3a3462b72715ce2b0181036e06d86c09e5b0c8475bc2bf15a138560e482b515991b0604b814b0d822b4c6878adf046a01da360c0971e2e2b2c6838ac723560724566821702fe052c0ce86531b363aec70a86c115bd036e06d8ac903823ada06dc393071a0e641ba80970296385456f80db1be22b3206dc21f012e341c56a803d15b62b5c0468ac702fe025c01880db158206746b78f2c9fff140c2808ad31c2a2b7a792c2b9158919ae2dc8ffe8cc70bf421644e5958209cc56741898076149c569801f0a2e2b7403c806f00d601b40c48a850136025c7738ad7158a2b341bc85bf041e07d43318239027219ac56d86a11b8a459456c4189830206142938ad30a2e2b7427e8079001e0c540128afb0c26185456a8f250c9e2b340fa818905821392792c0a115ae1a0427e8f2523971ba456951c784e6034a792c0a115ae003c28d8add064e469427e81850c26186c6bc86d71bc62b24293851b15be2b7419385b50a8e0afc2724de383023c9268dc0a12395194632880248553028456b91c700f20264542809d158a0aa4564803b00da378c56981b51a36086456790f984da09d46de4de3813a2b1404c8a85026a00ec00c80a115ae01e4037806b061e2a2420190f907f22b6c309861d0c2e1b3435090c104362b3c56f8e2f0b5e378c25142a9826a085c32c41db841e07d415481daa35f0fe420191aea39f1a0431991cf04e6030456051cf99fa33d456984fd0a2e0bd48e6c31515b9127e1bd849ea393195c68b80c0a38b0c3c732919189fa140c2d585c715b93b9e04c80768b230c3c1898ad709722b6224ec59115b612741fd8ad901ba2b1409c8d7920d6006403c82b7159e09cc564802b0c3a1a8477386cd00120672773c07900de01ac6f58ad7095a1c242bd83ae8b232b6c24e83fb15b203748e2449d95b641ac00c80790b2212741878ad71d9602845629191159a04e456a803d1dce470410891b9159d164656d868100f201bc0368173158a04e48e482f50c5613f42c88adf0c0616aa8e4c173238b2b1418791c8a32312741849190893b03248358681093a2b148e291c995ae02848bd51c5895a280224ececb01ba0c3c56c83fb05dd0cd60508ad7013a2b1403c806f00d62b447678e630636184c30e86790d420cd41d7845d094e12b424e8adaa38304dc10986cc9e7f2b340ae8021014603cc03c806d1f16373c0028ac70dc613c479f8ac90376429c0d65177862a0bc46f6cded0055430601d82191b2941ae062837521822a148bb8ad9239241ac5698387238a2b7c564823300ed41ae0648375060243048bb80f3238e2b5c56c8a8500ba03148358adf07060e2456a8adb239a39dc0d58ac8a0d713f483585270a2a2b2c5648add1b320ca48e05177a3964304542805d00ce0dd406480c51f562b4c1c2917715b53eae15f8bcf15a213f42f78dbd002209c47d58ac8a39b473456d918d00420dd41d080c9018a473c8bb80f2a39f371c76591c515b147361c2918c9bd7084410b8acd1bd62b2a860c0db237e2b3c13782771b7a2b4c1c390c1046a2b7a8e4d1c901e6026c8e5d1c715ad472676591c786f20ddc68f51c580ba019c1ba8313070e2b7c03b822f1596060c8e1c19d2383194401551bf856e2b126e3c0dd1b8d46f601180111b9a2b426e2c131026a2b0406f8dc4a3772b6406f8dc6a37309cc56451b7873a16a28dad19d158a0c348bf51a182fe08441cb8ad5234245d28d9cac101be2b628d0d19d23421a246b7819ca2d34674566808d001e00943098d7922d22b241088fa2a2d34674566808d001e009430d86690c261a041ba86e909fa46c456f839d072e2b6c56a803d1ee20fe420183fb15822b6406e80cd210a09cc5618acf027a45a28d8cacd011a08548c085b91df608e40fa8acaa35f034c56051ada2f62b128d4c1b9035d43061c290c115b5343e6878df1159a46a456481c12357025c01951a9842a0e1c28281a30cb6469e34582f6a3433dc4687c3f923420ffc68751a5810e00928d1c5f51a1d4686560814901b6033a8cfc08d0b7e0ed28cec30f06162a14687cd0f15b1466e0de8032a2f33f4414891279af62b0a7b0c2bb159a3d8456180391a413d861138e1315960a4435f4e1380763d82371c131027204d456d9179158116de0d18d211af20004893417d843e14141c3858503360bac709809b15ba14bc02c817d062200c456c8d0f01be2b145608089026a34820bece1315ba16dc0448ac502fa199e2fa8ad88b6f384c56e85b7043e0e1c282919b0dc6164c2ad90e705462b3c333860aa33714141c391999b220bc28cbc6d515ba46545428d07012e45d28cac08d043e464e1878fb8a3230b0456841ed811204e40f6518f8136344a860c37921822b5a519c36515a11b062ae918a8ccf16dc2808211003a00240028183159608b40f581f103e60a4411c8ac30cce364430b8eb9004a2b4c5428a3315b60e2409f86c0946708b41cc815921823b1456b809706fa28cc0998ac49adb0e1c1c18d1fa3162b4a0f6c5b70a020844360803b007200245658ac31a3e067c148822d03e6196c0f686750ab6164a360c211003a35b4317866303061b040f98acb0b263abc69a855b051e349a241c483076946361638ad2a3170b1c56a4027807a0ddc01351899c0a2b028c3c23523070ad456750e58cb2)) (q (ReplayFast.packedGroup 6 0x564561847715b6117c4f447ad8e0a2b4c09887ad058e0afc56a8ad1007a00446eb47ad805e2b2410e8acf1ae64792382c02f15921c145608155159e08740348ad702922b1404587ad150a0c3c1bc8f3d0a0a2b7c0348ad70e0a2b040a48ac50116053c5618039026200bc564801d02aa2b3c10e815715b61eb4542830f093e16bc039807109fa16aa3d6c70515821eb406f90ea95130c0c17747ad80d22b5c3828ac102922b140ab8adb095a2b64266830b07f61eb40638a008e0b01a456b8379005e2b240988705158a022c544840315b605640a98acf15863b0c10e80391afd2a260348ad70e0a2b1404583791c3a2b3c0a88ac30e7e00bc5648211159a3874567806915ae1c14562837901162a24542802f159234247b08ac69c3b01a456b8705158a0de40458a8920e51c160348ad706f200bc5648097028e05340a58a8515862b6c567808708061c12034d1271c3a2b340348a85005e2b247d18ac102aa2b3c7cb8d09158d3e8e7d18069150a025c03580bb01da00c27d1d1271c3a2b340348a85005e2b24039806b1a122b1c0bf819d03423e8c10f84fd15a62b7c18085cd1bfa0f22893c069150a025c56286571a2e449c5608d7b158605448eb512782aa2b3c0349073a30e2a1270ec0690c7345fc5424069a24e2b3c0aa815115822b0c0348d171af501a631c8add224e2b3c0ac8adb02a2052c562808320e62b4c8f78ac3007200bc564801d026218646e78ac71c3a01a28f7c381231538760178ac900e2085c1088e1ca0e7449c5678151158600e40a58ac50106056456d815515823b0c31c8add005e2b240988071070a100c7ba80c320e6345c56682170c322b2c6e78dcb158d449e8938ac1029246fa893c02f1592087409891ef224e2b140418658a3df18ec6b7802f159218e456e813100e214cc7cb8d6b010a2b1c70ecacb159a372e0fd8dca8c7300bc5648e1d01062b140a4814702962b045618acf224e18e468b80050c3247ca8f6c5cd079138768f7802f159204c48f68ad30a060c54873821d159e38746b9cd73005547b61638ad523da2b6c8f791f11b17362c75b51f1807a00bc56486130c2e18cc77291e5159d47be02e91ed1a3f2b6c1c283811a3d47b60178ac90262055c0ac91e9958214cc56750a981120214737cac5012e2a1270ec13102aa05440ac8ac11d86387456d402f805e42a454291ed036e06ec5668add010a47a43098e6f23e200aa8f4c02f23da06dc8f48acca3db42a4542802f158e003c8f68acd037e2b748f986130c6647948f751f380520c848f8c3150d822b428f7cacf0c6646fc893c149028e449a8f6d0a9150a003c04280230c2647a6319918323cb05540a89127a24e2b028f0c0972359474e1808ad2a15300bc04b91d3158900be0178149158a343e0aa91d6805f42a401742198a3606ba017cac104322b140a58acf029a2b6c0178d0e843308640178ade84332a1404181311ada47940008003001e35fc56382150436086456691e115954796041813123ca479e01180071df1479600c8131010637046b48ac30442054456751a78c7a1a2c17a50a980d600ca02dc0c1234e18f2017c071035e145c56e90a915a601ac02d802f150a0c543ad519b9a32030202dcadd00e206b40628ac123ca100c56d8159029a2b1402d919b22f5479603881ad018a2b0456e81af09fa04c4060863d0d164744542831505e52db620182f48433016c56e8a85010601c48f48f2f1dde2b4c27e851715be0e1c7338ad109e2429a02dc05b15be2a14041813104322b1c0078dc100462b0c30981530c662b6c06083f908062db4569421980b62b7c5428083159e47945698315043200ac56d861302a618cc8934e4385722b3a02dca850106016c56181531c862b3a8f2cacf0a4e3bdc8f34219810604c40358071062a100c1c2862b15120884109821915ae2b7c5668acb0b9a06dc126c1fb0499016e02d91ed15a60e1c8f251ed80b647948f5c383231547a65678daf23cf0ae456651e5814e00e48f1c1311afd016e542805b0436088410a8acb159e2b340aa815115822b0c8f08ac7001e37028f0cdaf054e3b5a241c21f06ea0e641c6839315b62b5c56a8327010e120c013418984362b7c1078acd03120aa28efc06700b608340508de71bf60e445698adf09fe466c8bb8a84a3bb0c542818e64a3b72b148ecc27323af0adc567435786f2003c19391a50c3a1a843098681010e0d5c56f85b509fe0ed47648ddd15aa0e5423f8ada86af0de40078327234a18743508087072e2b542dd83570761169e0e081bf0376145c5428acd158e169c56991d700e645a48ba51d7846616aa7d2c2711b99169e007851707420afc2d38ad10ab60c6c8d286130cba19e475d8acb1f4a2b541ad8377066d47562da85b915ba06fc56645a784660e6c2d351d1a3a245fe04b91749ec3025c5628f610a0645fa7b0c17f012e2b1404581350342195c68b80c11ec20aec201821f159a2b6c56f80991a253e8e0bf8f351f46068456f820d04220e448c88acca3a706f48bd51d1959a466e04c919aa2fb025c8be8ac4a347365400380bca30f025c8df4e158982128a687c5f915bd1b0615f8ad281b7461c03b4097a346025c56986c11a1d025e04b80db1592070401940db81b6343e5678e1523551b066878adf23a22b248d581c703922b1c56686c10722) (ReplayFast.packedGroup 6 0x27456282a91af62b2c56182b71df62b3c1208eae9c8700bc1fc83ff238e2b026f7d0a90c2e00aa6e5cac1028243926d1c61d0d42184c33c8377057e2b4476780111c3237bc19b85af216a2b7a5b8c4d709f11a4628a82bf0aa20b2c27c40db8d22036c1d089ef9d9646b206dcacd072200bc06d46f1a3122a12348c02f01f519fe13991728ccf00bc1fc83fb019e037456c4657a1522b345478ad7005e008427186571bee2b6a32bcac121522b345478ad7005e00842718dfb15a619fc18a86870d16345c30e8f75000600a2271ca8521522b34114822504462b7c5648acb0a02366432d868b09c62a148548acd04522b7c1138acf01062b1432b869101ba199a348c02f22e2033a32bcac121522b341128ac904522b7c2808223159636646bc86130cae345c1138acf1cae000c79680288c77020c5628a8f15ae00bc31d86668cff00bc03c8a8f15ae42a4566867f15be37ec271c2b315a51046112841115a606bc27e802f061200442718adf1b460bc4345861d0051138e27e802f0a2e2b7427180fb15ad138e547837922ed104611281ad04da06bc2f78dbc8677197411884111596157419d8ad30a363cbc5638ebb02fa2b32208c633070616141988411159a06fc1158efb04e639b48bc8ac0882308c401e8237215210447778cf504e6372c56086cd02762b0c1058eae882308c4340803d005e13f428d8ad3003e0bdc36682f107f2471c5608703026a2b6c562919d1cee2b5a19dc231053a007c33c86810cba0e0c01e833b0aba10448548ebb0d9a2b1c77781bb1ace13f413982f7158204ec4f74411870619e42ae83370d222b3420884fd0af6164a208c1bf0dd90f060858ac285670c5475c40fb814219fa02ec02f00ba08a46fb405d958a2b347218ac5150a3d845648375005e3d0405d83c109463e8402e846b15aa0dfc569841115b203ac27187be80bb00bc1ba84a307f23d0402e8ec3158603ec14286f10566345c13682750c3246f21e0ca85017600bc25c83c115b203ac71785270a4a145c5698b7106fe0ffc3d58ad5059a10b27b0c05d00ca019c32c40fb80ca0dd42518fa107f2117407d86f09e8308cc3778ac89e6b0e7425e4eeb89fa0bda740c5051d020bda772c38d15ad3b061488aca9ceb0094002819c8a533b2c05091ac8a43148429485ea9cdf0a4456140bf817e34647b84e37861e46d45424e279cea2b0266ec51f19b9387610f8adf005e0e446f5449f8272127a241c501043e067c32d86a10905372e00d801d23722b026d1c37d070e2b5c6fd8ad29b3f08cc0078a8f005e06fc56e83271b4600946f38613048e1a046cf85aa9b8f0adc04e8ac49b470e6c1ab8ad29b3f13f429391ca9ae7007401d8a8f1ad6195477290c115b604dc0a08ac51582371c70f8ad89a1f088c6e549eb951e0e8456a835b06ee0eba4f4c39b005e08a47734705959205fc5698f350cb61a2c38289e915b60fec20191b293d32b24569817f1e6a195c68b8655070e087c00e8097158a022456b8a8f0f5a2b6406f8dc523462b023d6ca8f15922b4c0bf8f350cb61a8404b8ac522ca16e42da8acd1be22b72382c3871dd519fe1148da28c7703746cf420388d24452092c21b024905f60df81ae81130e3c04d817d15b212e41e480890ba64782044c097158a022431d8acc81132b740348ad304062b7c27f8387071e026c0178077041a05f456c84b9012e2b146e2808909460fe420a8ac11e820bda101c38f013600bc03b817d15b212e404b8ac51b8a01a45698233045e2b2456584a30a0636641fc841523922b020bec38f00d22b4c04b8ac522fa2b74188867f159a05f48c78e4282fb026c0198add15a62b7c27f8acd013600bc03b817d217e06e40d38acb04062b1c0fa88cc82fb2b4c56f8acd159205f40e6467f812e2b1431dce3723ad09be7a082ee80d301a48be8adc80d30b1c56a82bf15a20e6404b8ac5005e01a456b836d06b62a3c1bb83190f4e09bc7598dc509fa18ec04c8de71dce189c564820d1c262b2a31dcad70a6e2b342df82b513e6216c56785d7005a344a137cad706322a3c04b8ac515b212bc4f583af0d3a19fc7c48ac71a122b342df860313e501a61648097158a00bc0348ac11c4e10840698ec1056e09bc5674069857e0b1c034809b0062025c05d80ec80d30dc485e402f8f5a2a1404b8ac5005e2b6c0ac91d6805f1eb45428097158a00bc6878ac0805f01a456b837b0f5a2a1404b8ac5151e1c14569802f159201cc31d8151159e087470e84fd06020b1c1fc8ad5007a361a31dc02f15921eb454289e904222b346848ac702fe2b0c0348ad7012e2b14256837b0e0a2b4c09880731af618ec31e8d6f0d86068427e8301058e0fe456a845f091527a656180391d8601a456b837b151e478a3d6c7ad00d22b5c3828ad306363ada3d6c06915ae1eb41bd8adb02b22b3c0a691be8f5b01a456b8a8f13d235cc56287ad150a39bc567815515820544561802f159235ec31d82bb1ade2b34684912b158d39be6b991be9c3b00bc564806915ae2a3c70e8131043a348270ec70515a600f48c547ad80d22b5c54787ac9ae701a456b8a8f005e2b2409880970292052c8f48a84951f021c0458e6e93d313f43d68a85012e2b143828ad300d22b5c0178ac900e601ac18082c7057e0b241fc8ad506da00c401e8ecf018e2b045478acf02a2))) (q (q (ReplayFast.packedGroup 6 0x182c85c8183158e343c565424d803a2a1418983c9098e2b620fac03d004e05fc06d8adf043e2b4c1c38add0ba600a404b801d150a3cf418983c915b216442638adb158a04e4690417f805205fc1268aca82ff05fc56a8ad315ae00a401781f51bce2b220fac097003a2a146ee86891ade36620bfcad703ea05fa126c02f0c4d05fe014802f1bce2b24569809702fe2b7c1268fcb159509361bc801d150a0c3c54782171e790836111824c83eb00a40178de715922b5c569802715ba171c0bf8ade8343088c7a2417f843e00745428a8f232500a65698097004e00a403a81a115b900a603a8add003a2a1401781c5037e2b1c564800f00522b7c79b865b1af21a2c3098f8b158a04fc56b8df707162b6c56a87031dda199c560413f861e4692014c01d150a036c56b8a8f061e00a204bc02715ba00745428097159204fc0e28ac7001e05fc569850515be036c72d8ad703e60c3c8d281878c2a193c0c3417f804e2b740bf8ad71db20afc163837082ff0074542802715ba04fc0e28ac7001e05fc1ba839307362b5456f8eb7037b0e8418d835b1c3246942c386130cf20cda0bfc01d150a009c56e813f038a2b1c0078097159200bc15f8ad1063646943098d791f2e2b3c1138076827f025c564802715ba04fc56f850515a60b1c0bf8ad71db20afc1b8417f804e2b740bf822303431744128417f951e009c56e813f15be025c564850515a613f41638ad5003a2a145658eb70aba0e841c1801106360d6c798915f09c2154a09fc5c70341025e27e80270c7e2b72013c01d150a00bc01384fd012e2b241548ef7158e04fc56984ff15be03ec0bf413f844a00745428d9f1dc9025e013802f0a02140c56f8ad304523802014d12b001e1942013c09715be14dc00e8a85005e04fc0148ac90a5e009c31380771596138c6cc8d790c26362a014c13f012e2b7c29b801d150a00bc6f3837505f62b4c8a68315037a2b5c1c5838f23be2b5456d82b30d1618740fa8daf158e003c01441f5803a2a1401e831509ca374c33f8656837b00745428315151e07d45638daf0bde37345688d0700221a2c30e91a4827f0074542802f027e2b2415482251dee2b1c0de81f515a637ec6cf8ad683eb0074542800f15f62b541c5817f86ae2b5a09fc09715be0074542802f043e009c31380771596138c6cc8d790c2604fc569838703d904fe00e8d8b1509009e10f801d150a00bc03a8375037a07b45698dfb07320e4c56b8adb15aa16d41938027090604fc0a2818315862b3c56582911dae05fc56341ed862a3cf20dec01d150a18ec32b4097803a2a1401780fb04522b5c03b8a8f06ea0e6c1cb8ad315aa37743448d6f037a2bec0078ac71dee025c56441bd805e03ec56b801d150a0e5c56a839b15a63774345861d0d1235bc1ce8adb06ea0c9c547809715921494012801d150a000c008800f15a22b1c6d78dcd04e2389a04bc01d23ba2a12034d1c7159d007600e8ad322fa2b7404b8ac523a22b24281806900f2026404d8acd15ae38dc1088379061a12b47a590e6834308a4128401d803a2b7c4f491e0811301b40d7405983ea08e200ec05915ae0074682405980b22b4c8be8add0daa2b3404c806880b301640378069803a00ca02cc02f00b22b248bf8acd0132379a02cc06915b645cc1c4917d15ba025c562802f03da2b341138ee6803b00bc8bf8acd003a2a3c56b80fb15be01646fd8227159e17e40448ada80b345fc566802f012e2b1402c8ee7044e475a02ccad322fe2b340e18ac7037a2b24017917d15ba00745478ad701f62b7c2808f370cb61a2c1c5838f15aa2b6c776870307f22b0438280ce803b45fc56681c3158e06f4564817f013245f456e802f041a3b9c1ba801d1c3a087c10e8ad715be2b3c4f48fff15a60c3417886891ade068200ed17d15ba00bc8bf8acd041a3b9c1ba81bd1592025c562801d15be03ec4f4839d15ae2b4c56d830d0a0604e4873401da2fa2b74017917f159a08347738375037a2b2400e81c3158e025c56285011e6e195402c8d9502722b6c1c78dc507322b5c3d68ad880b32b7456485010b0a00f402c8ad5072614ba106d17f159a06f4564917d15ba025c562820d0452089c1118adf159e2b2c28081371ada384a71bc379061a140c8cf91990d3909be1bc830b04dd12b604b8ac5095a12bc8dd8ada84df04d41ff826e9a0f0de418182f08c732b4c5648d07158e3acc56f91950c71341e108801f151e0dd4037919715be0e5c1ce8ad515b600f471b8ebb21ce18bc36685031ade184c56e8e751a0e2a1275dc13902862b1456080970cce2a146f68f709d67084411b839715aa0e7456d8e37007a2a3c1ba802f23422a1400791691bae04e45624e77959a0e4c56a839915b60e6c56f81b509ca18e472bc3271cad13960a1814509c9395e00c803d042a0dd43358da3857e3b3a6cfcef7158e003c154839b07262b7c56a8d9f15ba0c9c2da8e191d6d367e0df82188e130e641548acd057e2b4400882c715aa3acc56c832507322a3c0128e190b722b7c1198da2855300bc0be8de68367128c56d417d9dee2b1c007809d158a028456b802100f205f40d98cf5037e367c565802315ba2b7c154861d064e475456086a10e1218ce7298ada82fb01b4319817d15b918ce04e8ac50c664764560463380f2028456b83271dee2b1c01586130c66) (ReplayFast.packedGroup 6 0x17c56e8ecb0c263cfc562402980462b4c01780d3019e41ac0018079003a2a140508ad7061e009c5678273159200ac3098d791cca000c037806d0a0a464456f40279b8e000a011c02f01a6033c8358003003a2a14011820d057e009c05183352315009e01780d3000601e4037801d150a02847d58acd1bd6084c0348ac8804700bc0678003003a008c76580f2804700bc0678003003a008c0138acc804700745428ad9064a0e8401780cf000601e40378237014605cc015861d0d42008c15f8ad1058e27aa013c09d01e5008e25481b280070074542802f004e00a4569802315ae0934001839907362b6c56f813902862b145608059041a2b6419284a90a250166126802915a6000c1cc8adb028603e4560400380462b5c02c802915a6009c0018ac904220074542802f01b6184c6bc8d6b033a068c5658005058e0afc03b8ad515a208bc0de8ade81b7008c56b802915a6007406d8a8481f3008c56b805900522b4c01390a9003a2a1420c842115b22b6c19284a9058e37bc56a869d1b460eba06dceb7017f004418d91a48047036c0148ad3003a2a1401390a9057e2b4400880bf0d2a185c01140bf80522b4c1c680f909fa2f3c05f8ad515be00bc12681451d8a2b2c2ae8059066e0d4c710828515b604e40fa4285884213047a641df826a2b1207cc0bf15aa2b7c0148ad3071a00bc12681451d8a2b2c2ae80031592060c02c802704223664329865b1b361a4c33a81df0b260a142d783c706a60ce422e80f90781093601380031592084485480bf15aa00f400e8a85003201640148ad3057e2b440088d68828b2b3c1c6802f0282051409b8ac115b62b142108e14817f00a48c6405980522b4c02c91eb15bd016605f8adb004e000c56482112152007454280591b96344c56740bf804e000c56482112152007454280591b962b3c017837b07120e0456b8adf15aa08d46c4406586ee462a02cc02915a600bc0328059019d01960148ad3005e41ac06980598842347a014c02f0052019402c80bf07f2033c83580d282ff0b0456a402980062b240148ad7027e007454280270422068c32d868b02fe42a479e831315b200bc37182f7158a0fe41068ac102862b6c1c784bc841b0374067417f80062b240148ad7027e009c108801d150a42a42db413f8a0a025a05fc13f06fe0e1456a80bf15b504fe0148ad7004e000c564821121523a0404b40bf80522b5c1c7801d150a02fc184859114660f1205fc02915ae009c0018ac90422007454290a91f72025e06d8ade80b3009c0018ac9003a1bc2014c2eb004e000c564801d150a00bc8ca863915be00a439e8aca8053000c5648183003a2a14187802700062b2410890a92385000e0018231159e0ad40134003805e000c56b8d8915aa01640148ad280b3000c56b802f1bf100a60018ad7005e00a46fa8ada8053000c56b8027003a2a140178029062a0c4c56e80db15b22b7c02c84e50272050c5628ac101ba033202cc21506fe00f4854801d150a00640178d951b22016438182f7158219fc8d74059842a42a400e8a85003239fc30984fd1dde373c563402986fe00f40018ad7004e42a400e8a8500522b7406d8adf042a01646e98dd709fa003c7778ac680b300745428145159e0cec309802a8053009c854801d150a00bc03b839115be37b41594003804e08dc00e8a85005e00a456e832700ee016473b8ad30daa2b7c1ce8397036a2b6c56a84e500062b04041c2732305000e20180bf1ee2000c345861d027d016600e8a8515ba0c9c01385bf074208dc017805915a6149c1cc839305fe2b7c2eb8adb15aa21ac0d480d302fe395a02cc4fd003a2a14193802721521b5456f839715aa37b46ee4029804e08dc00e8a8500522b4c02c84fd0a2e2b7c8c082150b72020c854801d150a04fc008800f0dd22b44563868909e219a40ca81f30471020e00e8a850c261a043744059835e00a45698027046e3bbc563801d150a003c09f861b0cd246c456f90a90b4e16bc02c80831595016610780588107009c11b801d150a00bc85f917b22d22b12014c0272152007454280190a363cbc3848ac715b6003c1bd802915be08540da84e5058e2b5401e8d68805300bc7004027803a2a14566802715ba00a40418ad7012e2b24112851b1b3d05fe0a18ac0812f020c56b8acd012e0074542802f02fe2b1c1068acb1b32194c6bc8d9b0c26093403b8229044e2b7c567837d1ae509360c1824d159a00a403a839307362b5456f8dc902490836126808315ae2b34014802715ba0074542802f0c4e08347c883930b5e2b4456a8011063638620bfc08315ae2b340148097005e05fa126c08315ae2b340148097004e2b7401781c5037e2b1c564817f82fe184c6bc8de31e6e2b2c56f839b0c4d05fe00e8a85151e373a041cacd0052025c0138add003a2a1401780db0ba60e3456f862707922b2c10d80831592060c0bf81c5033e2b1c6bc800f0c263e2c0fac4cb158905fe017802715ba00a41c680831592189c56581830ba6036c56f8097049607cc6cc86531b3604948c54083837e089410c4029804e2b740bf85d300522b240df90ec8053009c56e817f0ba600a4569801d150a020c56a81f515a20c24569802715ba05fc06d82a915bd07d61b283c681072b4c013817f01b62b7c56e85d30052007454281f501062b1412682a9870e)) (q (ReplayFast.packedGroup 6 0x11ba19ccf07174d0cd624984cd071a10a218ac43f05da1bec6af42ef815e0f6c1f842b39f1a3822154c09100a50a162f681a91ac203242f48662849b160c2bf88f684730b042b64009801215142a1853f1501085e248881683df07a40f7822f1f0d083627f840483eb35044b441eda1fe4274163856483bf031412f900683b7166471a41bd89ba0bf429541b384b632d20d1ca5d08fe29ca0cfc8ff14e9067612f810a831317842f4827e83030bb4286417f95762afc2fc8a9c82fb36dc18d8aae828b0b142b3413f8a9e330a07cc3d72219036e22587248187097c04b40bf8bde178c05f87330f3902fe2f78912813b412c074409788ca412484a89f681070564251406983ca15b2032c2e11e29017e1a3856c80bb0f6c816405986d60dc4017c09500a100a60a381e90c8e353a013c5e70bbe09f2012c18d2199008e22f8df2803b08a42e6824e80330d9c2474009942e2842001c5a30b560e5c2b64001803a008c000800300122b340518215012d00260128ac9000200245608003003a2a140be8027159e00a4565818904362b1c56f8daf036e149413680188053009c567802515920024560801d150a008c001807900522b0c6e0800f158e06dc0fd90c280533b8472c8eae804b008c000821d042e2b3c5658025158604bc770402580122b0400082171596000c70e8ad704222b3400e8a8500f235ec6e08d170022003c30c8ad1158e00ac7c8832715b9008e0008003013a2b341098acf041e2b2c10a8adf04222b24033806300122b0400e8a8500462b4c0128613239e0fe4721840315b23cd456d40258052000a011c00104262b3c1078acb042a2b7c1088ac921f233f2000c00100462b4c0128ac900ca00245608003003a2a1456b8ecb01422b143778acc804b000c012852915ad00960118ad3003a2a141bd837d15b62b7c2938708804700245608003003a0de41c3838515ae3b2c56f805d15b500666e6841115a1001603681ac80030024560801903be006403486130d020024560814315b600940028ac90002008c017826d04ea016456980031d960024560806d003a2a146e68ad10636341c79c84fd05de2b640d783f923023cd456f405980063b2c0048ac102862b6c09d8ac3003a2a14384841b0a4100be0018ecb003201a430d86d70cd2184c32e8009158204ec5618025000a2b240008023159a01e4036801d150a00bc6d28acb00b22b1c6b381b5037613f456e85bf064e151c2c0823880b306040ed401980020024560800300f2007454280190c0d00060048ac1000601e400e8a8500be00048f34005804a0024560800300da00bc02c800502762b0c03486131af20abc6b58ec080d3000c0048ac1026a2b14014cecb00f200745428e6300562b448ce86c0800b00a456680091582000c03c806f003a2a1400c86cd1b2a35a406186130caa00141fc802b033e0bb427e91d280b30024560800300f20074542805f0cb100a60048ac1000601e400e8a85013a2b1409a8658804700245608003013a2b1409a80a115ae01e400e8a8500321b346b486130022008c0154025959e00a40128ad1007a05fa012c029000e00040048ac10282000c03c801d150a016456680a115ae0c6c77c802480b300a400380091582050400180591d963c9202cc00915823d2400e8a850c2602fa014c0091582050400e8a85004e1824566402395a20c3c3604009827e01646bc80030052028456b802300f201bc036801d150a01a42f88083159203e41208d6b01b62b2c12f8009043e2b7c69b85eb238a107c569400981062b2402c8d7900d235ac56580030052036c01185f1027e02745628079003a2a1400c819d00121b347d781331cdd04fe0018d1b005103e603480db004603246a7875481b7020c56480591af235ac565800300523b5c5638f9720d22b3a041c069000600a404e91da80d301a40418ac880d300bc066800300520274011801d00d2016434080030052027456280a115ae008c1fc8079003a2a1418783791dd23dc417a8adf15aa13f42818add22022b2c10b862b027218ca041c02f019a00a400e8a851b5e2b1c0078003003a2a14014817d09fa028456b809d00460fe4764806981e6106456940598c26000c01480a115ae008c03c801d150a387c56c841915a60c3c0154029804600a4569841915b200745428069064a016456b4069804600a4569842115b6106456c801d150a2b3400180791bde1a7402c8ad706f612a41d782bf1d9e462a02ccacd0006027c8ba402980522b2401183f900b2184c3408069010604fc179408380460fe402c86130d0201a456b837905dd01a602c861300522b2401183f9003a2a14187831315ae2b6409f841500d22b6a02cc01d150a000c03c802b061e27ba014cacd005200bc04180cc8053008c001806d019200a456982fd036900a601180c9000601e4036801d150a00a43098dcf158e06b40dd91cd005500a6340802301920fe4014805915b501a61c2868105ed01661c28681000601b477581b48053008c1fc800300da00747298ecb233a06d41bc84fd05e9008e01780d300522b3401180831591008e014802315a600bc06980cf000601e4037801d150a016409f8ad701460c3c0b9802b0c26128c24e405980522b34108801d150a008c569802f01a6033c835800300f2399c79e81a30b6e07b4568830f1af2) (ReplayFast.packedGroup 6 0x2f203ecc7517ee2f6458984af00f91a0621c8443110919fe2f784dd0a5519e61378c7a8ceb19d41ff82b918e519d65cf83ff192919c65c98e7116290ed61be85b9076919ae1c391a68cd3459c333c3ff234d198e26b85b30821197e0c690cd09ae1ff232ec02d014705cc051465b887e1f3232bccf5039519560c68af08ca712ec037806b0826128a09ec13d027604d40a08bcc827b194c099813d16f5194e5ba8b728ca30794103464f831609aa323c4390f8902260e0851b011200ca258c4b11cf2393a320c48512bd18fe01f8e908c77111422188c8800b0014019442b87ba10aa31ccd4f1aaa0aaa319c4df069e15ba318c37d0cd518ae25e81088c53065c829822a8c4f178c2f3852c8c3b01441b7461b8b0215fc46e4615886e34ac346832a8c2744342f2811a8c1f11f42ff45878b0e1bda305c8030afe2012304c4791a990d5e14f83568c0f0f941698b708bf311f41ab45d38582159a2e8c49522d5171e5a08b3f05722cf22e0c5710aea25322ddc571007516de0f1856a8b6b2484222891c8b4f17c42d345b38b4239b21abc0f706ad169e2168593831208c40b14591853e1ffa2c6c07b168d161e3528e5c8acb15e44a6455d90e215e443b455392e205843fb4547938615cc4e345298476144e12080768a171d3c3e84505831a3fea281c5e70bc63f44338852c8a03337c6718b3515760d6437344ff88fe410223dc3d308f617dc517840489cb05e4074407d826601f2271c4370d55134e1c28b6c84df022c13744c781164592260c30d22a912f61a191428967138453c44638142118a258c379151106f62f681bc892307fc0ca401d81420072241c0d71b611206225910888770e5c7e5414f829e042a04ac095224910d62f88f3288370e5484b438187ba1d8a1bac5f120b10a862a18ef0851727fc23f8a0884b3159c2b6839b0e7901f603e914a843f0a444ec41d9843e10d20bec3071d71058e2f08fa882bf057c6db831306160c14552415f82be058c18f83171559058e65583251545057e0be8cac81b7177c2f38dbc818702bc06d403b854225d4061803b08fe07644b1403b82be17d401d82a112ea058c4b184b30d8a33e426385fe82c700ec15089750966058c39586c482c70fe401d82a112ea12cc36486c50df233e448c84d30701057e150897502c6258c21e847f02bd095e37b83d11eed058e150897502c6030c0af81d988fa25b4818891882c7030c1508975088625643c68af71231057e01d82a11d2a25d201dc78d04b20a2c1ba803b09621c1a01dc25905160dd42fb86f70cde030c150897503b225ec0b087fb02be058c390848108fa25b41ee8ed108e2160449480f5053e424c69c8d6504ae086c01d437583b2400a145c96312760a844ba847f03b225ec12c854305130adc38341d9854225d40b087fb03b2011c4c14259854225d40b087fb0f1a10f422188f912c507662d782a10c09045e0548116818711e41508975083610ec48c82a112ea12f42ff870f0d9612cc20d82a112ea0fe424d84bd0bfe1c3c36580c3125235343fd870b0cde05743c681d904aa424c07a8129015202b439d895883b30a8420d83f9093612f42ff870d0d621c3c36580c31aa6138c37c84c1054225d40af81630576106c1fc849b092212f42ff870f0d96030c4948d530e1a1ac4385866f0e4603d40a9828b0512128c2ed825906ea0e742038d7f04360764634848311611306150849b08ea0e54251815704fe17bc26044e3879a3f840c440c3854225d46a687fb07c2030a25ec29d056e0a7c48c8929097a1b2437c84d3907a4074260c97f1abe24ea25ec2a1096625d2248c3f9054225d44c184c1107a246425e86f519f2369c8058381053a1242260c2a112ea10ee21d893a88cb1a2c683441b854225d4743878d0982258c20d88b10b0225ec23284b189c62462232c2a112ea17fc38786cb1a9a119220dc96309821e3441e84d3054225d4121891909c61c1c25883a10bae0e7420d900289c70a7414f86ad04be24a2269c963127614dc1508975088e1c1c263c29d12320a7c2f889290f1a097c32044c193060a844ba8d631275122e05680f287470b1c1b542a18c06260c150857b12950a86263883d0c063f144c1857d116200944bf85bb0b660d4c25387210e4624ec26983a3075a25642228f4f203233ec37b86fd053a0a8c48c829f05421a9435b86d3125218a4318825f0d261b0c14b80f50982122c19b8466898300944bf8d2905da0b4c26044c789c6131c4ac44e3907a134e3018db31276260c2be88b11f8a00940c6897f0236162c2f284cf221a0c542248962898f180c6d9893b130615f44588fc5088a3d3c37e86f50c1e33e441e802512fe162c7ee82b50b811306012818d12fe13e42678f6e897b3d3c49d44ad939e3a0a24ec44d0851124680e897e8907090c41e4465808e1fea0bec17d19950e4e1c98cf505290cce1a1833288c70e448f6445d8bda10b221ac3870a0a35d2210c4d30b1a142220fc4db03e1106e0c690111d1a37fc7f544158a9e443a208c56d0ace08bc2d543c1878210fc3de43c18f5210e43d5403b8076197a1ccc27f0dda0a021c9c231036905460a882b0871f0a7423c8c78871b06547234389886a1d121c0c96312520dee14f8da686cf137c2b6435b9dea142a1abc5ff0e1619bc35b846305110cee082810902a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45668382df0d061384310819503e6393a053c0a701ca32245fd8b1718de04d401b83030da9029e85384e1014e000457c8b1108ca1bca053c379006e0b7c5fa8b5b026a458a031c1b9006601b48d48035000a19fc27e809b1a1246ac6ed80a700c6084c5bc8ae317262e5407290a7167613c408a8b8f1c4a39e46834213837200cc03691a9006a001433f80a700c613f404d8ddb0426039485384e109e208545e18aed175a0b7e1b080150606341c33d82de842b06e40198063013646ac10a82bb170108560538387037200cc03691a9006a001433f821301ca429c2788e8300c646ac2dc82150d8624f41818b7d056e2e6a10ac1b9006601b48d48035000a19fc07290a709e23a0c02d80a700c6007c28885ef013601e46ed826d222a1aac38083cd07b611442538373059a0ce44f98a2314621cc41d98a2b06063dfc2438f088427018c0dc91ab05762e0a053cd09037200d40538b9101be31d2053c1b92356018c15d8b7e80c706e401a8d09235643ec06f827880b706e4019806d235200d4002867f0a2234248d58ddb00b612c406081f300c6029c32690fb01be325c1098c74814f019c10a8b2719ae309473880e516d5019e63a8bf71626039434440639a12016c25881b9006601b48d48035000a19fc28880c10bde026c037806b2356376c219863501761b5c031819104363f441788625069e129426680670442085462f406799a20ff466d4063886602ec36b84b103e6019c031867f0a2217bc27e81970c52096c6ad86930d56041c252845f19a232cc18b80a688bf10cc26682150dc62f646388c6b18ee0c5c22f828a8c9b2edc10a8b908c6b342402d84b1037200cc03691a9000a19fc28880c10bde026c037806b2356376c10d82f10c4a083c1388bb704422e72107c433041d18960dc8005006601b48d485ef04da1bc210dc43300de01ac12f820f8d5617ac380866680b706e4019806d2352001433f851100b6086c0608705041d163e0838296841f34240dc80350c6a1c0c06f820e843706e4019806d235200d4002867f0a2217bc02d8fc104b61aac6ad918509e2026c0358d092356376c08380c10e0a163c10d821517aa2c2c6278bef189604446ea8e248b1f083c0728d54841f32241078c5c818306e401980051f82096c8c2806d235217bc69986f11d49016e0338063037200cc03691a9006a001433f84fd013634248d58ddb03e61894060858f00b6193415d8c3501ca429c5a884f1014a306c05e846588ca18f2326cce7185e2ccc0728e7116dd163e6418c010e120c2c33440c18c4a06e4019806d2352001433f872100c617bc27e809b1a1208542c783ff01820c2c1828c6d09e218a22c7c2150c4a06e4019806d235200d4002867f0e4207cc28885ef013601bc0358d092356376c326826d222a1aac380858f0de20b0c178836d05221294011458f837200cc03691a9006a001433f85110bde445413680e504ce0b342b3858f1079193610a8221161e2fcc6318e7101ca2d62312c1b9006a07cc0318d090c4a088410a864d0e4643ec06f8c628e4706e4019806d235200d4002867f0a2217bc68491ab1bb62e545c68b7915c60394136911516761c041ed8013022a1144253864a8c9b189410a8221037200cc03691a9000a19fc39081f300ce14442f784fd013634248d58ddb08661c8c5c68b930c9a09b488a830b0de20b0c178833905220202391c2150442018c0dc80350066026c68491ab1bb643ec06b8b0f18c22fcc5ac84af002604543254625837234248d586251732300487d82b718d118960dc803503e6019c8d582130e4a189487d82bb181d189639181b9006601b48d480050cfe14442f784fd013601e48d58ddb17862bb45d1830b04da445437882c317760ce43128e6b17591c9606f82bb170d1c8e5e490fb194d1c860f981b9006a34248d58ddb0e0a1c8431a870301be30d415d8c888e431c8410d821517de2c2c6288e7101ca2d4a390c709041e31745868bf101ca39c45ab470999122c6c60080e51ce22d8a381cd090c6a1c0a382c1b9006601b48d484fd1a12016c31a86fb0e072e2c1078b988df710cc0dc803300da46a428880050bde026c037806b235600d413880c90d5617ac333c4a507b613344fa46359a12088410d8215171243ec624405b80ce018c1ff805a896312c463d821b189912c6107821518b1029e25880a71af6199c31a8cb3164e188472744b197d22f8c2588af48cd704ec88a40c18cd60302269c1430806466c2694637826a05046034039807218da378c2cd0bd51bbe6598361164d1ba660d836116110bc62b382f0827733fc355810681170df400d80390276029c3188d7f01162fda371c6e31955008e63a8c6f190a31f463f8bdb06aa008a373cd070d063644310869d1c9e435459546e3803631cc5928cc7183a08541c181351cd10bce1798cd08daf17c42168f53095317a438043fd87fa12a44af46798cf23002258c3ff09611b5600f83871b251b0e2f786c184b609fa34fcb7f056e2e72326cb9316f212bc5ca42f19fa2081a040c2f10102022c57042f18c4a0ebc34e869f1b221934178807d174a2b9c7358bae8d570f842f546a1832e13548774693859a429219ccf0706722ba41b08bb88c4b188c3128d910d420bc41d78bb3095e2dfa346c13501791a267388b5c8b7f16fc67b46678cce) (ReplayFast.packedGroup 6 0xd468491ab1bb6007c01cc30d0b7e019c5c8401f803e39c415d8b18803f0aec5cb401b8372376c684803300da46a400381930a2e10bc01a80152356006c07a8043003e039401c8b4f05762d8200fc1b9000a00cc03691a90bde001c68485170d42065c0c980152356007c6198dcd056e09b465240438066026c68491ab006a08545a682bb16bd00e6093830d15e61f7200dc1b9002a00cc834803500d634248d58ddb003500de6698ce3061a33aa00fc30d0b7e31d200dc27901ca171c0978104802b34240dc8033000e01b48d4851f0a2e161400285ef2356376c00a8193032e1a8400d83e10d563fd412a80e3058211bc23c8475040e03d40eb801f0e1617ea00fc66f051a16d200dc1b9000a00cc219803500da46a42f780070a3e01bc28b91ab002a1a847d286d7032e064c0358dcd0866097c07680e30172416c4fa4015886617bc04d825b0d561c042f583db13ea1f0c266400b81ae3552003c1b9000a00cc03691a90bde13f404d807900de01ac68491ab1bb619fc288805b0426018c21986fb0dae001c00f800b06160de400a801b00722e3c5be8ae50b7200dc263849f0d322eac8e084a5173609b435540398616341c08a8d9115c62b8434e84af0769006e5768115175900561bc830b04de0ffc26982f51b221a7400d83af002a1ba200dc433094e128c58281151dc500561da83af17ea0d8457c400b8bde13f403c800b1702304c5808c2f07fe0c1401b838709a61b5439f8c2b0c6e2f4c88a821b08d1002e21986d70bde13f403c806f00d60054005821b00360ffc8b3863d0d1600e41c382f6807332f418282f2803713f45e18aeb175200dc18286d5026e04cc5cf820316ed002e21984cd00160fec1c28a010e6a0c146c38ba8802b129c25584a300172efc6748b2f07fe0e1c01b8d86800f06e4002803300c610cc03691a90cfe1bec36b809b00de01ac8d58007183a002c25384ab09463332005c1b90066026c0038cd1235630746848c7300da46a4002867f0a22002c1c18cc70c4a0ae464a400b837200cc03691a9000a19fc03186fb0136001c5d891ab183a04d46ed8b25006e006c02d85110bde01e46848d870d9a00e43248be702ca043433a826d0cd5001e0dc803300da46a4002867f00c61bec6ed8d090bde084c02d809b00f246ac0058ae715fe2c9c5898b21003604d425790f1062e0ed434e86991b0a1b34003868c801706e4019806d235200d4002867f00c61bec68485ef0426016c8d5800b174a0c5c1b08b7f176e005401b84af008616e4318872d0c061ca2021cb9118d6035c1b08e3116b9005600581b9000a3424019806d235217bc33f8213002a429c741807d026e010c2dc8b9121f6317a03ec063037200cc03691a9000a19fc28885ef013601bc03591ab16fe09c410740438016018c0dc8ddb000a00cc03691a90bde19fc109809b026e010c5d290fb1919010e18b836106e627ca00ac063086606e40028035006601b48d485ef0cfe1444037806b2356035c36b8b7f02721a7c5da826d0d561292005c03700c606e40028d09006601b48d485ef0cfe1444109805b00f246ac00d800b184a2fdc608837d0b720c5c1b0801507623764045869b02822f443108c05008609b488a810d0275002e03181b91a12016c8d5800b057619e2005c1b91bb600cc03c800500b6342403691a90bde19fc10983b300c612bc09a80bb003600dc1be8d7f00721b34317800b0c3e192434c86611c46043403e8b6516ba0c5c1da407d83720014684803300da46a42f7867f0a22084c03e80c103e6393c15d8c6a80fb018c21981b9000a00cc03691a90bde19fc109807d0c8a02e203ec1b900c610cc019806d2352001433f85110bde34248d58ddb04b61b0c335862517ae01f45f281f70249018e0dc80351a1246ac053806301ca31d4052c2bb183d018e16f80a700c606e46ed80051a1200cc03691a90bde19fc109805b013601e48d590a71d060bc457f8b271626000409a90f10b72029438c8d7e85e30b7c053806300b606e4019806d2352001433f85110bde01e48d5803707fa2d2c61280a506fa35fc0a08143180a0bc461043fd85be029c031801b0372376c0028d09006601b48d485ef0cfe1444109805b00f204d41d98b6b16ca2d741be8361002a35c40f981f701822d521d9c135006e02947398d7f06fa1bba16fc0a700c606e4019806d235200d4002867f0a22026c68491ab1bb631cc5928ccb183a03945b48e7103e607dc0608c56814f06e4019806d2352001433f8ddb2356342404d85ef0426029c16f8b1505762c0216fc1b9006601b48d48035000a19fc8d58d0900f2026c2f7851100b6084c03180a7042a00dc16f8b4d185e02941c38d7f028618dc61582f184da1aac38087c285bf00dc0dc8033013601e468481350576320c5af838722c508560728c7f057630a2109c4f120a6065a053c06300b606e4019806d235200d4002867f09fa01e468491ab1bb6029c10982150606341c26986871a2e0b7c07282bb16050b7e29b8001014a02f40a08706842b084c0dc8ddb000a00d48d58d09006601e403691a909fa016c03180a705762bf2109c1b91bb6001401a91ab1a1200cc03c806d235213f402d8063014e0de433f85110bde00dc08a821301ca0aec5a480a51afe05040a18c03182e09b488a840d0d561f0a109c2bb1829)) (q (ReplayFast.packedGroup 6 0x12ae0b087408933002c29c854305e224e474c8581119912460b088de8917421413d446587ae10c2203ca6314e110161ee882a85e3002c150c2a105e20a8443243d59a0a03c217fc59b05fe14aa1abc3dd0932275a183c06b0d7905f6855870a817b34941f383cf1a520f542028407017a34640be429b90f210f443d40838f9e17ea005c4af04b6002c6a184d28017122c25784ab0bde004c293859b0016020c25181570d81002e1ab84ab091612bc12d8527002616742f7859b0016134c2b58cdd0a3e356c2288465053637341f0851119a632fc183885710c61f84430829f0bf10a6e6ad83570bde002c228846504b614dc0ef8d150d2601dc6e6813b000a06541f08a3b1f4e0a6c0f9851104e61244280809f01e115ae29b84dd0dd5149e257825b0bde14dc26e8dbd0a5511a6251815308e909be234826f1425144614585430ff22232260cdcd06d5119623284c0898f280c21c89f88983217c21c885c895712ac25784c709a6120429381b289570d5c24584c1095e096c26384ab0d5a32d47d0851f1e3d134e1ab84aa8983122c25784c70982149c1ef9020898f14dc0de44c186ae06cc25544b1a20a2922257c357105a150c41c44ab8ece150c3ad448b8c06004a234c26f0aea27b2138c5270a3e117406582711e3e3682232c543088a21f21abc35708bf06a42f7853721b50d5e0098603035217bc29b835708be11a21abc3570352004c2458465053a12ac89684af126a150c4b844af8a6e004c2f790cf007611fc21e8da70e1e1b2c6a684af0fd6150c3fb44af8ae624dc820805d128d12ae497854312a911a63be85430f110176056805c88bf096c22f827d050241a40aa8db90db90d5e23281a90a6e11a42a1893506ae24c2245c1a90bde14dc13e914904f6189c1cd80c50b3a01dc817802d1ee511a623281a90a6e11a2232c1a90bde14dc232446992e20d5c4b0401380260022030c16f0915004e0098061035217bc29b84651fad0f4e2428a8a86af0f3c23f843d0bde0d5c2f3802705020a7405d910286af17bc375852d05d616142028dab0bf5018600480610a6e004c0d490fc80c3002403085ef14da11a44088013142a06a421f84ab14f612141e9835704be279a255c06107c242944be406180c2002216fc4390f8101862a28a030a8a11a440484af14161214255835701ea274412f828d00c20b7a257c3e10a8a429449b44ab8b62235a1e9c48507a609f4140829d0176408a234c009002611a4255897c88d3004c23484ab8bde356c12d8537035209f414090fd1209127e0c28714890f0f84852445f84be14dc2f781a908bd11a62a2893688cb096c22fc4dd1b7a1baa1ddc3bb085f3314492442b816a353a206c3db02290ff61a2805887730d3c03443b587fa1e4c4cb8909076a1dc44c2880110860ee4057864f07650ee64ca85f9132605844c78a5907121d044c8847907720f74754857313350ff6301839485df113c17743fb8892392a1f8c48d08550ed61da8996877315fc4c643b58f26242442191450767160445b43b1869e159a145c28b08fa121450042f381620bcc1f843af8456422a1cac9970af226721c3c16f0252053c076428d851a43d450a4385a1b226421c1c4850e0d0df62cf85a100ed0de60578d5485bf0b7c2b88a1286b3099c19ec5e920590ce60368d0a82eb01bc0398174825b137c2b74125824a04b217bc15508610bd60e88e33039902760e3809c85e702c46e142f18a72219a16dc2db0f4d0b7e2b982b98af22862148c3cf08721a9a146c5810af22342143c581118909be2bf857313e109a66ad8936848b0414239423d81563a1210dc5810ae6233a104c04f041108562ed828684270f84171871302060d1c69783bf0072076c0f3856a841f1c4c1a3829106cd080e0f2900f00d106e61ce8e0a82cb0f84864414189be17aa09cc18f1d1904de26f86aa826b05e47f64133887a3a52092ce45025d045617083ee807f013c38a823d048a3a140968fdb077224941a083950db609a401f410f83223c0a060c1910415029e0b08388814b13447b5408b9bc217947544089887234a2040c0631fe101160228ab92166333a03ec47f1d29019e0dd912e80c7159c2b6822f03d1016e87f833119e501167b384c1156500e61dc83bf00ed008e2269158803730645f0810f16cd00566a5864112cd004e6d68ed31129001e03580cc800b06e4019800500da46a40038089057e17bc350800b84b636f2003c1b9000a00cc03691a90bde13f401a809b00f201ac68491ab1bb6001c28b851f002a004c12d8d5b0d561c04083800b0f86008c6a7829b1b9a1a4c072836d003600e475e8d270b5e07cc02280a5099a016c19e828b09a611f45de83390101016e67186e7197d011600f82bb1a45010e1839152807338fc88c402380661b0c0358de4803f330466a830319c9006e0118b94801706e40028013001600d2009c1b9105a06e4002803300da46a400381970a2e1a8417285ef0026097c6e640138372376c6848033013601b48d480070326065c28b86a1085e00142f7851f1f4a07cc00a91ab0036004c00f8b31178239c4616401f83e6007c15d8670803f2fe42de8cf68027065c0c981f3006a00cc03c806b00da34248d58ddb003e00e45c28b070026010c02286231b0a3cac1578c0c80870d4c1ac9151184d007e0c981f3032e) (ReplayFast.packedGroup 6 0x97482781511a4d0a861139032841b23ac473857714a9043e29b851f0b9a0a84004810f0542188c28f82a10012173429b810f04190a862e686250a6e330c150800b10851896150851f0c490a862e6851f041a002c29b84e5021e0a82272d13b0316090c863420d8a6e08347f885cd198614fc28f84e4841b083429f85430a3e002c4df46258016265c29c89988933090c282818d0932082a2e6c5cd0a7e147c00589168437086c46585771425187e0c789cc8c1b22fc2c189a68b732d143068aa306322ab21ebc44b07ae045228fc61f0c4a16e4005851f031e210a30fc6250c3e16e400585450a3e063c42a46258b9a187c00585451235188e3118a190aee2342311c5710afa233a28fc51f0b71187e2dc800b0a6e187c0128f551051188642085fc8c3f16e400590110c3e063c83a461f8b7208343f745b9801616e41ca85f58a8615144e145bf887e111452045b98b7217d400585be8beb150c10d45cd801624222e3c2430b83082c70881d48b7316e42e0800b0a6e213c281c18b1e0a44ec28182648b83002c2a183b51e0a210a2dfc8bb0aee27022dec25d17d916e600589090a86002c48a45b5811e04ba2d8c06f049d15ae11481d28a77090401681d48a5b3bec296449d8b8200ea167c2bf1e8502ee064849c8017002c16785b5017614ec2a285b08177002c05d82cf0ad616d6167800b0a6e17bc0d48f4309aa059a2d8d0cb127115ae2b5853f219624f22b5d0cb1301149e3ec85770ef112ae15f86d6859f02ec1678526873313cc2ef85e70732033c0388155095514b60d782250409149e7b185450a7e226214dc68105350b3e29b800b059e02ec7aa8dba859f149c12d85ef1b9a0b3a293c1930a4d0b3e00584d5059d149e005851f89aa3bf2288cebd146d02ee30180ba85bf0b7c1f244e5904a160c4394499812a1262006c7c7166a2aec5e2800d17d512b677d8fd50ad1088e0f582231fa512ae0d780268933014c049909889231a14103445f818a0a9c13d445d9c9209ea16fc3d1079e2572124c5ef0b3a06ac29640f580a236d484c40bb801602ec07a81178a6e330a07ac0f5022e02ec0058537049224b416f910f1fc90b7e26b82918aea00ea124c00b0a7e25242c18575115e195401d40bb81ea117405d837901ea3f7a0bfc88b1ab102ee07a845d0016136405d800b01ea14dc69f845f008e0a446aa800b0a6e13d402380f5022e34fc22f80bb0522064406280c910fe3e4c06a8e2d04f214dc27982bf1e2621fc12484a305be159c0bf85d51eb640aa16fc5370b9a1b8440c858310b50a46005853709e60afc27a80c510fe34fc05c82df2356342414842df81e605e404f908e8177002c07a85371a7e117c43f8047071213cc27a82d304e202e405490d7057e124413d829d017600cc8d58d091a0a0c1c2eb85850b5a059416f40bb853a03c40a58179013e1b8442f886301762172248c1af000a0ce4078445f808e14dc22880c920ee0e2412f825b09e613d405c82bf1816117c678906902b200cc272445f835e001419c80e88713179c1c4445d8eb614fc3b443898bbe0e6217fc4d920e10b7e16f89f508a20a2c178cc310576321216fc537006e17f439b87ce852338b413c427181de46ac076426988fe353207cc44b01f1083629b9046822f002c171800b0a6e2a0a07ac0f50016011c7419011022e14dc2568d3f214a1d5208bc53701c617bc29b8451057e3d0c0028d111f4a03ba07ac00b0a6e045c07180f4822f14dc00580e30192117c0058fcf0a6e17bc26a82ff1d06404402391511a7e222487e81bd05fa3fd43b281ab000a1174605876b1d4e02e40c980e9029a39f476e820681eb17bc69f845b21fa06f417e8271084d004e16f87ca8017004c301800a817b150c7ec400b8932002c05e40a784863e12005c49101ea029c00584991a8a14fc49b40f5801614fc24c82690bea0bc4005853f0932280c23f89d10a222022053c499014e02f6005853f141d029e05384990f82126400582f1204e029c05e87cb0f12097c10640bd8f960f3c3c4825b0d4e1c341bd87a4814f029c24c82f1204e02f452080f51ab6255207ac47f101605846a687410d8e0a7432189551f4e353c07a8116817b002c29f849904d2097c0058499052211fc10687f70aa635341c486c70d921b1415186a50d6233e405e4291801614fc24c8a0281770f3c23f80ba841b0f3c23f8d4f01520a44596870d0d463494357820c814f1264178902709320bc405389db12aa29046ad847f0956202a053c00b0a7e126413480a68177408c39d80bb0e81144614f84aa814f002c29f84990a220a7c05340bb815202ec7a340a79012029c5014511801614fc24c89d089a70c1c30e4491801614fc24c87ae86af137c38042f186ae097c005853f09320bc449b8e9911961c042bb84df14250d5e005853f0932283c005849906ae14fc3d74357801614fc24c82f113a20a7c49b8d5b1d4e06cc40481a50bf21afc157876b1416451c16383568017124424c800b09a6278c3ea8d4512f1124624c800b09a6278c12f8a7d14a643a44bc8d4f01521ae453b83e10faa356c288880f092229a2288c5f11ab63a9c4078dbd053a05844b58eac89a7126400587d509a60de44bc44d38932002c53e87d5053e294c87489791ab6203c0b085f90e820e2453b84791e3a29a2257c3e108ed))) (q (q (ReplayFast.packedGroup 6 0x236a39fc73f1206160c51c473f8afe1604470473d8e6e1de235cc6b914ed100e5e38cd5201a33ac20187c88e6f15f42c087d6885b36f4216473197da15421fdc2bf07f50efe1df809106d91bce0ea851b0395109e21384308d0f0ba4379442781b2109a194ce2120ae10a2193cc9f06363242192c40f00890c8e37082bf063b0c941938329063a0c8c552430394763d947b486868227044c181830906363252089cc8f152e0c3c646400195e62a1c184811300021cc40888b428e6b0b04208473196920c245a54325864e0c9418f831715710c96555832519751cb61b582c700891cae2b9857111291ca611281d48e430bcc1744327864e1c8418c831b15791c8655a832119c90ebe2ca90ff075e4272181ca9906062a6a1d3c7210fa60e9c3da4709858e1c22392c2c71db63a92391c7c70e450d261a4807683b3126c0af828b19a633b40ec8c428e47126c6754721874a0eac3dd422f85d20b047c384df0ada08bc21581e88e331e64242879a8e172dc41608e0c825b0f1c1c88d8902591c2676d856e8a030a2c280443b88760d1489f470595523e0455846718ce2268a381c7510af21d32001c0030df7137c2b446f3808a0ed2193ccc1196e0c9c55346f19db60b420b3c7d90afa1dda06dc0db02cd1b8e6608abd14760c6c5e78ce48d7b34a447a46a1853a42bc29a4669957a163459b45b983f61ee2060cd150dd20304102866900a5146628c8dbc808b16e402246879eca3d7a2eec3c302bd067e47f8a67090a067a2afc35f07da427a28fc0b504d513fe2f8844d01920fc21b0c43f0f950d5640880f714f508ee4e889df0abe278a09fc25f097903ae1aa83611651030e35e823b01d6030c09f89a50dd222f4301851e827f1af411d80eb10a604fc2bd89c6847708ec061c0eb09fe030c35e86e910a622f409f851f8afa271a061c0eb13821bc407589bd0d0e0064403816109fe1af406189b10886043c42982811e0a420c4e282550bee3b3425e86f50bba0f444dc40c3937a043c06186f300fa26d227fc0eb0032201c4de8687134a13fc35e8161021e1b8c4d884430bee1bfc3658a05133513fe07589a50afe270200cc0eb0d0e1c0c00c84ff0d0e1af411e851e803303ac34386a109fe1af437d80188d4303ac4d284ff0d0e043c4da86a1136210e42fb86f70d4a407c4cd44ff81d61a1c27f87039232187c42944ff81d613fc4e3857913811bee8a288528de3160445e44ff81d626f427f86f1134a266c02380eb0d0e351c4d88443021e270435e82d9015617dc37b86d10d4a160449588bd0bb200fc0c284e88de303ac2bf86f08d7b03ac48c44ff81d626d408789bd087a17dc37f899b09fe138c4d844ff81d626d44cd89bd0d0e02b427f89a50d7a22f42c086f1808e270235ec43d021e3a140ae807c89ff043c21e85f709fe1bfa075c6bd0df603ac37886e919711af630186bc81d71bec35e80eb0c0632e2350cd470d411bee35e823b8c0608ea379c0c313651af637886fb0d7a1ba42bb8cb9027e205235ec51f0d7a15cc4dd46bd8d0e1bc437d86bd0ae6213c379864f228a3c1437b80a9100a262c3218d5d097a26da35ec6fb0d0e1af428f40eb81d615c448d46fb8fe615dc2b8891b01d62272378c6f10df615c42ba89a7027e211237dc57512151bce08785f7207626ba27fc6cb09fd1bc62b9857513450d6605783588ddf0f3c49946e983221b6a0b6c16d1cb103ae4148025031a090c7f5854f218d0066226816f015604bc094808f01d600640a7805500da3e3c8274019889a3954246801920b91b9e0238604847b05bc11e46e3815e427a36dc2650bce40a236ac6d5088a10fc4a746d5926210e449746cd948a10fc4fe46c78aee22ca24cc0250a9e1262362cddb1be2082a31ac54f20c116fe31a894f087a254a263c5bf098d1b061ed910c8d7b02bc3278573109d1a9e25d846e8d4305bc056844f1fed1a7e449857911351a761718ff28d17428434546878d0e1d5a27dcf5109f51a6e22d8e408d1b0524066468b832a3a22343c7a10d0e1a2c34646998f3e15fc3ca468b8ef60a0434585730f3d1a362b887a28d17153c272468984861a22112c22503691a26102820b19ea4382343c5770edd1a1626c811a8c770bb423d4061889e018223dc43d08f5008e24a8022801f003c7c5428f851e07722a3c5f121b50c5629f831485670f741594503918e18ec22388e485030a0474c8503004a08ee2a385790ae227020d3c1a70476072a281c54d0a051a0e1da8445087e26a2340c04d222d199e2f685e70ccd19fe10487150cf308ec0f8466980da07c2330c23b03990b5e16c82d70f650a068a7851f0cd2096c2f781a904fa0a040aa86608ceb45b42c088b48ce30b644cf466b88f233ea334c25b0bde06a413e828102aa356c85284dd02760b246938de50a69199e17e85348cc3033c12d8a608cab0bbc4d4464d84ba3732324c2fd0c45191e2c28a208c8b03fc8db8ab68c83123431242538402094a31ecfed02aa03c231bc6470f9918d6221843912bd16a61c885a88c630aac0bb815a880f1fe4203462f9f4e3a2c07e90c500ed12be4b8844312a9040e08184ae88e7040c31484730bd24252314c10308e9189e0da81d28347068c23e8a648c4b10141ee8ab68c4717a472045cd8bae36bc297451f8a3e22ec2b988bc8a3f15dc2c089c082a3) (ReplayFast.packedGroup 6 0xba425381f3055610ec2cf837d05a20f1c098816b00461a4467e81d101ca1a0c6488b1d187636fc60480170c95023689f8204807b020432780a90002062c86e83ed097a042430283b507e2030c89d81d70316090c34090dd2106095432782ab068a3e1c0f190ff0b0a076c0da84e50396173c07280e101ae056c23c849b07f200f430089c8807b318c64f8c9d181231045d0808d042200f41bb8d8687e345b419083270a860b641f7cf6d07d10fb6040818b0c0a090c89d9013041615347ca865686c31044039839d020a11da040c0810c060d821f5c8e70b0628721b0c36107d6063c36d43eb86c207e43674363868a136c03143618e7e063c13285e7067b08bc0614327888a0c8614f8986863f0b4c18cc33100b108960ea822503a1069e1a79142810318140618081068a044626f87628103181406181a7031e044415580010cea0c7c26f8057031e0ba438483b50ec60b1c1a58321022634240e385d70ac60c64281901b01010c666488c9f0632007a18fc2ab034e04440c78605018619d41da800109be015c0c782e90e121d8c163834f06960424190811301ca0c7a190c3c50baa173c036802d0c4d0c7e08980e715de182a0fcc34509be018a0d3c32104ca179c088831f1ffa0ed415580c30ec6069c16080570cea07e42818447088a160452641f998762c7464881f906c6139c46d432184ca179c2f185e9000209ac0888451063e3ff41da80e50556030c3b181a7058e0b04213834f1a3a19d43ad431f84ca179c06181a70e7e08be5b882c100c5069e1a280628223000405782670bce030c3028763058241e207dc5810f6d020662a8c6703ee2c7a033c4df0b2a2ffa032cc370576322a000c465000200c4708809b00ca147c215818b031e180c03382e9045e12f43b9406786e61cfa032c465000218b4018809b00ca1334037806b00ce063c1ed8115031603ea033c2651a2a17a42f183ef057e1e6472084a480cb0004018806b00ca147c0e3818f1f1e38443168465085604141da87910c061c0c04a8c0d163e04445ef4065800200c47c78e1100d601b4232806704ba345438d82952106063c08381eb00ca03ea033c0010062384404c80670316082a033c00108ca3844040826504ce063c1f583ed0c06019a040c4650c06020419e909f0e7d0206000803100da17a470881e908ca098c040870b018502061f680679e1e1cfa00dc0710e9a0d82000c4650c06000468a818f0f3e15e43d140018102019c0d3826b031e0204000822f018500060d3826b04ce000404084650c06006a068c2d70f3d006e0c783b505560c9c06887910e06006c1e08c910f3e0b643cb401b8bc619241f890d1001215440848d0d00362a8418f832081a3033406880710e9a19241b0c5510c4d0c9e1da82ab063a057c2a882fd07820c9a190cc91153a0c84652400181020004033c0b50c9d000623284c9034e099c13585e70bc6063c040846508ae0ed41b08419019a00040388073045e180c07f874d00ce3f1c313436184ce178c2f482ab0f220d84084844903de030a224c05715de1d221b0c48d1e323952000d081083203340358051098a00020d3c081016903ee301873e812b15142a187d6810311940408603034e420c2f485e307de0afc720818b0f2a045416085e701860ed43c882ab0ace0d8404a90f301f6082a1b0c3130cb615e41b041a781021194301818b0abe0ed439484c90186062c0d3864f089203441f690830bd20aac17b8109098a12ec31c815b0de60bec2894313993e2a741878c968103119404083db07de0b9416082bf058a180c3c882ab076a0c4c061856d0b6607a2189c0090aa22a8464d831319490206291826b04ce41e40c785e705820b84040452388ca180c1f68523031e41b2291c6cf0f42098c23283b508920fb41f584df0bd617cc3ce85218bd60b1c29185210a3215bc76b81d28f4309943cd86ce8f3b131431c479b83de1cfa096d0f3078e01d40f4812c864f1e4419347999d26444a324c5e30c91119623280c28f2b17a43c6c2e507dd199e33381c103791de603681b488cb11940c587690ef21812193c32715391de60c586890a9a42223b4c0311c22026410546999c820b1c17c82fd0821119623281ef04ce1a6405a41ef84ba07bc3a2463985561d3a232c69908b61efc23287690c711c262a6909d21fe165484d463989be02d46a786390ec60d3c38447698d32116c3b484648eef091c13c476989be02d41338d4f0bc61d8c163862288cb11940c78699016a0e9e6a786390f220e9a34cc46507fa1a623b2c5cb03a50ff617083fc8d33063c34c4763a0ca159a3adc4df05a2044c1a583c48ea30b0483281448e131e44384474d80e201ac1274591a102385c14b4001855600042c8811288cb09ac23280b48e13126c3e38ca2874f0f0c1da845b0f7e0e9c64f446588ca18c61728b7088cb099468a874d0212179c302806306960d1423280d1093618c481782ab08b21c22232c2650bce178c68a8063058e0b0415583b508ca01ac44580310e9f1e440894465819a1284232470982ee28a413c43018602332438447298aa21ca417a474d869e444a3a2c5e71cf500a6014901701e10e0612e8295052e079c75a802901e1067e0cf8541080d000e0f4800285ef0d3c88841598bc617a40ac82f6869310141a483808e7f1cfc2be857b0af2)) (q (ReplayFast.packedGroup 6 0x6c17980470f260ba4181801f9a06007a00dc2f30b8a153c3df82e9076a057c018806f0035038607080e481d708a412740e58002035c17983c30f26007c37082e90062063c7468ebc81c3000406b82f3002e0f0c3c980df038e00c4132806d1d7a17a42f381e904720b4206fc15f05d213ac0c7833c81af000406b818b1d12116a06bc0df0c0a000422d8459016241f41ed826701ae0b143a88ebf0bc610c42d6815300aa05ec09740df8c0a005c87f806681af1a340668121025d019e00c8000806f00dc119856a806f16ac2d88626802f000400b89cd0156187c1608397006e010c1e28d81005a03ca01bc001058241f42288001002e1ccc2f180ab228a187c16082cd072e0aac1da8675006e044c2478d81025d00de04780e701be049c2358430802f005c0008f5922760b041af818b20fa116c3b485dd0769005e00082c120fa005c132818f1d4600dc22985f300863fc42ca83c2806f000400b8ea304ca063c160907d0bda116c01b85c900870ed401ec15f038e007a01bc3970b56168c038834f019a368421440178002178c00b8623058241f41cb82ab1fd21e4c00dc01b07860f142e2809b0605006e0af801f0c5a04f200bc001058241f422a85e300020b0483e82cd0d35000600b8f05008608fc00082bf00b1000611f8043002e000412e801b006e00f489180d307c211bc03380bd01ae3e1c4108f052099035e7df8fb1052902f6016817301e1019e00d823f002e097401e912307c21a9a01ec001002e097411f801b006e010c3018d4f10423514782807100e604c484a816b1aee040c3a681511f0e137c1b783710822131432682c309fa143c292803d01ae019c05e82f1051a0c4463b82bb184102f66758c8b188e33645e5821107fe38aa033c0670bea0a32033c0eb026a0a3201bc44d1caa091c891401b847e010c00b80011a9e34544108d451e0a097400d82f900e201ac03990950206069c0a88f87007a34240e3800501c2161426f825d13ea02f42f0806707920e5401b819f01d502f64fa8d4f015209742f58531079a0bc44fa828b0f9e02f407242f984ba448c1f0846f094601d41ce8f8702a1069e00d80170002351422840e58bee33ec37b8f9f0f9d006e00b80011a9e09740218f05034e177c00d80e5005a091c8918f2300ee030c0f38e7a8037000400b8f050086069c1ef823f04ba006c123912308de108c07890251c760dba123d0950ce5006e11f80171e0a010c0d385df0eb20b4c1ef825d164610cc209801b08de448a00dc017000209741c9823f0086353c0548d15030a20846a28f0500e2006c08181511f0e161412385370ec902f605e853f0a861ae2123c5f70dee1bd436886a519f20fa412384b11499091e2c084e909a223a211fc043002e3c1412e8345068605440389122834f09740bfcea31b9a016200ec52f003a074a040c32321ee074a021c0430c060202075cc330576321a00fc01f2036069c65d830b1961011672e83e7049a2892021c001002e20846a280811e0a015c12e817f072603ac02282c71b7a17cc20b842505f208fc021828705d20bec222888f048e186c29f8a34848f19c4660423f83a603c41238edf223d01160758017000220846a282e91a9e3c1402280e500860a1c52c801e8087005c6a7800101ae00b4072808102fe3c1412e888b06520f1489185f300ea04dc0a8401f8086007a022c0eb002e000412e808102fe0e4c4108d4505d23c140e9823f048e05440228303050d011626f82e908a21d641a583c5008a0a1a075c01700020974040817f104235146a78d151e0a071c07582cb058e36f42f98417084a03c419c81510b86159a17dc3eb0afe160446940eb850e0ba407585cf02bd03ae29b80a908660bec0758287850e27b42c188ca81d703ac1f742fb933e15fc4d7417f9a2a351478285bd0a9a114412a817f058e0bec87f815100da0f14523417f8a5e1734002817f11163fb212ac5950b3a0542021c043196e0c3465641a7862e0c1466740eb85b20b544d140c1869e0b42046c00905d2007c6728cc1058e03ac3384081802e2084782873e80a7071c28c815e807b0e040a5863c802f000404090830316193c2f485e30bce43740548017221e1054012835f0dd214dc16982c1057e02347528411034e16141c8806f00e60e74029842704160724060815703a200f41c2898e807b0aac01e8135888a04d20e8c1571ac904d632a8485135503062288134811b062c374808d0cf203020d3c3611d49055e1908771064e0fba09ec1c904f100f654f8c99061e328200bc0c3000202040c5803d2106005c30185e70c9e0d147c3813d0aa21044112839d076e039407084cc827b0004040818b21ba193c054803d2106005c1da83f11f0e179c73d83450c561a041be82ab0c9e420c09e816b031643742f385e902ae035c0ad8495097e0dbc0fe868304f1055e0b580f1018e055c8ac81a703fa0da437982d0834f07cc1558683163a36fc0208a9c827b05ac25d80d902b5005e01e860301860004040818b21ba193c05483b507e20ba401e84a721060aac0d38109002e04240e8401783e61544004853b044a30f45ef8c9300a6038406b8017163e303409e915683a302a41da83f105d20aac0e8820b1f2a27ec379811283a3179c2f185e903a239b41638535037e45320e8d13d0482023405483b507e2) (ReplayFast.packedGroup 6 0x1cdc2bc8774801338a426940078af216043f34001802e180c000801900a6010c000801f1a9e345426f825d0e66005c81e818f21063ed40038551072a002400e8f87006e00c40e18f8f020500de68a818f05d209741c981d3054200da029c01f04ba00043998d15031e420c7da80070aa20e5400485f308ae0f0400e8dcd19823e1c0684043803e09740008d4f1a2a001c3998017207a063c8418fb50aa20e54004801d1f0e0ba43cf82d7056e306201bd0830c4e093c03780a1064a020200fc0670002007c00380370be609940c790831b9a3a8c070873e806f000400f8265031e1ccc8418731003a3e1c39f401f800e005c0008043003e451405589cd02de02740fc812f04a6015404780e4803f000400385e7003e00dc1a7818b03de098c0c780430602154483d801d0e4218cc0988ed71f7a074a00fc26b015200047448043000e179c155801f16e208bc08b83c108ae1c9416982c10ace10443b487930722055c189401f800e007c0038550808700042f185e9002e03fc01b89cd002e17a42f180070bce007c2a88b71057e1cd434c84bb0d7500de131818b024a07bc75f805500d6042a00fc22505ea1de4018401d806e001e00080190002007412e8d15055a1ccc7da80070086007c7c38053058e39b2029c52f000a115c1ca82e90605007e00e825d055a00043998d4f1f6a005c003813507820e5402985f5003d014e22b829701fa167c1be84a51f3a047a021c0070002007412e87331a9e34541568fb50a6e07141e08457072a047c7c78127003e3e1c39083c700a5007e14e90ae803b000400c84dd0002025413380b1000e0994399801d059214841e084570199007626e80d70002025413380b1000e420c13282ad0e660074002852f0b4207a41da84570472007a00ec4dd01ae025413282ad2106037c00e8fbd076a08e4181401d83a6007476b82390085037e000809504ce02c4399800708ad035e0618001002e0aac04a8733000e420c13282ad038a071c13380b10782115c13c817102d214641da837d1f0e04b406f4095802e001c0008095228a02ac0b7812f02523ad4074808f06c60062066c1c30c5a03ea04ac09504d6063c327879b00cd025600380cd0bce000405880d7057e13dc04a40d7a29e03348a68fad0466035c00085a91d7a098c01880b11d7a075407581210d0d035e0668263000202c400380d681f70aac13c40d79d1a02561da83c108ae0aac3c88095194903360038001002e033404ec0ab139a05bc04e40cd8bce178c00080cd0a36145489b8018819b152c00080cd0c9e1e6c00c40cd8a96179c2f180010162033429a81c100320ed47c382e90c7241ec894838b21e6381c1a786b4819b000400c851704c60004058854b0bce17a400384fd002e167c2d080cd042e0d3c03b907b04720ba434081e8819b156c15580b108ae0f0405480cd03de0d1449284bf0f221c6465140cd8556115c1e083b505d241ec1f88f591882314c07d86e4800f16f45f685ed002e00042f480ff01ae000400b85ed0bd203fc06681bd05fa192487e82330c8a04f409c8006827b07bc1a284c51249001e32482fd0bd217b46a884c50d0e12ec6fe8007086103fe72a848d058e3cec31240cd802e000406b80cd002e152c0008d510bd217b417e86490cce03fc7c3801881ff0ed41748639097243cc55b40cd8a9617a42f68017000214540668641091a3cea066c0cd01af02ac2268386819b17a42f68d511c82035c06684bb08610336840868d019a04ac03880ff009e07a43a240d785d20ed42f482ab0bda41ec1cb83510b423a3c26284bb086242040958e110e9d005e000801704ba3ed468a90830e66046426f80d71f0e181437d8567218a0d2c751813d0be6005c12e80011f6a1ccc2c890830232137c06b8567026a106c163845b085104f6163854d037a173429784551fd2222c6c081b7056209e209ac10107c20d3c23a412780ea3a5a08fc297023e09e201bc01b006200da06bc01704ba000439990830232035c30282550726049c1a285c90b960dbc02586dc824f005c000825d210604647da8d15031e1ccc22d80d70c0a165c17481271f1e00c41e2831d0f25049e00b825d00021ccc7da87bf08b6353c14b862f023e1dda06bc5c30c09005e0008605002e035c09380188263023c130412789be02342b3908309ca0b1c8a640d78c0a005c00080d7003202367c381110df60d3c04640d78a9a035a046c1e900da01c402a808c8243062c33f40e580da189a046c10b024a423409540178002005c163808d057e038407285c906d5039615f851106d502360008017058e0b2c046801921fe1d8c06bc18b228a1a22046c0010032005c15f808d031e2dc2046c001011a451400b82c70596018a046c0d7002e3b1c046818b05e9023606b8001002e0afc83e8ec705920e6c1e183b508b61efc17a8081011e02341d382630a39035e00b85150aa1005e000801701ae18142e4836b01ca0062081cc0d0576319a072c2c500c6062c21784630e29038685181f881af000400b83450031006e036806f0b55005e00b800100361ccc30f85e90bce035c39082d081af000400d80170c0a1ccc2f391450bd202ac30f85c305a20ba46a389510b963ad406b81d301d208cc0da859b0db1035e04780e7025d006e00d818b0c0a44ec82886888037000406b82ab01c2)))) (q (q (q (ReplayFast.packedGroup 6 0x23409b812f9a5204ba0abc3471bc201a4208839d00e609120a8c1e5047104b608588290186042c578812c827b20742c1886c825f04bc51541398afa228200dc3470036378209bc57d026b34a44534131811a15f469488d4825f02342c186bc825b246c2bd890a821709942f3825b09f20b940968001021504b6132825b0bce13e417280c305a60974088826b015241fc752858503a1042e0858846824742bc85d4121888a3dfa08fc57f0b02206a08bc57f1089044629b8e8d021d042e2228842820710fc7b6808881ff1d7c1f3876081fb0b1c12c40fb84b6373434990a281eb149c2b8816681d73a8c85140e58002435a070c72b0d3d03460008194819f112c74e40cd89b644da050c001227102360468a230b0623b2046c57d0af6234a032c0010d15010655e8041166d010e02188950af61572029c8930afe21d201ec03d0ec10146000884e808715fc2ae401d803a209c2c18876807b10e43af402f87b63fe200ec57d0af6206a00cc71106dd005e0f29000801b0f841a1847508de3f9c0918e2906dd002635f8e490255000e00180750e69001e0d280028003001c74c8000800f001c8658000800f001c004854d050200042f781a9219d002600480010be2005c12d800d1e52001c50680551caa141c14e8dcd001600746a28e91003242c200ec00d0002005c00485f10a0e0a746a7825b1b7a0f7c00580b5220e109c21990b080130034000825b002e014c003801d0c06283402a834307c200242374017801a0004003801d007a005c86985f104b6010c01782e11e520dc2021d0d30be2096c17083731c8e014407a81bb20d209f200bc0070c06000401e85f1000e007412d80171ab60f7c22d842d0086173c0658d03224200e200bc001002e45ba021cf290981005e01e8017000100f60038603003a00f4021804588b21032021c00106f200f6003803d0c0627d201ec0070c060034000800b043608342fb86f70dfa1bd435286d319f200f40218577047623f41bd88f0808729ac53f837b13c900f62b985811fc623ca00ec00d1fe1005e0d981a50be2096c75380c90ed61c041ef82cb08610036000800d002e434c1fe40178002096c1ab8007001a007430180170002002c22a8fe9005645bc09a87228057170c7c3401d83f2003600b80a1000e0004005825b003a033401590d307b6015c01e860309be05dc070849b1452116402182a71c5a003468181c3038e175c76d84028087122c14b400d819e041c006403d814200ac1ed800121a600740668017000e002c12d801f01ca180c17b8a2908b20a1c021803d0b0a222c06886fa8057000406680170056353c05a8001019a005c1e0802b1a9e02a40058135008900ae00b80070002002c07283c1003e45bc30184df018202342c28042803b005c05080070002002c12d81b70376007486983db00ca180c0bb84df1e4200ac070c01302ca0d3c314859709450196050801d0002005c005825b000e0d5c7de81bb036e180c869817701ae00ae24d87c700c9007605080050376000400b800b04b60d5c17483c108ae1b8c00e8cc0802f00041bc8017000203346ad80a1000e156c005825b03f2180c1a28f870b0a165c015845f0946262408389f5052e01fe14e8d6480570d4c0db81bb000a3b6c4fa845119c22af466a8c8706fe021419b86950c2e19a4015802f064500a60ed8568802f000406683790002356c12d80070052005c22f807f0b2e076c817802d0b86074a03fc4df08be004c37d8567020e079c1608ea3058e0d2c14b8077205e129413b802d0c0634c40e984510b9e076200bc0290002356c02b80070ab6002c2d780170b3207a430185c30b9627d4228807e802f000400b80a9000e002c009860301c100a600b80a101520004005800701d6137c01485850c063b6c17489f5008603061f080c081ef0a9c8ae402989be00140d28d5b0016096c00986fb0ace3a8c13a8297005210cc02240eb802e02a4000800700163ef430180d701c101fe6228b3718b6321c03f818303ee1992072c2c10221003624d800c808733ec2038581008503864fa80458bee0bec308804481bf1afc3b5847081af0d3c1b3401389be0ec2003c007002610cc1ed81150e7d034633e82828027001c000825b002617bc0d480d114c2419a068c1a904b632d4263809d8af20272009c0130d9d02763668439088a281a009c0070002096c04e8357002615e431b409d8002356c04e40cd84b60d5a00bcd550001001e003800106f2005a050ce470001001e00080071ab6005a04ac4d10a11001e000800b04b6001c04a85ef0352407426e8dbd0d410256000800704b6025402a809d89be1cfc1a28f870037104400d83910c3902561f086cf0e7e137c1a28ea91bc2022e1ce841080b30d0c02c40078002002c04a808b0bee001c37b40958d9e1cfc04a83470bbe018a003c73f0d4a1adc00380a10afa295c53d83550139028647388f70fca3dfc07b82d30632119a003c6b70d4a15e42c0800711da23ec04ec467063e3dfa04ac6cf012a0002003c0070af2160407b88fa812b096c09b408b811615e42c088c2811723042be89e6810316147c34017802e1cf2033c24d14590156693810700a701c40f5915a8087101c477857f11b100de23c8585011500c614a915b0561007e1638110803b1ea416d87ae803310cc7258a28802f) (ReplayFast.packedGroup 6 0x1d5c08b821706b2365c1d488410e0d085e10d80010c06085a10dc2151222086c489847d044a111c484422585123a5210dc5790c06246a10ac11709c2085410d80c31052345403481948437000408b80c3042a01a410742178af2215210ac4bd022d083e2c0889c806f359401b8706841b0d1c1ee8f231c123aa40a9820d06de013403b81db0b6d08362e485b70071080e4528121115104d645088a505b204d20f5c5790b0222ca091d10502463c32034c34700d2080c2f2820e83bb25bc090895a83af0004421413383b6004a090c2d902410286050825d2001014600181d700a204cc00088708267000c0eb8051128d03f686c887c80a3014472381dd00a2002c07e81d7000625844b8855302650776001860303b9014600181d700a2245207ec0fd03ae000400181ea81fb0a440eb8003041a25c43fb80fd0b0622b48a08927053e1e242fc821512d1083607e81d70006245410d878881fb03f40eb8003200903f60eb800301fa25c42a984af0006075c48a800b126e0f2c50240fd8006075c41c8915041a160c07e9141115908568a0844b0e2e0b04159420d8006075c3c441eb9c8e213a07ec0c9089a02f410b844d0bd2179c2e880fd220d075e11281d70afe07ac08b800b03ef059c3f68945128201f60b0807c83af15fc08b81d71de61dfa0ebc1eb0d6615fc41781170016000c49f8945125a15cc2fb803b0176070c37b820d048619bc352891f040a24ac14f81d7042907ae2bf877f0472113c0fb8117001624b44a0843f0bee07ac37a8799123e33e41e98942847307dc2bf8117001608be49f892d020625020fbc57f0efe045c10d857f045e07dc49f422f8afe045c3bf84ff001624fc4a1892d04ae17da114c5870bed0896723811684370fec24042178172032465a86ad01da08c472441eb8ae607ac0e1420d8386029c0ee41f7888a24b208bc117000215fc485413388fe04ca0f7c071045a00a20f5d1410075077605d816a82070b6408141c38b0215fc451416b92fa15ec4a3413b81360f1a01ac001006904c6282865e825f137c73d412d8bd204ea094c2e7073103460688198822301d433140bb8afe1592039c4472081000e00184d509f20b94096800300e6042c012882f105a1d5426a84f905a613d40888831088a41bc2fb80c90dee1bfc36286a50d960fa405480ef01d211340ae8a05106d02360ae81c480e7042c0019011031d000e0858003008e06fc001834d20da042c039813100e604b408586d502d61aca039c10b01761d5431a849d021602ec3aa86350c0a04bc15f80030fea0b4c08580bb0eaa18d408885f70dee1a9437a8cf90cde02dc096807309861324094808c817702ec001810b008e127205dc003008e18140968003008e04bc3fa82d30216044405d85f70dee1bd433786a519f202320cfc2c1131105ae22680c9095504c60b58780825f04bc3738002825f042c301818e8253135c2548f1080e7135c09482c11d4a10441618073073a35f2091c585216d023604687f5024615ec0ee8d29127d048e0cf895b07ca176c091408d811a04c409741bf8efe15ec3c74003837e042c001849c837f000c0858174800718c4001417582ea1fba003cef30385000e0858007093a042c003800302eb126441e8575105d001e085800322822dc41698111000e05d436a85f7037e1bf434786d503d624bc4ad893f18ca255a0dfc5f70dee1bd467c86a51a5207744b24175800e2dc41698003228204b408581110c0a06fc05d81750f0210cc2fb86110379001e5b882d30006450426b812d021604445788755057e001c0acc4ad20ee33c483481590cfa00a20f5ca450af6286a0eec57b144e41544e941d994a209a440641d3928a09a43f64123947e0a7c0eb812282eb2dc426b914101761cd40ba8493099a0e442e941bf9caa1cbc1ee82c706ea04120decf7f0f0902ee26b8b710192113411c81e3057e02ec883876b031105ae222877c8007042c00187ee826f032422680ee800f1b5483740038216000c0b5810b00062bc43aa4003800e000c5b882d31d1a04b40858111057e074c5788137019206f42f4825f1d5634d471790ba837b17c465a81bf038206f20e9c4d7095a13bc0648cb50bd2097c7558d3520d2344c85d40078006135c5b88e8d025a042c08881d305a6155c003825f0d5a04de4fa813683a7000c5b882d309ae042c0888af1095a13bc678812c80072dc4169810b0222000c0ec81d303ba2bc40f7800303b204b412f84d70e010776085875483b3135c69a86030ada44cc85d41d396e2042c05c82d31d1a04b408881d315e2076439c844d03823de2001c4d716e2042c0ee875515e2000c085812d03ba1d545788b7109ae044416981eb03df0f0409b41eb84be3c7c39a80730b1d07765b8810b09ae0b4c746812d022207743018557000f001c67881d883bb04b412f8b7102160b4c08881d315e21ab40ecc6d5026f17dc37b86a5026d074e74681d18c06155a09ac135114906de2ab81b6838b03cc8b080e8804f3f4427a81dd004d070e0598f00837b072c1368dcc836f0e2427a41b58b0a020a0d3c5f1083a3a820b5c16b0f1d060e0c1860c826315ec098419f93ba34a44f0418f82d622cc2c1894c8317217421f8878830715f42bd88b882f724fc7bf894282e3207c2c1886e82d715ec2be88a282cf411422387b0826f)) (q (ReplayFast.packedGroup 6 0x6e405383be814b002c052814d1d5a029c175836d074217dc37e86f50d1e1b4c67c832b21c60b6407640a5927202942fb40fb834a1982053c2bf05863ab204ac0091de61aca00ac0091de6002c02881850d6617dc37b86d10d4a0982004c00b02da00a40058095002a029c07d825504863c2c02785bf0ca2078c00484511b5103ee04a822e814f005404a85bf001617dc05d804f0af208e200ac255012a002c0538451002a01a425e4015801616fc014849b002a33aa053c5bf0bee1bfc365857f03a6250204ac14b014e18140a480ad012a417c099409589be025407d81511a91025600581670bee1bd467c86fd0da6090c01481cd0336352416081450b0a02540d185fa81f73524160812503fe0d9a053c255001607dc05383d90e260d1c034833a814f002c0fb8605048600a424d80a703aa07340a083db04ea0454073801514bd029e005824703ed02062b98f6d03962202014c0290102138430185588103020401481bd0366029c2f7916f01f6079210cc1cb0f9d07962bf875c836706f412d8d5521a6020476a80a6810306f412d8d55005202042f880e50d5a06cc0d5821907be109c7fa876a810306f46aa80af1ab6096c05480810052002c05385ef09ba1aac0418d5b1aaa02bc12d85ef08a227d427082e90b9e0794361827d1f2606ac10c815f0d2643fc13741e584b609942e784dd0b8617bc35581f303b2126c2f7825b0d2636f41cf853503560014139807701e2057c048850083b301ac062904281070a6c2fb85730dee1bd437f86a519f21b2c0e580830b0a3e1c0ec8a42839739741f38882837b00a43aa80290102002c27081bd03ca072c2aa8217905a20c435985f70ae61bdc41e86a509b616546f081211069079624082fd0aa9072e014802a837b00a40ddc00b02db00ac419883702ce11fc67d85851f0e15cc41e40a789c200a42aa4081805213842ac402b8afe20ba014c02b0c0613842a8802b0052000411d8049889a0a12015c001001601240e586b300561df43c082d903ca1534121878b09a217dc2b986f700761b4435284e9030a1c5405384bd037900ae00081cb009200a42f88605048602040dd81c10d021c5401581df02f202e40e2402b8c0a02040248243037608140158fd081db293c8828a4a810300a402486050002090c0e586b301da020410240ed8e7205b40764081801633c465a829d051e02046b240ed800206ec0e380ed19e1072e02480290002002c779877d0f0e111c302854d04861e2c2fb84d10dfa1b4c10b820b1c22072c0cd84210a12020401d42178002058e2b982470075012600082170002091435981630052002c10d854d048617dc37b86a504c6082c10280490afe05ec2028f1d092e3b1485f8cf082f724b4126817a84c70004359800b0bee1bdc35286d1030a09862bf892d04a7093427485d909a20f9450f424d85b224fa122c163005200046a3821682c700a400080510376071c10b873919e23bcc076c0b9049a0712014c0290c060004076823a805303b4514802902c60004005877d008a1e0416c81e50a9a090c3c587150bee13440c28d0083cb000411d416381da000410b40ed81da00a40f283bb09c203b401481e5009e15442f781a902c603bc0a541e58c0a05b62e7842e82c701c422f80c5001209ea076c00101da153405d4149815a05b2076c0ed005213842a880ad0292052e00082548293137c2e1856705823522016c37d019900a60008029005a153411d402d89c21544301802d000200a43be89d5001617dc37b86a5008a1e047f18782805b000410b80298002091401485ef0a9a06a401680ed01be0954077c0cd0b42167c07740df80161b542fb86f70d4a01c422f80c504f6058c06f857903ba24f2077c71100ee14a4026865c81db0004117402d805200b42a68252805b0914014800108a206a42f780cd0b3e03bc01681cb01da14a2016c1a9000200b41be80ed817203b2077c029000209142a680bb035217bc066859f0b4211440e380b9038a03b41a290151cfa0dba014c4e10aa2180c000824509c2154413080290376070412a800101de0694121800101723e1c0e285971cfa082a077c451018a02e40774029800213842a8824304c209540a585df0292117c32881e5009a00a20a5c00104c209540a4845f1f5e0a940f280691c710526000800b048a1b54270855104c217dc37a8cf90dee1a9412a8451048600040a481cb005a02e407681db1f0d03b606280ed029609ea0a4c4510002071c05c84bd038a03bc7c38345029205e42c283bf05a60b7c041426180020914117c00b0afe08ba122c2450a9a086c12cc60504af113c206425380023f0a122c2450002094c12ac5730075094e1ed81410bbe093e1708f87068a1bc20a0c3db02820b847c383451db641ea126c3391c91091e09782e1068a07fc1b8424589c215440008603001607de2bf81f6847f0abc0c4423b8af21e3a11cc97712ca1bbc4ad421b800202ea10bc57f0efd05a60008925068202dc0b48216816f02dc74242179d1e14a40f18f0a80970dbc2b3856d00963ec2045c08b0acd085602782090e2a078c8048d9d06dd040639385e5020106e62508da1226104061a38de12216040423981b8822f045c2a181d7022e043c29c85430a82138448d8917213a0ed40f281170a860eca08bc2150186138410d80a10002) (ReplayFast.packedGroup 6 0x54c7d84009801a006400080090b021d4a01ac6030f1d006600680090b021db2006c00909c20034000838c801b00240208009001a180c0f5400d806a002400c8ef3001a002c35985730b021f8c45581610bee3a5437f847d0d9622a41ee807e806b006400684e100123bcc02d86b30b0222842c084e100123bcc00590370bee1bdc3528203006a00dc14f889e80b703242268049017a05bc30183350aa2248c24a819900ee069467887391b72073200cc0190012016c03085790b02000430188268103062c21c911c80c3356c000800900160a6c2fb86ff0d96160402ec81f104609a43ed405b86f20062029c8a50afa256a00cc0190012002c36a85f70dee1a9436a8581026900d608084b28033017430180611066002c416843f0bee00d400c800909c220dc029883b05da11ec0fa86ff0d960f642b9858100fd014e03088371066002c2fb86f70d6e017400480350032014c2b98581107a016c454406180ba180c0308009001616044508081115222bc455863b114d02062c085730016059c2fb86ff0d9600d400c800907b201fe01d88ab0fc61824754406180ba002427085ef03521534867903680bb00240f5405387b23fd425e40418b02204a01ac05d003100a641f857d10250066004800d0002047a009cfcd007500460b780ad0b6a0182006c1c300130024008800d0026006412d85f122de37340754019805200340048035001600441e08457002607cc00c810d009e010200cc009001a00448b7400d801a180c004800b1c8e01fc0068013000200640088001013a3db42b98881057215e416c808914dd0066097834503fe078c1b78019098a132c06283d4802700343018012808707641574013801200042708042802300340048e47000200a417780350022103412382e1098a15cc39688688023002400682ef00a5003600480131aaa096c000800b012a00448698083001a17c422d84351b9a428a006c0a91fd200340404011812a00240098d550052020c05a835302ee096c00583e3081a0b842b9850b183200d422c8a9307f217c40088dbd1d46308c61383091ee219ec16e4095812a020c0528604812b004c0048e471aaa020c12380b48107004c004805380020792009c0091c8e014c1008d55015e356c0548001001601fc009808306863dec3024053801235540578d5b01520004014800b00fe004c04183e1097a0d0c30280f7147a11ba009c01300a501fe12d8bed01c9014e004800109c215cc0294013801235540578d5b0152096c000800b09c2137c380829b0bee1bdc352801301420a6c0e5821910b21c1a009c3e102ca0d3c00983071a260a648884045883e3f44375403f8066437a016c40b0057066c77f40159bb600cc04d8372801300ac00a85f100121d54014803f035200b201fc0090f0e1df422387550052002c3c584d11abe1bdc368803f0f020b642bc84e90f1e06142e3403f801215fc3bf8755007e15e43c7824302c61c5201fc0090efa1e2c3c3875500521d1c01f878f04861704004857f02c61dfa01fc4471abe1bfc36583ab02c212da016c02d0475005600a802b8c06002411d401580121d5401480150bde06a40168604802b00247ae87870eaa00a4005878b09a217dc37b86d10d4a11643be857f0efe00ac3c0823b05b2090c7f184e9093e0052015c57f008a1dfa00ac1770e9630ca004c009007e032400a844d05fa1b5a00ac03f002a0024005807f0056085c00a8579107d01fe2bf83d7105d00fe01f8603002a06ea01fc0151066002c05d8604802b00a400481a9002a17bc016d0cf04a9005600481a9005243f43028009035217bc10d8095002a037c0168254802b095c10d40098012180c270803f01ce065c00a807f0055039e0048603001200fc064844d017a00540b783351246125403b81a50b4e33c485682c71c363b142b78fc2802b002401f84ff0016001c00a80fb01ce03b46af40e7888a039a07dc957088a17dc076c5790dee1a940ee403f8012180c004800b007e20cc05dc82d087e17dc37b86a50176095c7f18830807f086c005803f0daa17dc37b86a5002a039c2bc8fe312c9039e2bc895a812b0ef402682410cb900fe12b8008802b15e449e40098016002400a8d47012a20dc0158831009e110c07385f70dee24cc36886a50bb220b416c84e91fde0614054803e81cf00540048095005613840cb807f842a082403f852d051e32d204ac015001218141218095014f3c2c05381a5045a33c2053c5f1014e077c01c842e814f090c78581f1014b3e1c2e4842e812b002400a8d470d6600a400585f70dee1a9404a80a5030a14ec2bf817b01f60d22052c5f70dee1a94368857f04a502562bf892c802b00240058015106e00ac7798831088620b416c85f70ae61bdc41e86d10d4a048449585d909d2061403f829d006e20d203fc52d19e1005600480c90be200a40058015012a1814121807f04be1ce40ef827f034a00e414e90af0bad01fe00580290012005404a86050486032403f853b01f607540e682051fa23e1c2c281db0ac2029405386ad027e0424335815a814f09b438040a59c9205340738c7880ff00543028573007601fc2cc8f8680ff00240648ef3002a1814005809501723e1c2c280a501d2001403f8cf0814b00240648f870b0a39243568cf11f32062409f819b068a04bc0ff80a502f2))) (q (q (ReplayFast.packedGroup 6 0xbf47fa82a91c920284022849080b700b40118fcf0c0900b600880410eaa3bcc064907704be02f405c802d038a00cc0369069035e33c2020c01100461814419883702ce016c41880410bde3a0c2a484d505a611fc04486471a7501060088833105a059c02d883b1062010441b405b804618141fa802301c6008c0088605106e20b441d8537001a016c00184f109da20bc1d2817502ce20dc39280c120c634b202dc1670d0a091c41e8a9108f2418c31f84bc80af0d94848405185c601262bd882e806b3bec3768294805b0ce406e81af08b9009e01387e8805700443aa40278e0a0c3c18d8cae8047004400488388023008c3018023004e011c013800b0046004400680090f1225c449b8d470106111c4aa89470bee0e9416a86f70dfa1bfc352868f0d960fa41978a05015200840464027801a008c0098009001600443c48971126e111c2fb86ff0d9603243fb85f1005a182478d40238022003430280350056063401380230005009e012844d02de1364013910e806b1814006801100560634001807d0047008c2dd878e8057002c008860500121e244be844d009225e47798955126e162c2229019071e33ea014c593047d009e86f81c9038e07041ef8205196a33c402d828e80230044301800b001a00441218029031a1054282854f1fd62bc410580030d021c542ef81d5004e0b9c36a84511c22077c6438179057630ca014c00912c2002c4b8843d0bee1bfc365807f0de9004e26c841480230034008818d004a000c34280290daa004c01d857112c9004e00585f70dee1a942dd893d12b634a416984f9099e004c18a898080530034008818d0006008e171813080370f847544011802200240b5401180120044302897d0036008c7e28009001a17bc0d48937098e03bc06680c50b0a09ec14e85fd0e1a1be47a74023801225f44bc8961126e00244aa83cf0055006e12c8011837e1814008800d031a1e3c00d86850b7605a426580b680370044006801b07821df4012878b0f1e14f42dd802509ae04c40ab82d30bee1e147be8780803700340c680b31ead00460048788801b0024006803500221134064801b1072064c00180cb0c26029c02380bc80370034301800d002200d4064844d09fe006c014816f21be0cd4047813b07be248c011808b220d00a600d800d006a0044028807d0331006e0068011006a03b426c8066802300343018029001a180c0c780ed01be006c0088057007615c40304011801a00d4076801b00221b5400585f70dea1abc06f80950afa259449e896f1952260204ac8a11152229c65488ae8023036c008401b8036063a029c44f07b61e3200dc0ed006a002c00680df04ae014c36a85f70dea1abc04a896500c2260400d896f195224f204ac5f70dee1adc2be85710076135c04a801b082222a419883d108c2121445340ed801225f42be88ac805710fc7a786f50d5e1bf4369800b05da40642c584090056143201ac00d006a15f43b640db815a0b9c1fb40cba0220b8c27d40bd817209c2053c0c9036d01f626c807c81173ac40ce812a80fb3bcc064844d017204dc36b82bf09f2071c27940679de611340338f7921be05bc05c4067a08e0b8c0e384f880af135c1a3805f011604447db81e88037135c00d400d80ae0034416405780ae003449a405780ae019c03e80a7001a22842bb803a80fb015c033800d0016011c0b3893100fa1faa033c00d027224f202bc00d001224da006c00d106e00240068971019625dc02b8067014f135c52d80ec80af032c0068977001225c42a7800b02ce02f406d895f00ae114466a82ed12e5015e004800d12e2032c0738976801b03dc02b800d088e002c2fb86f70d4a029c41e85771025029e00488390eaa17c426b80a704be1ce481a86ad0bd608c44188e9f079a15247778606814f135c053801f02b1029e2a480a681ef00a402bc00d00ae03dc12f84d90e0103de02b860501da019e07587ee80c31b1c01d4057801a111c00580090f1203242fb86f50dfe40dc67c86cb00ae3c7423c80730e0e17ec4a3829d0b0a3e646f0405780121e2400584470bee1bfc36586f519f240dc02b81f904be1ab414e860f12d1015e4a3806708fa01ca016c5f70dfe1b2c2a9866d12d10036223800b0c0a015c00680bd0bee1bf437a86d319f21abc419883b1b4e0bb423f829d005a0d6a02bc605088e002c00680bd0a9e011c06d85f70dea1bfc67c80f708a2335403084d7208e015c71f9151166e33841ae894905da2502030c44700c200ec2bb88a680c31b2c03040f78c0a039c006c447001600242fb86ff001a25542718960801b002c22385f70dfe1b2c004800d128e01cc23f858311e1003607b800d206d03de00584470012101c11240bd8bde3a0c2a480bd19dd03b62a78b3881d7153c82340e78a9e038a00cc4d70032152c471401981f2006205dc3430175006626b801881bf152c82340cb8b5e1812020c47f09c6010438786b10bfe1b2481f40bd83520b3a05dc3e11fe638a4237401789be0ee400b40b58bde419a053c5ef213a3ef486740a58e760adc46f402b853a00aa050c0cb029a0624755409d827e1aaa04ac06f06820edc30e408982fa3492041c243014d01fe67c806188fe40fc6d3405b89be40e488382c70115010622083cf08fe355a00cc3db049d00361ec84df1d52378402f8713060e) (ReplayFast.packedGroup 6 0x142f9854d008101861f0847480bf0d0c4c4405588e60dbc7bd805f007100b60ca89cc804f360c0cc81d4804301540164017853e00da008c3d10021003e002891a801b137c6f0400b8eae02ac0058081002e2104620800f153a3634241802718122e843ef8161109a00840828603001900865ee8dbf1bbe44d4629400f8016020400b88411882003c631806104f1003e00b88410152002c11b800f02ba383c7288ba117ba1f7c6bd82bd1a2e19dc30c86430b1a0472007c0210016020400b88411882302400787570fbe03c472f8dbe801f36d42008c3b03e6061c0074061810a08447078e511742380c5ee40278016018200bc00b1d1634547d38017034216e40fd806b2232092c01381070b96320200bcd4f00163e9c12e8081002e318c61f821d04f20a8c6c68e0f1a7a051c54a8b950cb2021c03d8c7f1b1e2c5a030cd8d04f1005e0058081002e01e46a782b504f20aec6208d8d1c1e027c0488211153a2e8432c87570286028c3a0884c802f002c7d38d4f04ba005c15a82791b1a383c69e8f9b153a2e8470281430986328a00bc00b01020ad4620400b9f1e005c2d2800b0186137c0f7400b8556010412e803d1f1e005c0aa80d31a2a1ccc03083dd1646169411a822d0016020c03e8c888107005c2d28235007a0aac0208d4f01aa020c155804104ba00f400b815501a61ccc03083dd1646169411a822d00fb1bec03e40178556010412e8089006208d400b90bb0185005e01e82ab0082022c12e8733011a005c070408d80820aac0ca8d1481170aac020825d007a1ccc04480311f1e00cc07886030671022601e8f8f024e3c5c3f8407d80fa37a2005c1a10015020e15d8c34810308ac0d681b10466446c061407f800a26b203ec58b0b12225a038c4690935019e002890d0002211a031c10102310186063912280bf0784103405d89ae0d1c109806280b700144274055800200f2005c25d0015014e002884280a30014486404b800a2452024c005121d01160228047800a2422022c00503ad010e0c8810a80830014414403d800a1d5a01ac0350a6e043c0f6803d007f02c4056802c807b00d408785e11f7643fa01ac02b000a165487f803d007e00d438482430bae0e2c1a2860300020f140a4802c806b00fc00084db007a00d487f83310b2a180c0168d47058e17dc295914d0dee178405f86b7012e2444679890e807f0ebc01ed0ff0a9a20a4160907c806b10cc7e490fe805b00143bd402b800a030a014c005122d009e02380d0804b10f4236402382020d1c393910b08e6179425f804a802b009426b805f1bc20d1c0ab81e31c9a2492008c6f70dea1adc67c8122801b01c40358250801700c41138e8a801301b471e400788a209e2002c009000a096c5308005000e0bfc00440078012001407280068013002c004800504b6003474182c318710036005800504b6002461c8d3f0a6e001400585ef0012008c00680af04b630e46ad800109aa04b46de8693002209f429a829d0b0a02046b2401184b630e40578001002a092c0d585171d4a349c00880430d863c9c04082788023356c05780d908a200a42628d7706de1c72006c00b00121354002825b001a1d0c61c400d800a096c00580b50a2e00243498e6d002a03d2004c0050002001c01180af015200240084007800e0012005c005000200346ad90d3007a356c0008d55001602a4869802a801b00140068015004e008c0548001005a002c040813d0bee1bdc35283e702e100b6002800d002a009c0118001015e1d7402080af0016000451485f70dfe1b2c2c1805c804f00340028001208e155c301800d000a008c00a8027005a0b8c00580a904b600044fa85f70dee1bd437f86a519f21b2c01f803508be02ec02a81cb036a3e1a01fc1f9097a072c440857700b900b600580a900020f04015c5f70dee1a9407f4027800202bc360812903a2116200ac1911c8d00360028001001a008c05480150c06009a008c00b0021009e0048887111a029443e40239aaa001200ac00500022244004800d1aaa02a4008c0fd110d0036002825b1a86001e00080090ecd00160068009000a00ac0088839000e05bc00a844d09fe032426c90df007e0f546ed809900d641740958207033a087c0d34015800a00ac008800d000e002441c8047107e20cc00a80490bde008c12f8c391b9a0b34851402382de013c09582e3151a13141ea8333029d005600880091072001c023883f105a20ec2ab802d0a7a2a0c41882d30045001e00a8005005600440034015800a180c0158011107e014c00488390af620bc02d8015017203cc6ed803301360b8c1b9401580220014416883f008a20cc2bd882f001220e426a85ef00a200540308485098a12ec1b582c7004d0146004801100a220e2030c09d1069016e015800502e600444168009107200cc26484cb05c60e8c0af405380120014015801100a620e2022c005005600440228007889a032400380bc808b01143018004808b00440228831107620b44198009107220fc2ab8a8305a614f4011c437004501160048005002220e4020c603005b155c07140238b160f3c1768d291a76185435486a309120eb434786d319f21abc19681811fba14cc204400580461b9c008800d004618143aa8041019200b48088e830a9213541248bfd1de6151c002805b017234fc8a880e921fe)) (q (ReplayFast.packedGroup 5 0x5c26b825d1a9e02a4005822908a200dc20780c0803b000401c800d008615f440a401b800200f400b800d00860f6c6a2835910820074000803d015e3514085802b0086001c4e584f1069e0fcc067803708660e0c02740178056000400680450a6e15140038038801b011c00b800d00020092006c001001a045c010823d0059005e010802f008a011c02580a90a86045c0618067088a006c11480370046005c483404b801a045c0b7820f1d0a006e2bf801a807f006c0008056805f011c08b803f008e00340178020808f012c000805a806f013400280011095001e021800500020ebc0034035888a00d2003c0050186135c0038585210d001e3018053102a214442685830a7e111c4228cfb1aca0ea40038840806b111c03f400d801a015402880470a8600d4024800500aa011c061800d00a200c42218579001e16042bf85f700361bdc3528121009a00dc106800711690156006800100aa0164222805280b3001408b8021139a0614006800100aa014c2a182d90bee1bdc36886a51d3613a201ac5430205003600280c3022e003400080651d12091c012c57f00ad003600281170042351c061855b0062012401a843d08fe24042fb85850dfe1b2c484807300360094006804c804b10f42fb86ff0d9611fc03986f50d5e24043838221004a32a46b18696806b001408b85390a8200a401a800e80af00144224055800a211a027c0051091013600289108073001442a4031800a244a013c11b0005006e002890a800f006c003860300c6016200dc0070c06018c0268027068e43fc06b801b00aa079c6c18dd11f0618741f083070e260a4c1628f871e3e170c31340278686180c0038063004e173c30e806f07c20b140cf807114b6030a013c343009a0004003860300c603ac018836f0c3a024c013403180620d0c239804f007100c61a184730c06013400380eb00c634cc068805f00c2015c14982c50062067a030c36f0c3a360c04981ce80bf173c7d9861c80ab0d1c06b847306de079c01c404d85c60154003860300c601341a380d7003611cc0f383e100721c4c30e836f05260c1c6c182c502fe3c7c3298323022e2192026c0550582067c162804d006311cc003860300c6017c30e822300da0c1c78f803080bf38a478f80c280ab001c0208d1509e20342026c25d0081001e0348061068601540268473000e01dc027c4b50185001e1a18055000e080468a800704860102003c05f0686398419f80750c0601540278473009a05e400282b105c227d4003406186860154030805f08e6013403481e1052607f47d8803900ee175c34e8ff31cc2373403580010aaa121c061406b8bae) (q (ReplayFast.packedGroup 3 0x15f444e400b802a00dc09882d31efe019a001c00b008a000c2198447006a10342bd89a08007001c0068019002e000a00cc019001a002c26b8009000201140188067075617dc0088d2d0dea00dc23f8cf90e3e0f7402440198016003426b8007004e063400d80190afa1dba00dc007001a135c0138017831a060a005c001001d002600080450a8a003c006810f000214dc022853f00521b7c87f40078082000600680450002010c015810b002e006c03384450bee1bd467c801d0c06001c278800b05562104310801f0b0a42ec0f4806d0066044c7c3800880170034085802b003a001c2788603008a006c03384450002) (ReplayFast.packedGroup 2 0x5000201140018603000e111c0184007801a000c00380e7000e0034001801300120004005803b0bee135c3018031121a22740088583006e0174485400b8ab6030a001c0c30002000c007857b007d000e001800b04ae0082005c00d0012001c000804500161114033400b8bee1bdc352800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30230 : (runProg 6 (evenMask 217) (s30230,get4 s30230 0) p30230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h60 h63 h64 h66 h94 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u96 := (R u32 Z1606 32)
  have u33 := (R u97 Z1659 97)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u60 (R u57 Z3019 57) 60) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s30230 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4954 u27 27) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R Z5673 u100 100),Z1114,Z1114⟩,⟨Z2200,Z7443,Z2200,Z2200⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z338 7),(R Z5153 u20 20),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1391 u92 92),Z5854,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2409 63),Z7725,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3642⟩,⟨⟨Z635,Z5299,Z635,Z635⟩,⟨(R (R Z1816 u67 67) u100 100),Z6941,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2620,Z3866⟩,⟨⟨(R u1 Z817 1),(R Z5409 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),Z7197,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u54 Z2790 54) 62),(R (R Z4789 u12 12) u26 26)⟩⟩,⟨⟨⟨Z141,(R Z5065 u20 20),Z141,Z141⟩,⟨(R u7 Z1149 7),Z5713,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z7471,Z2233,Z2233⟩,Z3373⟩,⟨⟨(R u71 Z370 71),(R (R Z5196 u26 26) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z6854,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R Z2451 u127 127),Z7788,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3696⟩,⟨⟨Z680,(R Z5330 u26 26),Z680,Z680⟩,⟨Z1834,Z7009,Z1834,Z1834⟩,Z2655,(R Z4297 u26 26)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z5457 u27 27),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2030,Z7261,Z2030,Z2030⟩,Z2864,(R (R Z4809 u12 12) u27 27)⟩⟩,⟨⟨⟨Z268,(R (R Z5088 u20 20) u27 27),Z268,Z268⟩,⟨Z1220,Z5755,Z1220,Z1220⟩,⟨Z2253,Z7601,Z2253,Z2253⟩,Z3451⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5229,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u97 (R u65 Z1692 65) 97),Z6884,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨Z2489,Z7813,Z2489,Z2489⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R Z5364 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1900,Z7059,Z1900,Z1900⟩,(R u60 Z2677 60),Z4675⟩,⟨⟨Z1006,(R Z5495 u27 27),Z1006,Z1006⟩,⟨Z2076,Z7285,Z2076,Z2076⟩,(R Z2903 u64 64),(R Z4862 u12 12)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z5130 u20 20) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5793,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7700,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z583,Z5265,Z583,Z583⟩,⟨(R u97 Z1743 97),Z6902,(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨Z2560,Z7838,Z2560,Z2560⟩,Z3818⟩,⟨⟨(R u32 Z774 32),(R Z5384 u26 26),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1937,Z7126,Z1937,Z1937⟩,Z2758,(R (R Z4759 u12 12) u20 20)⟩,⟨⟨Z1051,Z5556,Z1051,Z1051⟩,⟨(R u121 (R u97 Z2126 97) 121),Z7375,(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,(R u121 Z2956 121),(R (R Z4909 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4996 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5680 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2213 u59 59),Z7457,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3322⟩,⟨⟨(R u7 Z342 7),(R Z5160 u20 20),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6716,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2420 63),Z7729,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3649⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R (R Z5315 u26 26) u27 27) u100 100),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1822,Z6945,Z1822,Z1822⟩,(R Z2635 u59 59),Z3881⟩,⟨⟨(R Z887 u20 20),(R Z5423 u27 27),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1997 7),Z7227,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2827 63),(R (R Z4793 u12 12) u26 26)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z5073 u20 20) u26 26) u27 27),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u71 Z1165 71),Z5721,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2237,Z7479,Z2237,Z2237⟩,Z3384⟩,⟨⟨Z440,(R Z5200 u26 26),Z440,Z440⟩,⟨(R Z1600 u96 96),Z6860,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2459,Z7794,Z2459,Z2459⟩,Z3712⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5336 u26 26),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1838,Z7023,Z1838,Z1838⟩,Z2659,(R Z4485 u100 100)⟩,⟨⟨Z952,(R Z5464 u27 27),Z952,Z952⟩,⟨Z2044,Z7267,Z2044,Z2044⟩,(R Z2875 u127 127),(R (R Z4839 u12 12) u100 100)⟩⟩,⟨⟨⟨Z287,(R (R Z5093 u20 20) u27 27),Z287,Z287⟩,⟨(R Z1229 u96 96),Z5762,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2269,Z7634,Z2269,Z2269⟩,Z3469⟩,⟨⟨Z529,(R Z5251 u100 100),Z529,Z529⟩,⟨(R u97 (R u65 Z1700 65) 97),Z6888,(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,⟨(R u128 Z2499 128),Z7820,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3760⟩,⟨⟨(R u71 Z736 71),(R Z5368 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u97 Z1908 97),Z7074,(R u97 Z1908 97),(R u97 Z1908 97)⟩,Z2693,(R (R Z4736 u12 12) u27 27)⟩,⟨⟨Z1015,(R Z5522 u100 100),Z1015,Z1015⟩,⟨(R Z2081 u100 100),Z7289,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u128 Z2912 128),(R Z4869 u12 12)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5134 u20 20) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5802,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2334,Z7704,Z2334,Z2334⟩,Z3550⟩,⟨⟨(R Z593 u92 92),Z5272,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6911,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R Z2584 u58 58),Z7847,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3825⟩,⟨⟨Z788,(R Z5391 u26 26),Z788,Z788⟩,⟨Z1963,Z7153,Z1963,Z1963⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4763 u12 12) u20 20)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z5655 u100 100),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7382,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2963 121),(R (R Z4937 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5044,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z5693 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2220,Z7461,Z2220,Z2220⟩,Z3337⟩,⟨⟨(R u71 Z362 71),(R Z5178 u20 20),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,Z6790,Z1487,Z1487⟩,⟨Z2431,Z7772,Z2431,Z2431⟩,Z3661⟩,⟨⟨Z654,(R (R Z5319 u26 26) u27 27),Z654,Z654⟩,⟨Z1826,Z6984,Z1826,Z1826⟩,Z2643,Z3886⟩,⟨⟨Z908,(R (R Z5445 u27 27) u100 100),Z908,Z908⟩,⟨(R u71 Z2013 71),Z7241,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z2843 63),(R (R Z4799 u12 12) u27 27)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R (R Z5078 u20 20) u26 26),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u71 Z1172 71),Z5729,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2241,Z7483,Z2241,Z2241⟩,Z3390⟩,⟨⟨Z485,(R Z5204 u26 26),Z485,Z485⟩,⟨(R (R Z1604 u96 96) u127 127),Z6866,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7801,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3719⟩,⟨⟨Z705,(R (R Z5354 u26 26) u100 100),Z705,Z705⟩,⟨Z1871,Z7029,Z1871,Z1871⟩,Z2663,Z4543⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R Z5469 u27 27),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z2053,Z7273,Z2053,Z2053⟩,(R u54 Z2879 54),(R (R Z4845 u12 12) u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5097 u20 20) u27 27),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1233 u96 96),Z5770,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7639,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3498⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z5255 u100 100),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u97 Z1706 97),Z6893,(R u97 Z1706 97),(R u97 Z1706 97)⟩,⟨(R u57 Z2509 57),Z7826,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨(R u71 Z745 71),(R Z5374 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1921 u69 69),Z7081,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R Z2713 u100 100) u124 124),(R Z4748 u12 12)⟩,⟨⟨(R Z1020 u92 92),(R Z5526 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2089 57),Z7300,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 Z2922 128),(R Z4885 u12 12)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5142 u20 20),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1381,Z5817,Z1381,Z1381⟩,⟨(R (R Z2344 u110 110) u125 125),Z7712,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3593⟩,⟨⟨(R Z597 u92 92),Z5279,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1788 u33 33),Z6924,(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2602,Z3833⟩,⟨⟨Z799,(R Z5397 u26 26),Z799,Z799⟩,⟨(R (R Z1975 u110 110) u118 118),Z7168,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 (R u54 Z2774 54) 62),(R (R Z4772 u12 12) u100 100)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z5659 u100 100),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7433,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3060 121),(R Z4943 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5061 u20 20) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5702 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2224,Z7466,Z2224,Z2224⟩,Z3355⟩,⟨⟨(R u71 Z366 71),(R Z5184 u20 20),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6849,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2440,Z7779,Z2440,Z2440⟩,Z3689⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5323 u26 26) u27 27),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1830,Z6990,Z1830,Z1830⟩,Z2647,(R Z4179 u20 20)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R (R Z5449 u27 27) u100 100),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R u71 Z2021 71),Z7247,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2855,(R (R Z4804 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5082 u20 20) u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),Z5740,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u60 Z2245 60),Z7487,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3427⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z5211 u27 27),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u32 Z1614 32),Z6876,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2485,Z7809,Z2485,Z2485⟩,Z3737⟩,⟨⟨(R u7 Z714 7),(R (R Z5358 u26 26) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1895,Z7033,Z1895,Z1895⟩,(R u60 Z2668 60),Z4607⟩,⟨⟨Z999,(R Z5484 u27 27),Z999,Z999⟩,⟨Z2059,Z7278,Z2059,Z2059⟩,Z2888,(R Z4855 u12 12)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5105 u20 20),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1254 57),Z5779,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7672,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3505⟩,⟨⟨Z576,Z5261,Z576,Z576⟩,⟨Z1726,Z6897,Z1726,Z1726⟩,⟨(R u121 (R u97 Z2541 97) 121),Z7830,(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,Z3803⟩,⟨⟨(R u71 Z751 71),(R Z5378 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1928,Z7119,Z1928,Z1928⟩,(R (R Z2718 u100 100) u124 124),(R (R Z4754 u12 12) u20 20)⟩,⟨⟨Z1025,Z5544,Z1025,Z1025⟩,⟨(R u121 Z2115 121),Z7346,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2945 57),(R Z4898 u12 12)⟩⟩,⟨⟨⟨Z334,(R Z5148 u20 20),Z334,Z334⟩,⟨Z1387,Z5824,Z1387,Z1387⟩,⟨Z2401,Z7716,Z2401,Z2401⟩,Z3620⟩,⟨⟨Z615,Z5288,Z615,Z615⟩,⟨(R u97 Z1802 97),Z6935,(R u97 Z1802 97),(R u97 Z1802 97)⟩,(R (R Z2611 u118 118) u122 122),Z3860⟩,⟨⟨(R Z808 u96 96),(R Z5403 u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1984 7),Z7191,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u54 Z2783 54) 62),(R Z4781 u12 12)⟩,⟨⟨(R u54 Z1095 54),(R Z5666 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2189,Z7439,Z2189,Z2189⟩,(R u63 Z3231 63),(R Z4947 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4955 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1123 u94 94),(R Z5674 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,Z7453,Z2207,Z2207⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u7 Z339 7),(R Z5157 u20 20),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1392 u92 92),Z5857,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 Z2411 63),Z7726,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3644⟩,⟨⟨Z641,Z5300,Z641,Z641⟩,⟨Z1819,Z6942,Z1819,Z1819⟩,Z2623,Z3868⟩,⟨⟨(R u1 Z823 1),(R Z5412 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z7198,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u54 Z2792 54) 62),(R (R Z4790 u12 12) u26 26)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5066 u20 20),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1158 71),Z5714,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2234,Z7472,Z2234,Z2234⟩,Z3375⟩,⟨⟨Z386,(R Z5197 u26 26),Z386,Z386⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6856,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R Z2452 u127 127),Z7791,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3707⟩,⟨⟨Z683,(R Z5331 u26 26),Z683,Z683⟩,⟨Z1835,Z7012,Z1835,Z1835⟩,Z2656,(R Z4299 u26 26)⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z5458 u27 27),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z2036,Z7264,Z2036,Z2036⟩,(R Z2872 u127 127),(R (R Z4810 u12 12) u27 27)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5090 u20 20) u27 27) u100 100),Z269,Z269⟩,⟨Z1221,Z5757,Z1221,Z1221⟩,⟨(R u60 Z2254 60),Z7627,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3452⟩,⟨⟨(R Z519 u27 27),Z5232,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u97 (R u65 Z1694 65) 97),Z6885,(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,⟨(R u128 Z2490 128),Z7814,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3757⟩,⟨⟨(R u7 Z723 7),(R Z5365 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u97 Z1902 97),Z7060,(R u97 Z1902 97),(R u97 Z1902 97)⟩,(R u60 Z2680 60),Z4695⟩,⟨⟨Z1008,(R Z5496 u27 27),Z1008,Z1008⟩,⟨(R Z2077 u100 100),Z7286,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u128 Z2909 128),(R Z4864 u12 12)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5131 u20 20) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1322,Z5796,Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u61 61),Z7701,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3545⟩,⟨⟨Z585,Z5269,Z585,Z585⟩,⟨(R u97 Z1744 97),Z6906,(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨(R u54 Z2572 54),Z7843,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3821⟩,⟨⟨(R u32 Z778 32),(R Z5386 u26 26),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u54 Z1943 54),Z7127,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2761,(R (R Z4760 u12 12) u20 20)⟩,⟨⟨Z1053,Z5572,Z1053,Z1053⟩,⟨Z2136,Z7376,Z2136,Z2136⟩,(R u121 Z2957 121),(R Z4921 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5015,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5681 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2214 u59 59),Z7458,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3326⟩,⟨⟨(R u7 Z343 7),(R Z5168 u20 20),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6732,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2423,Z7730,Z2423,Z2423⟩,Z3651⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z5316 u26 26) u27 27),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1823,Z6971,Z1823,Z1823⟩,(R Z2637 u59 59),Z3882⟩,⟨⟨Z901,(R Z5425 u27 27),Z901,Z901⟩,⟨(R u71 Z2007 71),Z7237,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z2830 63),(R (R Z4794 u12 12) u26 26)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5074 u20 20) u26 26),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1167 71),Z5722,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2238,Z7480,Z2238,Z2238⟩,Z3385⟩,⟨⟨Z478,(R Z5201 u26 26),Z478,Z478⟩,⟨(R (R Z1601 u96 96) u127 127),Z6861,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2461,Z7798,Z2461,Z2461⟩,Z3713⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5337 u26 26),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1839,Z7024,Z1839,Z1839⟩,Z2660,(R Z4495 u100 100)⟩,⟨⟨Z961,(R Z5465 u27 27),Z961,Z961⟩,⟨Z2047,Z7269,Z2047,Z2047⟩,(R Z2876 u127 127),(R (R Z4840 u12 12) u100 100)⟩⟩,⟨⟨⟨Z288,(R (R Z5094 u20 20) u27 27),Z288,Z288⟩,⟨(R Z1230 u96 96),Z5763,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2272,Z7635,Z2272,Z2272⟩,Z3470⟩,⟨⟨Z538,(R Z5252 u100 100),Z538,Z538⟩,⟨(R u97 (R u65 Z1701 65) 97),Z6889,(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨(R u128 Z2500 128),Z7823,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3762⟩,⟨⟨(R u71 Z739 71),(R Z5369 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u97 Z1909 97),Z7075,(R u97 Z1909 97),(R u97 Z1909 97)⟩,Z2696,(R Z4742 u12 12)⟩,⟨⟨(R Z1017 u92 92),(R Z5523 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2082 u100 100),Z7290,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u128 Z2913 128),(R Z4870 u12 12)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5135 u20 20) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5803,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2336,Z7705,Z2336,Z2336⟩,Z3551⟩,⟨⟨Z594,Z5273,Z594,Z594⟩,⟨Z1765,Z6912,Z1765,Z1765⟩,⟨Z2589,Z7849,Z2589,Z2589⟩,Z3826⟩,⟨⟨Z791,(R Z5392 u26 26),Z791,Z791⟩,⟨(R (R Z1971 u110 110) u118 118),Z7157,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4764 u12 12) u20 20)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z5656 u100 100),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2166,Z7392,Z2166,Z2166⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4940 u26 26) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5057 u20 20) u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R Z5694 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2221,Z7463,Z2221,Z2221⟩,Z3351⟩,⟨⟨(R u71 Z363 71),(R Z5179 u20 20),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1490,Z6791,Z1490,Z1490⟩,⟨Z2432,Z7774,Z2432,Z2432⟩,Z3663⟩,⟨⟨Z657,(R (R Z5320 u26 26) u27 27),Z657,Z657⟩,⟨Z1827,Z6985,Z1827,Z1827⟩,Z2644,(R Z4031 u12 12)⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R (R Z5446 u27 27) u100 100),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨(R u71 Z2016 71),Z7243,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2848,(R (R (R Z4801 u12 12) u27 27) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z5079 u20 20) u26 26),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u71 Z1174 71),Z5734,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z7484,Z2242,Z2242⟩,Z3422⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z5205 u26 26),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R Z1605 u127 127),Z6867,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7802,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3722⟩,⟨⟨(R u7 Z707 7),(R (R Z5355 u26 26) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,Z7030,Z1879,Z1879⟩,Z2664,Z4571⟩,⟨⟨(R Z968 u67 67),(R Z5474 u27 27),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z2054,Z7274,Z2054,Z2054⟩,(R u54 Z2881 54),(R Z4849 u12 12)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z5098 u20 20) u27 27),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1234 u96 96),Z5774,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2290 u100 100),Z7656,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3500⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5258,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1712,Z6894,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z7827,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R u71 Z746 71),(R Z5375 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,Z7107,Z1924,Z1924⟩,(R Z2715 u100 100),(R (R Z4751 u12 12) u20 20)⟩,⟨⟨(R Z1021 u92 92),Z5533,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2095 57),Z7302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2923,(R Z4886 u12 12)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5143 u20 20),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,Z5818,Z1384,Z1384⟩,⟨(R (R Z2345 u110 110) u125 125),Z7713,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3596⟩,⟨⟨(R Z598 u92 92),Z5281,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1789 u33 33),Z6925,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R (R Z2607 u118 118) u122 122),Z3854⟩,⟨⟨Z802,(R Z5398 u26 26),Z802,Z802⟩,⟨(R (R Z1976 u110 110) u118 118),Z7173,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4774 u12 12)⟩,⟨⟨Z1076,(R Z5660 u100 100),Z1076,Z1076⟩,⟨(R Z2186 u122 122),Z7435,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3069 u124 124) u127 127),(R Z4944 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5062 u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z5708,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,Z7467,Z2226,Z2226⟩,Z3357⟩,⟨⟨(R u71 Z367 71),(R Z5187 u20 20),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6851,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2448 u127 127),Z7780,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3690⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5324 u26 26) u27 27),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1831,Z6991,Z1831,Z1831⟩,Z2649,Z4235⟩,⟨⟨Z917,(R (R Z5450 u27 27) u100 100),Z917,Z917⟩,⟨(R u71 Z2022 71),Z7257,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2857,(R (R Z4805 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5083 u20 20) u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1209,Z5747,Z1209,Z1209⟩,⟨Z2247,Z7535,Z2247,Z2247⟩,Z3428⟩,⟨⟨Z493,(R Z5216 u27 27),Z493,Z493⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6878,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u128 Z2486 128),Z7810,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3738⟩,⟨⟨(R u7 Z716 7),(R (R Z5359 u26 26) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1897 u33 33),Z7042,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u60 Z2671 60),Z4631⟩,⟨⟨Z1000,(R Z5488 u27 27),Z1000,Z1000⟩,⟨Z2070,Z7282,Z2070,Z2070⟩,(R u54 Z2890 54),(R Z4856 u12 12)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5127 u20 20) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1265 121),Z5790,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7683,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3506⟩,⟨⟨Z577,Z5262,Z577,Z577⟩,⟨Z1729,Z6898,Z1729,Z1729⟩,⟨(R u121 Z2544 121),Z7831,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3805⟩,⟨⟨Z754,(R Z5379 u26 26),Z754,Z754⟩,⟨Z1931,Z7120,Z1931,Z1931⟩,Z2719,(R (R (R Z4756 u12 12) u20 20) u100 100)⟩,⟨⟨Z1044,Z5545,Z1044,Z1044⟩,⟨(R u121 (R u97 Z2117 97) 121),Z7349,(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,(R u57 Z2947 57),(R Z4904 u20 20)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5150 u20 20),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1388 u92 92),Z5825,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2402,Z7717,Z2402,Z2402⟩,Z3632⟩,⟨⟨Z625,Z5289,Z625,Z625⟩,⟨(R u97 Z1803 97),Z6937,(R u97 Z1803 97),(R u97 Z1803 97)⟩,(R (R Z2612 u118 118) u122 122),Z3861⟩,⟨⟨(R Z809 u96 96),(R Z5404 u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1986 7),Z7193,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u54 Z2786 54) 62),(R (R (R Z4784 u12 12) u26 26) u27 27)⟩,⟨⟨Z1103,(R Z5668 u100 100),Z1103,Z1103⟩,⟨Z2194,Z7440,Z2194,Z2194⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4948 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4960 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5676 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2210 u59 59),Z7454,(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨(R u7 Z340 7),(R Z5158 u20 20),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,Z6713,Z1447,Z1447⟩,⟨(R u63 Z2413 63),Z7727,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3645⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5307,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1820,Z6943,Z1820,Z1820⟩,Z2632,Z3875⟩,⟨⟨Z864,(R (R Z5419 u27 27) u100 100),Z864,Z864⟩,⟨(R u7 Z1995 7),Z7200,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2825,(R (R Z4791 u12 12) u26 26)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5068 u20 20),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1161 71),Z5717,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2235,Z7473,Z2235,Z2235⟩,Z3380⟩,⟨⟨(R u1 Z389 1),(R Z5198 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1590,Z6858,Z1590,Z1590⟩,⟨(R Z2453 u127 127),Z7792,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3708⟩,⟨⟨Z689,(R Z5333 u26 26),Z689,Z689⟩,⟨Z1836,Z7017,Z1836,Z1836⟩,Z2657,(R Z4351 u27 27)⟩,⟨⟨Z948,(R Z5460 u27 27),Z948,Z948⟩,⟨Z2041,Z7265,Z2041,Z2041⟩,(R Z2873 u127 127),(R Z4820 u12 12)⟩⟩,⟨⟨⟨Z270,(R (R Z5091 u20 20) u27 27),Z270,Z270⟩,⟨Z1224,Z5758,Z1224,Z1224⟩,⟨(R u60 Z2256 60),Z7628,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3454⟩,⟨⟨Z525,(R Z5247 u100 100),Z525,Z525⟩,⟨(R u97 (R u65 Z1695 65) 97),Z6886,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨(R u128 Z2497 128),Z7815,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3758⟩,⟨⟨(R u7 Z725 7),(R Z5366 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u97 Z1903 97),Z7061,(R u97 Z1903 97),(R u97 Z1903 97)⟩,(R u60 Z2683 60),Z4699⟩,⟨⟨Z1009,(R Z5499 u27 27),Z1009,Z1009⟩,⟨(R Z2078 u100 100),Z7287,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2910,(R Z4865 u12 12)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5132 u20 20) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5797,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7702,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z587,Z5270,Z587,Z587⟩,⟨(R u97 Z1746 97),Z6909,(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨Z2576,Z7844,Z2576,Z2576⟩,Z3823⟩,⟨⟨(R Z780 u12 12),(R Z5387 u26 26),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1951,Z7145,Z1951,Z1951⟩,Z2764,(R (R Z4761 u12 12) u20 20)⟩,⟨⟨Z1058,Z5573,Z1058,Z1058⟩,⟨(R (R Z2157 u46 46) u58 58),Z7377,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2961 121),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5017,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R Z5683 u100 100),Z1129,Z1129⟩,⟨Z2216,Z7459,Z2216,Z2216⟩,Z3328⟩,⟨⟨(R u7 Z344 7),(R Z5172 u20 20),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6733,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,Z7769,Z2428,Z2428⟩,Z3653⟩,⟨⟨Z652,(R (R Z5317 u26 26) u27 27),Z652,Z652⟩,⟨Z1824,Z6981,Z1824,Z1824⟩,(R Z2638 u59 59),Z3883⟩,⟨⟨Z903,(R (R Z5443 u27 27) u100 100),Z903,Z903⟩,⟨(R u71 Z2010 71),Z7239,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 Z2836 63),(R (R Z4795 u12 12) u26 26)⟩⟩,⟨⟨⟨Z184,(R (R (R Z5076 u20 20) u26 26) u100 100),Z184,Z184⟩,⟨(R u71 Z1169 71),Z5726,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2239,Z7481,Z2239,Z2239⟩,Z3386⟩,⟨⟨Z479,(R Z5202 u26 26),Z479,Z479⟩,⟨(R (R Z1602 u96 96) u127 127),Z6864,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2463,Z7799,Z2463,Z2463⟩,Z3715⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5352 u26 26) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1842,Z7025,Z1842,Z1842⟩,Z2661,(R Z4501 u100 100)⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R Z5466 u27 27),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z2049,Z7271,Z2049,Z2049⟩,(R Z2877 u127 127),(R (R Z4842 u12 12) u100 100)⟩⟩,⟨⟨⟨Z289,(R (R Z5095 u20 20) u27 27),Z289,Z289⟩,⟨Z1231,Z5768,Z1231,Z1231⟩,⟨Z2275,Z7636,Z2275,Z2275⟩,Z3472⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z5253 u100 100),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u97 (R u65 Z1703 65) 97),Z6890,(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,⟨(R Z2502 u110 110),Z7824,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3763⟩,⟨⟨(R u71 Z740 71),(R Z5370 u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1911,Z7077,Z1911,Z1911⟩,Z2699,(R Z4745 u12 12)⟩,⟨⟨(R Z1018 u92 92),(R Z5524 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2083,Z7298,Z2083,Z2083⟩,Z2914,(R Z4873 u12 12)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5138 u20 20),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,Z5804,Z1378,Z1378⟩,⟨Z2339,Z7707,Z2339,Z2339⟩,Z3589⟩,⟨⟨(R Z595 u92 92),Z5274,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1773,Z6916,Z1773,Z1773⟩,⟨Z2590,Z7850,Z2590,Z2590⟩,Z3829⟩,⟨⟨Z795,(R Z5393 u26 26),Z795,Z795⟩,⟨(R Z1973 u118 118),Z7158,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4768 u12 12) u26 26)⟩,⟨⟨(R Z1073 u69 69),(R Z5657 u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2177,Z7408,Z2177,Z2177⟩,(R u121 Z3058 121),(R Z4941 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5058 u20 20) u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R Z5695 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2222,Z7464,Z2222,Z2222⟩,Z3352⟩,⟨⟨(R u71 Z364 71),(R Z5180 u20 20),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6835,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2434,Z7777,Z2434,Z2434⟩,Z3665⟩,⟨⟨Z663,(R (R Z5321 u26 26) u27 27),Z663,Z663⟩,⟨Z1828,Z6987,Z1828,Z1828⟩,Z2645,Z4103⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R (R Z5447 u27 27) u100 100),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨(R u71 Z2018 71),Z7244,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2852,(R (R Z4802 u12 12) u27 27)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z5080 u20 20) u26 26),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u71 Z1175 71),Z5738,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,Z7485,Z2243,Z2243⟩,Z3424⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z5208 u27 27),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6874,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7804,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R u7 Z710 7),(R (R Z5356 u26 26) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1893 u33 33),Z7031,(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2665,Z4595⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z5477 u27 27),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z2055,Z7275,Z2055,Z2055⟩,Z2884,(R Z4852 u12 12)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z5099 u20 20) u27 27),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1235,Z5775,Z1235,Z1235⟩,⟨(R Z2291 u124 124),Z7658,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3501⟩,⟨⟨Z573,Z5259,Z573,Z573⟩,⟨Z1723,Z6895,Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z7828,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3795⟩,⟨⟨(R u71 Z748 71),(R Z5376 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1925,Z7111,Z1925,Z1925⟩,(R (R Z2716 u100 100) u124 124),(R (R (R Z4752 u12 12) u20 20) u26 26)⟩,⟨⟨(R Z1022 u92 92),Z5542,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2099 57),Z7332,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u128 Z2924 128),(R Z4889 u12 12)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5144 u20 20),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1385,Z5820,Z1385,Z1385⟩,⟨(R (R Z2346 u110 110) u125 125),Z7714,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3613⟩,⟨⟨Z599,Z5282,Z599,Z599⟩,⟨Z1790,Z6931,Z1790,Z1790⟩,(R (R Z2608 u118 118) u122 122),Z3858⟩,⟨⟨(R Z805 u96 96),(R Z5399 u26 26),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1977,Z7179,Z1977,Z1977⟩,(R u62 (R u54 Z2780 54) 62),(R Z4778 u12 12)⟩,⟨⟨Z1077,(R Z5663 u100 100),Z1077,Z1077⟩,⟨(R (R Z2187 u110 110) u122 122),Z7436,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u60 (R u28 Z3091 28) 60),(R Z4945 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5063 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5711,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2228,Z7469,Z2228,Z2228⟩,Z3359⟩,⟨⟨(R u71 Z368 71),(R (R Z5193 u26 26) u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1553,Z6852,Z1553,Z1553⟩,⟨Z2449,Z7783,Z2449,Z2449⟩,Z3691⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5328 u26 26) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1832,Z7005,Z1832,Z1832⟩,Z2651,(R Z4269 u26 26)⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5451 u27 27) u100 100),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u71 Z2023 71),Z7258,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2858,(R (R Z4806 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5084 u20 20) u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1212,Z5753,Z1212,Z1212⟩,⟨(R u60 Z2248 60),Z7537,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3430⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5218 u27 27),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6879,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2487,Z7811,Z2487,Z2487⟩,Z3739⟩,⟨⟨(R u7 Z719 7),(R (R Z5360 u26 26) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u97 Z1898 97),Z7053,(R u97 Z1898 97),(R u97 Z1898 97)⟩,Z2672,Z4635⟩,⟨⟨Z1002,(R Z5490 u27 27),Z1002,Z1002⟩,⟨Z2071,Z7283,Z2071,Z2071⟩,(R u54 Z2891 54),(R Z4859 u12 12)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5128 u20 20) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),Z5791,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z7684,Z2295,Z2295⟩,Z3517⟩,⟨⟨Z579,Z5263,Z579,Z579⟩,⟨(R Z1734 u33 33),Z6899,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u121 (R u97 Z2547 97) 121),Z7834,(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,Z3806⟩,⟨⟨Z758,(R Z5382 u26 26),Z758,Z758⟩,⟨(R u54 Z1934 54),Z7121,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2735,(R (R Z4757 u12 12) u20 20)⟩,⟨⟨Z1046,Z5548,Z1046,Z1046⟩,⟨(R u121 Z2121 121),Z7366,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z4905 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5151 u20 20),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u92 92),Z5838,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2404 63),Z7719,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3633⟩,⟨⟨Z628,Z5292,Z628,Z628⟩,⟨(R u97 Z1805 97),Z6938,(R u97 Z1805 97),(R u97 Z1805 97)⟩,Z2613,Z3862⟩,⟨⟨(R Z810 u96 96),(R Z5405 u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1987 7),Z7194,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u54 Z2787 54) 62),(R (R (R Z4787 u12 12) u26 26) u100 100)⟩,⟨⟨Z1105,(R Z5669 u100 100),Z1105,Z1105⟩,⟨Z2196,Z7441,Z2196,Z2196⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4949 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4962 u27 27),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5677 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2212 u59 59),Z7456,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3318⟩,⟨⟨(R u7 Z341 7),(R Z5159 u20 20),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6715,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2414,Z7728,Z2414,Z2414⟩,Z3647⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z5313 u26 26) u27 27),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1821,Z6944,Z1821,Z1821⟩,(R Z2634 u59 59),Z3880⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5421 u27 27),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1996 7),Z7201,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2826,(R (R Z4792 u12 12) u26 26)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5070 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1163 71),Z5720,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2236,Z7477,Z2236,Z2236⟩,Z3382⟩,⟨⟨(R u1 Z398 1),(R Z5199 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1591,Z6859,Z1591,Z1591⟩,⟨Z2454,Z7793,Z2454,Z2454⟩,Z3710⟩,⟨⟨(R Z699 u94 94),(R Z5334 u26 26),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1837,Z7021,Z1837,Z1837⟩,Z2658,Z4403⟩,⟨⟨Z950,(R Z5461 u27 27),Z950,Z950⟩,⟨Z2042,Z7266,Z2042,Z2042⟩,Z2874,(R (R Z4838 u12 12) u100 100)⟩⟩,⟨⟨⟨Z271,(R (R Z5092 u20 20) u27 27),Z271,Z271⟩,⟨Z1227,Z5761,Z1227,Z1227⟩,⟨(R u60 Z2259 60),Z7630,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3458⟩,⟨⟨Z526,(R Z5248 u100 100),Z526,Z526⟩,⟨(R u97 (R u65 Z1698 65) 97),Z6887,(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨Z2498,Z7818,Z2498,Z2498⟩,Z3759⟩,⟨⟨(R u71 Z733 71),(R Z5367 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1905,Z7073,Z1905,Z1905⟩,(R Z2689 u20 20),(R (R Z4735 u12 12) u26 26)⟩,⟨⟨Z1012,(R Z5503 u27 27),Z1012,Z1012⟩,⟨(R Z2079 u100 100),Z7288,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2911,(R Z4868 u12 12)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5133 u20 20) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5799,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7703,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z590,Z5271,Z590,Z590⟩,⟨Z1755,Z6910,Z1755,Z1755⟩,⟨(R u54 Z2579 54),Z7845,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3824⟩,⟨⟨Z785,(R Z5390 u26 26),Z785,Z785⟩,⟨Z1954,Z7150,Z1954,Z1954⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4762 u12 12) u20 20)⟩,⟨⟨Z1064,Z5574,Z1064,Z1064⟩,⟨(R (R Z2159 u46 46) u58 58),Z7378,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2962 121),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5042,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R Z5687 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2217,Z7460,Z2217,Z2217⟩,Z3335⟩,⟨⟨(R u71 Z361 71),(R Z5174 u20 20),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1484,Z6764,Z1484,Z1484⟩,⟨Z2429,Z7771,Z2429,Z2429⟩,Z3656⟩,⟨⟨Z653,(R (R Z5318 u26 26) u27 27),Z653,Z653⟩,⟨Z1825,Z6983,Z1825,Z1825⟩,Z2640,Z3885⟩,⟨⟨Z905,(R (R Z5444 u27 27) u100 100),Z905,Z905⟩,⟨(R u71 Z2012 71),Z7240,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 Z2840 63),(R (R Z4796 u12 12) u26 26)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z5077 u20 20) u26 26),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u71 Z1171 71),Z5728,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2240,Z7482,Z2240,Z2240⟩,Z3388⟩,⟨⟨Z482,(R Z5203 u26 26),Z482,Z482⟩,⟨(R (R Z1603 u96 96) u127 127),Z6865,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2472,Z7800,Z2472,Z2472⟩,Z3716⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5353 u26 26) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1844,Z7028,Z1844,Z1844⟩,Z2662,Z4535⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R Z5467 u27 27),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z2052,Z7272,Z2052,Z2052⟩,Z2878,(R (R Z4843 u12 12) u100 100)⟩⟩,⟨⟨⟨Z293,(R (R Z5096 u20 20) u27 27),Z293,Z293⟩,⟨(R Z1232 u96 96),Z5769,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2281,Z7638,Z2281,Z2281⟩,Z3489⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z5254 u100 100),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u97 (R u65 Z1704 65) 97),Z6892,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨Z2507,Z7825,Z2507,Z2507⟩,Z3764⟩,⟨⟨(R u71 Z742 71),(R Z5373 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u97 Z1914 97),Z7080,(R u97 Z1914 97),(R u97 Z1914 97)⟩,Z2705,(R Z4747 u12 12)⟩,⟨⟨Z1019,(R Z5525 u100 100),Z1019,Z1019⟩,⟨(R u57 Z2086 57),Z7299,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 Z2921 128),(R Z4876 u12 12)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5139 u20 20),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,Z5811,Z1379,Z1379⟩,⟨(R (R Z2342 u110 110) u125 125),Z7708,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R Z596 u92 92),Z5277,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1787 u33 33),Z6923,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2596,Z7851,Z2596,Z2596⟩,Z3830⟩,⟨⟨Z797,(R Z5394 u26 26),Z797,Z797⟩,⟨(R (R Z1974 u110 110) u118 118),Z7166,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z2771 u125 125),(R (R Z4769 u12 12) u27 27)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z5658 u100 100),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7423,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z3059 121),(R Z4942 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5059 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5699 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2223,Z7465,Z2223,Z2223⟩,Z3353⟩,⟨⟨(R u71 Z365 71),(R Z5183 u20 20),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6848,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2438,Z7778,Z2438,Z2438⟩,Z3668⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5322 u26 26) u27 27),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1829,Z6988,Z1829,Z1829⟩,Z2646,(R Z4171 u20 20)⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R (R Z5448 u27 27) u100 100),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨(R u71 Z2019 71),Z7246,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2854,(R (R Z4803 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5081 u20 20) u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z5739,Z1182,Z1182⟩,⟨Z2244,Z7486,Z2244,Z2244⟩,Z3425⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R (R Z5210 u27 27) u100 100),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6875,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7808,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u7 Z713 7),(R (R Z5357 u26 26) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1894 u33 33),Z7032,(R Z1894 u33 33),(R Z1894 u33 33)⟩,Z2666,Z4603⟩,⟨⟨Z997,(R Z5482 u27 27),Z997,Z997⟩,⟨Z2058,Z7277,Z2058,Z2058⟩,Z2885,(R Z4853 u12 12)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z5103 u20 20) u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u57 Z1253 57),Z5776,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7668,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3503⟩,⟨⟨Z574,Z5260,Z574,Z574⟩,⟨Z1724,Z6896,Z1724,Z1724⟩,⟨(R u121 Z2538 121),Z7829,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3799⟩,⟨⟨(R u71 Z749 71),(R Z5377 u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u54 Z1927 54),Z7117,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R Z2717 u100 100) u124 124),(R (R (R Z4753 u12 12) u20 20) u27 27)⟩,⟨⟨Z1023,Z5543,Z1023,Z1023⟩,⟨(R u121 Z2112 121),Z7336,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2927 u118 118),(R Z4891 u12 12)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5145 u20 20),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1386,Z5823,Z1386,Z1386⟩,⟨(R Z2347 u125 125),Z7715,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3615⟩,⟨⟨Z609,Z5286,Z609,Z609⟩,⟨(R Z1791 u33 33),Z6934,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R Z2610 u122 122),Z3859⟩,⟨⟨(R Z807 u96 96),(R Z5400 u26 26),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1981 7),Z7183,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4780 u12 12)⟩,⟨⟨Z1079,(R Z5665 u100 100),Z1079,Z1079⟩,⟨(R (R Z2188 u110 110) u122 122),Z7437,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R u60 (R (R Z3092 u58 58) u59 59) 60) u64 64),(R Z4946 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5064 u20 20),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z5712,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2230,Z7470,Z2230,Z2230⟩,Z3372⟩,⟨⟨(R u71 Z369 71),(R Z5194 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6853,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R Z2450 u127 127),Z7787,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3692⟩,⟨⟨Z679,(R Z5329 u26 26),Z679,Z679⟩,⟨Z1833,Z7007,Z1833,Z1833⟩,Z2652,(R Z4295 u26 26)⟩,⟨⟨(R Z940 u20 20),(R Z5454 u27 27),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2024,Z7260,Z2024,Z2024⟩,Z2863,(R (R Z4807 u12 12) u27 27)⟩⟩,⟨⟨⟨Z247,(R (R Z5085 u20 20) u26 26),Z247,Z247⟩,⟨Z1215,Z5754,Z1215,Z1215⟩,⟨(R u60 Z2250 60),Z7584,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3445⟩,⟨⟨(R Z515 u12 12),(R Z5219 u27 27),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u97 (R u65 Z1689 65) 97),Z6880,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨(R u128 Z2488 128),Z7812,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3741⟩,⟨⟨(R u7 Z720 7),(R Z5363 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1899,Z7057,Z1899,Z1899⟩,(R u60 Z2674 60),Z4655⟩,⟨⟨Z1003,(R Z5494 u27 27),Z1003,Z1003⟩,⟨Z2072,Z7284,Z2072,Z2072⟩,Z2897,(R Z4861 u12 12)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5129 u20 20) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1274 121),Z5792,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z7698,Z2310,Z2310⟩,Z3519⟩,⟨⟨Z581,Z5264,Z581,Z581⟩,⟨(R Z1735 u33 33),Z6900,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u121 (R u97 Z2550 97) 121),Z7837,(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,Z3808⟩,⟨⟨(R u32 Z768 32),(R Z5383 u26 26),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u54 Z1936 54),Z7123,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R Z2745 u61 61),(R (R Z4758 u12 12) u20 20)⟩,⟨⟨Z1049,Z5553,Z1049,Z1049⟩,⟨(R u121 (R u97 Z2123 97) 121),Z7368,(R u121 (R u97 Z2123 97) 121),(R u121 (R u97 Z2123 97) 121)⟩,(R u121 Z2955 121),(R (R Z4906 u20 20) u27 27)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5152 u20 20),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1390 u92 92),Z5839,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2407 63),Z7723,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3635⟩,⟨⟨Z629,Z5294,Z629,Z629⟩,⟨Z1808,Z6939,Z1808,Z1808⟩,Z2619,Z3863⟩,⟨⟨(R u1 Z814 1),(R Z5408 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),Z7195,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u54 Z2789 54) 62),(R (R Z4788 u12 12) u26 26)⟩,⟨⟨Z1108,(R Z5672 u100 100),Z1108,Z1108⟩,⟨Z2198,Z7442,Z2198,Z2198⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z4952 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30230 ok30230)
