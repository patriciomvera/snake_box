import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s26485 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963853891194765336) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 963870383869182006) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192777) (lf 7231916385199915925512) (lf 62128917192777) (lf 62128917192777)) (lf 811091)) (node (node (lf 112161730035853) (lf 6715389554328785485864) (lf 112161730035853) (lf 112161730035853)) (node (lf 132504104607913) (lf 954868682172563520) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769431) (lf 7674611223571009454092) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 48929945346057) (lf 954855488033030184) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705591) (lf 963882478497087564) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479638) (lf 7969849211738563002400) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3490133)) (node (node (lf 15100813465) (lf 9371900847131911159852) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821735768226848774) (lf 1035951066443448416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 7969903274725300846660) (lf 66527500755017) (lf 66527500755017)) (lf 7084306412609045069848))) (node (node (node (lf 1597603) (lf 6346436651858344083484) (lf 1597603) (lf 1597603)) (node (lf 1044931881915941000) (lf 864793387868880954) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14295916739) (lf 7969885227341442498568) (lf 14295916739) (lf 14295916739)) (lf 8523800663)) (node (node (lf 5436088337) (lf 7822239234749645635624) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1035933475465379904) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509781) (lf 6125012668180596998164) (lf 123709622509781) (lf 123709622509781)) (lf 3211559)) (node (node (lf 119307280490633) (lf 1035920281325846568) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 963886875201421396) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 7969786163542802956324) (lf 123709622460577) (lf 123709622460577)) (lf 3440993)) (node (node (lf 15235080355) (lf 8855473077860397006892) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 1144046255204139120) (lf 48933166964745) (lf 48933166964745)) (lf 132506789404841) (lf 774702705502683160))) (node (node (node (lf 11074117765) (lf 819740900799725596) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 7896161328929044070458) (lf 97318390292645) (lf 97318390292645)) (node (lf 972894631594852500) (lf 6051198665889813790732) (lf 972894631594852500) (lf 972894631594852500)) (lf 1720444884563640414)) (node (node (lf 10182728842672787832836) (lf 7527136365566029725736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 855784546461073558) (lf 116554944118856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698569931) (lf 8560036930209727168534) (lf 14698569931) (lf 14698569931)) (lf 3309881)) (node (node (lf 18143888236557) (lf 9371783753541599313964) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 9372026969911710318676) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 8560226090190170095654) (lf 61029942616103) (lf 61029942616103)) (lf 3506547)) (node (node (lf 56628540203047) (lf 8265006136212335362102) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 8559955857719852957704) (lf 13758980291) (lf 13758980291)) (lf 925741) (lf 864774696171208728))) (node (node (node (lf 10201669764) (lf 1144000075715379228) (lf 10201669764) (lf 10201669764)) (node (lf 4228243495) (lf 981890277923422272) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 8191029985643268849676) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 10256777044238822162438) (lf 1035920280117641256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1405189058061467672) (lf 123153356161096) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 53332690034767) (lf 7010483408616565243930) (lf 53332690034767) (lf 53332690034767)) (lf 3162439)) (node (node (lf 1826971) (lf 94564711465004) (lf 1826971) (lf 1826971)) (node (lf 97926681079912863791333380) (lf 1080981566367072342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 7305793463174249873470) (lf 135805726941351) (lf 135805726941351)) (lf 3539327)) (node (node (lf 26940786663461) (lf 7896125297933001785398) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 7305631303900850290696) (lf 13758931085) (lf 13758931085)) (lf 1974385) (lf 83570937364504)))) (node (node (node (node (lf 155659) (lf 9371927857734559154200) (lf 155659) (lf 155659)) (node (lf 128104447402149) (lf 8855446061760190873654) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553901350691461298487312) (lf 7231979435594699227144) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2023635)) (node (node (lf 647185) (lf 7527046293573482151976) (lf 647185) (lf 647185)) (node (lf 131954281685160) (lf 963875880085143616) (lf 131954281685160) (lf 131954281685160)) (node (lf 66526426882073) (lf 8560081960708442816524) (lf 66526426882073) (lf 66526426882073)) (lf 3244315)) (node (node (lf 5972893717) (lf 963862685945610280) (lf 5972893717) (lf 5972893717)) (node (lf 11732696719070832541742) (lf 8855446073854818779212) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 53332689952801) (lf 7674728328156437577760) (lf 53332689952801) (lf 53332689952801)) (lf 3424599)) (node (node (lf 123708011454617) (lf 981879283478380588) (lf 123708011454617) (lf 123708011454617)) (node (lf 15436669122) (lf 1035951067651424352) (lf 15436669122) (lf 15436669122)) (node (lf 62129454227529) (lf 8560262135479863541828) (lf 62129454227529) (lf 62129454227529)) (lf 7895963151853741735960))) (node (node (node (lf 1409359877) (lf 7527028272577902870556) (lf 1409359877) (lf 1409359877)) (node (lf 11611234467) (lf 864793389747929146) (lf 11611234467) (lf 11611234467)) (node (lf 14430134419) (lf 7969903241739952013320) (lf 14430134419) (lf 14430134419)) (lf 7986667575)) (node (node (lf 1812127763) (lf 819747497869492264) (lf 1812127763) (lf 1812127763)) (node (lf 11946721428) (lf 1144019866925072448) (lf 11946721428) (lf 11946721428)) (node (lf 1008925627905638552) (lf 6125039689778361270292) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3326247)) (node (node (lf 972865490711134356) (lf 7084369473998944649260) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362477601) (lf 981901273710936148) (lf 4362477601) (lf 4362477601)) (node (lf 1892579) (lf 8560262117887677497380) (lf 1892579) (lf 1892579)) (lf 3178857)) (node (node (lf 10773096719422698307588) (lf 837769591081353270) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120437257) (lf 6051162634893771505672) (lf 44535120437257) (lf 44535120437257)) (lf 131957033582760) (lf 6863008534118911098904))) (node (node (node (lf 73735) (lf 7084387479601361141788) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 9371900854828492554298) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 7010429357724455305228) (lf 48934106488855) (lf 48934106488855)) (lf 140203773386943)) (node (node (lf 10537345173) (lf 8265006128515753967656) (lf 10537345173) (lf 10537345173)) (node (lf 1107989974220062870) (lf 981902372551442504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794261) (lf 7305793441184017317910) (lf 1794261) (lf 1794261)) (lf 3506491)) (node (node (lf 1279039888305635340) (lf 7896071249239915102252) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 8855419057754612645974) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 7969786166841337839658) (lf 128108608643271) (lf 128108608643271)) (lf 3408249)) (node (node (lf 88859811120685952419553286) (lf 864791192066850870) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (lf 1957999) (lf 8486367048604578218008))) (node (node (node (lf 106507) (lf 954848890963263516) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 1080969471201968192) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571270) (lf 7231817308207136849932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326217)) (node (node (lf 118209782161559) (lf 7822338313941447966760) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576050203) (lf 8053882952) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418639) (lf 8560009910810986151962) (lf 69825364418639) (lf 69825364418639)) (lf 3293511)) (node (node (lf 999903581619568790) (lf 7822338316140471222316) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 954875284410613892) (lf 8486511200076538052698) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 7674737351848366751806) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 105559827677195)) (node (node (lf 26940786663433) (lf 918834387595395126) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 8560009900915381501960) (lf 6376005711) (lf 6376005711)) (lf 62129454063665) (lf 918817893578801176)))) (node (node (node (node (lf 548883) (lf 9371954879332323426328) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 100063612010550) (lf 97318121808009) (lf 97318121808009)) (node (lf 16107839692) (lf 8560145008904202862600) (lf 16107839692) (lf 16107839692)) (lf 1728691)) (node (node (lf 1140957193) (lf 8264916056523206393896) (lf 1140957193) (lf 1140957193)) (node (lf 1499315) (lf 8855419045659984740416) (lf 1499315) (lf 1499315)) (node (lf 66526426865737) (lf 7969876222341210996748) (lf 66526426865737) (lf 66526426865737)) (lf 3440925)) (node (node (lf 5972893705) (lf 981877085797302312) (lf 5972893705) (lf 5972893705)) (node (lf 12953575607) (lf 112158239916108) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401054597152) (lf 8560226086891635212320) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440987)) (node (node (lf 2885984291) (lf 1008900881242652716) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1144037459111116896) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 8560262136579375169606) (lf 57731139051561) (lf 57731139051561)) (lf 756688308335345688))) (node (node (node (lf 4630618117) (lf 774704902646890524) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 963872580610621498) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 8560226073697495678984) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16577781975)) (node (node (lf 14161191059) (lf 9371765736944066543656) (lf 14161191059) (lf 14161191059)) (node (lf 4228309015) (lf 1008918473160097864) (lf 4228309015) (lf 4228309015)) (node (lf 123159866671256) (lf 7674755343157132083220) (lf 123159866671256) (lf 123159866671256)) (lf 3178801)) (node (node (lf 1269787) (lf 8855256905078282829868) (lf 1269787) (lf 1269787)) (node (lf 12953567408) (lf 1008922872817385556) (lf 12953567408) (lf 12953567408)) (node (lf 1859747) (lf 7969849215037097885734) (lf 1859747) (lf 1859747)) (lf 3162479)) (node (node (lf 11611185315) (lf 8264979114614571089974) (lf 11611185315) (lf 11611185315)) (node (lf 57730333810761) (lf 7305541231908302716936) (lf 57730333810761) (lf 57730333810761)) (lf 15235375275) (lf 819738701776470040))) (node (node (node (lf 1122313) (lf 864776898415689756) (lf 1122313) (lf 1122313)) (node (lf 96768634421388) (lf 102262635266106) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311441748167) (lf 7674512144379207122956) (lf 119311441748167) (lf 119311441748167)) (lf 140203706269886)) (node (node (lf 14295474325) (lf 864783495485456424) (lf 14295474325) (lf 14295474325)) (node (lf 3691323417) (lf 1144031961552699464) (lf 3691323417) (lf 3691323417)) (node (lf 1843405) (lf 8560172038198548529174) (lf 1843405) (lf 1843405)) (lf 3277119)) (node (node (lf 10537312397) (lf 8855301941074556616748) (lf 10537312397) (lf 10537312397)) (node (lf 15235375299) (lf 8486511197877514797142) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 7674728336952530599984) (lf 131407277777063) (lf 131407277777063)) (lf 3187075)) (node (node (lf 127005875314855) (lf 963870381587365942) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 8191029983444245594120) (lf 42336231399437) (lf 42336231399437)) (lf 13503521126143398363182) (lf 918817891968155672))) (node (node (node (lf 1155085) (lf 1008892085149630492) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 7896125303430559924288) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061472918) (lf 6272613637970259607564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162383)) (node (node (lf 963870386017198226) (lf 918826689671823400) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 104466155454634) (lf 1144040757645852744) (lf 104466155454634) (lf 104466155454634)) (node (lf 140202833862875) (lf 8560172040397571784730) (lf 140202833862875) (lf 140202833862875)) (lf 3244363)) (node (node (lf 53330676293661) (lf 918828890037256236) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561924366468) (lf 1080983764853358682) (lf 116561924366468) (lf 116561924366468)) (node (lf 9076870067985174806694) (lf 8191291221909447508030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 7084252369413516525592)) (node (node (lf 57727112241161) (lf 954863183272247350) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 8560027915313891016712) (lf 6375989319) (lf 6375989319)) (lf 132506789224625) (lf 8265096191712208519192)))) (node (node (node (node (lf 1335429) (lf 1143997876692353048) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 9371981917422762115126) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 7969876220142187741192) (lf 5839167571) (lf 5839167571)) (lf 8121147495)) (node (node (lf 2214731785) (lf 6863008542915004121128) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 1035933474257403968) (lf 12550856883) (lf 12550856883)) (node (lf 53332287234073) (lf 8560262104693537964044) (lf 53332287234073) (lf 53332287234073)) (lf 3244321)) (node (node (lf 119307817394327) (lf 1035920280117870632) (lf 119307817394327) (lf 119307817394327)) (node (lf 140200551866551) (lf 9372026965513663807564) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025113761) (lf 8560289137286418513952) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)) (node (node (lf 12013838499) (lf 1035922479141126188) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 131949449314404) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 8560262142076933308496) (lf 66527500509225) (lf 66527500509225)) (lf 7822194189957278826520))) (node (node (node (lf 10000343173) (lf 6863008536317934354460) (lf 10000343173) (lf 10000343173)) (node (lf 3020251173) (lf 102262635036730) (lf 3020251173) (lf 3020251173)) (node (lf 14564368581) (lf 8560289124092278980616) (lf 14564368581) (lf 14564368581)) (lf 8121032793)) (node (node (lf 7748434236364146507923) (lf 8264979106917989695528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 112158239719496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275530) (lf 7969714098252183502870) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309873)) (node (node (lf 14698373275) (lf 837764093523214380) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 116556286427220) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 8560172046994641551398) (lf 6778560549) (lf 6778560549)) (lf 3309935)) (node (node (lf 774711505958748292) (lf 7527136373262611120182) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135754527527676485877768) (lf 5534689829625983565832) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15168258218) (lf 7084387477402337886232))) (node (node (node (lf 79791760605864921497911300) (lf 1008892084880998428) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1144016568390189114) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415303) (lf 8781316788803793485836) (lf 135804250415303) (lf 135804250415303)) (lf 3252619)) (node (node (lf 10256632912558071889926) (lf 963862685005971496) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8120705065) (lf 119854821228616) (lf 8120705065) (lf 8120705065)) (node (lf 1679517) (lf 8560226081394077073430) (lf 1679517) (lf 1679517)) (lf 3522881)) (node (node (lf 1564833) (lf 954857684640268332) (lf 1564833) (lf 1564833)) (node (lf 55530505183301) (lf 117655798054998) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 8191327243009885143088) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)) (node (node (lf 1035927981128999074) (lf 1080963973643829302) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912724082885) (lf 7969687068957837836296) (lf 114912724082885) (lf 114912724082885)) (lf 17114734831) (lf 1008889885857742872))) (node (node (node (lf 112711552835717) (lf 85769960849436) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645491159056) (lf 9371864829330008408128) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603593) (lf 7969732107153134878732) (lf 48934106603593) (lf 48934106603593)) (lf 3293455)) (node (node (lf 18143619768329) (lf 9371864816135868874792) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 954875277900152908) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 7969741125347505913888) (lf 140202699612375) (lf 140202699612375)) (lf 3342673)) (node (node (lf 10625756950164750401552) (lf 954857685714108460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687883331) (lf 9371981937213971415130) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498697) (lf 8560289153779092930622) (lf 57731273498697) (lf 57731273498697)) (lf 702645112806801432)) (node (node (lf 7046766629) (lf 8265105215404137693238) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412361) (lf 7674593206973476683784) (lf 53331750412361) (lf 53331750412361)) (lf 1085498367650955440) (lf 8043744270026546003992))))) (node (node (node (node (node (lf 155653) (lf 9371909843336049639448) (lf 155653) (lf 155653)) (node (lf 7046766601) (lf 8855419040162426601526) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192721) (lf 7674638242969750470664) (lf 62128917192721) (lf 62128917192721)) (lf 679987)) (node (node (lf 918828892453707908) (lf 6862963506918730334248) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105564995944616) (lf 9371900858127027437632) (lf 105564995944616) (lf 105564995944616)) (node (lf 53332287348761) (lf 7969759128750899150860) (lf 53332287348761) (lf 53332287348761)) (lf 3277079)) (node (node (lf 5972893719) (lf 9371900844932887904296) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 981896875664425036) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 8191210140623480274976) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 15101075617) (lf 8043744281021662281772) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 1080987063388242016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 7969930296323065118788) (lf 66527500754985) (lf 66527500754985)) (lf 756688305114120216))) (node (node (node (lf 106663500726404) (lf 6715371533333206204444) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400875) (lf 7527136375461634375738) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 8191246156226359771144) (lf 14295916691) (lf 14295916691)) (lf 8523800631)) (node (node (lf 5436219409) (lf 7896026211044618059816) (lf 5436219409) (lf 5436219409)) (node (lf 12013838485) (lf 9371981922920320254016) (lf 12013838485) (lf 12013838485)) (node (lf 119311441764505) (lf 7010456383720266088468) (lf 119311441764505) (lf 119311441764505)) (lf 3227943)) (node (node (lf 119307817394313) (lf 1080956277599633448) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592305) (lf 8855401042256591503444) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976446263456) (lf 8560081973902582349860) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490145)) (node (node (lf 12013887651) (lf 1080958476622889004) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 5460866824533992112136) (lf 57729259986953) (lf 57729259986953)) (lf 16108036326) (lf 8855211858086892765208))) (node (node (node (lf 11074183301) (lf 8855256896282189807644) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 8265096210403906191418) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 6124985642184786214924) (lf 1761367) (lf 1761367)) (lf 1720444884563640382)) (node (node (lf 10268876947) (lf 7822284270745919422504) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220161190) (lf 1080980466318344264) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698504347) (lf 7969786155846221561878) (lf 14698504347) (lf 14698504347)) (lf 3359035)) (node (node (lf 15944730714125) (lf 864785691287486508) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1144030862041350228) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 8191327237512327004198) (lf 57731273252903) (lf 57731273252903)) (lf 3539315)) (node (node (lf 88858040197222780681601030) (lf 864791190724673590) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 5903633718300100444168) (lf 14698520779) (lf 14698520779)) (lf 827469) (lf 7527136356769936703512))) (node (node (node (lf 11275411588) (lf 918820093944234012) (lf 11275411588) (lf 11275411588)) (node (lf 7449468967) (lf 1008911876090298432) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 6125012663782550487052) (lf 135804653068487) (lf 135804653068487)) (lf 3227913)) (node (node (lf 100615582834835) (lf 1080956277062434856) (lf 100615582834835) (lf 100615582834835)) (node (lf 11511308769138040963096) (lf 1144037459110920264) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 69825498701915) (lf 7231844337501482516506) (lf 69825498701915) (lf 69825498701915)) (lf 3211591)) (node (node (lf 1564823) (lf 1035922479140896812) (lf 1564823) (lf 1564823)) (node (lf 97926681115941660810297348) (lf 9372026971011221946454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 7674728344649111994430) (lf 131407143297191) (lf 131407143297191)) (lf 864774695634010123)) (node (node (lf 2751782949) (lf 918834386253217846) (lf 2751782949) (lf 2751782949)) (node (lf 936861435992506508) (lf 7674566185375712411656) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129856913489) (lf 1143997876692123672)))) (node (node (node (node (lf 286731) (lf 1008889886126374936) (lf 286731) (lf 286731)) (node (lf 97318121824393) (lf 1008906380142968886) (lf 97318121824393) (lf 97318121824393)) (node (lf 101553901350691461298454544) (lf 7305766411889671651336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023603)) (node (node (lf 385035) (lf 7822194198753371848744) (lf 385035) (lf 385035)) (node (lf 1080969475564863656) (lf 963875881427320896) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332287332425) (lf 7969849200743446724620) (lf 53332287332425) (lf 53332287332425)) (lf 3277083)) (node (node (lf 2214797321) (lf 8486466136592473571368) (lf 2214797321) (lf 2214797321)) (node (lf 106115691405495) (lf 1008918474770874444) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287299617) (lf 7969876233336327274528) (lf 53332287299617) (lf 53332287299617)) (lf 3342681)) (node (node (lf 1008911880453062808) (lf 8855419034664868462636) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 126458200121538) (lf 9371981940512506298464) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129454227497) (lf 7969930297422576746566) (lf 62129454227497) (lf 62129454227497)) (lf 8264898033328603856920))) (node (node (node (lf 2483101701) (lf 8264898035527627112476) (lf 2483101701) (lf 2483101701)) (node (lf 12550774955) (lf 864793391090106426) (lf 12550774955) (lf 12550774955)) (node (lf 14698569923) (lf 8560199052099731406856) (lf 14698569923) (lf 14698569923)) (lf 17114783975)) (node (node (lf 10134659219) (lf 8486322021404397453352) (lf 10134659219) (lf 10134659219)) (node (lf 1343636) (lf 954875276826345544) (lf 1343636) (lf 1343636)) (node (lf 1008925627905638552) (lf 7010483405318030360596) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162411)) (node (node (lf 972861642219094152) (lf 819749695013699628) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047604256) (lf 981901275053113428) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 7969786164642314584102) (lf 15504007363) (lf 15504007363)) (lf 3228009)) (node (node (lf 88255274378863047984037892) (lf 7527109351664846848054) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 6272523563778688778248) (lf 57730333745221) (lf 57730333745221)) (lf 16108036264) (lf 7084369463003828371480))) (node (node (node (lf 188423) (lf 9371783744745506291740) (lf 188423) (lf 188423)) (node (lf 96768634470564) (lf 1008908579166224442) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232641372183) (lf 7231790286609372577804) (lf 52232641372183) (lf 52232641372183)) (lf 140204243271902)) (node (node (lf 10268876933) (lf 864783494143279144) (lf 10268876933) (lf 10268876933)) (node (lf 4362526761) (lf 1008923970718318664) (lf 4362526761) (lf 4362526761)) (node (lf 1794253) (lf 7453367393773962166294) (lf 1794253) (lf 1794253)) (lf 3522875)) (node (node (lf 10537361557) (lf 8265006130714777223212) (lf 10537361557) (lf 10537361557)) (node (lf 14161600707) (lf 981902374564741206) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 8560081977201117233194) (lf 128108608643239) (lf 128108608643239)) (lf 3424633)) (node (node (lf 88859811120685952352403462) (lf 9371810780636921724982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (lf 69826572574799) (lf 8855301930079440338968))) (node (node (node (lf 221195) (lf 963856088875843612) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 105561169920064) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191327264458147414166) (lf 7305604284502109274124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195149)) (node (node (lf 12282159251) (lf 7896125290236420390952) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629418) (lf 139646433263688) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913153249393756520526) (lf 7969849208440028119066) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3342663)) (node (node (lf 1318945) (lf 8265060173910305767468) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 8855446081551400173658) (lf 112163408068740) (lf 112163408068740)) (node (lf 8781695141208057757862) (lf 7969885257028256448574) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1080969471201902599)) (node (node (lf 57727649128487) (lf 9371864823832450269238) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 6125057697579801018376) (lf 5302214727) (lf 5302214727)) (lf 132507192074449) (lf 8855355973274968883224)))) (node (node (node (node (lf 548899) (lf 1035911484024848408) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 1144014369366769718) (lf 128104984289445) (lf 128104984289445)) (node (lf 131956429430988) (lf 7305793433487435923464) (lf 131956429430988) (lf 131956429430988)) (lf 135255098540210)) (node (node (lf 2214731789) (lf 774711501595705384) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 981890279936835648) (lf 1532083) (lf 1532083)) (node (lf 48933972287513) (lf 8560172032700990390284) (lf 48933972287513) (lf 48933972287513)) (lf 3522845)) (node (node (lf 84122774184073) (lf 1008898682219397160) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117047) (lf 1144026463994675276) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321425) (lf 8191327234213792120864) (lf 15101321425) (lf 15101321425)) (lf 3490139)) (node (node (lf 2886000675) (lf 8855446056262632734764) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 1080990361923141732) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 8191327257303536304202) (lf 66528037642313) (lf 66528037642313)) (lf 9371702677753190219800))) (node (node (node (lf 4630683653) (lf 774704904525938716) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1008908577555415098) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 8191327221019652587528) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16577781943)) (node (node (lf 10403111059) (lf 7084387486198430908456) (lf 10403111059) (lf 10403111059)) (node (lf 3691307031) (lf 112156897542216) (lf 3691307031) (lf 3691307031)) (node (lf 1794139) (lf 8560226080294565445652) (lf 1794139) (lf 1794139)) (lf 3211569)) (node (node (lf 50031738724379) (lf 819749698234925100) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567392) (lf 9371954912317672259668) (lf 12953567392) (lf 12953567392)) (node (lf 6778806341) (lf 7305793449980110340134) (lf 6778806341) (lf 6778806341)) (lf 3244399)) (node (node (lf 11611218085) (lf 837769592960401462) (lf 11611218085) (lf 11611218085)) (node (lf 48933703852041) (lf 7453115184498247565320) (lf 48933703852041) (lf 48933703852041)) (lf 15973761226) (lf 8855256894083166552088))) (node (node (node (lf 40134926016521) (lf 9371810766343270563868) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719403) (lf 1144016568390025274) (lf 3288719403) (lf 3288719403)) (node (lf 119311441748119) (lf 7969660049559096819724) (lf 119311441748119) (lf 119311441748119)) (lf 1148553160883421374)) (node (node (lf 14295408773) (lf 9371810772940340330536) (lf 14295408773) (lf 14295408773)) (node (lf 8120623145) (lf 1008926169741606984) (lf 8120623145) (lf 8120623145)) (node (lf 1843357) (lf 7674737329858134196246) (lf 1843357) (lf 1843357)) (lf 3309887)) (node (node (lf 720662262378037388) (lf 864785694508711980) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 8855446079352376918102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 7969876242132420296752) (lf 135805324288199) (lf 135805324288199)) (lf 3219847)) (node (node (lf 127005875298467) (lf 981884780365283382) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448837) (lf 8559964864919107715080) (lf 5436448837) (lf 5436448837)) (lf 110621361578709332299202606) (lf 954846689523990552))) (node (node (node (lf 42334217805837) (lf 1008892086491807772) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491191848) (lf 918839883811356736) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798001593970114710) (lf 7010483400919983849484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211535)) (node (node (lf 1253401) (lf 8486421100596199784488) (lf 1253401) (lf 1253401)) (node (lf 104466155454618) (lf 131949449314376) (lf 104466155454618) (lf 104466155454618)) (node (lf 140202833862871) (lf 8560226083593100328986) (lf 140202833862871) (lf 140202833862871)) (lf 3293515)) (node (node (lf 53328528744465) (lf 9371864818334892130348) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 119854821310554) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8560226103384309628990) (lf 1908841) (lf 1908841)) (lf 702645109585575960)) (node (node (lf 3288670245) (lf 8855392018564662329398) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 6494001586253917896712) (lf 7449731143) (lf 7449731143)) (lf 132507124957392) (lf 954846690597830680)))) (node (node (node (node (lf 1597573) (lf 1035911485232824344) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957412) (lf 1080963974181027894) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6107603027) (lf 8191237149027105013768) (lf 6107603027) (lf 6107603027)) (lf 8121147479)) (node (node (lf 3288473609) (lf 7084369471799921393704) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1080969471202197568) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 8560289126291302236172) (lf 66526963769369) (lf 66526963769369)) (lf 3277089)) (node (node (lf 119307280507017) (lf 1080956277062664232) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325179) (lf 1144026463994839116) (lf 17114325179) (lf 17114325179)) (node (lf 15101272273) (lf 8560036937906308562980) (lf 15101272273) (lf 15101272273)) (lf 3342687)) (node (node (lf 15235063971) (lf 1080958476085919788) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 139646433427556) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 8781623070961850581072) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 7895981166252251250712))) (node (node (node (lf 11074084997) (lf 7084369465202851627036) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 1144016568389795898) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368533) (lf 5534689831825006821388) (lf 14564368533) (lf 14564368533)) (lf 1693419988264484952)) (node (node (lf 1220629) (lf 837761896379007016) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1144026463994478664) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 8191075027137100775446) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178809)) (node (node (lf 981886983818403986) (lf 837764095402262572) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4765294659) (lf 1144030862041186388) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 7674737338654227218470) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359091)) (node (node (lf 1368103) (lf 7822284278442500816950) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 5682263782215928414216) (lf 1663051) (lf 1663051)) (lf 130857051963562) (lf 837753098406936600))) (node (node (node (lf 79791760605869319544422404) (lf 85768618442780) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154468903) (lf 918839882200711232) (lf 3154468903) (lf 3154468903)) (node (lf 119311441649815) (lf 7231799293808627335180) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 10256777027746147745798) (lf 981877083783888936) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120705049) (lf 1144034160575987784) (lf 8120705049) (lf 8120705049)) (node (lf 1008926177527169180) (lf 8191327228716233981974) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3547567)) (node (node (lf 1826977) (lf 963864884029227052) (lf 1826977) (lf 1826977)) (node (lf 55531042054213) (lf 1144031961552814166) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 8560262124484747264048) (lf 131407143526567) (lf 131407143526567)) (lf 3408255)) (node (node (lf 126456052383911) (lf 100063611781174) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027432139) (lf 8559982879317617229832) (lf 14027432139) (lf 14027432139)) (lf 140203907735783) (lf 83569595187224))) (node (node (node (lf 94568470126724) (lf 1035913684256079900) (lf 94568470126724) (lf 94568470126724)) (node (lf 106114751766697) (lf 7896161332227578953792) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882133) (lf 8560027917512914272268) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 2214797335) (lf 7896161319033439420456) (lf 2214797335) (lf 2214797335)) (node (lf 35738356244535) (lf 954875279242330188) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070935) (lf 7969786161343779700768) (lf 14967070935) (lf 14967070935)) (lf 3375445)) (node (node (lf 10625756967207516176400) (lf 8486457131592242069548) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 98530627489893313900199942) (lf 1080983765390327898) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 7674737355146901635140) (lf 57731273498665) (lf 57731273498665)) (lf 6346436649659320827928)) (node (node (lf 57727112224777) (lf 963870382527004726) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395977) (lf 7969741112153366380552) (lf 53331750395977) (lf 53331750395977)) (lf 132506722107568) (lf 8265105198911463276568))))) (node (node (node (node (node (lf 286725) (lf 8265123213309972791320) (lf 286725) (lf 286725)) (node (lf 97318121824421) (lf 981884782378696758) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553310987325458780586000) (lf 7969786148149640167432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1666396739890462770)) (node (node (lf 139275) (lf 7084324435803647606824) (lf 139275) (lf 139275)) (node (lf 131953275011240) (lf 8043744292016778559552) (lf 131953275011240) (lf 131953275011240)) (node (lf 66526426882121) (lf 8560054939110678544396) (lf 66526426882121) (lf 66526426882121)) (lf 3293463)) (node (node (lf 2214797333) (lf 8043744278822639026216) (lf 2214797333) (lf 2214797333)) (node (lf 11732417495893935570990) (lf 981896877006602316) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332690018385) (lf 8560145022098342395936) (lf 53332690018385) (lf 53332690018385)) (lf 3359063)) (node (node (lf 106113677893785) (lf 963864886311043116) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023044291) (lf 123153356193888) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273269289) (lf 8560226106682844512324) (lf 57731273269289) (lf 57731273269289)) (lf 7527028270378879615000))) (node (node (node (lf 1089541) (lf 7084306414808068325404) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 7822284280641524072506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 8560181037701221892104) (lf 14698602707) (lf 14698602707)) (lf 7986798679)) (node (node (lf 1204243) (lf 8043600163634562908200) (lf 1204243) (lf 1204243)) (node (lf 1458340) (lf 1080969471739166784) (lf 1458340) (lf 1458340)) (node (lf 123709622509721) (lf 7231817312605183361044) (lf 123709622509721) (lf 123709622509721)) (lf 3260711)) (node (node (lf 720660063086346376) (lf 1144006672785539112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592289) (lf 963886876543598676) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 7969849213937586257956) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 15235113123) (lf 1144008871808794668) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 5682227753418909384712) (lf 48933703852101) (lf 48933703852101)) (lf 131957033582760) (lf 774702706844860440))) (node (node (node (lf 13221666949) (lf 819740902141902876) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 954865382295502906) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 6272559594774731063308) (lf 52232775721031) (lf 52232775721031)) (lf 1720444884563509310)) (node (node (lf 10537312403) (lf 7896071247040891846696) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161174) (lf 116556286296136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 999919527894007962) (lf 7305766419586253045782) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391803)) (node (node (lf 18143888187405) (lf 7527136367765052981292) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 981902373222563926) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 8560262118987189125158) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 88859811084653856798556166) (lf 8486367065097252634678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 6272568599774962565128) (lf 14698504387) (lf 14698504387)) (lf 827437) (lf 7896071238244798824472))) (node (node (node (lf 92369178402948) (lf 954848889621086236) (lf 92369178402948) (lf 92369178402948)) (node (lf 7449600047) (lf 105559827742784) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 6272586616372495335436) (lf 122609976533143) (lf 122609976533143)) (lf 3260681)) (node (node (lf 12282175639) (lf 92367030386728) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 126450683117640) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 7305631313796454940698) (lf 69825498701911) (lf 69825498701911)) (lf 3227975)) (node (node (lf 1826967) (lf 1080958476085690412) (lf 1826967) (lf 1826967)) (node (lf 117111747289283) (lf 1144031961552978006) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 7969876249829001691198) (lf 135805189808295) (lf 135805189808295)) (lf 100060390408203)) (node (node (lf 22542605918217) (lf 8486421108292781178934) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 7969714090555602108424) (lf 5436465227) (lf 5436465227)) (lf 62129856913457) (lf 7822338305145354944536)))) (node (node (node (node (lf 548875) (lf 8855446045267516456984) (lf 548875) (lf 548875)) (node (lf 128104984289447) (lf 1035927976699265078) (lf 128104984289447) (lf 128104984289447)) (node (lf 131956429430988) (lf 7674701293364533772296) (lf 131956429430988) (lf 131956429430988)) (lf 1859795)) (node (node (lf 647215) (lf 7895981175048344272936) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 9371909865326282195008) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 8560145011103226118156) (lf 66526963769429) (lf 66526963769429)) (lf 3375389)) (node (node (lf 48930482233353) (lf 963862687287787560) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575611) (lf 1035940071327170636) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457315920) (lf 8560172043696106668064) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067)) (node (node (lf 1335331) (lf 981879284820557868) (lf 1335331) (lf 1335331)) (node (lf 15436792007) (lf 1080987063925211232) (lf 15436792007) (lf 15436792007)) (node (lf 66527500738633) (lf 8560226107782356140102) (lf 66527500738633) (lf 66527500738633)) (lf 756688306993168408))) (node (node (node (lf 4630585349) (lf 756690506016423964) (lf 4630585349) (lf 4630585349)) (node (lf 12550758563) (lf 918836583665827898) (lf 12550758563) (lf 12550758563)) (node (lf 14698569875) (lf 7969930263337716285448) (lf 14698569875) (lf 14698569875)) (lf 17114783959)) (node (node (lf 10403094675) (lf 8855256902879259574312) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 963882476215304264) (lf 1499191) (lf 1499191)) (node (lf 119311374647448) (lf 7231844334202947633172) (lf 119311374647448) (lf 119311374647448)) (lf 3195179)) (node (node (lf 972865490711134344) (lf 7527091331768779194412) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691323553) (lf 1008922871475208276) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 8560081975002093977638) (lf 15504007331) (lf 15504007331)) (lf 3309929)) (node (node (lf 10773348921001831055364) (lf 7822257256844736544822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933166948361) (lf 6493884492663606050824) (lf 48933166948361) (lf 48933166948361)) (lf 16040878251) (lf 819738699897421848))) (node (node (node (lf 319495) (lf 864776895194464284) (lf 319495) (lf 319495)) (node (lf 96768634470540) (lf 1035930175722520634) (lf 96768634470540) (lf 96768634470540)) (node (lf 103367511432038939215151174) (lf 7305577262904345001996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204243271870)) (node (node (lf 14295441557) (lf 8486367057400671240232) (lf 14295441557) (lf 14295441557)) (node (lf 4362526745) (lf 117654455763016) (lf 4362526745) (lf 4362526745)) (node (lf 1794205) (lf 7674728322658879438870) (lf 1794205) (lf 1794205)) (lf 3162431)) (node (node (lf 88521223348365) (lf 864785693166534700) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 9371927891819419615318) (lf 15235342531) (lf 15235342531)) (node (lf 135805726957799) (lf 8560262121186212380714) (lf 135805726957799) (lf 135805726957799)) (lf 3449251)) (node (node (lf 100616656707747) (lf 918834384642572342) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388921869) (lf 7674521149379438624776) (lf 44535388921869) (lf 44535388921869)) (lf 69826438291535) (lf 864774699392434200))) (node (node (node (lf 352267) (lf 963856090218020892) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 1144019866924679232) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 7453178237092054122508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 118209782145171) (lf 8043699242826365239336) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 1080990361923141704) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913288357932669026382) (lf 8560145018799807512602) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3490121)) (node (node (lf 35736342732825) (lf 918828888695078956) (lf 35736342732825) (lf 35736342732825)) (node (lf 116561454579844) (lf 1008926171352268890) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076843046387410583718) (lf 7969903271426765963326) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 6198808653873847435288)) (node (node (lf 2751782921) (lf 7896161326730020814902) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 6272631650169745866760) (lf 6375989323) (lf 6375989323)) (lf 132507192074417) (lf 918817894920978456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080947480969642008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 8855473083357955145782) (lf 128104447385737) (lf 128104447385737)) (node (lf 16107962577) (lf 7453367386077380771848) (lf 16107962577) (lf 16107962577)) (lf 2023543)) (node (node (lf 3288473613) (lf 774711502937882664) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 1008911876358930496) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 8560226075896518934540) (lf 66526426865689) (lf 66526426865689)) (lf 3178785)) (node (node (lf 119307280507029) (lf 8855446054063609479208) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114341567) (lf 1035940072535146572) (lf 17114341567) (lf 17114341567)) (node (lf 123710025179345) (lf 8560262115688654241824) (lf 123710025179345) (lf 123710025179345)) (lf 3539291)) (node (node (lf 11208532131) (lf 1008900882584829996) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 126451891093604) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 8560262138778398425162) (lf 66528037642281) (lf 66528037642281)) (lf 7084324427007554584600))) (node (node (node (lf 4630814725) (lf 8855211860285916020764) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 102261292859450) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522401300) (lf 8560262102494514708488) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577650871)) (node (node (lf 12013723795) (lf 837761894499958824) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1035940071326974024) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 8560262109091584475156) (lf 52232909905947) (lf 52232909905947)) (lf 3244337)) (node (node (lf 10404368996933625331722) (lf 9371765739143089799212) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 106115624206496) (lf 1035944469373681748) (lf 106115624206496) (lf 106115624206496)) (node (lf 7047258181) (lf 7674728331454972461094) (lf 7047258181) (lf 7047258181)) (lf 3260783)) (node (node (lf 11342749829) (lf 837769594302578742) (lf 11342749829) (lf 11342749829)) (node (lf 57729796874249) (lf 7674476113383164837896) (lf 57729796874249) (lf 57729796874249)) (lf 15973761194) (lf 819738703118647320))) (node (node (node (lf 79790579942186610048679940) (lf 918820090991411228) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 1035930176930496570) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881991) (lf 8191020978444014092300) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 7822122132367603810436) (lf 918826688061177896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120623129) (lf 119853479051336) (lf 8120623129) (lf 8120623129)) (node (lf 1745101) (lf 7674755344256643710998) (lf 1745101) (lf 1745101)) (lf 3350935)) (node (node (lf 1319067) (lf 9371810775139363586092) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 1008923972329013334) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 7969885249331675054128) (lf 135805324288167) (lf 135805324288167)) (lf 3416479)) (node (node (lf 100066833784994) (lf 1008906378532159542) (lf 100066833784994) (lf 100066833784994)) (node (lf 44535388872717) (lf 5903651732698609958920) (lf 44535388872717) (lf 44535388872717)) (lf 13503584176538181550126) (lf 963853888912949272))) (node (node (node (lf 80999653353768227677749252) (lf 1035913683048103964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 8855355995265201438784) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 7231844329804901122060) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 18143619768341) (lf 8855355982071061905448) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 1144046255204073544) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321431) (lf 8191327230915257237530) (lf 15101321431) (lf 15101321431)) (lf 3178833)) (node (node (lf 53330676293657) (lf 7896161321232462676012) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151028807) (lf 1144034160576069722) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243941) (lf 8191327250706466537534) (lf 62129454243941) (lf 62129454243941)) (lf 702645111464624152)) (node (node (lf 26940786647049) (lf 954863184614424630) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 7231871349203642138632) (lf 7449862223) (lf 7449862223)) (lf 132507124957360) (lf 8855392002071987912728)))) (node (node (node (node (lf 1335443) (lf 1080947481506611224) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 9372026953419035902006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6107619411) (lf 8560172030501967134728) (lf 6107619411) (lf 6107619411)) (lf 8121147447)) (node (node (lf 5435957257) (lf 819747495990444072) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 105561170149440) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 5903633724897170210836) (lf 66526426767385) (lf 66526426767385)) (lf 3195173)) (node (node (lf 88520954912905) (lf 92367030616104) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325175) (lf 8043744303011894837332) (lf 17114325175) (lf 17114325175)) (node (lf 15101272225) (lf 7969759141945038684196) (lf 15101272225) (lf 15101272225)) (lf 3375457)) (node (node (lf 11476983971) (lf 94566053871660) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1080990362460094566) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 8560289168072744091736) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 8043555118842196099096))) (node (node (node (lf 13221568645) (lf 819740898920677404) (lf 13221568645) (lf 13221568645)) (node (lf 3288702989) (lf 8855355991966666555450) (lf 3288702989) (lf 3288702989)) (node (lf 119311307415701) (lf 5682263784414951669772) (lf 119311307415701) (lf 119311307415701)) (lf 2089087)) (node (node (lf 46731190542357) (lf 837761897721184296) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 963886874261880904) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 8560009908611962896406) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227961)) (node (node (lf 1286173) (lf 8855274919476792344620) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 1035944470581657684) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7969885243834116915238) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 56628003282983) (lf 7896071254737473241142) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175202411205714526218) (lf 5903624711100845686792) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 925797) (lf 837753100285984792))) (node (node (node (lf 79791760605869320014209030) (lf 1080949679992668188) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243499) (lf 954868679756546112) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415255) (lf 7453160222693544607756) (lf 135804250415255) (lf 135804250415255)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 1008898681950765096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120508441) (lf 123152013983816) (lf 8120508441) (lf 8120508441)) (node (lf 1826911) (lf 8560262110191096102934) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 1269911) (lf 981879282807144492) (lf 1269911) (lf 1269911)) (node (lf 55531042086981) (lf 1035945570093285462) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 8781623053369664536624) (lf 127008828350631) (lf 127008828350631)) (lf 3441023)) (node (node (lf 126456052375714) (lf 1144014369366540342) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082829) (lf 7010483398720960593928) (lf 114912724082829) (lf 114912724082829)) (lf 17114718439) (lf 1035911484024619032))) (node (node (node (lf 112160656171140) (lf 1080949680529866780) (lf 112160656171140) (lf 112160656171140)) (node (lf 132503030833321) (lf 8265096213702441074752) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106603545) (lf 8191102043237306908684) (lf 48934106603545) (lf 48934106603545)) (lf 3195157)) (node (node (lf 48930482233367) (lf 8265096200508301541416) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823350956091) (lf 8043744298613848326220) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587355) (lf 8560081971703559094304) (lf 17114587355) (lf 17114587355)) (lf 3391829)) (node (node (lf 12953329821) (lf 8855392013067104190508) (lf 12953329821) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 9372026973210245202010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 7969885260326791331908) (lf 66528037642343) (lf 66528037642343)) (lf 6715371531134182948888)) (node (node (lf 3288670217) (lf 8486466144289054965814) (lf 3288670217) (lf 3288670217)) (node (lf 62127843418185) (lf 8560036922513145774088) (lf 62127843418185) (lf 62127843418185)) (lf 974931) (lf 963853889852588056))))) (node (node (node (node (node (lf 548869) (lf 981868289704280088) (lf 548869) (lf 548869)) (node (lf 92919941079177) (lf 1008906378800791606) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901283135817486237712) (lf 8560081958509419560968) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023651)) (node (node (lf 385041) (lf 774711499716657192) (lf 385041) (lf 385041)) (node (lf 131954281685164) (lf 8265105220901695832128) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106505241) (lf 7969786150348663422988) (lf 48934106505241) (lf 48934106505241)) (lf 3326231)) (node (node (lf 1677893641) (lf 8265105207707556298792) (lf 1677893641) (lf 1677893641)) (node (lf 11732696719620923899950) (lf 1008918473428697164) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 53332690018337) (lf 7305793446681575456800) (lf 53332690018337) (lf 53332690018337)) (lf 3408215)) (node (node (lf 123708011454621) (lf 9371909854331165917228) (lf 123708011454621) (lf 123708011454621)) (node (lf 14362927298) (lf 1144037459110953056) (lf 14362927298) (lf 14362927298)) (node (lf 66528037642341) (lf 8191327254005001420868) (lf 66528037642341) (lf 66528037642341)) (lf 7822176175558769311768))) (node (node (node (lf 872488965) (lf 756690504137375772) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 8265006138411358617658) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430134467) (lf 7674755336560062316552) (lf 14430134467) (lf 14430134467)) (lf 7986798647)) (node (node (lf 1543675923) (lf 8264961092519480180776) (lf 1543675923) (lf 1543675923)) (node (lf 1458324) (lf 9372026958916594040896) (lf 1458324) (lf 1458324)) (node (lf 123159866687700) (lf 7305604288900155785236) (lf 123159866687700) (lf 123159866687700)) (lf 3309863)) (node (node (lf 7969714099905612644488) (lf 6863008545114027376684) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356162593) (lf 8265123246295321624660) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 8560145024297365651492) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 1351717) (lf 7084387493895012302902) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 5903588682303826657288) (lf 57729796874309) (lf 57729796874309)) (lf 15638249640) (lf 9371720692151699734552))) (node (node (node (lf 13221798021) (lf 9371765730346996776988) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 954865383637680186) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 6493920523659648335884) (lf 52232775720983) (lf 52232775720983)) (lf 1720444884026638398)) (node (node (lf 14295408787) (lf 8043645199630836695080) (lf 14295408787) (lf 14295408787)) (node (lf 1107986125593821334) (lf 1144030862041055304) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843419) (lf 7969849206241004863510) (lf 1843419) (lf 1843419)) (lf 3440955)) (node (node (lf 1279039888305635348) (lf 7822284272944942678060) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235326147) (lf 8486484176279750525014) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 8560289140584953397286) (lf 131407277777123) (lf 131407277777123)) (lf 3375481)) (node (node (lf 88859811120682653817520134) (lf 8855301946572114755638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119860459299010) (lf 7010438362724686807048) (lf 119860459299010) (lf 119860459299010)) (lf 630829) (lf 864774698050256920))) (node (node (node (lf 11275534473) (lf 8855392004271011168284) (lf 11275534473) (lf 11275534473)) (node (lf 1450033) (lf 1035933474257174592) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 7010456379322219577356) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 14429659287) (lf 1144006672785145896) (lf 14429659287) (lf 14429659287)) (node (lf 34638576115739) (lf 131948912345160) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451415) (lf 7674566195271317061658) (lf 69825364451415) (lf 69825364451415)) (lf 3260743)) (node (node (lf 1827007) (lf 94566053642284) (lf 1827007) (lf 1827007)) (node (lf 116561924366530) (lf 1008926170010091610) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076870068535266394310) (lf 8560172060188781084734) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 105559827677191)) (node (node (lf 3288670247) (lf 8855355989767643299894) (lf 3288670247) (lf 3288670247)) (node (lf 5436465223) (lf 8191075019440519381000) (lf 5436465223) (lf 5436465223)) (lf 62129856716849) (lf 8265060162915189489688)))) (node (node (node (node (lf 286739) (lf 1008889887468552216) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 1080963973644058678) (lf 128104447402121) (lf 128104447402121)) (node (lf 15034097868) (lf 7969849198544423469064) (lf 15034097868) (lf 15034097868)) (lf 1859763)) (node (node (lf 9961593105863934033926) (lf 8043555127638289121320) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3959873587) (lf 981890278594658368) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 7674728317161321299980) (lf 53332287332377) (lf 53332287332377)) (lf 3391773)) (node (node (lf 5972959257) (lf 9371909852132142661672) (lf 5972959257) (lf 5972959257)) (node (lf 140200686117051) (lf 1080976068271964236) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457315872) (lf 7969885240535582031904) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391835)) (node (node (lf 2617548835) (lf 9371927868729675431980) (lf 2617548835) (lf 2617548835)) (node (lf 126458200121538) (lf 9372026976508780085344) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500738601) (lf 8191327255104513048646) (lf 66527500738601) (lf 66527500738601)) (lf 8855193843688383250456))) (node (node (node (lf 2483134469) (lf 756690507358601244) (lf 2483134469) (lf 2483134469)) (node (lf 102266125508770) (lf 954865381221662778) (lf 102266125508770) (lf 102266125508770)) (node (lf 8043744303020015894674) (lf 8191291192222633558024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114783927)) (node (node (lf 12013707411) (lf 819747499211669544) (lf 12013707411) (lf 12013707411)) (node (lf 4228309031) (lf 981896874993221704) (lf 4228309031) (lf 4228309031)) (node (lf 123159866687640) (lf 7305631310497920057364) (lf 123159866687640) (lf 123159866687640)) (lf 3244331)) (node (node (lf 972865490711117960) (lf 819749696892747820) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115624206496) (lf 8855446078252865290324) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859779) (lf 7305766428382346068006) (lf 1859779) (lf 1859779)) (lf 3342697)) (node (node (lf 11342749859) (lf 7896044233139708969014) (lf 11342749859) (lf 11342749859)) (node (lf 57729259970569) (lf 7231754255613330292744) (lf 57729259970569) (lf 57729259970569)) (lf 16040681643) (lf 7527091320773662916632))) (node (node (node (lf 581639) (lf 864776897073512476) (lf 581639) (lf 581639)) (node (lf 95119165653132) (lf 1080966172667314234) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511432038939215151126) (lf 7453151215494289850380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204243140798)) (node (node (lf 10537312389) (lf 8855301938875533361192) (lf 10537312389) (lf 10537312389)) (node (lf 8120705079) (lf 117655797940296) (lf 8120705079) (lf 8120705079)) (node (lf 1843413) (lf 7969876227838769135638) (lf 1843413) (lf 1843413)) (lf 3244351)) (node (node (lf 10805813397) (lf 8486367059599694495788) (lf 10805813397) (lf 10805813397)) (node (lf 14161633475) (lf 1008923970986836054) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 7969849220534656024624) (lf 131407277777095) (lf 131407277777095)) (lf 3506553)) (node (node (lf 127004935774371) (lf 954863182198407222) (lf 127004935774371) (lf 127004935774371)) (node (lf 5167996997) (lf 7969669054559328321544) (lf 5167996997) (lf 5167996997)) (lf 13503584177088541540430) (lf 9371810764144247308312))) (node (node (node (lf 614411) (lf 981870488727535644) (lf 614411) (lf 614411)) (node (lf 62126769446953) (lf 7822338327135587500096) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076770979996205891734) (lf 6125039685380314759180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260685)) (node (node (lf 14429905047) (lf 8265060171711282511912) (lf 14429905047) (lf 14429905047)) (node (lf 1414162721943142426) (lf 126451891093576) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357932668993614) (lf 7969876230037792391194) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3195211)) (node (node (lf 53328528777241) (lf 8855355984270085161004) (lf 53328528777241) (lf 53328528777241)) (node (lf 954875284410613892) (lf 1035947767908565082) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266164902) (lf 7969930293024530235454) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 6715317487938654404632)) (node (node (lf 7046766631) (lf 8265096208204882935862) (lf 7046766631) (lf 7046766631)) (node (lf 7449731147) (lf 6493992579054663139336) (lf 7449731147) (lf 7449731147)) (lf 132507191877809) (lf 7896161310237346398232)))) (node (node (node (node (lf 1204357) (lf 83570937593880) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 1035927977907241014) (lf 128104984289417) (lf 128104984289417)) (node (lf 1728595) (lf 7674728314962298044424) (lf 1728595) (lf 1728595)) (lf 8523817079)) (node (node (lf 5435957261) (lf 9371720700947792756776) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 1008911877701107776) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 8191327223218675843084) (lf 66526963769417) (lf 66526963769417)) (lf 3211553)) (node (node (lf 88520954929289) (lf 1008898683561574440) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325111) (lf 1080976068808933452) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179297) (lf 8781623044573571514400) (lf 123710025179297) (lf 123710025179297)) (lf 3277151)) (node (node (lf 11476967587) (lf 9371954890327439704108) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1144040757645852772) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 8191327260602071187536) (lf 62129453998121) (lf 62129453998121)) (lf 774702703623634968))) (node (node (node (lf 9463472261) (lf 774704905868115996) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1080966172667084858) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916741) (lf 8781623031379431981064) (lf 14295916741) (lf 14295916741)) (lf 1144050110474928310)) (node (node (lf 12013756563) (lf 7527109343968265453608) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 1080976068271767624) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 7010483406417541988374) (lf 52232909840411) (lf 52232909840411)) (lf 3260721)) (node (node (lf 12550643867) (lf 7084387488397454164012) (lf 12550643867) (lf 12550643867)) (node (lf 12953452704) (lf 1080980466318475348) (lf 12953452704) (lf 12953452704)) (node (lf 57731139018789) (lf 7969876236634862157862) (lf 57731139018789) (lf 57731139018789)) (lf 3285391)) (node (node (lf 11611185285) (lf 864791188845625398) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 7969624018563054534664) (lf 57730333745161) (lf 57730333745161)) (lf 15973564586) (lf 9371765728147973521432))) (node (node (node (lf 79791760533807327459983364) (lf 981870486714122268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 1080966173204283450) (lf 4228259887) (lf 4228259887)) (node (lf 135804653084887) (lf 8559955859918876213260) (lf 135804653084887) (lf 135804653084887)) (lf 3227907)) (node (node (lf 1237015) (lf 954855485617012776) (lf 1237015) (lf 1237015)) (node (lf 4362412057) (lf 1080983764853276744) (lf 4362412057) (lf 4362412057)) (node (lf 1745053) (lf 7969930271034297679894) (lf 1745053) (lf 1745053)) (lf 3440961)) (node (node (lf 1319063) (lf 918828887084433452) (lf 1319063) (lf 1319063)) (node (lf 46734412161093) (lf 1035945568885309526) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 7969930285327948841008) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 126455112851618) (lf 100062269603894) (lf 126455112851618) (lf 126455112851618)) (node (lf 5167947789) (lf 6272586614173472079880) (lf 5167947789) (lf 5167947789)) (lf 16175194343) (lf 981868287690866712))) (node (node (node (lf 81000833945388945089052676) (lf 1080949679992897564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 918839885153534016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348821) (lf 7305631306099873546252) (lf 53332287348821) (lf 53332287348821)) (lf 3260687)) (node (node (lf 1677910037) (lf 918826691014000680) (lf 1677910037) (lf 1677910037)) (node (lf 855786745484361882) (lf 139646433427528) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17114603743) (lf 8560262112390119358490) (lf 17114603743) (lf 17114603743)) (lf 3244369)) (node (node (lf 10625612834976674545680) (lf 8265096202707324796972) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 56630687899719) (lf 1035947769116541018) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 8560262132181328658494) (lf 66527500755045) (lf 66527500755045)) (lf 8855139800492854706200)) (node (node (lf 2751766537) (lf 9371900852629469298742) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 7305658325498614562824) (lf 1712209) (lf 1712209)) (lf 132507124760752) (lf 954846691940007960)))) (node (node (node (node (lf 1597587) (lf 1143997876692516888) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957384) (lf 1144014369366933558) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14430150867) (lf 7674737322161552801800) (lf 14430150867) (lf 14430150867)) (lf 8523800679)) (node (node (lf 3288604689) (lf 7527091329569755938856) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1144019866924908608) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 7969669061156398088212) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162407)) (node (node (lf 119307817394325) (lf 1144006672785375272) (lf 119307817394325) (lf 119307817394325)) (node (lf 1144019871287689398) (lf 8265105231896812109908) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101206689) (lf 8560054952304818077732) (lf 15101206689) (lf 15101206689)) (lf 3408225)) (node (node (lf 12013854883) (lf 1144008871808630828) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 1144040757646000230) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487591464) (lf 8781695132953935151192) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 8264916047727113371672))) (node (node (node (lf 10000375941) (lf 7527091322972686172188) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 918836586618650682) (lf 3020201997) (lf 3020201997)) (node (lf 14295802005) (lf 5903624713299868942348) (lf 14295802005) (lf 14295802005)) (lf 69826438225983)) (node (node (lf 46731190509573) (lf 864783492264230952) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 1008922871206674504) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070923) (lf 7969741119849947774998) (lf 14967070923) (lf 14967070923)) (lf 3277113)) (node (node (lf 18143888236565) (lf 837764096744439852) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1080980466855444564) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 7969930279830390702118) (lf 61029942616135) (lf 61029942616135)) (lf 3424627)) (node (node (lf 56628540153895) (lf 8043645207327418089526) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 7969660047360073564168) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 925773) (lf 9371783742546483036184))) (node (node (node (lf 92369178402948) (lf 85769960620060) (lf 92369178402948) (lf 92369178402948)) (node (lf 7449468971) (lf 963875879145504832) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 7674521151578461880332) (lf 122609976631495) (lf 122609976631495)) (lf 3514795)) (node (node (lf 10256777044238889312262) (lf 92365688209448) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1405158271735889944) (lf 1080987063388209224) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 53332690034775) (lf 6125039693076896153626) (lf 53332690034775) (lf 53332690034775)) (lf 3227973)) (node (node (lf 1564827) (lf 1008900880974020652) (lf 1564827) (lf 1564827)) (node (lf 55531042021381) (lf 9371981935014948159574) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941383) (lf 8560289146082511536176) (lf 135805726941383) (lf 135805726941383)) (lf 3506559)) (node (node (lf 1384489) (lf 7822338321638029361206) (lf 1384489) (lf 1384489)) (node (lf 14027432077) (lf 7231844327605877866504) (lf 14027432077) (lf 14027432077)) (lf 139654084813030) (lf 1080947480969412632))) (node (node (node (lf 112161729912964) (lf 1144000075715772444) (lf 112161729912964) (lf 112161729912964)) (node (lf 132504104607917) (lf 954868680830386240) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 7231889365801174908940) (lf 53332287348809) (lf 53332287348809)) (lf 3162391)) (node (node (lf 1677910025) (lf 954855486690852904) (lf 1677910025) (lf 1677910025)) (node (lf 69823350956087) (lf 963882477154910284) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587351) (lf 7674701306558673305632) (lf 17114587351) (lf 17114587351)) (lf 3424597)) (node (node (lf 12953329817) (lf 954857687056285740) (lf 12953329817) (lf 12953329817)) (node (lf 98531217821732469624815622) (lf 1144034160576233562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 8560181070686570725444) (lf 62129454243913) (lf 62129454243913)) (lf 6862945483724127797272)) (node (node (lf 7046832169) (lf 8855401025763917086774) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192781) (lf 6494019600652427411464) (lf 62128917192781) (lf 62128917192781)) (lf 974899) (lf 8855401009271242670104))))))
set_option maxRecDepth 524288 in
private def p26485 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c94376472f8eb21cea36ac6d50e5d1c6e36a871a8e171b5438546f98daa1be238cc7190e711cb638c872c8d831c6436047178e6e1c5a35fc7370d7d1a6e39b869a8dbb1d4c36e469d8ea61a72302c7430c091d063a086048e771cec3024e7b8132012473d4eb3809a3aca76ec0a901b3012c06c4edb86920e1a76cc03d1b993b5e01b80609cf739ec02a4ed58a5e008a769c257013e0c9c13846a3855e1a8a738ce7102ed39e602682b51cf13a5629084149c5307a47144e8d8bb21942369c7190da538a604d8e948d4709840268e8d0d4638a2353c2b30d4d1a8e35187450d9d260e27289829bd300ec6f44675807219d2768c9c90aee270a6e3c03b1b8d038e07180b89d9f06540dc4ecd81ce11ba761c5f11d853b2e33681d69d93006c1c44ec780320752762c55703ad3b0e105833305113b061568a918cda0752501ca0315220b3c5bd4ebf807a018275cc5e1082926be07380608cef369c4d7408f8cee023a424c4a500c119b600c80628caf00643404015802a195c336483990720bfc4244681842e018a33ac11300bd19c6024808f009219c433a87510e8a198434080551d72036275ec5e7080d3aee28b846e9d73077c15681d49d6f1b843304eb59ce205ea33dc67b011d3ace12d8e288ddf1b8c3a986ee9d6307b4757c049011e19c43a8866100b200147154e45811e391406d46e5811e19c433a87510e8a19843728057000e0dea250c4a106d13aae0358eaa9d5b0ad43534eab81520ad47214ea79d4e023a754c6f5080d3a9e33a866300b13a9622183868caf1d1432b4ea38c7e0c22750c43d022a12c274fc04901f2036a205c50908153a7633186f69d3708cc1384e998ce2023a715ce2b03893a5e15a81ed04c23a5607f86a68e7b1d5439e86049d270bf444c4e918be20a22747c04903ca00ac02a4e8d85d20c12745c6630d693a261a083869d0f03e404c81e904aa1a9a742c33305053a0e2b1838c9d03012401683af00ad39fe19382789cfb0c941834e2f8c7e174c18385e106420a22353c0491c9e1c6435381c3001e00147174e4f8092199c3428e4e8cf719ec0e446d18e6e1b42718c5f10509370e0478e3102f51a2672386888dbf1d1436f46eb8daa1baa339c673011d102e047840b1b8619c273dce4b02ed39e605480d8844b0ba41124e77883a137c25d4e7589be2e1a739c75b0d8b1d543624e719c8e1a62737c03900c538fe1238e3e9cdb05ac199411988e60464234465f8cbe1c02735c4bb0eb61c3e3aa870e9cd3391c35746798cf2023a37ec7550df9399e01c80609ccb188427286449cc70fd471d4e6182ba0b1272fce3d066d397636586db0e2a12ea3abc7590eae383a72dc11700c926364c684e713091aae3a886aa9bcf00ec6f34e538e8a1a8a725c6990cc71d143314e438096023c72280e08d871d6436146ad8d5a392c13a466b8ea619aa71fc04100f51a7e3a986ac8cf7390c351465d809a394a32dc6eb011e197433d46558d3e1a9c32a865b0cc21ba471f4e598cea023a71fce3f00b1395e3a286e49cab1a9c38c86e89ca7064c0e24e51867e112c1c14dd98072376232cc04b013607f407f808f0ce219d432a86590cc21a04727c055000603626e2c03b1b89393601d80629c971d4c3594e499c8a023a720ce41011d391e3a286809c8b1a04721c7450ce9390633b8dd501b11ae632d86b89c7f001c1be4e3d829a388233fc7510cfd38ee025802b013203e4711c055011e388c330468b8e6e1a2a71cc159066d38de10380629c6b0ca41384e338ea21a7a370c7510dc138c671186948d071a0c39b86a49c5f036402a867d8cfe1d4433040c182ee030434b87530cf938b632d86a69c571a9c047865b0cf138a60c981c29c4f09c4712c08f0d62388e3a886709c4300fc03d4e1f832a075270ec19503ad386e30b86431b6b36d431d4e19807a018a70bc5db0c9938560cf81a10c25197e32f874e9c2703a41634e118266051a707c6170c8938360648e0b85220a9a701ce030a1d38266e880229c0f01040dc4e058c461912701c6fd0eaa1c7a700c2931bff03341534dfd883610ca39fc73f0c0937ee34886ff8e9a1bfa364c7130e4a1b226fcc6fb0e1b1d643864df78e1a1d643a34df5897637ce30287110e9a1cfa382c7590e0937c631d850d0e971d2c3a687209bdf11e46f6c419086137ae00b801f06d106660cc819705e937a6108805e9bcb133c6f24de7842a01926f2c18b1bc705641984de186920f1a6efcddf185a0e6c6104ddf9bba30c41cf8c1e8d9b1d443664ddd87620e646124ddb871218c41c34dd9823a01826ebc6e71bab1cdc3414dd385260a926e8c1990336184a235c631071211aa6e7c6070c1a11b26e6c12300c1372e08f84b09b9302ac06a4dc78422018a6e2c21500c5370e3a886f49b83030c0d8802288e311c4304846a9b7b0d0c6de4dbf86820e226dec3d9078d36ee0ce822e8e4f1d543934db98c2218240ae815f058936de2b18daa9b6b1d1c6d9c7590ead36c66d88b2f08f62d4a6d8c481091a2c8a6d7c4210846008a6d6c28f05f60baa6d5c19d03b936a66d48481090a298a6d4ca5f092e2a1a4e8cda713a2125c4fc4da7890212144ea4da59b4a0b3c16c88a70902228a6d2cda505a626f424089c09b4b231424088c8915b0b3c16c88ac9b472a2c54b847f14d536861fe84011615) (q (ReplayFast.packedGroup 6 0x342600883829a0f07847eb4c27984e0f445da4ce59a0e0e746844c7798ee0ecc1da8d9098ef362c1db8d8c98d70e5460b4bd58c1a181c23746ed8dda1d3a2b7c2611d5915ae2b786070ad52ef65de8ce5028631da5dec145027e31aa5ddc6170c812e9e15a82611c912e965d28bbd174605045dd4ba5974a2e9c0a18bd4974b051409f8ba49e5b004c0028f2c9e4b0cec7924bc382062f0a7efc0fb17713f765e180f717793276085810701fe3272070c1cb0d0603826eecddd0ebd06b60c786e30d3a06b27edc21700cd3b1e1058ec700bd3f6633286e7073a0dec00380568b6316bc2d885669faf09543a946a781fe1a9a32ac65503893f5619d839306f53f4e0c78fd184c607127e7c03d00c91b7e36f86f09f9b155c3774fcb86860f1a7e4c62f0c993f1e70a81d49f8b0c8c0ff82789d4709947514fc3815203823d9c04b0cf11a26213835186a2184a07ac0a9027e03d434446c985b61eca2fec5290bfe17f479385b50776088c25c86c905d537d614781331be93f062ed8fbf8c56192a7dec6190c753eee20f86350c253ee631783130c9d3ede30b863a9f6b18d42344fb3852e031c1544fb189c612e27d7c6110549385e382844e98fb06241994c5f8c56385a62dcc7d18be0f2c62d4c7d879a0f446664c6198c20acc63e4fad85023eae0c483369f530d743a0c7410e0210c2670c5c90c8532ae01380548a8f151c3094c739f560b7a633cc671f5232ac0a18c7298cf319c6704fab8d82199a675c4e30975328e6758d010282322a32fc65f0865319e651814518cd3ea609f814118913e9e0ce81d69f4b3a047d1c67d01b13e861028ece9f3f065410281d69f3b23fc474835911ad068e0d181a50c253e6e387871f0a1d1bbe0ca820903ad0efe1f5833f07061bbc1df4f9987de0cfc2a283829f2f02a47224f9580de0fb43924f9384c239627c8c095013e2e9a7c7c0cb0555040608080de9f1b187c3214f8b84823e1e0cb822e9a5b007c7bd8daf01a9301e7c38c0703da34b27c4c03b00bd3e1e0ff81e703fa2ff2576c58d0b0e2bb27c2c57d0b0215dc57347578eae1d1a7c1c3cd0796312a791cf2306f53e06629810118751a2e1d983a9199d19be2b181dc80ef1a2c33780769eff029c0548c3c9c8b012c7224f7d808e008a7bdc52b0c66184a7bcc3f30a7e0df27bbc5e704f13dd622a838c9c93392406f4f73829e0cca736c2f91cd93dc6737812c997f0ac465f4f6f883211dc2194f6588323d92701c41908ee139470184329edb11dc2728f6b9cca3da62878f678e461d7a7b2c4771cca10cc7b1c6ff0eb93d8606482a69ebf163c31d4f5d86920e221b8c16706650d9e1b3801b06e1180630084309eb70a4c1544f5985260a9a7abc0e91eab18d42394f5385223d227a8c63505893d3e14085f49e9b107c2204f4b85220aa27a4c63501d20b127a3c22b05e91b1e37f86c69e8b18d407484a308d93d0e14083369e8306cc7834f3f84fe0cda79ec6c30d193cee11585b49e7308ac1784f3785260bc279ac27f0bed3cce06882aa829305c40a44f31883612f2797c04d0dd2395c7168e5900160712335c1770cd601d2184c2e906113cb61be8eb700b13cae12b832706093ca6016809b04020ebc02c4f278a5216ca792c02d072e0df4791ceb700ad3c8601b807c9e3f178c29f85d09e3b18b43264e31842638c278dc2b101b13c6614182870bda08720bcc0750cd605e2340c03d0d013c5e15a80d89e2b06e414a82a69d5701147554f13888e038276ac5311da93c462ac855f0c253c3e1a6834b0c253c3615a8e790d06070a785c34706d13c26398871109713c1e14882a49e0b17341834f0387d21c92780c2b301b116de2ec85b69dff17b41424efd8b72183c1534efb81aa02bc152469786760dea335c66b0d2d3be61a3836c9def005c0304e7b804e050473d4ef58a5215b2779c68303913b8620d8ee09d3b3a7420246ad8d5a3aca778c6490bbd3bbe1598edc9ddb05441ef807c9dd70d04774c455070d3b9e1a083689dcb37440dc4363838a1a8435486dd0dd61b541b1837f08f61672771c44b01c13aa63928ea89dc31b2c3024edf818a06bc011468981b61a2409a4eab887a0db274cc62d0c951ab635286bf05bd089e12986ad044d02d605a82a69cff0acc728ceb30d063b72717c67f1db938ae1a0836c9bcb041c02a4347868e0d143094ddf80aa19f476e44f38c5a13cc3254ddd8e4614326e0c03b00c10b2607c8edc85830b0430582c89b5307246d1ce5506f91d6631c82e28eab0fd47174753809a38aa33dc04d0cf51956027865488d711ac236475181963702112c06d04491d3612b8e7e8e8b0984755474387da394239fc5731bbd1cee26b8de48e7336a46d147378766377202cc04900b10156024805480b7012402d40578092015a02ec04900b9070e02681c2844f01b4113413580d604d21bfc04f06fd0df6027837c80eb01a403a43bd80de0ef21bdc04f06f50e0e02783828703013c1c041c7809a071a0e5c04d0395071602681c4839301340e440e18096038206dc04b01b5037602580dc81bf012c06f407780d201da1dfc06f077d1cc63a6873e8e131d34384468f8eaa1a3a395c7450e551af63a286bc8e4b1d4474c46db8ea21cc236cc6db0db11b2e36d86ca8d271b6c34947238e4a1c8a389c7250e251c0639287008ddb) (ReplayFast.packedGroup 6 0xe7466450f588de059423450f38c2e186c5b150f18c2e187450e50ef8c3e2d72876c21f1b82086a875c579173943a62c6858f0b0e238a670c6170e921d6c670863a925b0b3c49650e7a1a60a92872c35d06b62ae2871c41b083a2c92870c1971c0d41be83784811641437e31886131fff14ac7ff50dd8a5a073c2b650dba11e008a86cc04706d6435e01081b88c07180c25d50d581ae0b0270bce170e8d434e0d781b50045434646382cf1149230e46182cf1141384e31a8e12a19f109c7bd50cd859e24ba865c1671f81432616789308e13107438484ba9cd7188420e84e71cd61912863c4dd1ed33da432250c58a4e1cf25a4c4e309ca2d224c1c4e313051fe627184e50ff106fe0df8d408e131c2422750b3a16642ba6c0c3571b0636041e68c90a187126456247c385ba1f0a860c2d9113d42fe16987aaa0c7109c83150bd85263d8285dc4270c2542e6271841b0526123437f87110eba33ac707813105f2407237fc6ff216a10ca85bc0bb1c1542d605d82a6a1671c4437f8ff2a12705648494def86ae37ba858c1851e8542be20d84ba99d7106c6754b33966640c2856c48d092212543ec4b33891e124c5704ac79666125c56350ab9416122c4ed50a594fa125c52e50a393de12444ea5031901e1f8424587f69bf342948188df9214542a66cc8d150a123672178c29f05e13fde85290311ae21fdc7fb8b24a14b42ac85490a4a1572c7c5988485157d42a623d84911595429e1c3856a8fbb1f8c3c187dd0fc2160c70d50a595c211e45aa50a3964a11fc56250a18c2e187430c8a18a13f0a4c06882a6a13b0a7c1794d718936120424b87d49a07340c244849d1595340e3ec84850ff533fe67f8d710a16340a67fc5070a0a33fa150cd011ade14246ba429f853e0a84011509b8c3a186c4de5099861e0cca6eec4e5090237745dd509785320c64179509585320c641784431883610c2384c7090e212d162718b44a127018c0965091940a2a4c17f8b7ea11f18cc2968612a11b139c2718b54a11318343049088a1170fec286508983a615c2843c3b107560e7c6bd4b4f89ce2d3a842c6310c25420e20c8b4aa0d7159c2b885a103a931860e8906a80e701cc630508188963152396c72d0dd141fe6838c42a0fb1394320507b85020cc283cc633058d41de31a80e908d941d614085f6a0e701040414351869e0d42838c6330acd41be23d848d169d33862b98ce10be541b614c830b05e541ae31990268db315dc7de424d8d261b640b882f505e204c417c8149065601c4133824c9f6b3d547da80e9096141a61108f2104a1419e14c8f7aa0cb0bd40af82f0a0c718b430949198b32160448c506182e205b4405505f8266216a82ec2cf15d140de81b884e8e97143c3a5863a968b13945a2505b94ca416616789d6a0af039c23850559536414e1678a0ea0a309ec128504f884e008a311c62305fe190a826c27f1c7338e4198504b8c5615c2824c6330585411e246849115c52b7e246849115bd411618b82c4a087087c120821c9f6305fc1994b1d89c6139458e4df98902125c55e473f8852184a39bc73f0e6d10c67d88df90861410647f82d313e12d462738b509bef37dc31d471d8e1a1c7281fc2fd14a13dae272847705fa05c47b5503d8e021d3c7db503b8b022e02724c04b1c9140e6245848d15d140de0b787c6a06b05c40a3503384fe0cc2818c48b091a11dc5674179812605e276fc1b51dbd02d605580b49fb302747ec46a783da1a9a7e2c2571f893dde0518f769f2701347c94e35813e38d2184c25d06113c7e1f98f1e9e1b09847864e2984aa38a27f1c3f71fc531ae1d18c6a9fcf3f947f34aed8aee2bb2112c25d04491d3604f874c8e87013c3a1502f8246019a7c8c09b1f2140b617f8e049ddb00fc776502b8b420e22814c5450ca9409e14c82c2a04b0c4c7e446e58dca00040068f2283b306540ec50238566405a6f2c60f0ad9029e07c856e80530acc07f80a701b200a40f686851baa38b433281c9010e3792810c67d00ad407e30882c6a03b0a4c179501b840a387a80cc33b06fd3cb61198ed28cab3cb432a5017831e078c0e150158dfa10ca5dcc6250c3618845cf410982122ee2809c8150fd60d743fa45978b12165a2bfc5890afe164c5ca4fe3873a3fb239fcc770e7d1cde63b8c310e6e30d263bcfe318ed16562cb8ae90b2a237a2cbc5970b262472808c35d06b623522bac5750b12161c5774f8595d23e14572500f811a402c0e1500d8a86071c805c6a52013375406f4e7181f602a40a080931ce1401e0c782610385401601c80ab02260352801c1970371400630983471fff14b40114db58c2e36d43204ffd8a9e0e227fdc10b01320152738c3251ce23c6a7fcc52f078216ca70ac19503b9327e70a81d6977f2efc07f8c9e9fef11f4241848916613fd600d83869fa315147e84c2f872230ba7f9c41b0861341e0c78d068cd7024c3354dd79bae0e0a07ac4b701e93fc622580da9fdf0f646de84c906d13fb67f683a9075e36327f6cd7b076a35fa5f1c4d509612f865ef8be307222f827f5c391179931ae1cd8c6a9c8b026c0f482550e4a3914330800300a93fa61cf83ab18253f9e7f38d7d076e35fa7f3c3ad075e36427f2c39707460e846c44fe387420e741d18d988cbb096c32e4dad844636b2359c69d0d653f8661283931839))) (q (q (ReplayFast.packedGroup 6 0x8cc0fa82710d6606a28c3d18303ea461a86ec41f0c6a03a42374df189c62eea36fc61b09be37c219ec33d077a1b7c1b04037806e01fa7a2c41f1e8934862948d2098c7175c7934771855e40a23b7c7710ef20b3c3b7413f828a04fc631502984c2072272ac1c91caa406277ac23105ca08ba6d4c54304c236a2671c63121ba44740114c7587e640a2634cc69028604fc63a4c6998d205146714ca7994e3132650cca1188532a677a85de994f32bc0a08ca6994332840a08ca899d305140a18ce8a31b16445cc51838056460a100c20100b9462e07d810b021e2f3a8c4c55103ad068e0d1822ea30f3a2c13851859c8e3c6a8c1c1f500a93f7e2e085bd12c1389e00b8e269d6b0a3c1764105820a05ac64e8fde98cb01b40358c649c4b09647128f769c4f007c1b54d2f9d6a036267fc06d04a608cc713486184a609e242cc2b31a5d215e430885909c6215a150ccff054146060ce81d49def3bdc078517f97022cd42468b94a2fb0d241c7517b9d9e45e61488043054d3cbe2a08fd30d521b542cd41ad8a8606b41be40139e5e0df400680130ea545de2e085d08bab0fd42ea51759dae08628b9c0ab01e145c6074812ca2df0334155516d89be143a203c3e5080d459e8b38970a2d7265c01180c3054d45a61498612a23b14ac1c2856ca07b106423d903d08653dee1488f7b2239459e4b6858d12ad03460688e0a925b24b44a24cc98c22182c236497592ea33228b2c5290ad1458e14091619bc63d0a8afc17f22bb0c4419746c39b56086a346c28f02920bec34686c305d942760238a428167427405980229d7b028c75e4ea780923a9a8adcf59045d45661038e1ea2af0fc47ea515587d60cfc1bd41a5845e06942d945158a2a103a1eec3dd00fa006c1e351538bb217d28a8c5d90b693cee2948f3a9cef02440138dde9b470fcc0c78da29c9704cc73b4d2f856234ba0bbc09902ee392c02b514f872e36128a6c32d043d197e32f863aa29709fc2fa514980fa09428a3c56303ad3dde12c8f769c530acc7144d2d804234b23aac2650ea94036224900c974f01345d341ad83f206b2720c04b1c813bf61208efca28b0abc803514384ae19e435c8fc49f3315147cc8e550391368e2a28da31fa145061d4802d00ad3f66352866500aa00140e24f2381f23f641ce8dd51d3e00440018f229f2f01ac7cb513f84fa06cc110513d808a3c2a89dc0451bd6035289cc1b30549432e8658c5e86d301141b45137852e0a9a89ac1b31ba537ee20d80bd086637ec7085133862a44c6327912f82b60cca896c1710a1d1d5e3ab8fb69c0b138c702512b8b6a36ec2b850e39fce30648718c3488bb03b422e5129853a430a83bc0e920ee18447a84805900a353c1948d00a24f183c30382c4a1df185c87751118ac2184a3d4c2fd0f514296319856ca147039c096508da14642925b6c28122212c768468b1d16d9446688c8aa8a24b05640a950fd884e0d4a87bc2991c2542ee31a90ba97732ee487e41e59a5230d40f28d44a17f0b7485f4f7b832a384a6a4c2911ef5297e87b847b0922297a690c5d70b6917fe2ff86448e7f18c439f4d1d9b763332641c16102ce0bca63ccc791a92321c11b8d2098f331e4119823b190531e663c82351a39249e17f82fd124d442e17e82ec999b15ac6668edaa14f33348534bbf85f2386a3e0c9b705aa1f02083cbbf020e03dc5e74a438686008a519d10b14661244521510b891a442a891c27f04a144861a783c6a23f18441535113858e058c16150a3a146125c88944b58d8a1cf425a82eca1df2ee4877511d83ae384a88dc44b1f2d446652c82fb143d445e23a84711bf11dfe174877e8f270b6416d8792a22b0b2c48848b185b20b3c45850e3872a3082841d0e321062caa889c9cf13aa12344ed5111881e17ea887c8e51202122c48b51038c660a743094b4ba2062d2a886c2fd13513a4e1a089969ae32afc749889a9a0735c4681510b892e28ba861c6350e7d411e11785b8a06303140114f8d92be12344ac4997852a0a5c011429d85360a724c7c967132a122c4bf445d871211ba229c45d08a6184a4c3c997131e137c4c3429d853a008a55fc2ff060222ca52aca550fa6126c55f4a55892a12343ec46478c82191c30f8a5505fa2a82722c04d1c892d2e515830113912c762728b4a8ff72c743fd4b33966640c48618b30963f229427188a6958f2c7c8238ac696ef191c7c68b7709c62e22855c0c90555429685589f4964f2c9c5358a8109162a5a593d0a5092212345314b1f95ee2d0c2458b909463428431d4809892228c2402c323064a33ea3dfc2fb0f7d1fee58f84e7164d1fe63fc880509ce1fea401c80909be200a372c04f0dc9442631b8612a20f441c88482cb059a1e42884c7b505ae22ba883c9c911a20b443e6510585b60b3c16c877c944b289418089baa2070bfc17e89b4877f12dc1df510181de3d52739c2fd05d639cc3234c079526138c54b4bf3980e080c0ff81ef17e543fe05780b10c2543ee1fd90faa1fb18645af50fb86ae122c6c147f7862e0bca23ec4890fe911e63fb8479092611f456750f9a1f2124424a8796a1f3256424e87988fdf124424e87ee92eb25d423d84950f3525d64ba84890f3143de52e848514f5333631885688fef2c943fb8487158911e63f08479100133264bf898508fa1e925e4cccd1792) (ReplayFast.packedGroup 6 0x392275dc10318a23ab41f880df18aa1a140b386b902b6312461f874d0b823b4a756cfd5189600f470c820f18ae0e7c8aa837b189e0ce47f74e5b82060954159900b202d1c2e1248c43205e38646298c4b04aa079c3858d099b8a3102599c00f03851c2e1598103031e405c80786a90dd63f52124c26703c231641b98551041e3e9c0eb81db0dde40bc6228019053631041248c5300be396c1198c3b03e611244468fed08e1078624f815718761c2c62381e101e62ccc621820f093e055c61d870b188e07840798b331886048c62983f31c32312c7ea86e71baa3b0406f4b3384b20fcc75685450566072435286a91baa1bac68480dc8e17127c1f98681042e312c8178c531faa1b9c3748dd51c5a3f6c079870b1886098c2a282b30396003c06e470b81be0ab426041e180c23afc625849f007631040f08c43041e019a0f0c1e1166615143748e2d1fa519a67ed8c468a0b127c8aa427586761be41f3827506f6127e0ab8c3b02b6420213ac0350dd619a437c849f174606b413a8c46893f027402c42759cae0f9c02780a304ea056472c8257189106b61bc8c531db2312c19d81230df20f9c6f48c4117da00d40d68c431e963b1a1bcc6f922ee3de4856837902ae30ec0ad8c550a0a3aec343863902061c2c24f50ad8df20f9c8568380a2ef1be41f38f7906f642b6224872c9ef31b9c6ea8ebb82b605640ab8c551892055461d8f7f05623b8a6d1c15b18a91cb60ab8c3a8df30e741cc8391174617466298ed91895173e6d18ebb174509d60378c4f00da311413a85af18b1166e29f8c4b17da0e547bc872d0b3513061058a908813460415d8409215a30ea204c6870e361be4342871923020aec61d82b71f4e18cc29e815902ce0a2461f8c550bc2175c2948c590c260fd41a785d10b9e021c20484c118a21424275844308963b6c62644c18be2159c1ed84c11bc110262f084b309c60f1c1e4840907b63142856c2ad02be056461e8c3f01f63b7275ec15f18793ab60f581e103d2315c6208dc517451cce2f285410016059c62a83f504aa013433c87190ba11cae61d8f811d5909d60ff85e704b2028c75e82750a7e0f9c395873322ed1cae2f3825901463af413a853f07361cac2e2859a9e3f081c7674ebd84b21ac436d8f1e9d77096405181df073a31d462185e707ce0824620802b00b2199c33486b90df209d42e38ebc9b4709642f381df0146083c10a8c43188215146d18fd307220e647298c4b18a61ad476c8279065230fa39ac1e31881119662c83870712110c232845b0a7a315462983f502c63124132863f0ba61cd438b84ef0a06141c2078c3f09aa045c24e4b338a8a0cec1f983828a9b3aec23945478a9a151a52ac62f063219362ec864c8fe31fc460c839d1b051fc61c88397185912765998a55215a127424b87f0a403158c7ae8389069a16e28ffc2a51c1647f602180d496ef190c30b8b7692e717142e18972a07f125424d8b2c997309f48f24a53a07e2a724a0ca7f05fa291249bca13153e0bec5294935926a270c1808a28926b0bfc17e89b2924f116422886128f7f1efc4948937060225523dfc927126a0bec4a047b78f521efc3e747a98f521eda5e1cbc317ca03fc65c4bc382222f0a88ccb4b223139a61128e691f853d466648f50a3f7039c0954cb181de18d423643d1a3f632c41e88c50a3f70f541e58c4ea3f303e406f51f780420e228fad1470ac600841c751f38b8623da8f8c3f50e4947be69085a6880f0f2c20351ed831e3c328b2cb5d0b1e242a886c2d911bd3fb60b38f489fbb3e9c1274f6386860db268dc13920392ff62eb916497d72ff468d820317d52ff60fb81f917f920ae0c085228f531ea43d5476d8eda20ac0ba816f104920ae464816d10551db63c5878102e21db2738c5c51285292617f910c93ef27dc52482fb150535ce0a0817892af170c4ab4abb9576170c5754c9d9ec63fca082cc9d020a3f72688c39d07223072679ccf31ae633646888e71192938461d38d8a9bcb05c47084ca7883e4212637c41908f610ca05ec41b017a10ca5f7c60b0c1e159a5dec57307463fb25d6c51b0bf5050e0a18c6e97572ef46534ba997562fbc5d4823317592fbe11a823717dd2ffe3058de497db310429b8c4a97572eac5f6823b17fd464e3158529232547ae21284c4a3d306cc85551e780fa093a8f2c1b30495478e27c8e98a3c3374c7ac80432335477e2b88edb0b6547762de8b5aa3b7170449751d995da2a6a8ebc5c512a547562de8b60a3a70c4419951d186220b0a8e7c50902f51806300853aa39b17143d251cb8b7a2a728e4c2d50fbd471e2b885a2a38b12b40c484a6a387056c2394e8b9d1609e28e0c817237f16f440e51bd83063d0a8ddc217066d46e60ad8468a36f16f443e51b58cc201528d9c12b02ae04ba8d8c1dd043146be04e914095ff16f42df8afea35b2ce481c8b84a35312448d451ab95ba40e456051a9892e2cb28d3c5c31571469657491a38b7a2bca8d0c48d092a20328cfc185025d20460aa82f2900712543fe47f98ff2200c4084e25814638928cec5290b69466e115822d037146662b88fc7056e184a8cbc4551db5465687f8022a32717742b35191807e020a897c3a91aa544a689480229f730c4c8978fb8a31f18b427f864e8d67109489041a98092012c0278bca8323026c12981910056)) (q (ReplayFast.packedGroup 6 0x77c1088c470bca072a0f0c1bb18ae310c62c854104c606b40ef8c4b05120d8c62983ab03c2084462381cb8c72167c3948e330ee207140e5873318910d8e62c8289189606ec62b8c43035a077c091836303c20e9c628852117c6103a1b1c1231b810a2662581bb18ae310c2a081ad03be17842f185e518a2311c1088c4117da3f4c35486d504923a546294249875618e42ce41ad988606b462c80670492311c0dd8c570a82098c091811718a630ec0f786390566072435486d51c32150462583ab0b3a371c5f642498376315c2a0826303d617948178c5300ce045c61d86390566072435486d50b3e0eac70c8c4a83c331045f68f2e835b310c0d68c4703c231341398eb7188907860dd8c5703d640bc62982550a860e7c70c8c4b03c2045c61d8449056639520f0c1bb18ae07ac8178c531c32312c19d839f0a86095402f8f89004a31045f6818f06c506b68178c4303c206b4196865a835b07841568c530376315c0ad8c5505120a0c2f7823118a206b4626827302b2055c6228c4902aa30ec0c98c3d088e39a20f0cc530376315c0ad8c5502ae30ec22381e105120a0c2f7823118a206b4626827302b23114624815503260ad47348c3c83c3314c62b832d18920abc0f78639115d06ee0dd8c4d03c2056462c8c490492311c10b86810bda40bc625828918a60e4c19085d11886098415781571876112476086850d0e1b4c3758307203218f428b465b82ae0b022e8c5ed0aa216920ddc1bb1886083c2e7c5cf093f006c03141bb9b8a31040dd81591892098424f81df042e311c157914506461a947298dd50d7e1ad432d8c5904e63ff4622801b069208cc0308dcd04e2045c62987650ba230ea32dcdc51882127c0ef81591892451472986b50d4a1afc6ea8217188e0c8c15781bb1eee31440ab8c3b0b96314c2e8c0d702060b0417180df088e369c28c8c54893f019c03180f3022e006c32d8c3b1ffa316439a8386849309246218de7093e1c2c3964379a02e310213ac27506f21742779cef301bd3bc607081231bd23f6c62b8c4103f23c4c6268ef11b9a110c7fa4f1382463f6c62b8ed918960fc419d83951b52019c1058c429de33f6c62b8de9188207e477880670d0a082c7169007188519667ae8c4e8b97095c1918f131746026c35380ff03fa310c72786d30d720c1c182827104f218f417282310bc236ec622806d0cb2172c62c85630bbd3c4e191825704ce048c13b8dc100c2019c62a801b1e261b3c183863f071231642a7856304353c4e7238ea51de33f0c06f8c3d01f6055461f4ec18892040c06f4eb784a6056c0ac815502ae31546248c3d18760c8c17482b11efe0c143678e471dc6390c626427382b231240ab826102b6055461d8c55187a0ad47bf8e430d0a1b4c35c8e2d202e31040cb8eb7188e079c19181c9060e0c1429e863d05ca177c11785e1046209ca75bcde9042209040bf82829c873f0c789844318a63fd46e64de79b8a31040ef91450d4a3754157815502ae127c6f38c3c8397027c61f81e7010e072415780e182b23122005c04b056a002c72c8e431ca6003c0e5400b8012002c0704e25882a31426f3cfc31875342631c879088170fa42054765989e314405180a1188e30fc3408217205e312c1f18f8318a60e9446a47358886098c37c86f70a82315c6e2902318811be63528dd50566037a37bc2630566072232dc03b0e69173e2ab83888a2f14f42a185df0bda315a28ac2570e4914161d1820306fa3adc02e440780da097472c43719db6313a19fc3471ef909de76c8c4b0246145c13b8c4d067e31441c883e70676013c0338dc103be31040b282751876315c7ed820f188e310c0b3849f01463e9c15982c106f61d9432d433f97c6145213bc455095d019602783e500de028419f8391073201946258c5318aa00f43408c471f4e39643928e571ca61a5435885051ef21004194827904ee079c0f9823118863c7c620433f8142013c1f2806f067e311c7d385cf1cb10cfe37c8c550d02312c10b80a102d60cfc1f28d0906fa395c37b84070bc20dc41444d0987ee0eec34083e31f06085c29e8dc500c62354620801903c6075c62146f98d023e0c05083e50a12101437b8e5722aa112c2228c3b18a6046c7ed45cf87ca395c050804f00de3e9c2e78c550a121c9437a8ec08b9f34247d3804f00de0f9405087250d62099c19f8e5706fa14f4729816b0b9e0ca40f98e25117e09e462c8ef1065d14161f2806f0d62379c6208f75189a0cfc2828c3f0b9e019a282c6f90a093dd67ba853d0aae41fa2e7cfa703be083c2e78c4318b20ca48a28d0704f2312429e8ef18bc23bc2032c06f0736315c1c88c4b0d02311c7d386f9187e02841f3804f0e4a01927d3c25304aa09646228c4318b20674107918880cb1be461f8509067e01bc1c88c4b0736315c3408c47007a02841f3804f0d2a1ac47bc80651bce077c10785cf1882310c62c818f065209547eb8279011e14f41bb85e10bbe1c5c31e84ee9ef303cc194817a9d830f9c20291551f06112c2228ebf1876046c6294ebb82ce4202756c195040e075a72dc1f31cb6310c0818ec11d76021c046825304b2037c6228c591baa19948c18ba31d5a31441cc91551d8f16bc6274ec1a0121b9a75dce5b1886040c75d8ba30136460c330867f01bd3aee0818ebb07ce0e64051837b001a) (ReplayFast.packedGroup 6 0x1f243668f04853b057c0b38c3d18aa01ac2908ba3010e0d8c1cf829c8a430fd4107820b18ae311c12c85e5013e0ca43d986b904f10d8e0b38c5507ea057c61e806b1efe2e8c04c808722361484626408784b2021c1b141cf855a07548c081db032a3114620806d04be194c1cf81cf1745194e1588c488ba32e8c0d08e3b18ae0fcc2ab8c4c8b972e8c2cd837a8b3f15447ee8efe8b37382c2cd41a19746080c62482b1034231645d180990b3e31040158ddf00aa30f433081610cfe31548fc844308963a0c626459f834231645d180991892172c62683a30b3e017462a866102c219fc164c2c9187906865d18099034230f40b08087040631241588c4918aa18fc04c8e4f0da639f22e5c59b055a2e8c04c816b032a035c6248563228e3e7c0ef8c47065e049472783270f921ae436082e30afa3f122cfc0990746112c1f886e51e46099412b825d18a231646238c450bde081412082848343312404381a1189a0fcc2c4429d832a31020d0c5c9053a06840ce85b4853b02a46248087174616241f78c4f053a310401581fb0562377a2cec5e504f10a761a48ba30b360ab47d28c4b008e36fc521829d0aba430c1c3459b82d6035c624901b188e0cbc092832705621eaa2c4c0a900d60ac472040879746021c12f826504b231146248c4702b2058c0af8167187e30ec7bf8c5501f21504620802b03f60154330867f1d3e3fc42218c4d024a3a246258bed075e1f6a2a0d01b062e3e2a290c06b1f2e19c4221802d1d12312a28bc04904c615043a98725000a46d21cfc15902ce30fc7318c54839f073c336437d873e158c1be439f888600841c7837d9d76313215bc20b03ae018c62b803d189600ec5f68c41003614f461d80dd187e082c15680fb03f21e3409488df072a31342b183870aba31642218455124e037c62a82b70d0a312436987190ea90cee15d80dd06763b0c628433b8d02312c06e8c3f0576312419282ad01420df42ab833b072231321bec20b0cae075a19dc53d0aae15446268c59009e0f9c19d826506fa1b9c72b86d11cb20c1c03581bb8c7e06ec61e437b83ee31021bac09d0216473a1b1cc57041a311a13bcc4b0676166a032c0dd187e03ec13b85450a86316462b8065189e057c61e8e510b5e311213bc18f038e09dc3524361831e3f4480b81c718b209542a18c4718ae145c10b83151d210a2670c806302ce312c00c8c550676075c225853d1bae037a13bc0dd187e03ec6ea80df01b2112c0dd8f7e84eb0ac40c781e304c2070c3528e531baa396400480d884e70ac406e8c3f01f6045c621818f03c609840e18f0d0d4a30f46ea80df089606ee0b08c54822f037461f82f9022e312c70c81df0416083c623832f03760ac419280fb04623b4c35a86bd05bd06ee62b81df05620c9407d81bb138626dc2c4858d0e9a0b8c35f86b68377027c0ef82b1064a03ec0e881bb188a36ec1728f2b0d9e1b4435e86b705c61d340f0c57d0afe299a0ddc04f046633fc4a18375129d045e15880dd187e0c9417c81a71e96045a0d6c0dd187e0c9417c8c5703f20e5429b88df14ca082c197411781ba1304623832f03e6226c4db820f072a315a06ec1bb18ae02940ac8c4901ba31340f08207035a045c6258bed072a055c4eb81cb856230ea08bc0a503c2082c623820718820374626815918923b6475f8c53022e30ec15884491cb506b606e8c4d0376315c0ac815b18aa06b476c8ebf18a641dc1cf8639088a2b3a0d6c72d014a07841038c41189600d406e8c4d067606ec62b839517da06b413a8c5102b631541f882ad0396112c629837b0a421b8c36e83610792103a0f0c1bb18ae037462681ad205e314c1cf81591892382c0ab8c3b056222720e5c4491d821a1c37591571b45037606e81ad83be06ec62b81f91c9a310206ec1571b4602940ac8c491876037462c82650c7e06b410581cb188e1aec15883230d9a0c1a0d6cc3b01ba05646248c590c7e13740d640dd814a037434286c1039619b48a341cb814a056462481bb18ae082c62382b10646172c62981030eb106b68178c53088e40bc05281590cda075c0ea85650ca63d4448740dd82b231240aa8c3d1efe0ac472140a58376315c62181ad03be029406e8c5302463b6413b8c55039631341398dcd1b82311400d802518822fb40c98389070e14f422d865d18761a8434e81ab0466311c1598ef083971cb462181ad03be06ec62b854301ba314c76c8c4b072a0cec13b8c5507e20df43748e2d0dce375415981c7001e3b8a06ec1ad03be310c0dd8c5701ba312c1d581cb189a0cec0ac8c4902b6055c62a8c3b07e20ad46d441cb8e5a06ec62b80dd18960eac0e58dc117da040c3ed41cb988602941398c45035a077c0798e7f02aa30f206ec1bb18ae3afc31c8c43022e30ec15980dd189a150c1cf844915de276c5678bff1c2503760528ebf022e30ec0d680f303be310c1398dbf1d12311429e84430df21972052c1ad03be310c0dd8c5718b215040f08ed9007a314c75f80f3022e30ec15981cb0dee0e7c3528c4d1baa36fc74483410c62429c221860d0c1e03740529000839706ec62b81e11db2314c75f86391886045c61d82b3035a03cc01e8c590a82077c0e58c41031e3f4c35486d5201a167c62685e10bc60d04628836d099e10520e5c1e11db2314c0dd8c57188631642a08263035a)))) (q (q (ReplayFast.packedGroup 6 0x1452075c0071746000c0e882ad00a631040158127188e083462b81bb0cc219fc08b80ea8377016c1d7819d8746312c6df8c4c81d7312400380031882049c623820d18ae2e8c01582ad00a619fc0c68c3f01320c940d08ffb1876199407780e50d361afc0bd87590a0603aa0c6c15702aa30ec76e8c3c824f001c5d1802b055a014c04d80550cc21b3433f81170202312208bc15902c6057c61f82c91875040604d832304ae461c1828231046631141728dba81d712bc62940078006081c7a540038006001c5d18a9101ca019a003c00302ae30fc08580070006055c61f80990092059462a815d187a058c624805300aa198433286670cc61aac35f86b901d607548c0818d032a31146208f2d080e089462383f507d208c41428c590bde3142075c00302ae30fc0b18c4900a60ab4036c32505bd001e001802b005a3104625819503ae075431982b901d60cfa001c0531876001c62c806d039e000a036c10103f601b2080cc5715220ab406e8c3f000e316461d80530cda0adc623809f04b2179407d81bb0652037c13c86b90d0901b6548800718b230ec2e781171899000e61d805317460e7c0ce80990006314c0f981011baa199402e8055076e0e840158c57189a3f3462040079876014c0368007024e03fc5d141279876037407d8c3e80db00640318c3b174608e45d18c3b02d603e40018c53024e01b211cc0ff033b30fc0ac8c4902b631540aa8c3d00a606740eb81d5000e14f41568c591dba0fd413286850b121b4c38c809b0539067661f8159189205547bf8c3d031a06540ce8c41188a08e411291850d5d000e5d18053013203e40018c59000e06540ce8c41188a00ac02a86610cce19fc35c825f18920684796852084bf057c1be81f99efe036a001cba301f202640298309039e07e4000800300563904620825904be166c6238541188907e607c8053039e02640fc805500123e8a0fcc39f0092014c04c81cf1bbe388c61e826502be31220f9cba30886014c629810d088e112462a8c4d02c2056c0fa91f5187a30fc62b8c5901323f340e78ddf005631020ddc0fb1522035c2218053033e31342258c5502ce31248938273188206547568dc5000e41c20cfcff500c5014e0ef819f1876058c0b281571892315461f81bb00a607cc0ed81d522b20064620805f0236314c17481f90a0e316462b83f50c7e38642ab8c4b07de31320f9c1df0376014c0cf8c3b01ca017c01d8c4103f207cc62b833b188d06ee0ef80f303762e8c02f803b188207e40f9825d8cd2315a0ddc363033f077c0dd819f174603fc02941bb83be075400c81bb01e6017c1cf8ba28377077c0ea801900c6014a0cfc19f03be06ec2a8855718b2313408b81fb81e6019a08bc3f3055a37146208289022e31220ddc1d301ae315c15b81ff188d067e0ef8eca80a72e8c0cf8c5700a61bbc1bd4053833e315c5d180490a7a15442ab855518b231341f980531876058c0ae816502ae312461e8c55187e099431f806b01323c94339867918961a7c38c85d30bc206ec0ea9181031a3114112823104d60a1462341bb83a607dc15c80eb067e3102029c19f18ae154462c8557189a0fcc5d181fb00a631540b3815b037507ee5d181d5032a0dea0ddc5cb187d014e626844b18b214f415680df0d0e1bac3a181bb0706313c029800d00223904132825904be31246238c45062210220cfc2031745001e0eb855118ae451c62685c9000e067c5d183a30f0507d60b2816702b630ec0d08c3e833f315c02f8fcf00762fb43c6400798ae075415680e51876001c2258c5502ce05840ad8c49187a30fc76e81a10d0a391c15b86d30d721b0434c8c47013e0ca412b874d05c63de418385e91bb9001e0ea80e51876315c15681d70a7a037c3438dd50dd619940cf8ba30746016c003837e833f07540728c5701ba0adc61f8c4722be0ca470c88bf072a312a036cba3032a310401581f500da31240ac816302be059c61f8c3b1efe315404c844700aa19f406d406d974606540fa819d188a067c17c806d187e055461e82f70efd01b60ce8c4504ba0be45d1819503ea01b4620802b0092026402a8e230cce1ae47968c4703f6167c62a8c5702ca068461d41fb87e2480462641f5988207ec0fa852198ae167c62342e985f2314c0ae8c3d0a4203948ac81db03aa46046208551033e311417b8c5705d207e431c88bc8a43314c02f80190076075c620855118ae07e468444ef82ae043c61f43ef888a455c27787170dcd04366298f81021a055c61f439f821630fc0ab838181fe30ea1b1cc3b02ae042c61f430987e60fd41f78c4d18aa465c627429d8eaa311a0ddc44b070102160ef808502b2057c0b38c3f187a315414e806b01f214845d1408583be3124132808501ba083c1058c3f18ae311c07d83270bca027c15882790d6a1ac472386cd1dba06ec18340859892077c5d1830900d600040048085187a055461f80f900aa198433f8f1a86132e8c07f8ba3189209941b18c3f02aa056c61e8c5507ea0c240158c41040a162404d8c468613056c62a863f07ea05547bf8c3d04ca077c0258e23013602746238c51041a315c1588f1b0d0a3754369866506123a8c02d8c4505ca0edc0ce822f18a609f474a43639746312413281df01ae05ac04c81a118ae08341048c47024a0cbc620832723060ac471d85d10cc2) (q (ReplayFast.packedGroup 6 0x38b4009800d1875004e0018c4302c631241579016801b00145d18dc51882000c621804d000e3dfc0af82751891001e0018f01188500160018c43000e31240b1815f00a630ec61e80051baa3bba002c00518ae001c624816718aa014c0af8159187e02640068c4d00b630f40358003188601343328e8f1882004c047405b87ea0fb462c8087189d004e0018c4304b60954009400d800e31240af8c3d00d6056461f809902ce31540b18c3b1efe014c0028c570006310c1f8844b1fe2391488d8dd5188e096c3328c451d1e00346204007800a315c0018c4304c2016c61d815d02ca055c61e8c55187e01ac04c8085000e311c2f8832501121a540bd8503082902260018c43009a3e543928c4f07ea0fc462c8c4d010f0d247fe4007810a016c61d8157187e02640ae8c3d00d6059462a800518ae000c62181e9064e001c0bd8503082a000c6218261009a17842f5874d18b247c43584007810a016c61d8157187e02640ae8c3d00d6059462a80031886098402686950d361c947ec83f10a7a001c626408586c6016e1cf800318860ad4130805b031a30fc04c86a680b7000c62186851c5a07b40018c43056a001462b856f200e3acc04d8c4100273114623800d848238c2002c003188607c40068099187e055c0aa8159187630f462482b5073e063478686851baa00147168665037614f4814400f8bde1052006c00d0006310c0f8800f189a150c1d1801304c2312402981fb00b319f402e400f873e003a029c15902c630fc07c8c3a801f003c627806f0006310c0f8800d0a2e31640298c5300b23a0474780551896310401280051d120d046df863108a214f42ac86130ea63f5c14f825b188e3e2c622405980de000c62186610cc619fc7c98c4902c6057c61d8eef1879014e0018c4303e2014c62a83b700ba1984331867f1f2631240b1815f1876111c0fc400f8692000c62181f10ae63d746ed853d001e312c01683af00b21984719865d188a14a42d78568801f0f6420784cf06cd00360018c4303e202240078c5900a631541f883ed189a313c00683af1eba312c1ec85d7082100360078c590112014c62a83f1189a003433083ed189e0d2402e8059021a00940168c4b1db60f64250840e80a7000c621816502ce056c61d80531891003e044808d0006310c1fa830918aa05940b3872b18910036719867f011a000c621800d0a7a19740e281c9188a003c02d8c3b056a31240ac8167187e315474f83ed08860dc202dc16518aa0fb4763400d8cfe02240018c43001a31240038c5502ca056c61d8053814e30fa006c15902c6057c0b38c3f18763dfc62a8e9f07da110c8be8c4e800f0fb432c4003800e000c61f80dd02ae0e045d14003800e000c0b5805b1746083c10580fb18ae311c61d8329013e058c0ae816518920cbc61e8c5500d6003462883e90bd2450c2fd876a801b001c001805b174603ec61d820b188e083c62b820701e6014c75f80610036003462c85e504ee1194626400d8006016c5d18207041e001c0798ebf1896043c62980fb1876058c6248c41001a06b4626405b8216001a006c56308b60e32003c003039e19fc0068c47041a082c62b8ba3000e07d4024805b1892315433286630d36021461f8099064a05ec0d083750a0630ec628815d187a01ac20a85ef18b2021c1fa8e58810b055c0e5818c801b003404f809b009f30fc06e8ba2800f073c33f80070006058c0af81fb18763dfc626808501b631641be866e801b0034194832301c230fa006c1cf0cfe000c00686b50d6e198c34d805b174603741078207187e315c620817b009e03ac626404f8a06037461f826703f63124197810118aa14240278eb918a104060b2816118763dfc78d404f809e037461f83f10a0e450c629876304e6046c61d40eb8a06000c1078c57039e1b6c00380eb0a7a158c0ce8c59010a30ec0b181651892315431f83f504b2174a075d1f703b9003613380070006014c0f9800d189a03ac62082210aae36ac62282531d3503ae0ca82090cde315c0758c58801b07cc5d1805b0cc601240e7867f000e000c02981fb1892095c13881010412385462b853d03ea31541f88e59001a1412080c2571746099c0e786db0d9a001c0018c410442040411982b1188a30ec6d581650a7a154462a8c590c7e17520f9c1cf0cfe001c001805301ba083c1038c3f18ae31040758c5903e631146db8c4d009e07ec62485af189e01bc1f5851483f7058c0af816718763dfc7f88c54839f001c00180530cc21a54358805b174603741058207187e311c6208329013e05ec28181cf1b5631140f9c253046638d20e7c0530006083c62b820b188e037461f8329013e03ac62c853d0ac61584626819d0e9a21846248c4502c6057c0b385b1187630f462a8c4f08960efa0cec5e10bd23892093cc4b17da0922075c2590b39016e001805b18ae08341048c471882026c8c1405b8006014c0758c47040a310401581bb1ff6016c61f83a302ae313461d8563010a3162075c0070006026c79482012306312c1db83a31882314c6268e150ac63a2462c845b010a30ea003c00303a2001c5d180eb040a08246238c570136049c3308f29033a0802093c007000603ac1048c5703ea31545d18205188e026c02482ad0d9a19fc08b818d189230fc8ae8257064606841838c3b01de03943e2876309d2) (ReplayFast.packedGroup 6 0x310c02680531876058c0ae8c49187a0984035808f0d360c940bd4053800a31441f4800b1746013c0038c4d0006310c02c815f1892098415a80530a7a0e347ae8443189e01bc72440598006310c0058ba300b209546238dc71882063c61e800518a2037461f850907d2001c62682b31dde078c34286871c5a1c6c0e3853d071a3d742218c4f096e13aa02ccc3d00d63dfc0028c5107d2013c0018c4305663902005c001000a31440278007189a000c62183b307520ed46298c4b18ae36fc7448eeb0a7a153c221845b18aa316461d805b073e098c0058f971d7a3122000c00518a200041f28c4f07d231540038c4d00b2465c62940598006310c0028c5100020fa462a81671892059461d82b502b630fc0b08f7f009e142c07e8057864a34ba000c00518a2013c02c8065187e00045d180571892058c61d80fb02ce3154284815f1efe30f40018c4305663bbc6978685065238b46238dc71882063c0f181c680af0014628804f00b200045d1800900ca30fc0038c4d0006310c0268261011e1a6c0298c3b02ca3154284832502f603cc02b845b011a0e1a02bc4ef18a5014e0018c43000a3144027800904c2001c62682b5001619ec22181df033d00260028c51009e001c6268003188601bc035808b189e30f41a4815d02be30ec6248ea5001500060328c3f000a314402780031886014c0358001001230f40ae815f1876312407c90211e2d014e0028c51009e01640018c4300ae315c0f88eaf04c231240b1815f00a630ec61e805d0cc219fc777405780ca30fc0028c51009e001c62680031886015c62c854f1b7e312c033826104b63124622816700a616bc62a914107a2142474e4067800a3144027805900063ac46214057800a31440278007189a000c621804d073e098c72c86632282015c6258025068238ac26a836a80cb0014628804f0006310c052815702b22e8c61d8e971891013e04e80a1009d016629e80591746001c626800518a2000c6218389071a3d7400d83410696110c62783e300c201bc7c180f301ce30ec5d38c4902be059c61e84c518aa12dc55740598a7a001c6268003188601641c48f5d0682313c625806f005a07b475340598006310c13081c1037a31240298059022d001e0018c43000e30ec0b18c4904c200146288157187e02840328ba3073a0f9c036854500ce3162036c1ed0ca9019e0028c51000e30ec0ab8c3f01420f9c0ae8c3d00d6000c621804d02c6312413087250dea059462a850900ca2e8c1ce84050792102c2f0808f0e2e14f42a185df18ae18f427685a9096612dc0ef8c4f1d4e3f2c0168c4a80cb000c621804d000a31440038c3b02ae30fc05083e702ba30f403581631892098472c8e531cae019408d806700c20ab401e8ef71896110c1c8869680cb001462880071876055c61f816518aa1424629852300ca0e6422287d901ce2b2a032cc53000e13bc61d4007800a31441f38003188601340038c3f014201942258c5502ce05846248c3d1efe098415a806b1cb2390472980f301f22e8c033c003188637040338c4103be401a032c00518a2001c61f80a107ce01b4624815f187a019407d8f9680cb000c6218255188e01b4624800518a2001c61f83e701423c8c5d180031886371c62081e305660192036c00518a2001c61f83e701423c8c5d1800318860984005854318ae37141398c40800f001462883e70006310c052815502b605645d18c3d18aa312404e844b0e8900160018c43000e315c0f7806d010a311c0028ba30006310c0438c3b02c631248a28dc71881021e0448005174603740368085188e001c62b80031886035c15981291bd231040c781c7010e023600d8060811301b40428c47000e315c0028ba30006310c6e38c41228a063c624816318760acc0e181c706c2098c29e8087189a316400d838d0bde212420a406d800a2e8c06e8c3f0006310c3528dd50d7e022461d80fb1dde0acc61e815f00da3122044c00718ae00145d180031886058c624808d18a6022429e8543010e313400d89af071902360018c4302c63124130815d187a00145d18085188e371c620818f0d4a1b44350869d000e315c06e8c3f02363afc03082af064a1a8c5f68019004a0c146228ef50355022635286bf0d52001c62b80051746037461f80031886022475f80f3055e0c943ac4089800a2e8c0428c471b8e1b54003812718ad02160428012810f14f42a18086810b1784042408787123132042c003188600145d1800718ae07ac043808504ce086a043c0dd187e027c0018c4304aa3704079832904f21ad435b8e471ca61a6c0bd808718aa141c629811b18760acc59980d8810f059c0808c48810b000c6218255000e315c0f580051746386403380631c9a312c5f680f3003631040c788df072a0eac6268c53070e046c1c48443187614f437c81c4800f00145d180dd187e000c6218085188e095404f8006810b17c4009c415001b13442084007800a2e8c6e28c4101ba30fc0018c43000e03ec61d816302ba05940098c49187a3154729806b00b63e4a003c0031886021c62a805b001a01ac0048c3d02ba057c61d8c49000e0ad40424087810e059461d408782c230f40b38c490006310c15a8e79010b1a0c042405b87e2016c62640858006310c0028ba31b8a0de2006c0051746371462080031886013404786791baa))) (q (q (ReplayFast.packedGroup 6 0x19b62d5856c8cd308248e34667834616e232ec47d08f1196e2e18a348cb30b4c45d465785a622da189cfe30626309232ac8b505a626a2329c9ab0b8626ca323c5c51271191614a8dfe8c7f007c7058edf1e0d17a6252882a8bc7178c2f48d5c8c7b158c793459782b611b22cac4c7099e10ba2c5c58b21d2165457385991235162e2c58af3231a248a2c5c5970b2a162c47246058a16263a301cb7309c62e1201dc03b1c6d17fe1ca8e108bcb36246c883911b3117566c78d97073636722e9c06900de31b22e8c1331cd509be31a846f17aa18442e7426984d209bc4d145cfa17644a22e5c5cb0b9e2a2c16988c48b9f0b3c165890c8b97228c50082d9137916c614882c48b3f184c216c42d0856008a2cdc59b142222a416c89c28b37166c48e859d85962a722cdc2d30b130b3c465457f94362a9417d8a568aeb15d42bf883b05a621422bfc2cb05b221122bac823105e0b3c412456f869e35220f9cc5b03e631741ea8cd48ac311ec24689068ab72a942acca1b0596248a2aac2d3138d1516491889504da23422a0c1f71ff514fe6d88b8d16c211dc59f45219b560862114c531045216d223ec1b305550e8623d847c86fb0e841be884a8a2f2d3c5c3451589c6137c568450b892212344af404b8096013466045098072465215dc2bb03b9141e7ac8e0b063d14164ce85bd134513be01d8f1489db366c2f28d5689d7058c0ab8e8489d3132c05b44b38886340c57084830fc1128645388af091a2282247cd0310022b3c24c8b5488f311e458885c7133911e62e285c312e111962e285c322cd11362ec864a8893187c2718644888f16f45bd444582de123c6fd437f82660dfa1c1c3830e91102e41f85c3108110264e184078b8626e2202ca4914750fe62468dfc87eb42bc38e912c87e70bf40fd43f1816e057c7a443ef89c607ea1c0c7150e261b2c3af838087cf13d465843d98b1e166453243d19196163445f43cd93960b4c46943bf8266106c1d1ce5d1d6907ee09981fa874320e41bec37d10a60c0441d439f812232aa1c1c6fd1bf90e062ff910a86ff0bec75a437d85fa0bec423437b91e216f447a427984f240b21bcc2db15310dd63f485bd0fd50dc62458a4a86c724d449b43618bb2478a05bc0b702750cee58e8b7e864f188483e431387363442184c243050903f631880fc848b0914870430789464372182c6312239078e0f1914485ef18f4877414d829a0712176c06918c90ba65dd864685c7098c7cc42c98c2e2ee212ec25d08f10a6e14d908e8573163448c42b795922b6c2728ad2856b010c704429f81f605ea14ec609203d012602487f107420e641c98c168093012414e83ad074a307a14ecd7b0766304a024c0491af90a2605d903484f33d9c8964277826633aa13ac27f062a0cc20e0c16b1e7d037e0ba848f0a1d028670b863a80ab18bc84b829906323982024c0a11b150046048802700aa198433f86e100d201241f88ff10896388c00880df03820e0a139d16b0196382a138c4fd000509962ee8f2684c318bc18e82c284bf177c2d9425d84ba12143f7425d84ba122424a8abc84bb1f4c23d87d484b3327c163425382663ad2124c31301b9040678e85b505f2040211dc28f0e7908e67bd8f06846f382c78380cb1d9d08ce17e8e64833b3b542dc418d831a0672112c78f0b7a1e32103c5270c4a1812100c315231d07ee707875b0d8a1c3c30182ec83f3305c1e68c1483e7316c66541eb83d607cc47841f59e1e0e1a00cc019003a03520f9cf9d03d60d5c46f41ef808a3be20f5d0111f3907a62ec90248137026c7fd83291d15073e17d830114d9072e058904e8393062479f41c78522352486d41c5807e01f20e1c8e70b1e2baa0dec9970c2506ee2ec8f1c835b2d2c50f41ab8b8e170c4c441a189c63e6c25d419f963a2e420c6c1ef17d5016e02d857f031a16342c08b92831b15fc0c68b98833b2fac0f681e317e106362bf90ea826b0084117412b8c56169a045c53f089901de298808a806300c4049814100ee04d2093c1211ccd045e00e80170371044607282992089043613f85fa821345e478341078522032c154410184460baa07cc0e9094a03840e98f0701f2109c1c2846e81f303e407540fd8a560e142b340f9808600ec09540eb8046030c70540e18522384a06ec2911e0e382c19882c300863e82036c06d191231ec1198c8481b7137c5b140d9968e13945b440a796d62d245be40a5814a32ec07f8be6814b042c07d8bd081431fc41d48c20813f14a42d1409da3162f0a047c27b066d022e1e185b8811306dc06982a8810f041c0818111021102163d487b705fe0c043dc406d80da352c11b8d2280db08ec11a8d1e80cf057c89240658bde0a1a02ec0a11e05016e7c28aed0aea2bca02cc195067d015e240848d14f5014e1a685b2809f153c2d1400b85663a1a004c55d0aca184a003c0ff1bbd00162ad91108007192c30385b28003000c621800518a2013c000800b1746037461f800918aa05940b381611876312461e8f7f04c20ad403580071c820fe402b4007801231540b28c3b00162e8c06e8c3f000e313407980fd00c2314c00d8ee88013002c5d18001000a31440278007189a000c62183e900a603cc6e080611882006c01e8389189614f41d380091a0e0972029c00518a2002c5d180dd187e14241f4804f0006) (ReplayFast.packedGroup 6 0x2fc39e871b062a0a4c2e18ab91562215425c81710e421c2c8b6822b1e8e2abc26185b68e7b170c55c82db0fa1192e3998df909e22ba456e8acd017e0a4c25c87210e7a216c89684dd0c951cf605f829305b63d843ed47338e6613c405f84d10e791d0e10985f68e7b1c2c263822b03d11cd62e187d08e6702fc14984d11566171c4b0872d8456419238dd0bd017d1c666fe8ad48dcb14bc831435d86ba1f42370c52514c9146682c85bd0a311b6682d8ae88cb7134437144f1817e13c42de865b14d22bcc11590950a310f3e5798ab90db60f3c57044f1817e2ba45738a651fbe08ac167909513ad12e620c847b0dfd0c562e18aac817f02fc25c831504e317641e18270897f2b042e18aaa862b12fc25c80bf062a1b64278870a8db32acc37084f18bb2103c79a431589e20c5474644bf817e12e436c84bf0dca1c2e2e289568dcb176420785f70dca17ca25fcae9097e2992370c5c712c112fe32584bf0005192e2ec864b0c5e416236cc4c7017d12e625c84cb017d1b1e1678a688c8f16f456146058b86296a25cc4b90dc22ada25cc5bd017e132c3708ab2889b0a440fa43cf87fe360a0cbc28d216902fe38580bf020312e456040bf889a0404302870b0e361c643638101079e11343858647017e217c57084450fc217647fc872b054a0a9c06580c322d63b540cb9150817f092405f8725051e187436c472b8c1e0a54394c22f22a11b6620d86df0ae61b6431d40bf88360f2442d8add1f7204cc4eb861d0dbe15cc05f47258b8a24aa38ec5c512cd191e3238a348c0b13441008df8889b1134560870b097317144ac444d879e12e4363870b0e321814226871b95aa17144ae444d889a39c42e2883112be176409983f509ba137c325862d12b511365328add10b604cc1fa84dd09be2b34316844c8e33136408046058c0a171438bd03915b91c2e1e786f9020106ee31685d90e1606ea36cc7490dfa1b6439e47158bb21c4e385864c8df3176436f86e50bee0f7c1ed825118c606cc2d346e584fa432c2d346df8bb2000c1ed85f28d8f134408046b98a5244aa25cc101079e28d451c8a210c8e0b6c3dd85d904523fe413984b8817b04cc05e86c71d6917f62fe865b8b7a17144b245fd9fbe2b9a259c4b314690f3e2fe83cf0202196c8d2805b0b1615cc36f86e50b0e2b5c3158fb913b244c417c84d910ba0efc26e86b88dcb2b9c37b8fde8dbf28d42c38a368cb7196c8d18101079e196c25985bd15ae3ee44ec84d10c3a106c56f863b0e921bf411d86d98a663fca124c62f0491196e1e7810115aa28d4574841b07923ee426c84d113ae216c56e861d0266123405fc65f0c7602fc3a486fd0e1e3fcc8578f3109c20cf22fecac30b7a2b02292c5bd14d112e616789a8879f0f3c2de84b914d1146616789d8897316f457982cf13b216f42e289651e820b6447144b38b7a28da1e7ca6520ba275c5738ae91fbe3d0488641a5834a44840d141e98b6e12cc8a841018dc604045578a2d15560f3c52d90cb15722ad430c8ab30a4e106c0f489cd051e08ec3a484b909ba3c241dd800289731764325862d155a11ec36c43cf95720b3c4e683358bb21c4a080c6e30cb60f3c2e18ad50bb207a4080862b0a52318c1e38de1004241aa080c5d915d22b9408085730b063d3c46f41018bb22b9457481e913ae18741478ac10df2106c19a8add1f7a171c3a489610d8a1cf479a852507ee040436f8acc866b07a44eb8ae9066a0b4c46f43358bb20a0483a83151d1a146419a43cf8dca170c1e740038bb2000c2d981670c0e19321e7c65b0dc62b045328ae90836176437c83cf15ca3f046318c5f0dd213741dd82f90ae612e42fe8df6879f171c4b083cf0ae6160c8a9827d11bd1be657490390df10f3e2ec841b1f7a1d2436286fd0e1e3fcc1e784b909ba192c303862f22a236b44eb47138c5e3f24385c1670c951be623d8add09e62b3237bc1b304f60aac11086f59bb20cda377cab914b60b3c4e646eb958a297416789ce8dd3464c6f082648dcf053c19b46e58b862b52371c6e1156e16f455946e18b7e170c57346dd859e29b236dcac521ca2ba236ac0cb09611b4e76a86128da3030c87346cf8bba3cea259c52f078d123e259848e8d9b13e423646b98bba3efa35bc0cf20611ad635a87e1059a276a35ac2cf05b61eb20fcc1f9175d1ac61cb8d348d5f2f4c0858cbc8d5703fc07d8be88d53147c19b46a79b960cda352c70d1c951a8e0a78f3e8d4301fc0a9469f90b2331234ec1711ed91a6e07d8bde845b1844216822d05e919ce6ff82ab052e19cc86946879336171c5874673855611f46ff860f0c16382c700867322660d243438e391f160a0434bc5df0b691a1e8958e390bae406c1098ca88ce711f46ff86110c1e182c70086668c8b19cc0668dff0c22182c30786450556380426a84c90372164600d86848b0b1a1c2c28b950b222bba2c2c5850af62ba2343c8e5123a15e44904685878e199a189c3131862453c6c64683808e3c52339c0cd0ce60aac0b1867b0d0305fc19b467b9b8e05640924673819a37fc14b8645055606dc011867306923bf419846739bfe0334155860f1c0219cc71c8f8b0b6919ce0668e0b055611f46ff86731c9a19ec0b1867d82fe049233dc67903b2182c8199131195119e6307860b0c223f1c2b64673a09a16aa338c1592065)) (q (ReplayFast.packedGroup 6 0x74c70684a707b20f4408882d904e6070c1a3842b0b32363c6c38395116a237441388db05fa0fba088c63302211dfe2b990a50a5a1dfa2b4c291053a1d9431985730ad21ecc3db4307899e0c1a38ec0d30e390c1e36c85d7053a0c1c25682910c6615cc2b487b38f6607d42b347b383a61dfe2958272860f1d943c180e5060d16660e184bf0b3216345a2891287b31dfc1ec858f159a11ec56043d991b211ec46b430783023dc4094429d853a1ecc3c183070ac6038214ec76507a20a741488fed07b11e0e3b287b6853b0a743b283d10f661e0c0e985631f6a109c3dc47838eca1e0a3d9c57301fa1d943d981d30f7309cc3dbc3d907a11ece3b283d10f0703841ec41c38f06070a3d4cdf116511e0e2cc858d123d0a763b283d1053a12941ecc2d905b61e342c68782853b0f6427a829c87b31b641ec85730f1f146c2f943d98c6603e414883e70852134c8ff429d81de0f9c238856305390f461ec83d08eff16642c6849111fd1dc63068461214915a62b4856b0a560e1a3b5c63303a22ff23b2c6d903a218cc2b98bfc8e8b074431987448ec73b3c889474585220394163473d815a04ea392d1ff003203b4137471d818e008a38bc48908f61fca37cc2db0ff9061e0c391d28dc70b6c465465b8c66196a370c1d1222517362e68ea88dbb17044cc46d980b618cc2c5865b83a2196a1bcc37910251a3617e84e51ed119ce18880e50581041e0da81068cb70a4488946558522382c326c7510549192e32589b705a622fa325c2cf05b22272323cf5905260a940d781b50a5214960e59084896712cc2fe4519884e437a261c0ad01a912ce0e784b313b20b4c89a88e2896716f425942f1861a0bc2259c9d7039e0b4c46f8293227217f20fdc5190dc1073e0d08ae90e3a07ec82681c98342276c57481fb14d6072457081cf1472217c16588e50b86171455c896704fa06cc128807109961a340998ad8839f06845358ae913b61ad416588e523d21c720e4c1a115d2170c2688ab8834307240d082d3039e130c0fd80bf09661494323864b0602458c46e83ef11b6170c26588d48c97458c4734647a2c6209a292d1630ca912ce0fd81cf03420b4c8b188de839307ec0e781a105a60b5425982d3237a1d4c0e485c5110d12ce46f8fad0fb506860e784c303f602fc4ee89d7135220f425989d50342149426489d28a4b0fbc17c90330e4906864e7908d13aa277441e89a90a4a106c09983ef1cda0682259c64713ad073e26180bf039e1b64259864b0c9a0b3c4268a2114c60fbc53085c30996296a326c64b017e12cc36c84c3039e26a441e89d507de14964e984cb0a49192e36c864b059e170c2688a5a8c971b64323c5c309a22732261c4d703f6130c269864708ea13bc24e4647817e07ec261864d09a6192c32d90b1030a3cfc19980c91ec20aac32380668cb70b4c16a865b0c2e1eec3a983011e8605ac7b484e3099a1f5a32dc8dd21621f62325c0bf03f6130c32684d313ae192c0c28f3f0e49192e4ea86170ea63d0c83d816b05f23da4271864a8c9b277416982d511ce42c43f144ef830a42c406482ab1e7e13bc097464b899a274a323c2951c0d130e26186d88a4b170c4e644c38d6a130c16782d3117e47a473844c38d6a26dc16c889d23d21c9225fc2b709c6139c56541fba34a12fc0fd85250c8a47242de84c28a4b12fc0fd8525098512fe0fd84bf0987275c39e86d8896b460466641fb83f6132c37144b38dba27720fdd1a50c9607ec2b9858b0dee17f20fdc6730c9612d4259864d0986196c323830108ea12542de8ad710ba2b7c3ef81fb03121be232dcac10cb61c5a37cc4dd0c0b004c29144b589861874259828f0c9a3edc18087490d8a3ad430285bd158612d456b464d817e1934575467389b21b8a25ac7571f6e1d2437e8ff30a6612d2326c5bd15e9181682f8ad48a4b0b3c2924405859e297a0e7c405136e10140e78a20880b101417d8a4913b909d626f8df483f31934746860b02c20bca0f4c4df083a37d205fc6050ce602fc0f484d50e1507a60fc827503d119ce3a281e98c0a02fc0f4867314c907a605f81e903f21be43b182cf0b8a0cd44954763819a382c16782d908fa227237cc6f9017d1d6601d812483d302fc0f487db09aa1cd23aac58315c919ce2e184d514b507a60f4860595d202fc26a91a683d307a405f84d505b618120f4c2db14c906960d281e88c8b033433986448ea71d4c16a82d30f051d4e3d682dd11391d3616889da8e8b3ee44eb80bf0e7b0b4c46f82d50fb603343394733883e437a37cc6f90db21c6e0668e0a8df30f2c57446b58d6a1f0453543cb85b61f6a0fcc0bf09aa1b8a07bc0ff01ee2f020f9c1f301fe07e461383cb07aa2eca363cc3501fe3372325c6d90b7a2bcc36389d8862b01ec1f140bf817e0c3c18a45b780320aa2278c58f0aee2382261c9d7097f16f44ec430f861e40740aa9098862b13c418a8ac1097e171437c8958897f12fc18ac31514ca13c42e18a5b0df239c21fad1a715d10c5605f84f1062a18b418d864c862b192c278831507ea171437c895a87eb0c5405f84cb0e661364149864b1bf2130c570885f15b2137c1fa85c502623d1c4b344c38e6637e405f829309e20c54265864b09721c842e284c30b6e05c48b686f912b916de37c895e8987136437c8830862b192c3998df909e2) (ReplayFast.packedGroup 6 0x29a292c60f0a56149242dce0b104e18cc87f4859903e2e440b7887e90ab21e45288a11077e2dca053cb53171e139c05340db9692036c05348538ae2466480d8fae909f0a9415380431b9121362ae82c690970114755801f01a9200e40182aa90930a1419b484794fe11ec54446cd85b2229a212c4250c5a1b3241fc48d0a2120f616988c0890b28bc2428a40907711f40d9827d09a2032c8a448398086400a418c4b121e9209630584b10ecd1ebe3d886d18b861eba125c27d04951a860ae917302ae1a82125c24b04a236ac8ba45e9904a418481b8a948b0b0a4c36842b9857216122a0c4f50bd100ae01585408ba702fc575406b80d6174a07cc63101f1209e14891fe813707f404d426384c631d2285c50b131d2096427877502ea21c2409c16f1381142e7c6850b092e25da324c6492261200e0228efa8fff45cc89b80f08feb143c4e1461d8c2e187487885bd142510160d08405092212144f647e98c62183c3f489968fcb0d6c1ac87e488bb3d0c83d87f508b91ff61b185c50f7d1fd60ad8fc08fe7278c1678a728fe30d6c4ef452d93ee0b6c51245258a5a14923f7c2931eb2031c39946e18c661b823f4c3850ae11f7e38e90d305551f561498ef903de06d47ad47cb9a9a1ab46a247c9932e1f22211c057059e176a210c6110846108487345e384f60882276c5e309d91f268b5801d21cd1b463688f588f8b062463e87c182c604b22aac8ad0aaa233a24ac1b51f1d0e861d08b23092a1ffa2edc7c10bb627ba3e0c48d090227b2097c189025d1ef64328c6f10d51eee18f818b02d11ee66fe8c6f169911365a2844c826f04dc80e47b782c6193a3d9c4ff1d31176e23d89f8827304e42ed464d91920b3c4534143852619347ac413f994204fc0a18cde8d3b1b8c44c46198c321a722c7c0050b1d036606c84e316a118e60028a130aee28622c7c59b000a15dc2c786388eab40fc3aa47838442385410f477d8eca06d40d787208ed313ac199816708e51d9e30890f48ecb0a9415580cf132d1d760b3816308e117e62fc901b0ad51c864cb86b7054d0f3645883cc8e2f0a9415386f9822e47f2371c2d3059e22ca2dbc2950b6d1b660bf812c8d930c3479b46c3997206cc13e86c28d3b186c30e89fc8c7322ac16788cc8b9b16042c68b348b6316c416782d50f9516c636489c68b332ef46358c13074e307a2b4c569220a0b5444d45698f020b3c3be4561932e149638e82a68a1f0b3c16a87c688bb0c7c215c17f1e850fce1498dd31eb206bc0da80c307b33ffc29243cba1fe03521bcd1a1165e126c3fa41d38ac2074a193c09d0ff2325c6198cdb1cee33d2181c1d705810ba664b8cf50282344a14ec0e5062e0b0202bc057150e11ec53e42998c6a1172144c4e5225908ce551858114d9022e38b8803164100162cc80050b02022c1ec8f4112c213441194005800a166404583d91e82266426886e284e72584119c5c7156505ce54c858114c9037e2c6903a8117022c19a86d88117166406f8599064e0de41e581731c02022a0b9ce0d0c720de40b982730c3216042cc8acd09ca28d43d9885a82e7022c13985810b32135c7a28a3510b6137426483f315a9022e2cc808b01bf09cc2c08adc8117166421582890eca0a242cc829d20de09cc0b987830b3209cc14e906f051205cc06f86f90532022a06fc6f909ca106414886ff0e421d7406f82330f7905ce2c083d90856001436c85e10f8e1da43b38a7f1512139420c82911e82022c4a68a291c161bfc05d87210eba3d94287850d05d2171c18181730b990a261448599064f09cc2c08aea851316c42cc829d20de09cc30c8569064e2c8470684e510ca05c48968f690e3e0be4347901d1eb204c41444327853209cc04582730b021664566408b8832139430c8f59017612e47b7875d0df60c9c382808a8b63166414e906f04e61604575842b0b3209cc14e83790c321a744a08b211c1a13942d888648d3b383434e47b385fa16c234ec2730b0216643d982fd10b61a7456647b384e616042cc8a34853b0de414e83cb84e616042cc83ca8f070b6c3f9437984e616042cc8378853b0a7414c83d921ee07347ac810701861dfe76a85ce8eab202c24687f2853b09cc2c0859915ba09cc2cc829d0ea91d9640c82db153d1d562c083cb0ad316041bcc42b14c90a7613985810b3210ac0028aeb146a299417e8e0d1ea6216c1f7815f02ce2b548f58f5d053909ce1398599000a1d54526842b1c020de2139c599000a1d545268299172e185c5c0842b15320f6459a917f1ba63d640da81af017642e45b7842d06f2383413988750ad22d5a139c6351c1a09cc7a988751e1e0be40b890c71ead1d562cc800508562a645cb8b8105b6204c17e83d91e8238344cc887507de2dbc26586e38b8e2c322edc42d098916c60b88f688b3316342bb800507b20a4489c85c512c515a60b88e028a2f0b7437144fb8042006c0dc44f182ba0b02215c3110855113628b8b6688571b64198828107b3001415cc2b909e20ae43aa88de800b1d9436c8633000a0c441ec82911e0e45ec16143d9862240ca1e8c17d06650c1e69085d717fa452c6dd429d884a13ec88041d391f6120447e41c38ff62eea088c01b1a59001614880051bfe1e0a002c633000a059c0b285b0800b1d9414e8307052215a436c85db0c6611343c1877f000a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c1c1528dd3052a0174140845d236101760f1802b092a07d478382a5132e0a5414b860f1ba609ec117831100ba08740ee81cf01261f141f480491db6158c2dd4093894e134420883131db618f202ec02b092a07d4152860f052e0a546e9827b045e0c447838997039e168c02e87c507d2012476d854f0b750176015849503ea0a9414b82951ba609ec03d860f0c1618441558f0701e6047c08a84a718fa057c13d822f05da1344281820d03be0c840e783110822059c3338edb035212fc04c888717c219ac33f809302f60acc34a8bc5179a096c02e4311948616e20fac02b085607d40f1c17f03c507d60bf88bb0056081418881b3092a129c8e284d118fa22841b380c3054614543ba81f5082223120faced503ea182420883131db63c443c385ba8a2b081433943e9881a003c7fc43118056084c34043078d821bca0c4c18917f20eb469a418987660e945fa4069809217f2015c6af005501366ce90a91932356c6cc8d451a2a0fa40348255009a0a7a086cda1162e2cfc87d8b8c805700ac0868189062209742568f0710060a946e982ab0c16073c77d830721c6006c1c543118622378c1888189021a1fc401586710ffe0cb47c58d210a2a12b47cf838d0bde0b044244311866e00ac0c4810d0ffe0ccc17c83110b92175c2ec85ef071a12b412e809d0e6e1f72188c02b04fe043418845158b6a183c38b41898312378c08685150b6e00ac13f8dd3045e47ba0c4c10d0a2a16dc0158f3f066e0a946e985ed045e062228ac5151bc614c47ac802b1f1647ba298c515021a00ac6f1827f0df11456086802b1e7e0cdc2f683118df23d641538f8b0313183c2da410d80560c84079818911be032c1888f0711c60a946e9810d0a2a0ccc308860b0c1e0a540af84a703aa0c1c333916b09a201ec0c682b9068607ac470431182fe00ac0c488df0186032c79f8337066605142f785d7071a1e1c2988f63061a0c4c18881ce8f0f0c347c545318b7214c40dc41898056062415282ab1ba60a5c14a80cb02fe198679f83370bda07961178938831305fc19b88a11e7e17b402180c3028b400c49c402b8b56051401585b71e0e0974256858b03ca374c40188d7039e36243c3835b0f1900ae0a28f07064203cc15282ab052a032c2d5858b031207540c6802b09a2198242dc5af0782479a3f8c2931eb2010c06a80ad23360bd23bbc8dd071905160a291e10d911dd62598ab90b8e259a335cc1b185e308a0fec7f113c505162d5866b04ba1ffc0a291c50b1630d446b822503fa07b46ad8d45065a406c7cf912710b519ae0bf814487eb1ddc2de8774828b0fd44ab87ff013a16ac12e858b186a345419b83211c7e3e2c64c8027028a045c413901b119e07b46a24145846206dc3358141028a33dc2618cb492af0fd445d494f8bbe24e2424c737039d0fd62d584ad094e228406180431f5631f417c8f8b09a2162c1b3884907e922c618985fc87eb0d9c25384750a3624e42e4838d062622c470d83f492733b542da484991423eac7c58849054646743a889390a363c446a489438626073a4a0c5b90782265a49cc5290ea20d3c2dc49379bb20aaa086c10d1dda448a1dacd891b060ed460c4935808a0f2a495c04506d924661b380488e6b1cd43ed48fda25e355a47dc1670a45239e6e3868091c705647d848e19a1a33c46498e7b1839237e0bf88a191420cca46ec3870abe3c3a1edc3db081d21c6152829523611afe16f82b30d16335a1cfc39f17f51ab6159867e8ccb010c772439f9a6e0ea469f42df83da1ab416f86bf0cca0e7c63f83a91901026625f8099056621c214fc0931b85026625f81ed053e1ab4048809918e1236e46d81e703da301246dcbfb03fa34aa0fbc1f717f5236646c82b3055e331a46cccbf1a6100466028cc31aaa356464381ed002122ce15989e28d5f393445946ab8d561aba358c07b119912fe35884be83cb07540f248d78ffe1b1a46ad0d706d922fe705829122f604541634899871a438a432c3410e6d1af67058109098641b235dc01f0036035234ccc351b120ea445f41f79a6e0e5c69e419183ba08720c4c0f30642062408f815502ae37e467b8cdd186a34a40fb86991ab606447148d4d2302351234cc32d03aa35dc8f68d448cc30d9c03e81eb18fa34346498c1d02be39ec67841e39f560cbc25387c0805737e42538c351a2a34a46a287c1005635dc3308e3303c519fe16f86ad0d762f147178bd68a2b1f0428a832e853f226416f86bf0cca0a7c5e491af10c90a7e35f86650d7a1a6435d867f053e3b7467291af19cd233e66e8d4505661f2a3ffc7ff0522213a0fac1f50ad9233661a839f193123161c68312917f10546cc48bb8f820cca45bc387009122d6148863323a122ce73782aa914f154c0fa451589d604b225fc8a717f10ade25f82b70a2a2b8a458c0bf157522b62e18814914f2fd41c88bf69143058c092489d8a3a12a244cc1ed0d631ac41d4839d1a651ac63588d3a910f2ebc5da8391176121fe6e386f48b33077410f43138b320c4a43ac0ff10e321ac5e4469b8d362f22435c3a910cb0e5c6694861808a011c155485f90be0ea41da8c9290bf32541d78c8e90bb3f9c7f044999b82018406982aa890f121c24c847f1001121e407848716a9179e206804889db13b46cf8d5b0bce366206dd01b03aa0a5415240a781b6) (q (ReplayFast.packedGroup 6 0x4c052817d1e85029625a80a51c160a9c70f860b0c1e10dc2d340a5896a004c27784d309b2133426b80c5019e053c7b983371e7e17c427d81b9085e374409580a50aa60e2a052c50100920adc39a8163014912d600984d709a613bc7fb84cd1e0e159415282ab0c1e053c7a184b50bc70ae444c842a8acb004c1528dd305560a5c14a80cf029e198225ac5d718c612d469044998bae1ae222eccd9075233421b2c8a906b2227a171cc0b07223032034c4b312ce170457940138026191424c8068813f008414a90e680ef345407d8cdc80d3004c322807700d23d0c140873a80d3004c03482e310c2027c78382a51ba60aac7498997039e10f41b284110e6d027e03b801305c606bc185809f1c710c2e43083430ac1027e03b8205035e0b8c43080690026027c2b0801f06820c2c22e8293061e18dc19f445d80ee004c17181af10c2158429784219f1616e2185cbff087e0a9a04fc077040a0b8c4308069013e004c7058249116a0c2c063867085c701dc034809f00260b8c78382a51ba60aac10e8611052a073c069856103ba117476d83c108220c4a171c06900ee004c0da81af05c615942cc821f1c16031c14884211daa184c15e83308acb01dc03482e3043e06bc0da809f002610842b0845d1db60f0420888b088bb14a41a980090aca3a0c14981a30b750b8e03b81af036a01a4009820508ba3b6c21085610a5e0f042088313017e178c171845d002601dc0d781b50ac201a476d83c108220c4c05f82050a5e178c00f830b0ce33e2c4a745e38c7a33340e785af0d91117603b81af036a01a404f8013084215842978353071a14bc1a98f270b721ddc149822e861741b418584f0813f06cc2f1406980ee004c0348861013e11747d982a51ba6184430582951486168c333827b1e4e154410c445d802601dc034809f10c206cc0d7856108420d0c22e8f59054e121e305866688bb01a44308077002606bc2b083430842168c15185471e4d0f561ea880d07fa1f9a034c01300d23c1c6e981cf0b460c5426a84cf081a012476d844b8a9e3c9a18ac43b055501a603b80130366168c18a802b09aa133c151840d114e01a218ac0130c8a133c2574077802601dc78382a505561844305860f062a133c7e3843b087e10dc2d3844a886f175c8ef4315802601dc339843f055501de0098077062a10dc21f8f59054e182c3078297052a42748268666862b01dc00984cf0c8a0c5425786710056175c69080d32296400a18ac0770026133c32284af0056034c18a85a72006348218ac64504fe1cec79f4077802616ac3398315008e191424390d90b16045c27d81b92006134403b8ed50b720e1c047842b1b7a19fa18ac0130b5619cc023864503620c5426781f50b16117426482a7011e10342158e930cff31dc61a46738b56004c2c58645099e07d404784c90d3210aa1f4c7f907d101ce3cb87ad0fa201cc3b94315802610f432281b1099e162c18a808f081a0dac61a834118ee132421546718c8a12bc225466b87c627a40f987b48b6f1d4c47287530b6e1f82247cbc910d6123a16fc87505bd18f60e888b48b6f1d4c3a64563931a2692273c801100e139c40f45319c7e397a28ac5ab0b46082445a44b797c21a6c07d848f9fd62f2a171c1cf0c6e45a2018cbd9179e30a45db8c1918660b8c5f284b7015200c2178c2f1039d023e047848e890f011c21e8f148897191415c844a88bb0d942b0444b899210ac0478898885702fc24782b707d314046ce43d587f610043f5431586ca1c720fac645095d023e68184868057447c22040138056004c0fa82a51ba60aac3058297052a00e46ec8f43011e0c54899822f129d0c56009802b03ea0aac1528dd9062a3b6c19b820b842e082c5ff4315811e07d4176c2a50c1e182c6e986110ccd023e01581f50556004c6ec808e83eb0174009409387821f2202ecdc71c71004e015809322c2024c015801300ba168c110405d805601740da81af0366078c0fa85fc85c730645db83d51859096e6108bcf186e30cc614844b05660b8a0f1c36d0686007c29781e30b7107d6009838d03ea0124049805d113a0cda0fac41501261aa2009c09300ba00ac00982a51ba60aac11082190c163bec2ab8551007e414435c401380ba00ac0da81af036607d400985fc83eb14a41b683430b72007c0f1c22f01aa3d62009c013005606cc0d781b500ba0974256852901261ffc0248edb062a07d410f856503c60f2c04341f58a52153c2a985bb0796456a0f1c0490412158c1da84ed202502662e38ab8812700ac02e80931e0e200c6e982ab1df6006c1c3809882f707742d1821c81330a0425681cf00260122049c02b050201743ff81df064238fc1028213095a0974049805b11ae33746a288cd056631ca049c05d0056024c10982051c7e06bc0da827b05021ffc1908099065a060c12e84ad082a055480e81cf0e6e0e1c00f834101aa0e7c043817a813300ac02e84ad012609ec14087ff06420264268841111f60cca04cc4ad013a06a420a8098835312cc3f04099895a027410982050a52097471f81af0e6e3b6c04c8367073e05ec14987770b6505ee1da822f0d321afc1d38c2c813314a479385b907c6157c3ea8f8a812700ac1098205035e09ec140805d0ffe077c19082ad0d7a22d416084ad04ba016c117832d013a1f2a02ec02b03ea) (ReplayFast.packedGroup 6 0x3bea187c1bf06d23d74014839f07fe06bc0da8561069a10e4187825e887338e4014836900260ffc0d781b50ac20d341a081bf073e084c20f8f5d04f610340e783ab08b2199a1ffc1bf00520e7c18ac5a306290da671c802904f60e7c206836907fe0d9c189877487ff06fc1cf85a287f711a42394369837e0e7c20686450b460da415383d5096646921eac31309de1cda1b4c1bf073e168c009840d0c160a4c3b381cf08720c4a18ac2a5043a0a540ee41bf805238e41cf840d0026191c0df838503b60c541b481af036a0d9c0e7916b0bc50da6009864705560a941b4899701960d962f181ce862b004c323863104f6084c2a4804f054a18440d185b483b714946538297052a1f7a0dfc0290026191c71c827b01020e7c20681bf03b60b7e1b3894283b7004c323863104f6077c20683210426083415582a506ce073c3088049034620c4079811508e6058416f41bf805238e40098525194e0a5c14a87df003606fc80d821319c506fe0098525194e18c407bc3150ecd00a61cf802901ee076c0df8f59054e19ac2d4840d002615940e781430755076e07b839f00520d9415181bf0aca004c1c48f0f08b2119c36c41bf83b60d9c0df43658b52036c35e40f780520e7c07b82a70aca16ac33c91b303ab004c0a1c45b0cf904fe5d281ed027d03de00980291c720e7c2d586bd01b6406c02182a3060a159407b81cf02861dd207bc013073e10341ff83b081b70a940c6829503a900a671c802901ee0aac7ac82a71f16183c06d8f5d0b71036e07b8029073e0a9c3058e3901b6004c20f81bf087243d207bc39f005216a471c80db081a004c2c580f70c160a4c14a82a3039e1c740c686ad06820fec1d58d411862361422d845d05660d9207bc39f0052004c07b8f5d07123c3c1a6862d04bd03de1cf80291c72036c21f81be805338e432280db073e004c29e86b3054e16ac33c82a71eb210342c581cf0cd63d3422d849301ee0f546598d41005230c2359c013073e034c06386b305461cca359c013054a0a542d586b30e3916662cc82aa8d7f168c3c146bd881a162c1b381eb03ea0fec6c246b99b9646e2234c11508d11596258849d0ac916660d785a30b311ace1c286788d5b107c87a843d037d1aa62d586788d3313ec1c4439f802638e4140827f073e3c1c70582910c6a037419686990e2e18d478388bf22e11a6e14884b10e491a6631a8695883e199208cc68b054e184430581188d17055c6e584708d0318c47ff8570884312c44278470873f0e7c71c827f0502004c275842105560a9c33d8fb1066612c40ad8cc88cf7059c33d84b11991108671c828104fe13ac1cf801308423ec419984b102b6332438b4421884238e413f839f00260c340b3815f0d0219fe359834908da376c0d144219c720e7c20780130cfe059c0af84210d0347ac26d467f850209fc2758fb1066612c4339c15b08e11086009828104fe1acc215860b054a010c303830d1ec6108216fc4bf091e0acc16f86ac88433e2c2da85ed12850e7e71c82810026107c13f839f05563d641538f8b0c1610ac23682ab1eb20a9c30784208cd72184749446d9a423d72215c4eb23861da21cfce39050209fc27586450026103c06980c7073e0ccc0aa815b203a10ac21d841f199211b415284fb1bb510ae20f847308e2182c27781cf08560c4a1cfc0c701a638e413f8013061a19ac1cf8c63033a04d41c4439f873e004a335c4c91bc20e7e21d875c831306241cf426f8c6a0b1c0ca826f03963c3c004838880e701cc3eb87e309c61f621d9c3cf073e0acc3358e1b1426170c4f543ad8ce619fc1d683b31aa119fe60183a5180119ce47e8c048ce321941b6466189ae178e25883aa8acb16ac1d7451582960bca277c43d227510be6b783a91ac90ede0cd892681eb30e45e080f517d10ec639b8ee7075710bc1d383b707560ec460b44b5a1c63f9c7f4885c85c712d41718397075235a225acd6318120e746b0449388ba2f4a225c529086d0ffe3188529124e15b21d7c40d075d00065d58ba5072e31a400083ff028232921d7c367075d10de39f851900450ffe6568397195d06fe15c85a7081a0c4c25981f513b60ffc0df8aee81eb2f6c61580f517a502f63bd888f1116208444080bd110510be1d3842f075a0e94618442f983a0ecc6c243fda1f225fc24987a487f70ff41fd840111e90ff648a83fd11dd06f631883051ffe06f2215c7330b4d0ebe1d383ae83eb12cc47240a59b8224da009c1f5014a004c1558dc7066e06146e041f5814a004c06480cf00c10296052801309a607d425343cf99ae1a2c5e7438b8ff236720bbcc3502161b1c0ab8d14814b0e2c052402d986a362468a802d021605da1dac0c9233d0ebe259812a814b029426c8012825710341e740a58026135c095825d014a134c206842b085e0e9e1da83af074e0ea461a43af985a0ebc6cc442f814a004c269840d09ae04ac12e842b00923b6c22585a28857004c269840d099a02fc15b85011b2e0ffc25980051e0e145421543ff95e62ae41ff8ae0814b02941c5c01303e3135c26c8366814b004c09584d709a612a4052412b830a032445040a58026134c26c80a516da029482684b50026135c26984ef1fee136426685e3022e13ec217838721c602fc0958109038d04ae2808ff708560adc6c38c331c3e07ac0f88d42814b))) (q (q (ReplayFast.packedGroup 6 0x23841fa885f075233a4659406d850a0264196800f002601b425287c080db0264186800f0026001c267804301aa007c1518213035e1344012c41105be112c1c44007801e0aac03684d1000e0cdc0a68250800f003c26880eb05560714003815f065a133c19085ab0b160d9c06d81eb1a1a23840858c1c800f003c152860b06661844155815702aa31f426881c501d63f1c30785ab0b16036c26783cb126a07ac0128c9319e2334460e8d671a720abc048800680db03ac15282950c1618441558dd3001e05147d58331066e3f1c17c822f1c7a131c26785ab039e162c0c6806d07fa02f20a2c28501d7003c009814504f603aa0a2c2a50c161844155833710e2055c0a2854c81d7003c0098099065a03ac0adc4a5214503ae0078dd3098e0a94307860b0c220aac26884cf0b220f2a04cc00f0053060c199400f801e3c1c01481b11e82004c31a82910212382c04c81cb01d63dec427825881d70a44867863501d60ad434d40298026003c0848e0b1e0e00a431a869502b500a6014800f0132004c14881091e0e06bc0bfc5cf01df14bc30687c91daa12c414c4029801e004c31a81091e0e00a407784d50286056e1488ecf01c21c5a0a1c2911e8616840e881be81df003c14881091e0e004c31e8ecf037216ac83c87710535003e0078e38808f0dc4523400f81de011c13f8281001e1a64023827f01de003c7ae82ec81df011c13f82810132004c31884eb01de0aac153867b0c223ec419984b10b2d03be023828104fe003c00984eb013203bc02182a30e2e06e40bf83b7025903be009863104fe374c152861103463482023c00f013200a402380ef1eba10540a182ab054e183c33583e30b3209142dc41438d7e16a40ad81d917e6010c715814303e9056e35f85a91ba60a9433581cf082a050e35383aa81df003c04c8013070a03bc1558f59054e0a5c33590d30b56073c20a8143075503be009800f008e02640a280ef008638ac20a82a3008605141c285ab02b606c43a881cb087e127400483ab11b607d20adc5ab1d9e06e45f9819b03ea249c1d540ef80260e1420a80ee828b046402182a3035e10dc2a4855d043d046611085570431011e00780990052105402382ab1eb20a9c71f82970cd60f8c1a490d30b56073c1d581d50961011e0148099001e10540238f5d023238fc0218e2b07c5046608c8f5d054a183c335841507c60c242dc41199eba09ec7108315036a38ac1974047801e02640098385082a011c077804305460a140d8844a81df374c152866b132e032c2d58364808f003c00986310132191c13d81cf008e0a940f781af036a084c21f83aa808f004c32381cf001e0e1431880990c22183c33589970346125425883ab0a9e16d2007c0990026003c19b815b0d16046441282a6801f011c8b18013001e0a9c308860b00d309fc215400f8132011c0ca916304fe01a402181a9018603bc007814481df458c13f8069008603ba0d4c2a3002612c4210815b0eba0cca077c5a709f6400c46a831305e101a600982ab054a184430586b90ed1011e0ca80ef0b520c3c034804700863d6423481ce80d302640ca80ef061e01a415381a9002618443058831066e056c08c41a9854e0a540dc85a9048210547ac81cf054e0a5c14a860f058501a618782a30132065407785a90b1606a41ea845d06da1d440348469882a0c4a22ec4150b52076422e8bf303ea1a9c39b445d89f6004c31686070873090434b43d581320c3c151819501de16a42c581a9018600a400981ef07aa1d4420a8313017e177c0a243d583de109c34486b9066e38fc197c41507c50c3e04c81950052004c15582a50c22182c41880cb07f6265c7fc86490bbd03be04c8195005203bc009862d0c0e0c3c15282a70086016c2d181a90623024c12f40ef805202640ca830f054a0a9c021805b0b4606a43e4913903de14c420a80ee83530a94153804301aa12c424e884f003e364461a86c706da3f940d4430f8526004c14b860b0c2220c424a87c9062a06cc09a82950c1e10540e785a3092a0b0e1888312832b004c3188099032a458c16182a7054a010c70f832f003a066c340856d0bda38e2161c0130c621844418817f0cf2183c19b83330bda214a0cac0130c62026418782c307aa0a9c021832f0336065433643d58d520c3e009809900520c3c0d781b5065e0a9c30789970026191c0d9839f826a0da61e085b8865f18c415181cb21be030c418430f8026191c31882ab054a18443078297052a1ae441880cb0f920fec20a830f04f63884117831101dd0c3e0b3832e83b70e140ed42c38d520a92077c3c107c5026626a8029802600a431a829101323c3c1c4801300523c1c7058109013203bc14886351e1e0c3c15ac2910796213c42640ef852218d4787841f018e0ad204cc0290212382c783801301320b0c7bd869b0052026400982c30c6a0a4420f80ef04b10b0e0098029052204247058f07219e0b0c187c0e10186065401142c38d360a442928fba813300a40098635052204241cf840d1e8218f42d180990c8a3c2c458409980520e7c31e85a3013106fe8a682c2813300a4705839f1e8210341ea85fc80530e7c20680131c7200a413d81bf06d20c3c18a81af036a084c21c843f07620ebc25980990a1510fe2588927069a45aa21cc01305260a8c0e783b10287050c25843ff9d92) (ReplayFast.packedGroup 6 0x78c003818b016a265c01182a7089602b40cd82f302fa07220cdc3890eb905f620780678336019c04e8213041205f20cdcdc7042a00ec1c4880511b217944e18579138902d600f852f01aa0a9c7ac860b208e0d243b3406d909e02d4308860b0c1e0a4c4cb80f100da1d9a095c1fb025506660078104804b003c012418d91b220144db408f902e143c3d8402581ee02bc0da81af0ac213542978daf011e0a4c30980250c6e06162d08c630bae0d240c1c40f0bf1009626a84c90049023e05781af036a158400f8007031613240c1807381e2023a012cf59000e0a4c7108c830a5e06bc0da87ef03ba056c0c5840f030a0d2449383410b6602742e48073031602741d58573042600940c682f90766125c23c418d875a06240c5809d031a0a82012c0250b861f9a0c6c2af06461eaa0c2c40f1906056c0c58471087a1ad40c284bf091e0acc3d7418381ee02bc0d781b50ac214bc00f8007031613240e4813b0306411c18583c10692020c0c68195881e00020c6c1af0a5e411c1a483c1000e07240da8daf05460c7c0c28085030f103c17141858a5e0274493843d06a600341e0840e830714bc0c5822f00f60da42dc846d081e0c2c02480010546114a0bec80511b21eaa047c31f011e12bc04e814f810a053a0adc15d02c60bca07bc4d501b9000618f800106fa0b8a057c00703160aac1528dd30c22182c3078295063e02bc77d8803007203dc33381c9096212740ad91731db602740428d65181e0e5c6b5415b90620ffc1178d2082ab08bc69085b503ba3c6410c414f8a021fe46ba40f7815e0aac77d8039000e374c15282950c1e03da0a6c287236103de11782870b6a088410c85510bbd02be15282ab015e374c14a871d099204ec307860b0c22001c33383c101ee45cc28087ba81ef0a94308860f0c16374c3338de101ed051642a8b38828717042de87a1127625e44c48991088a20ca016c02d008104fe3d18835127a25f44c98445131504f63078940825f0a4c179812582ba055409640a7814e04942c38b5b1cea2dd2092c0a70b0e1132084cb3f143621f45bd83bf14ad03d62268f6881d72cdc6fe8b7081bb03742e085bf0b7a25b206ec6870b8617144b740d981b22de426f8b5e81b703645c540bd80821e8a031c5c10b8a2e62030d0b916dd017658e819f0676137c5b240418b82171440a402d8b82171443b8b83149e2cdc2228b70802713d4664400f9b82018401c82aa800f001c0078f0710fe382a007c00f000e004c7a186ae8027001c6ec80a511ce0aaa007c007001e1abc003827b0dea11f2007c00700ba001c155803900c6001c1558dd9066e003c6e982a5000e0aac01c8997052a183c3058611002613041178061060a0484089846f0402177c7ae85ba801f001c1558dd92375001e003800f030e001c0078e0b00821a8c00780130c6a010406e81090522001c0688ef91c163834783813d0642127425880bd01b63b3c33282c708c21dc425a82b9029e00b206dc00f002618d414881091c163c1c7a18143035e06fc15d826e817b004c00786350082001c705829102123c1c05e81b91d9e19942d382c708c242242f686e68083003c08482910026001c78380410362024429785ce8083003c0848291002618d400382491c16031478380bd0cca3b3c801860d058e118402090a50d2d02f600782910026001c014c77d0a5e42ea007c00709a6001c007802902fa3cfa014c00f000e00a485e909f226a13642b24029801e001c0098029030a191406483b523d2049426c85ab08b6103416f40918eca06c40db87208053003c014800709b2135c2b24029800e004c3be81b3227209ec37b84271e66182c0144069829e3d62033c671075501062d585a30a321df2007c00f1c7100a610c88310aae168a007c007005201a4007828109f601047b082a7019e1adc46a80670122073c0a581988123198426c840e80cf00a4007828109f6001c02082a70d6e066c06790030bda16d2020c029001e0a0427d80070546265c020806707a1003e0148069000e003c7b082a7019e024446a84150b5619842db4091800e3d84109849d096213641d7400f80520a4c1518069001e10543418091000e02f40e7866103aa0eaa05ec02900d2003c2d540918b56250a007c2a30526001c009877d001e0614073812480d3135c0034029800e004c6e982a50eca1844305860f005201a4036c3490ccd01a614080688053001c15287651ba642ac799800f002500961f1880b03e62c1a007c60b0c22073c24e84b11062105433583850b460e9a003c00f0306474c007806d001e060c003400d90ea12da003c013001e056c003827f001e1344140800d09f6133c38b86110c16183c14984c70d090036009800f000e09fc26882811ba60a94308860b0c1e1da433f8666800f003c0368013001e001c00681b30b1616ac70f81b7036213441208e3f099e024419980251eb2057c20881cf05be0ec422d84a50d5600a2012c2a300490246196851f0a3a3cdc1d881ce804b003c009815b002616ac06a801f015a0bd4012400d801e0034036c183066d0036036800d050900a6112813f07e900360078013001a1294097400d8026003c1538007052e434c014832d02be084c80d83051eb2077c71f8321001a073c2678091013313441b3409180b6110c1d5831308aa116c7ae810501ea)) (q (ReplayFast.packedGroup 6 0x2a9a082c35307c6013c6db8243043503d61b191190232053c2c6835b086a1c043a7861d0c7503c6082814d167100ae00681b3005609f465c906904a2168405bcf210a4100ae0008495001a1f240d9916f005502ae36286fd05d610d4522402ba272183c00384db078a16e42d9847d052e18440d9831f06ce07242068353009e36dc12f9043037a049c0898df911b200ac1b18a07141e10046b7402b863e02ac6928d650a6e35da006c02b09a200ac00084950106133c003831f06ce07240ca8363016e06bc26384950106133c003847903321f24248801f0a5e04ec8238349001a322c6b283d70fe5003628d80f5001902de1b181c9099e0d9c18f82ab054a02dc308860b0c1e199c1a480f508f2066424880f081eb146c07a419992f2171c57c4195800e11e42e285c3125902d606e8495012602d43e481af02e714bc823416f8b2641520a7d119092204664fb8a2505fa0bfc4d640b585560a9406586110c16183c05a40b785560a9406180cb052a008a015c0b7036a06bc000814f016e00ac08c800082bb16040aac173059e283208cc1b5035e04640da81af208e1f241e284da801b0b8c091811b042a00ec633800d0d3e102a0a7c093208e0466297916a81eb048417140b7816e0a9414a860f0c16184400082ab0196030c01580f5023105361ab835b1621046606580b508f104161ac835b15f503d600381c9063e411c05a8a4301061ff4078850b092e12442e28b2c81e334946458d65047e0f5c29c896c816f000400382ab054a1844305860f052a02dc0e481210196030c003831f208e066405a8f5d14861ff40c340b780020aac06582a50c22182c30780dd016b024c33340af8e8617ca015c001019a0a9c307916f036a06bc003831f099202dc01584a303921404823809306163b6c83980af0ffa05a40918186815f055c08d819480570a9c307860b0c2200ac1858666813317142f4880b01ea2062043c7a70f321e7c7b2879a810b05bc0b68a9681032cfc5c68b611eca2e82039ca1b059a2a92033c5bf0b7a2c42012ced50bae4422008c80f02e21f32000c00f000100360068cf30722359a006c39b072a358a000c00105263d640ad8dd3036a06bc89c8025000e003408c80d50d7624ac05682f305ea320c71081590a46019c04e825d070e01cc26884c7078e318c0ee863721fe16b435a81df096a07dc109808f04b600443f28e29199d01ce12e81590822132c1fa82e9011e139c036c5bd0b61005e149913901b9003600082931eb2056c6e981b5035e44e401280070232035435d892b095a02b426382f3089638840ac81dd071213441e3851b001a1ad424784bf011e0acc368400d83e600343774013850e1afa000c007063e009408c8001002e44e40d9847d00da184440186bb039201cc040808500260972042c0ff1aca303c1cb8d6b029a0e1a040c4d1020901ce0ab81650c0900666778c910282342a00bc119004a026400380170556072415381b5132e06bc0008119063e00942688019010e021405a825d1aca1f940474019854e0a5c05a80f0802f046435d892b004a02bc28f80af000e046435d8001063e009400b84d10102006404e8085098e144c39e819f04ba019e6648dcf08e2439c39f83888033001c08c8019109e183c1518154802f001c18f8001023201cc04e8085015e072435d8019004a057400b81b521ce18440a78d65181e0e5c0338d6a82bb1aec06a807b016202b41fa8ca3029f09740a6c51308d502be00381c902321aec00083ab009205340ab902b015d05360008007039201241d581190d7600942918389098e13446ed83870a920f1c22f8666815f001c71e85a3050e15242a9814d036a0f2a000c119004a000428e81b3100601b4003831f004a12b40e484d1020a146c09a82e308b602ba09ac3750b7e22b2082c363015716f42e189e716320c0451e4001804a147405582ab036a04640128007095a072408280990001041615382ab063e041404284c7016e04d48398c670edd00060ae845b00f6146c00040ab8232212c05584d1004902ae08c8007039202ac256802501ba066428d814f08a20e2422c8f5d069a199a055c019004a213c05584c70c1e035400d83c7208d066e2e185bd13cd05f66b78c0f073a35aa0a6c1c9063e088410c85a31b76155c17180850f7e21d45d44119899e0092039c019000e213c8b9860b05461d9c033c28702320532012c007004a44e40d9847d0526003c03680671df6200c01f825109620c7c0c58415093a07241d5820d031203fc042807306f903fe2178c0e80e70d8c15781ad00e614b41ad8d0a815f02bc08580fb178d02be65b80ff17b901ce192881280db06cc12585a1227d019e01291390526184414a847d01a61584264860b001e001c14b860f0316019c03990f506920e1412f4067804a10ec23e4025804a12c405781b500da04d415380d5015a132c00f884f035e078c003818b093a019c2808e211b8202743fc82e90edd019e24e84b1036a04d40d780070896066c17981c90712019c5ea83db208d04d61498997026a04f20a7c31f05c60034042406d815e06d40d7802503c6001c258849d00da05f40a786b50962103c6e088b6833f328c3b741998b4234842948c630bae34720a7c18b003e14bc06a8f590a0e411c0cc83c5029d05f605781b5004a12c4036849d035e) (ReplayFast.packedGroup 6 0x18541a583730176380407981df0bbe17ac01287830886119c028811d0032142c2e291ab235246b200cc02b0032336c6a18d591a260acc12a83291da23bca00cc061031a215c17c815f00fa01bc00c407d95e22bdc2bb85d280df2ddc3ad85350dfa1c645604061820a01f4084835b0c062e6a015cd9d1b2a33746a28c991ab601bc1f682b3012a0954724401785263c3c1a689271ff2157c1c64013801213440268009001a00042c280211eb2374c70091350526125407980070026320c710813901b63fe40158dc7042a00ec08e81130b9214bc7ac80bb003e0a4c6fc80170c1218541a9802506aa105408481fb0baa029c8548168802f37e47ac80bb05260d1c309856d082e018415b805d01b242842c080171ab6326411e898680c336746c78d871a2635646a18543072a0ca453340179bf20adc3fd8b1d00c2005a06dc01301bd036606c80da81bf00340008e01094d020e31d87490dfa1ee45a085c11301005e31d8db50e9240543fd4013801a00047ac82930026048400b4013800200341498013002f320c82b4013809a00340008585092a005c30390fd06aa18547ac80210396007c14990df08ea115c003800d0002161401081dd009a00247ac80bb1ba6069c7009135092a004c09c8ff90b9204240418573043e17bc06f8639059e08ca06fc293020210d437d87030dfa36cc3498ce10c820be4179813100c2215c0a383251ce22992030c0df0b02163403041018b9a0402084c07d086a1bec6d98109173617144d241098c8619048488c0709c6188c505407d966201f459584e31685020e31d87490e8e1c9c37e8db3086a020c59687a91675020e2e2853b0a4e25ea026c0090002125404940179eb200840e5829319060fea004c04d0002003489a85850526001c04183491e1e002400b810918c618da084ce010c2a0dcc31884670302150409683f700a2049c0a78479020b04142c0858d02a904161dc86ed0c7502ae20883b0801301340418105001a0a4c00085851e1e0d2c1a48f59226a001c09080ab0012087c6318286820b003414980010b0a3c3c6e982150aa602ac31b81050a8102ae2528636810700040068e01009a374c2c2801f1eb244d41498495000e005c0558109023204bc6e3811302ba049c041814f88f2124409540838bf6020c7ac80bb0526131c28985f5029e105c01241699b2a012c68a8d911a8a356c64c806f07d60954194829e82bb320c238414f825610cc380874f029e11e4232815c829f36746ad8c99146208f42b1412f801a0004084802a8233374c2eb856b040a17d2084c0ab000201340068f591c0244d4090851b06ce0462055c001009a005c0068e0106ce374c7ac91350526001c2d08215041202ac0828049024d041628f815b025902ae2b98367017611d408a851b015503d6082908701ea36141cc8d7e81ff37f463781ab15f90136000800d1c02005c89a849501063d646e9858500420a4c079810903ba03fc0978f5d1e1e18dc22c846708c6053c6e3811d081e049c1b3812b08f212446c0804d08ca1604586404d9b12013416781fc829f04b40ac8810825f03fc00680011c020d9c0038f59226a04bc0908113081e049c082908d164e2b1c84380f5222e0bfc0b38d66820b04142f2412f81fe00340008e01226a04ba0a6c4b5024d04be1b3840f02330c4c09340ff801a00042c280210526005c08481dd1c020d9c0038f591ba644d410a8213024e04647ae834b1e1e18dc22c846708c6103c1d684db098a057c09584790922236407f8323081104ae0cc85c30b8a25a208cc12706ce04642078048823315cc01081dd06ce02ec23a8115081e02ae08c80ab024f1c2c13940ab815610d4380874f146211e208cc3670dd612fc24782b313be170c4f841099ba606142c241058bfe360c1cd8d7c81eb0e941c98d8c815712fc247835b06ae22ca051c3c506a5005e00b800c80fb2cc44348a81168609e44fa403586ce04aa015c12f02b21f02006c02b09a200ac0068001107600d2023c5bd0b862c5a01ac007000200340d9916f08fa02ec0e480f506ce00ac2819139052a0c7c24a87c9098e1cf401a807d0e7a011c05d81c901ea0d9c3078611063e028c79383490416104417140a3a3ce02ec0e480f506ce216c1a98411009e36dc10e8121105613740844035846203cc2d1805b0322349c6768d67038a047401a8c8d1ae63412023c04700fb071412840478c1e182c30880471e4e0d242b8820d17dd011e03e91e70176072407a83670a0608c418f80f310b60d4c20881810a82013c6db821d024210146b28c8b1a4a328c680803502f100ae006847d017600040d9916f000e125401584cb0e7a02ac0e481051972088c0d9827d04a212543e4916f22720a54146847d000e0c7c07980931ff2318c2e481dd04320f7c090811d022605a426e85010886028c5938ac71ce628cc02340a39a9e35bc6b68d3111b2331c051825500de0f947244105800e0d8c88c8119029e16341ad8093086a318c380874f146102ae0038001001a06cc8b7847d092a00ac89c87c90996183c308809306d23fe420a8223020a38ac1f082510bbe0d542e480bb039203d4305828d0c220c7c105813b02fa3a84253847309ba02ac084c1450b7a0422055c12701561d2430e816f0c75049e2c68126827711d47668df8824f386c2de8a1d059e)))) (q (q (q (ReplayFast.packedGroup 6 0xda020c01901b900260038009006f023416d8036801302940028291020e00247ac85850176030c02a80410c66419c0e88c6107e63ffc7878db9045a0be42b885c91c36020c30d91dd21e501c6297831101b90106052810700123d64061805501ba3b541884009814a0a443708008806741240b190788013001c01980a5000a042406e808d0206038c164863b09a20022019c0a5020e0a44317803303a2177429485711e1e1f22019c1090066134406e4033800e0294002808d020600247de80330dba2e4a019c5bd0b8a2682004c0dd07921d243a786fd0e1e1c8c00480f5006642dc07540338b8225e44c4883308363fcc6fe813302e244b425e80330a221384200833c80131d3c39187490e1e1bf43478041001216f42e280bd020a25f44c5851102923cc47f983f700e20eec1aa83e28213132c06e40e3820e0a4407083f1039a173c76a860d0186038a082c0090b7a1714099898a81ff03fc08282cf141e15f4506410581fe161c2bb82cf1429040e08185bd0b8a24f2081c93b0b82293a080c4f90c5a1edc21240ff83c2476207ec653059e288c2e18a2881eb2e0c2e08990814b001c036c0a500da023206fc4d100d1036e2ec862d06c20692055c5d90349029604690cd0b82414a036c5bd0b8a4322034c00100d201b2047c00100d30c6c0fc400b86ce399c04e81f7096a023c2f887e500d2354c60c800b199d01b61498001000e01b47b0877d213e3d642d882930dca02ec05285bd015503663ce8dfd0f31029e2e48ff880db0004149806d05f20bcc7ac80ad21ce001c14986e51eb202ec17c82f30262029c70080d9011a0b3c50489ff108627cc81a84b90d21036614986e5014a16f416791da814b015c2de80a4814f16c42de80ab0fe901b600380a700da000414985850dca380416780d90b7a171449840d98bb60a4c503892f1082283c4fd89f104da05c420c86ff0dae0caa05ec00902e20102036c06d01570b6c04740a7800e0232052d09b15362a2453f84190cbe164c2594037806e02f2046c08d0b82171454d408d92a216f44a6408582ea05b44394081810a019c0ba887280fb2c4c2e3899e80ef170c2e2894480df03fc095406997ca33ec68b8cf91a1e342c7c8839704c5019e3e6808510a1018e22689830b8625aa030c0630a090046008877880a704340788d8280a33d741c4802102e501363e9835d0fb501062e285bd132500b60168143027d00de02085bd0f4100d65088a9d059a205a004c5bd0b8a20d2000c00109a60022018c0770206043c65e401f85b60b544dc4017852a168c00781908013000400482931ba61df429780171ff2007c2d98351006218dc00482930002427c3be8f6102b614bc00b85b319060d24258847080630d242d08182803f00d4000800905263d8484f80371fee00c489c877d002e3fe47ac80bb000e007c17c8287082613b42d88080806f00d4004800105263d8484f84a8806b00c400b8009052600047b08dd3035e44e43be800701fa077414390ec806300246e9821500020a4c3be80171ff214bc0da81af1ec2427c2d18007086e229c1b3840d096212740248034802f000426c800900020a4c003909f1ec212c400b8367001e103c1d586b4803f002409b8000802f000400482931ec2427c24e84b11eb2056c6e9877d000e084c10a8209002e17ac26c851500d20d9c0a5815102ce027417a87350b5e0eb41e781891c5200c200bc5a30a9e151c26c83450bce00d2004c0010efa007c00b80090a5e006c2d991390d860d245f7401f802e0024000802b0037006c00f802103c900ae2d0804c802f00247fc80010012005c0158052802714ac0094017801214bc00b85b2802707c4009401786860d3c0048001006e005a027c067008e2e6200bc4d7000e10342d182df039203d425884a702423d848f4860b002d00de1a1852f0027135c01b80130acd00de20684d7000e072400986690ae242ac10784b10091004e3058631054a129c009400980021364000877d000200240158021069a00dc6319047009b06cc8f4824a806f000401b91e9001200ac1a6834b090e3d8201bc0370002135c00d8007039212c404680aa806f013c004402b86921df200cc77d0a5e0e7a004c00109b2000400c80091ec2183c30881f106a61df2009c007081a07c40094019800e000400c802b006e135c35a8367001e12d201bc00709ae17ac1b381c9001e0122015c0070002006426b840d0d6a003c48c40259822042c68240198002135c258400980020024855877d0686001c00c840f0025006600084d7094e001c00080091ec2182c06491e90efa0d0c1a7831f03921ff40c38017806e048c08d815302c211ca004c00900021df42d78cb90686135c00384b1001e179c0e4400980021df41a184d7000e00241528351002e12a431b80130bae103200bc0010efa00241a882a7054a0d0c26b80070c6212c42ef80130bd6001c0328e670f05004e0e4800d8092085407a400980021df400d860b00121d9c35085af0686135c003831f1fee1ad42078007009203d476b80a5042e083c10a880511b231e449440098002135c254860b00021df426b834f1061000600484d1001a00042c280091ff200341498c830012132c0038001001a44d402680090b0a004c1a0849505263d6400f8f0f0abe38841f1806507ee008433785c9002e) (ReplayFast.packedGroup 6 0x94400981fb082a178a009c5290c56177410687b323bd00360048f410002002c2ee800d0dd213f47df400d801211f40d982a51e82000400582650a5218ac2ee800d041a412c8ef8de103b613cc08086d50fd1003600481b3054a11f4128803f132e07140048f410002002c13283492196177436784d30025002e0048f41036608c400584d1001a374c152847d0c22182c14a801d23d2032c06687c9012604f427483391b56006c121806b0b46064408e81130242016c20a804b07c619ac09d8d291a2a351467b8c9919ba36640c7802f012e050403a80a90029006e005800d0b46006a00ec00903660a9414a847d00163d0426c801d032200e426a8efa803b002c2d1800d80123d0400081b30bb209f42fb83df04a1002e0048f410366002c855824b0019006e0048f410366086c6d591e4801b00247a0800b03660a9485580168017002400d827d001206cc152829508fa3d04000800b003e13fc0738cc9024205ea005c009000e3d040d9847d038a093c11180bb054a182c14686111ba6000400e801f019603343e48423001603fc006400b878a002a006c6190c761d2436286fd0e1e03f41778027140600341fc813310cd009e2df85bd15fe2c1c3de8e4b1605007e0048f410366005c152401d801206cc152829508fa3d04000801d09ee168c0c88121082220aa00ec009000e3d042d881350b7e007a00dc0091e8206cc12880b723c900365c185c31611002e27e864f02be1312004c00900161684865876b0001002e00684d5001a134400e81b5035e002c148817f00b2003401384d100ca0074005800505220b242558ff70c761d24024805102ee00ec00d40519eb2001c02884cd07d1014637e80bb0316345426585e90b8a0362024c2910412006a013c00d00ca0074004800b004e135400cc0490412081400c81b5035e382c04680d4804f003400e81b5035e002c0138023018e382a013c059001a019400e81b500160014148800704ba12b42688e0b0032062c26584c3109e1404013818b055a077c10a807b00fd009e018838a801b002c1488027001a006e18b84f105e5003600e81af036a006c0058027009201940288071099e12bc093840f0019006e037800b003a009c024801b00ca06d4031406f8016016400e80270092019412e801b1eb202ec1648005099a18ec3a486fd00dd018e7ac8291009b130c3fb4049836a06bc14886350b9e0b1c29780ed21a5006e00e81af036a027c01380650016001402690ed00ca0024005800500b2007401381af036a027c05284ad04ba014410a804909a6031476a90d30146006c2e4806280930144148884f05820b1c11786070b6a17ac0ac8049013a1cd2026c21304220132013c065003a06d40d780590012002c00282910bc2001c10282090076020c0688daf20e6133c2b0818b0a5e3eec30982bd057e1aac26485010ff2326c6af8d191af230e401382570135020e00e803b0412002c03281b5035e0024002829101163d6404a85cf1daa02b417a85ad010502561b3804c811700740da800b052206bc04585cf041208140048ed5011b382c14885cf0a5e02345d680ee811700740d781b5013e00ec104806500160014026c25d095a22646c4817700990196005871b00ca002c0348e0d01e600740da800500fa16142688093053a0ce41e481df041200ec1c68df9094e36546c883eb077a1bc433186b080fb06d40d78e0b0186008a032c00b00d21c6c032407186d6389c521817280d30a447a980e900e2030c214815f017101960058069053a001c004805900d200740d781b5013e02d4057822f0b92002c70680a520e600142f081df00fa049c00685eb00ca022c04a407d800a11d408a807c816b0294061801d036a3e1c49c4069814a007400581b5035e00241028209007601a40618ed50b0a383414885fb071a0d9c05184db0a3604943fb40a3885a028a059c3171a3501a600e803b0412081405280c3001606d40d78009013e36ec0578e0d0bf601a428d814c815f0e3c8be817280d301a426d40a59c16002a04acd45193235346ad8095032608d4113407d80fa2efc160409f9bd60dbc84e81728117053c0934083840a08242fa407f8a020c9a031c07d1b6a11342e2806280fb25cc03e40239daa0e7c0114071820e0a4407081cd0efd01a601183c503390166004833500150076783800b8012001c0ef80010bb2007402c81af036a02bc038829301be3d64034815b03ba147c28d807f09e6133c12e80bf071a002a038c00900aa016600480011ba61cac152401d803a002400085d9015e015403485130636194202ac0010bb23e1c8a886070e2500de0d78037078a05ca01bc1b5035e45aa016c0ab0c0e3e1c8a8401d801200746e9802d0001007600e809e805b176401682a90196030c0f2402d8c1e1ca2004c0f7014a0a44370800908ea0294148802d1ba63d640d781b5006e01542e781cb0a5e0a6476a4055811616f41d04037814a0a440028009005a374c7ac81af036a00dc038858480832a3423d8a82806f18bc18c9097204e0b14056805901663c3c01b402d808202f40528009016a020c1488055035e06d42e7860d08ea0f9c01640bd801202d426383790b7a1d52046c0b10531020e4ba85c1074100de23a803b0412217405f4009800e0294004871b006d015678380a4801302940048e0d000e)) (q (ReplayFast.packedGroup 6 0xa630c802905a60004015857322961622015c63b0e921d3c37e8723000223c448489131bda0f4c167883f0382232a014c0012081007e006800304e2007c00086530b86195a00fc0010cb2194a006c00d0006132c027400d80060034265804c801b000400182d30996002602880528007003c0018045006e002400685bd0a7d0036031800d005a420c000801f064200a4437882f10e621b443d884510fa0b4426f8527051e08ec39787410e621c1c38f86fb06be1c44227916d0a1a10cc25d80a908060302014c02b005216f45c6402b8b7a286a014d1d5005a111c09984df1bea14cc859400d805a420c59e8b3110d227d4592800d165500260048029005602ec17c82a70c1644c2031ca510b7a295a02ac2d303a500de0228001000e00da022c003001e000426d85a70dbd000e0038045001e0004001801f00690116003804480a7246c2df88f0809b066c50785bf13c501160018039800200de02280388007134400780010bb2073c2d38367071a000c3c78037096901162de8554807300042cd4037893e0f1a017c60b0e29003e00384c9006e0a342678001005e00b40078017006a00e45008a05142e211420e8e4b0a4e37ca01cc03900a6018c01685cb0266107426f8df50746149c17d8aa0807300b44578055122100d648e859d142100be2678001005e00e4032803505a6274402640358c32011401a85750266172c240841d09be1c2415883a280cb000434e80650cee0132032c00105a61a7201cc0010c9a0b4c01c4037899200da02dc089054a06c42b04037806e001c02d40638596214202dcdff00b30004883405592422434417852703d1014e88a8a92801f2a5c0078916806f00bc003803680a3170c1bd4037899e000401b8039008a3694026c6191ebe1d24387804d00a20b644de8e4b134d014626a840a809b0b644df40458c32229444d8823114622ac0b8848109be15dc3a540398d9a270201bc2d300020b3c16a82a7019a1e0201ac2cf118d00be00080070b3500b60168a010c4a285a016c6270c522d72015cb8516b22dcc26f81448017001c005400980120162011c5c31181008616c859b059e00662e1889e801700040058018803b007424d84810f11007648384890f1500660368060802f22f44da82cb145500560e98917121a11dc480400f8596282a006c52704e9002e2d3828322a5002637d8a510e1a00b2000c00d001600243a2800080130034865800b00121254027809304c9002e006800b0cb60002005c00d00160a440e88260801700240068007006a432c2de800a801b003414980171e0e06bc0da80150b9e003c31f8ed4801f003400b8f07036a0a4c00a8e0b001e1354034804c802b003c26c8017001a02cc00a800f001a00642c28339002e3c1c0da809301e6134426a8df914aa0ab41e4800903be140402e84a7071a364c6c783eb077a0c1c1704019802e0054007800d09a23d0426a8df9000e002452a8293109e062c25584cb0a02017466d8d130bd203ec8e64017801a023c00ac00d226a005a006c00f09b20034000801d004200547a0800f00d20064783401d804200340008f41001e0024003801d005613446fc807d0176132c0c584ab0a020174689885900ce0c9404282f70132021a010c00d00023d040078291003a031c06980230042439a015c00d0071007601b800d801e005400e81b3227209f4265860f001a094200ec015066a014c00ac00f0012001c00b8f41227211f414680bb09a20054265801d0b7a2e7459f8a1b16f600ac29386271dc1007654e8a5110f22dcc5c2801d1e7a379200fc5bd003d00a65b98b590052137c5c2402d90f22dcc5ac8e4b1709007e5ce8b6114ae2cfc5cc8a1b0056106400f402b90fa295c2bf8a1b04a62dea014ca9d008a051200eca5114220dfc5b9401780120182007c00900aa003c015801700020a4401440178056003c00b801d01b5005e00780dd036644e48f4801680570024028800f005e133400e872b005a0a9200ecf4100560072017c02f09a6003e004800f00ab0a4c89c847880a300047a08478804f03c436d400f801e00047a080268093294c5cd40399e0e000201bce0b0001005689c81b30071003e01b91390366005431687150072168c01b9139052a11f40d98f41002a06440079005024213fc6644039a2de005a01bc01501b6037200ac0372272182c38a8015005f00bc0288038802b00e401b9139098e1cf414a81b31e8200bc066800906ce168c00a8f21032100de0178055009200dc7834051819a0142024c053009101665ac8b391ede2e12024c055005e00e40668009098e012202ac02f0072033400491910e7a0154148862f015644f400ac0bf01e2005202ac009005e00e4066873d232202fc1b380f1002a014e39580550549011652882fb1421005602d85a31926011467881411a1a047c08e801480a30024024404b8b8629da024c367017e37e4253840d00a501168db8878807f18bc16281650c9d00be017829100720a8c01f824b002d00fe01c802f05461cac00bc291002d00e6004865c805f44e4013c00908f1007e14786cb040d007613e91528037149c20c8fa8802b0e3425a4013a3ae2a72006c5d90bee0f742d9400b80e62072004c00700123d040d98001001617743158529219608a4152847d001a13447fc84d5132e142403c80450196) (ReplayFast.packedGroup 6 0x763b6891711a2249402b801d121a1a3445e400f800e0004004800f004a16f4552892305ae2072012c291006e382c32a80c301963c1c21390df009d003e000858b001d008614881110e39003e00382910006000400480251c1a03447838e0b018a12ac7fb8043001e02440d8805500660084022855100fd003e007828b00a2356c31985a4804b000c00380091c1602ec026802500723c1c31981b71c160a44088805b0a520f2a012c0391c1602ec001800700120094026c0cd0b7a2e845528b8d167e01845b0402580023c1c0d88291009a181c0c58009000616940128439031633f404091c0804b00042d28f07036e00241338025237e058c02f86aa804b000478381b10522382c02685a5001246fc03a82c10cea00945f9832311a101d601d82bf0d5501560688ff70956000c2d280550c0e01141e2825e80e720bc2bd887a80e324942bd8b9e80df08ac79c824d05f21d84732406b85fa138c13b8133070100be319802e80d3171444a40558522015402681b11e0d01867b283251c05015e30f862112150156148807500a30a447838e0b019e1d8a026c1d722250116280805d1b3900fe26a836b088100e60048060802b2c041bb8b148013001c00a8001001200e401f82dd00d500fe2e287948073000400482db05b217143bd4015802a002401bc0e10047000411b4015802a1c6c26880371c1a0a44001800100120014022863b0e921d1c3a786fd1b661c1439185c50072251c4a5894912aa3dbc2728419004602ec3a5844f055205ac06b875880730b6444b888d11220a244104023800a399427282f921aa008a017cc631db6126200ac009000201dc16c802e80130054268800700aa00542688008806f000c00080788013001c00280691c163c1c0d8806f0caa00dc00a80430176000c0008009098e010400b82c90072170c31d80570e920b6437e81eb007d00e61b38001000a11d401c8a5f009a0b6417e81eb00e6359a004c0010b7a170c00482d914e900de2678015800e005426c8070802b005478381b11c16010c000807109aa035435d80b100a201ec01b4071802a01560008054802b001c00a406f8186010c14883d9009d005670580c31e0e010c76a8655052242ec06680bb000600040028015099601ba00ac0011c1603340618f0700863b5432a8291217601140018e0d036202ec00284db00420b2431d874f0e46170c02b82d9002a23bc47c828911d501a6003806900e20004268805480ff15bc793406d9e0e03e4027406980d201b403ec655008315bc63140398006010416c803880f718d41488075854a213c70e82c680e3001c03a800100f6382c036806509b2015201bcff7000a00dc7db87490dfa0a4442780710eae0be418140718176132c03887fa80ab170c02a407b85220a947058043036215840688075022201b203ac291054a06c47058043000201d431a8f4901c23b140e5816707f501d670580c3019a0a4415281b1008602ec0018001000a195403686331ffe001c2cf807500df01bc03cc6170c362a3416c890e80eb383470580cd05220a940d886330086030c7ff859f09b501ce072909280df011431d87490e8e1bf46d9806f00e2029c0e140719bfa31bc48282d9150901be3dc8a8305b2240a036c0010b4d01a600085aa80cb0a44319884f104e41e4058854b0c25006e00d858d000e019200dc0070036000c033c0010799006e00d8067000e00042ba801700d20b4c16786e3157e231c1f784d1119101a60038067002e00042ba801b00da1354016806f091a01a4250406f9f6e1d24387806f05b22c7c6b8875680df26fc4d38277138101b6268801a80d71714442406985b22702033c4cb003700042e1800700350196000864a8037006c167883c803743044dc40178036005a031d03d11fd015e5388a79207a29ba02ac0550f86230202ac2db05b21e12029c3831f6d01462949102809f00047bd40358a5e0da2017c035005d0136242847b1011011602b82d903a500fe4748ff311d900e60018001120611ec4874037800600043c988d3000600043c982dd0f9d00d62e185c5111100be44985c711e100b646182d905a626ea015c78d05b21f1a007c00f0a8900a600082388047186c0504021885a071a001c00305220c7401f401f89463d3200ec01d0f2224342418916801f09a45528269001d006e00091e0802f0a4c832400380060a4c832822b000600046e98f59052620e48324003800e000a005c2cb142d000e00180170192002c01782a68017006c00591cb1549002e000800b0ab1006e00184d9000200842cd802305a6101a00bc001001b441c00682d9217d00360008568800700340dd8002801b001c0064015905a170c414400f84d6254a006c0010072156c01c80010b7a00d2005c5bd0b35000e001862b000214a42ee85b52302477a001c001001e000c263800d04e2001c0058017002a284400cc5c313d100562cd802d051e00542e182cb14ed0056490890d1202005400d88f68017002c00685d90006003c13884c70002007c01485db0056006401b86191ebe170c3a4874713ca278437e8527083231bc0cb872e806f170c4ef402b8bb6278c4548a0d13f627c42c18fbd0e921bf46f781a08053000402a828f0c320004014802b05a600dc2b9914b0b1d00de2e1863b11d623cc3a48419218900ae16985c311d1))) (q (q (ReplayFast.packedGroup 5 0xc00a801d1c1602ec0158021098e009c00282d9004a2a7c0078a7e804f131c001887916b22dcc3968b9b00921744528401d802a000c00380010012382c05d8021004e00240008003002a382c05d8007005600742e384d11621008648e8005004100ae004802b005e009e0028026805f2e6c5ac8a9d167201845c2402b91962424489891f00c223fa013c2d9153e2a2481e8a7e804b0b6442340219212247c031891c803b253444982d91339005614880071bfe004600080090022247440b82d71539004628b802a801f014c5474009801e00440368011002a007432a8041001e00242688046803b005400780011e0e045c27d8633052214a42ca8612802b004400780010012382c06684d10b4e0ae41c6802706ce35fc2e180151571004600780010012001c268803723e5003e0128e0b1e0e06dc0d8800f0396004432a80e91ea6013c1c281671ea90046148800f004a3c1c0db81b10896009478381b1036e382c00781cb0c6a0a44000801100f603143694011804a3c1c0d881b71c16003c0e586350522031c369400f804a003c00e807d003a18cc0128f07036206dc70580bb000e0a440018001001200cc01d802109563fdc01c8011040607fc6028247176e00bc06284d9067e009c60c402f8316213c2618be5013a2f640a08778802300240128e0b1e0e06c400e802109563fdc003800f0022010435b40118522062c42780650062004468a402181a2008200ec0251c1602ec00380030002002401a8071003a033401c857b22ca2a845c480611679007670580bb0522000c0008009005e00740688038803b00bc48688d1122e01c4039806f003900d60128f070362382c05d8003000e0a4400080090086383432a80cd0e5a00e42e181d7008a00d42658b1b16022bec0308b0a806b140402e803510c62c6c5828afb161601ac51f4035806a3e2c2d38d4703ce357a022ca97151621445408a2b14ee3dbc26586fb0d4a2a4a021c025000e010c02240378b8600da022ce0b01763c1c0d881b70012000400180391fee12ac2e180370006000400481d70996140402e8d4300be07b461940438002009414880070012034402280030086245c4688925105e01bc486404580060074021c5c309aa00de3f682d714ed00be2bd8042804b009401b80251c1a0024003800f005e000c0268f5901761714022404d8b8a254c41b8995134a26144bf8f6b127d00be70680031c0200bc2e28953106e26544d28985127e0bf40b882f709ca3da423f8966808b254c4ca89a5130a01844bf4025800e0092021caa105ae206a01cc91711a22494480806112190096000800900d217144a982d70f49) (ReplayFast.packedGroup 4 0x8416982cb152e006c7008005223229ac55481df00621ce42728e650ebe1c8c84584d514ed004e01082d30596004c54e84d10095004e009802105a60b2c54e8a6b15020d6c0018aa9000a2c9c54b801d2232005400f84cb0095004e01082d30596004a010c00703be00440078018803f001c002801f137e0b64011401f85a60b2c549401b800e00aa007c003003e001c000802d00361244007401b800a006c01090ab034e007c0038001005a00bc007858d06b63edc3a487270dfa180200fc00509ae006a006c01f019a003200fc00d0946007c0738128803f003400f84a3083e00cc01e8157007e0d043394033801a128c8fd402d800a00b2018c0050b9500be00280668057001402c4025800e0092014caa50002008c4914027800222e40038005144e0b2c4d84025801e2392011c2cb0033001450880050b8a24cc00c89b5003b0a4c3964019800e001400c8005000627240118845143e13544fa801d09a2282a00ec00500d60072011c4d9000a0062010c007001900762658a048017002c00089208017001c0058aa0802b3274702400b800a002a008c0050b350036000800c801f0014325400d800a0032004cdb3089100160028291001e433c00480e10caa008a007c00500520022002c0051c1a00260038010800b0a440008009000e)) (q (ReplayFast.packedGroup 3 0x4c00b802e802700140018007209a00740158027002600b4008801b006200f400ac0150041001e003804100510096006803f004900e600680010071004e2458012803f0f0c00f40418b7a0042012c001004900fe2e18010801f003c8874029801e00a200cc00f0031002e007800a807b003c88c403b801e245a01cc00f124900de007897e806b003c4ca4033801e2692018c00f14b100be007893e805b003c4da402b801e291a012c00f11ed008e00789008043132c00f400f801e004600380010021007e0108001003d0086003800500020034868401f801a244200dc35b00270004012800d800e004c267800d0006) (ReplayFast.packedGroup 2 0x213540124001804a002c0038009209a004c1728003000a00f426880110002003400c80230076003c00d80148017000c01c400989a2004c00380030022171401b80330a1600d400d801718c6002c29380210c3e106c2718ff30e8242cc37d82e70011005e1dd8431003d004e26880110b8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26485 : (runProg 6 (evenMask 217) (s26485,get4 s26485 0) p26485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h79 h90 h94 h100 h114 h117 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s26485 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4874 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R Z5479 u124 124),Z989,Z989⟩,⟨Z2047,Z6831,Z2047,Z2047⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5058,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1226,(R Z5615 u124 124),Z1226,Z1226⟩,⟨Z2248,Z6977,Z2248,Z2248⟩,Z3425⟩,⟨⟨Z555,(R Z5155 u124 124),Z555,Z555⟩,⟨Z1566,(R Z5723 u124 124),Z1566,Z1566⟩,⟨(R Z2448 u103 103),Z7457,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3713⟩,⟨⟨(R u79 Z791 79),Z5276,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1790,(R Z5838 u114 114),Z1790,Z1790⟩,⟨Z2674,Z7804,Z2674,Z2674⟩,Z4755⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4904,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1022 u92 92),(R Z5509 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2117 121),Z6865,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z343 7),Z5092,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5645 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2269,Z7055,Z2269,Z2269⟩,Z3500⟩,⟨⟨Z587,(R Z5185 u124 124),Z587,Z587⟩,⟨Z1606,(R Z5755 u114 114),Z1606,Z1606⟩,⟨Z2498,Z7518,Z2498,Z2498⟩,Z3760⟩,⟨⟨(R u65 Z853 65),Z5304,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z5872 u124 124),Z1827,Z1827⟩,Z2699,(R Z4778 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4960 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5542,Z1103,Z1103⟩,⟨(R Z2186 u122 122),Z6887,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z461 u26 26),Z5116,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1388 u92 92),(R (R Z5666 u100 100) u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u110 Z2326 110),Z7225,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3586⟩,⟨⟨Z654,Z5234,Z654,Z654⟩,⟨(R u65 Z1689 65),Z5787,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z7625,Z2620,Z2620⟩,Z3840⟩,⟨⟨Z935,Z5436,Z935,Z935⟩,⟨(R u117 Z1903 117),Z6746,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 (R u54 Z2787 54) 62),(R Z4826 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5001 u100 100),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5590 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,Z6914,Z2230,Z2230⟩,Z3351⟩,⟨⟨(R Z519 u15 15),(R Z5133 u100 100),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u28 (R Z1418 u26 26) 28),(R (R Z5691 u100 100) u124 124),(R u28 (R Z1418 u26 26) 28),(R u28 (R Z1418 u26 26) 28)⟩,⟨Z2403,Z7298,Z2403,Z2403⟩,Z3642⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5252 u100 100) u114 114),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1735,(R Z5814 u124 124),Z1735,Z1735⟩,⟨Z2657,Z7769,Z2657,Z2657⟩,Z3886⟩,⟨⟨Z971,Z5455,Z971,Z971⟩,⟨(R u110 Z1968 110),Z6786,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2878,(R (R Z4847 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1000,Z5491,Z1000,Z1000⟩,⟨Z2054,Z6848,Z2054,Z2054⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z306 7),Z5062,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u72 72) u87 87),(R Z5619 u114 114),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2252,Z6990,Z2252,Z2252⟩,Z3445⟩,⟨⟨(R u28 Z562 28),(R Z5159 u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1579 u15 15),Z5735,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2463,Z7463,Z2463,Z2463⟩,Z3719⟩,⟨⟨Z803,(R Z5286 u114 114),Z803,Z803⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5845 u124 124),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2678,Z7813,Z2678,Z2678⟩,Z4759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4910,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1056 117),(R Z5515 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2125 121),Z6870,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z398 1),(R Z5096 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5652 u124 124),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2290 u100 100),Z7069,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3506⟩,⟨⟨(R Z595 u92 92),Z5209,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1623 28),(R Z5762 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7562,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3793⟩,⟨⟨(R Z885 u26 26),(R Z5419 u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1831,Z6717,Z1831,Z1831⟩,(R (R Z2717 u100 100) u124 124),Z4799⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4966,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),Z5550,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,Z6892,Z2198,Z2198⟩,Z3257⟩,⟨⟨(R u90 Z478 90),Z5120,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R Z1392 u92 92),(R Z5672 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7265,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3595⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5238,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5793,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z7639,Z2642,Z2642⟩,Z3859⟩,⟨⟨Z942,(R Z5441 u124 124),Z942,Z942⟩,⟨Z1924,Z6756,Z1924,Z1924⟩,Z2825,Z4833⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5019 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R Z5595 u100 100),Z1193,Z1193⟩,⟨Z2236,Z6924,Z2236,Z2236⟩,Z3359⟩,⟨⟨Z529,Z5138,Z529,Z529⟩,⟨Z1461,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1461,Z1461⟩,⟨Z2418,Z7305,Z2418,Z2418⟩,Z3649⟩,⟨⟨(R u79 Z754 79),Z5258,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1760 u100 100),Z5818,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2661,Z7777,Z2661,Z2661⟩,(R Z4447 u114 114)⟩,⟨⟨Z976,(R Z5462 u124 124),Z976,Z976⟩,⟨(R u7 Z1986 7),Z6791,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2897,(R Z4853 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4888,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1008,(R (R Z5497 u114 114) u124 124),Z1008,Z1008⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6854,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z335 7),Z5066,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5629,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2256,Z7012,Z2256,Z2256⟩,Z3454⟩,⟨⟨(R u28 Z566 28),(R Z5170 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u79 Z1585 79),(R (R Z5741 u114 114) u124 124),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7481,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u1 Z817 1),(R Z5292 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z5852 u124 124),Z1819,Z1819⟩,⟨Z2682,Z7828,Z2682,Z2682⟩,(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4925 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5523 u100 100),Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),Z6876,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z422 65),Z5101,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1347 28),(R Z5656 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7158,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3545⟩,⟨⟨Z599,Z5219,Z599,Z599⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5772 u124 124),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7601,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3818⟩,⟨⟨(R u90 Z895 90),Z5424,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1835,Z6724,Z1835,Z1835⟩,(R u117 Z2764 117),(R Z4807 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z4989 u124 124),Z141,Z141⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5575 u114 114) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2217,Z6896,Z2217,Z2217⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u90 Z485 90),(R Z5125 u124 124),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u28 Z1402 28),(R Z5679 u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7270,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3610⟩,⟨⟨(R u110 Z696 110),Z5244,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1704 65),Z5797,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,Z7707,Z2646,Z2646⟩,Z3866⟩,⟨⟨Z952,(R Z5445 u100 100),Z952,Z952⟩,⟨Z1931,Z6761,Z1931,Z1931⟩,(R Z2848 u53 53),(R Z4838 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5036 u114 114),Z247,Z247⟩,⟨Z1203,Z5599,Z1203,Z1203⟩,⟨Z2240,Z6934,Z2240,Z2240⟩,Z3382⟩,⟨⟨(R Z543 u67 67),(R Z5142 u114 114),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5701 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2430,Z7375,Z2430,Z2430⟩,Z3665⟩,⟨⟨Z774,(R Z5266 u124 124),Z774,Z774⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5825 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2665,Z7788,Z2665,Z2665⟩,Z4738⟩,⟨⟨Z980,(R Z5467 u114 114),Z980,Z980⟩,⟨(R u7 Z1995 7),Z6804,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2923,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4893 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1017 u92 92),Z5502,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2086 57),Z6859,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z339 7),Z5088,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z5638 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2260,Z7032,Z2260,Z2260⟩,Z3471⟩,⟨⟨Z579,(R Z5178 u114 114),Z579,Z579⟩,⟨Z1592,Z5751,Z1592,Z1592⟩,⟨Z2489,Z7486,Z2489,Z2489⟩,Z3756⟩,⟨⟨(R u65 Z845 65),(R Z5298 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R (R Z5860 u114 114) u124 124),Z1823,Z1823⟩,⟨Z2686,Z7844,Z2686,Z2686⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4952,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u54 Z1083 54),(R (R Z5530 u100 100) u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u110 Z2173 110),Z6881,(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u28 Z3091 28)⟩,⟨⟨Z436,Z5108,Z436,Z436⟩,⟨Z1381,(R (R Z5661 u100 100) u124 124),Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u61 61),Z7198,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u79 Z641 79),(R Z5223 u100 100),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1659,(R (R Z5777 u114 114) u124 124),Z1659,Z1659⟩,⟨(R u54 Z2579 54),Z7610,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3824⟩,⟨⟨(R Z913 u114 114),Z5432,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1843,Z6731,Z1843,Z1843⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4813⟩⟩,⟨⟨⟨Z164,(R Z4995 u100 100),Z164,Z164⟩,⟨(R u7 Z1139 7),(R Z5586 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2223,Z6900,Z2223,Z2223⟩,Z3322⟩,⟨⟨(R Z514 u15 15),(R Z5129 u100 100),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u28 Z1412 28),(R (R Z5685 u100 100) u124 124),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7285,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3619⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5248 u100 100),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1724,(R (R Z5805 u114 114) u124 124),Z1724,Z1724⟩,⟨Z2651,Z7727,Z2651,Z2651⟩,Z3881⟩,⟨⟨(R Z967 u67 67),(R Z5451 u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1951,Z6775,Z1951,Z1951⟩,(R u117 Z2853 117),(R Z4842 u100 100)⟩⟩,⟨⟨⟨Z292,(R (R Z5045 u114 114) u124 124),Z292,Z292⟩,⟨Z1207,Z5607,Z1207,Z1207⟩,⟨Z2244,Z6955,Z2244,Z2244⟩,Z3388⟩,⟨⟨Z551,Z5147,Z551,Z551⟩,⟨Z1553,(R Z5711 u114 114),Z1553,Z1553⟩,⟨Z2439,Z7419,Z2439,Z2439⟩,Z3696⟩,⟨⟨(R Z780 u15 15),(R Z5271 u114 114),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1779,Z5831,Z1779,Z1779⟩,⟨Z2669,Z7794,Z2669,Z2669⟩,(R Z4749 u124 124)⟩,⟨⟨(R u28 Z985 28),Z5474,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2035,Z6813,Z2035,Z2035⟩,(R Z2929 u128 128),Z4868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z990 28),Z5485,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2050,Z6834,Z2050,Z2050⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z298 u69 69),Z5059,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5616,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2249,Z6978,Z2249,Z2249⟩,Z3427⟩,⟨⟨(R u28 Z556 28),Z5156,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1568,(R Z5726 u114 114),Z1568,Z1568⟩,⟨Z2454,Z7458,Z2454,Z2454⟩,Z3715⟩,⟨⟨(R u79 Z794 79),Z5277,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1791,(R Z5840 u114 114),Z1791,Z1791⟩,⟨Z2675,Z7808,Z2675,Z2675⟩,(R Z4756 u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4906,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,Z5510,Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z6866,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z344 7),Z5093,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1322 90),Z5646,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2272,Z7059,Z2272,Z2272⟩,Z3501⟩,⟨⟨Z590,(R Z5190 u124 124),Z590,Z590⟩,⟨(R u28 Z1611 28),Z5758,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2505 u128 128),Z7520,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3762⟩,⟨⟨(R u65 Z854 65),(R Z5310 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z6713,Z1828,Z1828⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),Z4781⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4963,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5544,Z1105,Z1105⟩,⟨Z2189,Z6888,Z2189,Z2189⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u90 Z469 90),Z5117,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1389 u92 92),(R Z5669 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u110 Z2330 110),Z7244,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3589⟩,⟨⟨Z657,(R Z5235 u100 100),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5788 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z7627,Z2623,Z2623⟩,Z3841⟩,⟨⟨Z938,(R Z5437 u114 114),Z938,Z938⟩,⟨(R u117 Z1905 117),Z6749,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u62 (R u54 Z2789 54) 62),Z4827⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5010 u124 124),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5591 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,Z6919,Z2232,Z2232⟩,Z3353⟩,⟨⟨Z522,(R Z5135 u100 100),Z522,Z522⟩,⟨(R u28 Z1419 28),(R Z5692 u100 100),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2404,Z7299,Z2404,Z2404⟩,Z3644⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5253 u100 100),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1736,Z5815,Z1736,Z1736⟩,⟨Z2658,Z7771,Z2658,Z2658⟩,Z3999⟩,⟨⟨(R u28 Z972 28),(R Z5458 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1973 u118 118),Z6788,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2884,(R Z4848 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4883 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1002,(R Z5492 u124 124),Z1002,Z1002⟩,⟨Z2055,Z6849,Z2055,Z2055⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z309 7),Z5063,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1234 u72 72),(R Z5623 u124 124),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2253,Z7005,Z2253,Z2253⟩,Z3446⟩,⟨⟨(R u28 Z563 28),Z5160,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1580,(R Z5736 u124 124),Z1580,Z1580⟩,⟨Z2472,Z7464,Z2472,Z2472⟩,Z3732⟩,⟨⟨(R Z810 u72 72),Z5289,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5846,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2679,Z7823,Z2679,Z2679⟩,Z4761⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4914,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1058 117),(R Z5519 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2126 121),Z6872,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z415 65),Z5097,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z5653 u100 100),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨(R Z2291 u124 124),Z7073,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3517⟩,⟨⟨(R Z596 u92 92),(R Z5210 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5766 u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z7584,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3795⟩,⟨⟨Z887,Z5420,Z887,Z887⟩,⟨Z1832,Z6719,Z1832,Z1832⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),Z4800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5570 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2207,Z6893,Z2207,Z2207⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u90 Z480 90),(R Z5121 u114 114),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u28 Z1399 28),(R Z5673 u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7266,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3596⟩,⟨⟨(R u110 Z685 110),Z5240,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u65 Z1700 65),(R Z5794 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,Z7641,Z2643,Z2643⟩,Z3860⟩,⟨⟨Z943,Z5442,Z943,Z943⟩,⟨Z1925,Z6757,Z1925,Z1925⟩,Z2833,Z4835⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5023 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,(R (R Z5596 u100 100) u124 124),Z1195,Z1195⟩,⟨Z2237,Z6925,Z2237,Z2237⟩,Z3373⟩,⟨⟨(R u79 Z531 79),Z5139,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5697 u100 100) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2423 u15 15),Z7366,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3651⟩,⟨⟨Z758,Z5261,Z758,Z758⟩,⟨(R (R Z1761 u100 100) u114 114),Z5820,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2662,Z7778,Z2662,Z2662⟩,Z4457⟩,⟨⟨Z977,Z5463,Z977,Z977⟩,⟨(R u7 Z1990 7),Z6793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2910,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4889 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1009,(R Z5498 u114 114),Z1009,Z1009⟩,⟨(R (R Z2080 u72 72) u103 103),Z6856,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z336 7),(R Z5067 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5630 u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2257,Z7014,Z2257,Z2257⟩,Z3458⟩,⟨⟨Z574,(R Z5172 u114 114),Z574,Z574⟩,⟨Z1586,(R Z5742 u114 114),Z1586,Z1586⟩,⟨(R u110 Z2482 110),Z7483,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3739⟩,⟨⟨(R u1 Z823 1),Z5295,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z5854 u114 114),Z1820,Z1820⟩,⟨Z2683,Z7837,Z2683,Z2683⟩,Z4767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4931 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5525 u100 100),Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),Z6878,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z424 65),Z5102,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1349 28),(R (R Z5657 u100 100) u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2295,Z7165,Z2295,Z2295⟩,Z3546⟩,⟨⟨Z609,(R Z5220 u124 124),Z609,Z609⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5773,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u54 Z2566 54),Z7605,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3821⟩,⟨⟨(R u90 Z901 90),(R Z5425 u114 114),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1836,Z6725,Z1836,Z1836⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4810⟩⟩,⟨⟨⟨Z160,Z4990,Z160,Z160⟩,⟨(R u7 Z1132 7),(R Z5576 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2219,Z6897,Z2219,Z2219⟩,(R Z3263 u125 125)⟩,⟨⟨(R u90 Z486 90),Z5126,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u28 Z1403 28),(R Z5680 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7273,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3611⟩,⟨⟨(R Z699 u94 94),(R Z5245 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,Z5799,Z1706,Z1706⟩,⟨Z2647,Z7708,Z2647,Z2647⟩,Z3868⟩,⟨⟨Z958,(R Z5446 u100 100),Z958,Z958⟩,⟨(R u54 Z1936 54),Z6762,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z2850,(R Z4839 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5040 u124 124),Z267,Z267⟩,⟨Z1204,(R Z5602 u114 114),Z1204,Z1204⟩,⟨Z2241,Z6937,Z2241,Z2241⟩,Z3384⟩,⟨⟨Z546,Z5143,Z546,Z546⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5705 u100 100) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2433,Z7390,Z2433,Z2433⟩,Z3668⟩,⟨⟨Z776,Z5267,Z776,Z776⟩,⟨Z1765,(R (R Z5826 u114 114) u124 124),Z1765,Z1765⟩,⟨Z2666,Z7789,Z2666,Z2666⟩,(R Z4739 u100 100)⟩,⟨⟨(R u28 Z981 28),Z5470,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1996 7),Z6807,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2925 u118 118) u128 128),(R Z4862 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4896 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1018 u92 92),(R Z5506 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2089 57),Z6860,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z340 7),Z5089,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5640 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,Z7034,Z2261,Z2261⟩,Z3472⟩,⟨⟨Z581,(R Z5180 u114 114),Z581,Z581⟩,⟨(R u79 Z1595 79),(R Z5752 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u110 Z2491 110),Z7499,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3757⟩,⟨⟨(R u65 Z847 65),(R Z5300 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R (R Z5862 u114 114) u124 124),Z1824,Z1824⟩,⟨Z2689,Z7845,Z2689,Z2689⟩,Z4775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4953,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z5531 u100 100),Z1088,Z1088⟩,⟨(R u110 Z2175 110),Z6884,(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z440,(R Z5109 u114 114),Z440,Z440⟩,⟨Z1384,(R Z5662 u100 100),Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),Z7199,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3581⟩,⟨⟨(R Z650 u69 69),(R Z5229 u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1663 1),(R Z5778 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),Z7613,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3833⟩,⟨⟨Z917,Z5433,Z917,Z917⟩,⟨Z1871,Z6732,Z1871,Z1871⟩,(R (R u117 Z2771 117) u125 125),(R Z4814 u100 100)⟩⟩,⟨⟨⟨Z165,(R (R Z4996 u100 100) u114 114),Z165,Z165⟩,⟨(R u7 Z1141 7),(R Z5587 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2224,Z6909,Z2224,Z2224⟩,Z3326⟩,⟨⟨(R Z515 u15 15),(R Z5130 u100 100),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u28 Z1413 28),(R Z5686 u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u110 Z2396 110),Z7287,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3620⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5249 u100 100),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1726,(R Z5806 u114 114),Z1726,Z1726⟩,⟨Z2652,Z7728,Z2652,Z2652⟩,Z3882⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R (R Z5452 u100 100) u124 124),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u110 Z1952 110),Z6777,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2856,(R (R Z4843 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5049 u124 124),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1219,Z5608,Z1219,Z1219⟩,⟨Z2245,Z6957,Z2245,Z2245⟩,Z3390⟩,⟨⟨(R u28 Z552 28),Z5148,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1554,(R Z5715 u124 124),Z1554,Z1554⟩,⟨(R u79 Z2440 79),Z7440,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3707⟩,⟨⟨(R Z783 u15 15),Z5272,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1787,(R Z5835 u124 124),Z1787,Z1787⟩,⟨Z2670,Z7798,Z2670,Z2670⟩,Z4751⟩,⟨⟨Z986,(R Z5475 u114 114),Z986,Z986⟩,⟨Z2041,Z6814,Z2041,Z2041⟩,(R (R Z2930 u118 118) u128 128),Z4869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z997,(R Z5486 u124 124),Z997,Z997⟩,⟨Z2052,Z6835,Z2052,Z2052⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z302 7),Z5060,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5617,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2250,Z6980,Z2250,Z2250⟩,Z3428⟩,⟨⟨(R u28 Z558 28),Z5157,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1574 u15 15),(R Z5730 u124 124),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2459,Z7459,Z2459,Z2459⟩,Z3716⟩,⟨⟨Z796,(R Z5283 u124 124),Z796,Z796⟩,⟨Z1805,(R (R Z5841 u114 114) u124 124),Z1805,Z1805⟩,⟨Z2676,Z7810,Z2676,Z2676⟩,Z4757⟩⟩,⟨⟨⟨Z35,Z4908,Z35,Z35⟩,⟨Z1044,Z5511,Z1044,Z1044⟩,⟨(R u121 Z2121 121),Z6867,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z387,Z5094,Z387,Z387⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5650 u124 124),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2275,Z7060,Z2275,Z2275⟩,Z3503⟩,⟨⟨(R Z593 u92 92),(R Z5192 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1612 28),(R Z5759 u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2507,Z7535,Z2507,Z2507⟩,Z3763⟩,⟨⟨(R u65 Z856 65),(R Z5312 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z6715,Z1829,Z1829⟩,(R (R Z2714 u114 114) u124 124),(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4964 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5545 u114 114),Z1108,Z1108⟩,⟨Z2194,Z6889,Z2194,Z2194⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u90 Z472 90),Z5118,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1390 u92 92),(R (R Z5670 u100 100) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2347 u125 125),Z7258,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3591⟩,⟨⟨Z663,Z5236,Z663,Z663⟩,⟨(R u65 Z1694 65),(R Z5790 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7628,Z2632,Z2632⟩,Z3854⟩,⟨⟨Z940,Z5438,Z940,Z940⟩,⟨(R u117 Z1914 117),Z6752,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u62 (R u54 Z2790 54) 62),Z4829⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z5015 u114 114),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u7 Z1149 7),(R (R Z5592 u100 100) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z6920,Z2233,Z2233⟩,Z3355⟩,⟨⟨(R u79 Z525 79),(R (R Z5136 u100 100) u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1447,(R (R Z5693 u100 100) u114 114),Z1447,Z1447⟩,⟨Z2407,Z7300,Z2407,Z2407⟩,Z3645⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5255 u100 100),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1743,(R Z5816 u124 124),Z1743,Z1743⟩,⟨Z2659,Z7772,Z2659,Z2659⟩,(R Z4323 u100 100)⟩,⟨⟨Z973,Z5459,Z973,Z973⟩,⟨(R u7 Z1981 7),Z6789,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2885,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1003,(R Z5494 u114 114),Z1003,Z1003⟩,⟨(R (R Z2077 u100 100) u103 103),Z6851,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z316 7),Z5064,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,Z5624,Z1235,Z1235⟩,⟨Z2254,Z7007,Z2254,Z2254⟩,Z3451⟩,⟨⟨Z564,(R Z5163 u124 124),Z564,Z564⟩,⟨(R u79 Z1582 79),(R Z5738 u114 114),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7466,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z811,(R Z5290 u124 124),Z811,Z811⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5850 u124 124),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2680,Z7825,Z2680,Z2680⟩,(R Z4762 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4915 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1067 117),(R Z5521 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2128 121),Z6874,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z418 65),Z5099,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5654 u100 100),Z1341,Z1341⟩,⟨(R (R Z2292 u100 100) u124 124),Z7074,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3519⟩,⟨⟨(R Z597 u92 92),Z5211,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1640,(R Z5768 u114 114),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z7586,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3799⟩,⟨⟨(R Z888 u26 26),Z5421,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1833,Z6720,Z1833,Z1833⟩,(R u117 Z2758 117),(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4979 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5572 u114 114),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2210,Z6894,Z2210,Z2210⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u90 Z482 90),Z5122,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u28 Z1400 28),(R (R Z5674 u100 100) u114 114),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7267,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3606⟩,⟨⟨Z689,(R Z5241 u114 114),Z689,Z689⟩,⟨(R u65 Z1701 65),Z5795,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2644,Z7683,Z2644,Z2644⟩,Z3861⟩,⟨⟨Z945,(R Z5443 u100 100),Z945,Z945⟩,⟨Z1928,Z6759,Z1928,Z1928⟩,Z2842,(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5027 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R Z5597 u100 100),Z1197,Z1197⟩,⟨Z2238,Z6926,Z2238,Z2238⟩,Z3375⟩,⟨⟨Z535,Z5140,Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5699 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2425 u15 15),Z7368,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3658⟩,⟨⟨Z770,(R Z5262 u114 114),Z770,Z770⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5821 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2663,Z7783,Z2663,Z2663⟩,Z4733⟩,⟨⟨(R u28 Z978 28),Z5464,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1992 7),Z6794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2911,(R Z4857 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4891 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1012,Z5500,Z1012,Z1012⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6857,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3018⟩,⟨⟨(R u7 Z337 7),(R Z5071 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5632 u114 114),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2258,Z7029,Z2258,Z2258⟩,Z3469⟩,⟨⟨Z576,Z5175,Z576,Z576⟩,⟨(R u79 Z1589 79),(R Z5745 u124 124),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2485,Z7484,Z2485,Z2485⟩,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z5296 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R (R Z5855 u114 114) u124 124),Z1821,Z1821⟩,⟨Z2684,Z7838,Z2684,Z2684⟩,Z4771⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4934,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R (R Z5526 u100 100) u114 114),Z1079,Z1079⟩,⟨(R (R Z2162 u46 46) u58 58),Z6879,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z427 65),(R Z5103 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5658 u100 100),Z1358,Z1358⟩,⟨Z2308,Z7168,Z2308,Z2308⟩,Z3547⟩,⟨⟨(R Z621 u15 15),Z5221,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5774 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u54 Z2572 54),Z7607,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3822⟩,⟨⟨(R u90 Z904 90),(R Z5429 u124 124),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1837,Z6726,Z1837,Z1837⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4811 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z4991 u100 100),Z162,Z162⟩,⟨(R u7 Z1135 7),(R Z5579 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2220,Z6898,Z2220,Z2220⟩,Z3318⟩,⟨⟨Z488,(R Z5127 u100 100),Z488,Z488⟩,⟨(R u28 Z1404 28),(R (R Z5681 u100 100) u114 114),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7278,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3613⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5246,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1712,(R Z5800 u124 124),Z1712,Z1712⟩,⟨Z2648,Z7714,Z2648,Z2648⟩,Z3875⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5447 u100 100),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1937,Z6764,Z1937,Z1937⟩,(R Z2851 u53 53),(R Z4840 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z5042 u114 114),Z268,Z268⟩,⟨Z1205,Z5605,Z1205,Z1205⟩,⟨Z2242,Z6938,Z2242,Z2242⟩,Z3385⟩,⟨⟨Z547,Z5145,Z547,Z547⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5706 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u79 Z2434 79),Z7392,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3689⟩,⟨⟨Z777,Z5268,Z777,Z777⟩,⟨Z1771,(R Z5827 u114 114),Z1771,Z1771⟩,⟨Z2667,Z7791,Z2667,Z2667⟩,(R Z4745 u114 114)⟩,⟨⟨Z982,(R Z5471 u124 124),Z982,Z982⟩,⟨(R u7 Z1997 7),Z6810,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2926 u118 118) u128 128),Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4901 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1020 u92 92),Z5507,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2095 57),Z6861,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z341 7),(R Z5090 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5641 u114 114) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z7038,Z2262,Z2262⟩,Z3489⟩,⟨⟨Z583,(R (R Z5181 u114 114) u124 124),Z583,Z583⟩,⟨(R u79 Z1598 79),Z5753,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u110 Z2493 110),Z7508,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3758⟩,⟨⟨(R u65 Z849 65),(R (R Z5301 u114 114) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z5866 u124 124),Z1825,Z1825⟩,⟨Z2690,Z7849,Z2690,Z2690⟩,Z4776⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4954 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 Z1092 54),Z5539,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2177,Z6885,Z2177,Z2177⟩,Z3211⟩,⟨⟨Z453,(R Z5113 u124 124),Z453,Z453⟩,⟨Z1385,(R Z5663 u100 100),Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),Z7200,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3583⟩,⟨⟨Z652,Z5232,Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5781 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7614,Z2613,Z2613⟩,Z3835⟩,⟨⟨Z924,Z5434,Z924,Z924⟩,⟨(R Z1894 u53 53),Z6733,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 (R u54 Z2783 54) 62),(R Z4820 u114 114)⟩⟩,⟨⟨⟨Z166,(R Z4999 u100 100),Z166,Z166⟩,⟨(R u7 Z1143 7),(R Z5588 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2225,Z6911,Z2225,Z2225⟩,Z3328⟩,⟨⟨Z517,(R Z5131 u100 100),Z517,Z517⟩,⟨(R u28 Z1414 28),(R (R Z5687 u100 100) u114 114),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2401,Z7288,Z2401,Z2401⟩,Z3633⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5250 u100 100),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1729,(R Z5809 u124 124),Z1729,Z1729⟩,⟨Z2655,Z7729,Z2655,Z2655⟩,Z3883⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5453 u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1954,Z6784,Z1954,Z1954⟩,(R u117 Z2862 117),(R Z4844 u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5054 u124 124),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1221,Z5610,Z1221,Z1221⟩,⟨Z2246,Z6968,Z2246,Z2246⟩,Z3413⟩,⟨⟨Z553,Z5150,Z553,Z553⟩,⟨Z1557,Z5717,Z1557,Z1557⟩,⟨(R u79 Z2443 79),Z7442,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3708⟩,⟨⟨(R u79 Z787 79),Z5274,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1788,Z5836,Z1788,Z1788⟩,⟨Z2671,Z7799,Z2671,Z2671⟩,Z4753⟩,⟨⟨(R u28 Z987 28),Z5476,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2042,Z6816,Z2042,Z2042⟩,(R u57 Z2940 57),(R Z4870 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4881 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z999,(R Z5488 u114 114),Z999,Z999⟩,⟨Z2053,Z6837,Z2053,Z2053⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z305 7),(R Z5061 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5618,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2251,Z6988,Z2251,Z2251⟩,Z3430⟩,⟨⟨(R u28 Z560 28),Z5158,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1578 u15 15),(R Z5732 u114 114),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2461,Z7461,Z2461,Z2461⟩,Z3718⟩,⟨⟨Z800,Z5284,Z800,Z800⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5842 u114 114),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2677,Z7812,Z2677,Z2677⟩,Z4758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4909 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u53 53),Z5514,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2123 121),Z6869,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z389 1),Z5095,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z5651,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7061,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3505⟩,⟨⟨Z594,Z5208,Z594,Z594⟩,⟨Z1614,Z5761,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z7537,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z864,Z5418,Z864,Z864⟩,⟨Z1830,Z6716,Z1830,Z1830⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),Z4783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4965,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5549 u124 124),Z1114,Z1114⟩,⟨Z2196,Z6890,Z2196,Z2196⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u90 Z476 90),Z5119,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1391 u92 92),(R Z5671 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7261,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3593⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5237,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5791,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,Z7630,Z2640,Z2640⟩,Z3858⟩,⟨⟨Z941,Z5440,Z941,Z941⟩,⟨(R (R Z1919 u69 69) u103 103),Z6755,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4832 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),Z5018,(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨Z1182,(R Z5593 u100 100),Z1182,Z1182⟩,⟨Z2235,Z6923,Z2235,Z2235⟩,Z3357⟩,⟨⟨(R u79 Z526 79),(R Z5137 u100 100),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1459,(R (R Z5695 u100 100) u114 114),Z1459,Z1459⟩,⟨Z2413,Z7302,Z2413,Z2413⟩,Z3647⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5256 u100 100) u124 124),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5817 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2660,Z7774,Z2660,Z2660⟩,(R Z4445 u114 114)⟩,⟨⟨(R u28 Z975 28),Z5461,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1984 7),Z6790,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2888,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4887 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,(R Z5496 u114 114),Z1006,Z1006⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6852,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5065,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1248 57),(R Z5626 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,Z7011,Z2255,Z2255⟩,Z3452⟩,⟨⟨(R u28 Z565 28),Z5164,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1583,(R Z5740 u114 114),Z1583,Z1583⟩,⟨(R (R Z2477 u46 46) u64 64),Z7470,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u1 Z814 1),Z5291,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5851,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2681,Z7827,Z2681,Z2681⟩,Z4765⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4919 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5522 u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2131,Z6875,Z2131,Z2131⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z421 65),(R Z5100 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1346 28),(R Z5655 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7075,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3521⟩,⟨⟨(R Z598 u92 92),(R Z5216 u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5771,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7598,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3800⟩,⟨⟨(R u90 Z892 90),Z5422,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1834,Z6723,Z1834,Z1834⟩,(R u117 Z2761 117),Z4802⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4985 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5574 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2212,Z6895,Z2212,Z2212⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u90 Z483 90),Z5124,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u28 Z1401 28),(R (R Z5678 u100 100) u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7268,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3609⟩,⟨⟨(R u110 Z691 110),Z5242,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u65 Z1703 65),(R Z5796 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,Z7701,Z2645,Z2645⟩,Z3863⟩,⟨⟨Z947,(R Z5444 u100 100),Z947,Z947⟩,⟨(R u54 Z1930 54),Z6760,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R Z2846 u53 53),Z4837⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5034 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,Z5598,Z1200,Z1200⟩,⟨Z2239,Z6933,Z2239,Z2239⟩,Z3376⟩,⟨⟨(R u79 Z538 79),Z5141,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5700 u100 100) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u15 15),Z7373,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3663⟩,⟨⟨Z771,Z5265,Z771,Z771⟩,⟨(R Z1763 u114 114),(R Z5823 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2664,Z7787,Z2664,Z2664⟩,Z4736⟩,⟨⟨(R u28 Z979 28),Z5466,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1993 7),Z6795,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2914,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4892 u114 114) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,(R Z5501 u124 124),Z1015,Z1015⟩,⟨Z2083,Z6858,Z2083,Z2083⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z338 7),Z5072,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5636 u124 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2259,Z7031,Z2259,Z2259⟩,Z3470⟩,⟨⟨Z577,(R Z5176 u124 124),Z577,Z577⟩,⟨(R u79 Z1591 79),(R Z5750 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2487,Z7485,Z2487,Z2487⟩,Z3754⟩,⟨⟨(R u65 Z843 65),Z5297,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z5856 u114 114),Z1822,Z1822⟩,⟨Z2685,Z7843,Z2685,Z2685⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4935 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5529 u100 100),Z1082,Z1082⟩,⟨(R u110 Z2167 110),Z6880,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R Z3069 u124 124)⟩,⟨⟨(R u65 Z430 65),Z5104,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z5660 u100 100),Z1378,Z1378⟩,⟨Z2310,Z7193,Z2310,Z2310⟩,Z3548⟩,⟨⟨(R u79 Z628 79),Z5222,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5776 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2576,Z7608,Z2576,Z2576⟩,Z3823⟩,⟨⟨(R u90 Z907 90),(R Z5431 u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1838,Z6727,Z1838,Z1838⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4812⟩⟩,⟨⟨⟨Z163,(R Z4994 u100 100),Z163,Z163⟩,⟨(R u7 Z1137 7),(R Z5584 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2221,Z6899,Z2221,Z2221⟩,Z3321⟩,⟨⟨Z493,(R Z5128 u100 100),Z493,Z493⟩,⟨(R u28 Z1411 28),(R Z5684 u100 100),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7283,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3616⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5247 u100 100),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1723,(R Z5802 u114 114),Z1723,Z1723⟩,⟨Z2649,Z7723,Z2649,Z2649⟩,Z3880⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5448 u100 100) u114 114),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u54 Z1943 54),Z6767,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u117 Z2852 117),(R Z4841 u100 100)⟩⟩,⟨⟨⟨Z269,(R Z5044 u114 114),Z269,Z269⟩,⟨Z1206,(R Z5606 u124 124),Z1206,Z1206⟩,⟨Z2243,Z6939,Z2243,Z2243⟩,Z3386⟩,⟨⟨(R u28 Z549 28),(R Z5146 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1499 u125 125),(R (R Z5707 u100 100) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u79 Z2437 79),Z7393,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3691⟩,⟨⟨(R Z779 u15 15),Z5270,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1773,(R Z5830 u124 124),Z1773,Z1773⟩,⟨Z2668,Z7792,Z2668,Z2668⟩,Z4748⟩,⟨⟨(R u28 Z984 28),Z5472,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,Z6811,Z2030,Z2030⟩,(R (R Z2928 u118 118) u128 128),(R Z4866 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4903 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1021 u92 92),(R Z5508 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2112 121),Z6864,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z342 7),Z5091,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5642 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,Z7049,Z2267,Z2267⟩,Z3498⟩,⟨⟨Z585,(R Z5182 u114 114),Z585,Z585⟩,⟨(R Z1601 u87 87),Z5754,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u110 Z2495 110),Z7510,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3759⟩,⟨⟨(R u65 Z851 65),(R Z5302 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R Z5868 u124 124),Z1826,Z1826⟩,⟨Z2691,Z7851,Z2691,Z2691⟩,Z4777⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4955,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1095 54),(R Z5540 u124 124),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u110 Z2180 110),Z6886,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3231⟩,⟨⟨Z458,(R Z5115 u100 100),Z458,Z458⟩,⟨Z1387,(R Z5665 u100 100),Z1387,Z1387⟩,⟨(R u110 Z2323 110),Z7223,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3585⟩,⟨⟨Z653,(R Z5233 u124 124),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5786 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z7623,Z2619,Z2619⟩,Z3837⟩,⟨⟨Z926,Z5435,Z926,Z926⟩,⟨(R Z1897 u53 53),Z6744,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u54 Z2786 54) 62),Z4825⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R (R Z5000 u100 100) u124 124),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u7 Z1145 7),(R Z5589 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,Z6912,Z2226,Z2226⟩,Z3337⟩,⟨⟨(R Z518 u15 15),(R (R Z5132 u100 100) u114 114),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u28 (R Z1415 u26 26) 28),(R Z5690 u100 100),(R u28 (R Z1415 u26 26) 28),(R u28 (R Z1415 u26 26) 28)⟩,⟨Z2402,Z7294,Z2402,Z2402⟩,Z3635⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5251 u100 100),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1732,Z5810,Z1732,Z1732⟩,⟨Z2656,Z7730,Z2656,Z2656⟩,Z3885⟩,⟨⟨Z970,Z5454,Z970,Z970⟩,⟨(R u110 Z1965 110),Z6785,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R (R Z2876 u87 87) u103 103),(R Z4846 u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5056 u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1223,(R Z5611 u114 114),Z1223,Z1223⟩,⟨Z2247,Z6974,Z2247,Z2247⟩,Z3422⟩,⟨⟨(R u28 Z554 28),(R Z5151 u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1560,(R Z5719 u114 114),Z1560,Z1560⟩,⟨(R u79 Z2446 79),Z7456,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3710⟩,⟨⟨(R u79 Z790 79),(R Z5275 u124 124),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1789,(R Z5837 u124 124),Z1789,Z1789⟩,⟨Z2672,Z7801,Z2672,Z2672⟩,Z4754⟩,⟨⟨(R u28 Z988 28),Z5478,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2044,Z6818,Z2044,Z2044⟩,(R u57 Z2941 57),Z4873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26485 ok26485)
