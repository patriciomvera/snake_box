import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s33907 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 8191246182614638837816) (lf 90117)) (node (lf 12148056197) (lf 8265123215508996046876) (lf 12148056197) (lf 12148056197)) (node (lf 118210990497987) (lf 9150566962934502342742) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307497435301) (lf 765688908372852748) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112710479093893) (lf 94568200896523) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 7896107282434980642868) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301387) (lf 1103469879702585366) (lf 121510062301387) (lf 121510062301387)) (node (lf 110621361578709332299202606) (lf 891794097059708948) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1252030384766599174) (lf 1116978479696379932) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 93696104730989123407855638) (lf 954865381221597242) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698602707) (lf 1103503967650562116) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 936833390794637338) (lf 2007277) (lf 2007277))) (node (node (lf 121506840682645) (lf 1008922874964869204) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819316918) (lf 918844283602698312) (lf 12819316918) (lf 12819316918)) (node (lf 999920078253867162) (lf 8191210127429340741640) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522845) (lf 6789194543922755797030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3490133) (lf 891817185730150462) (lf 1597587)) (node (lf 15503515811) (lf 837764097147093036) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 1117012562812010586) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 882782498684698636) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957261) (lf 98960341893131) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 1026919679543509044) (lf 7449600047) (lf 7449600047)) (node (lf 8117504253868195217548) (lf 1103503964831989786) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 747680007421476886) (lf 974899) (lf 974899))) (node (node (lf 88520954929301) (lf 1026919681288339508) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953558581) (lf 1035930177333149754) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098995421161226388) (lf 5460866824533992112136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 991297) (lf 792721501253402656) (lf 991297) (lf 991297))) (node (node (lf 1564827) (lf 1026943870544150624) (lf 1564827) (lf 1564827)) (node (lf 15235326147) (lf 1008916276150272072) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034775) (lf 74773770731528) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 882796793409601574) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 891820485338775620) (lf 11074084997)) (node (lf 101166211170440) (lf 981879285223211052) (lf 101166211170440) (lf 101166211170440)) (node (lf 99135754491495030974873608) (lf 1117024657439916144) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 66528037642341) (lf 7305604288900155785236) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013723795) (lf 126450682822667) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 963870381587300406) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 134701181108260) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 909809594007109654) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 102264782454842) (lf 1269787) (lf 1269787)) (node (lf 1116994424628740248) (lf 963886874261880896) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1108003719927611542) (lf 7305586267904576503816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 891800694129475616) (lf 3326217) (lf 3326217))) (node (node (lf 123705863938201) (lf 7822194192156302082076) (lf 123705863938201) (lf 123705863938201)) (node (lf 97926681115943860034904068) (lf 8265105227498765598796) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018337) (lf 8191020978444014092300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 855777393594843178) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1188989884648439812) (lf 3162479) (lf 8781650087062056714310) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 9150404814656219037748) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175202411205714526218) (lf 1103483073171226636) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248810) (lf 792714904183635988) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 99516339658901) (lf 1080989262411497483) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995733) (lf 9150539923744552026166) (lf 103915996995733) (lf 103915996995733)) (node (lf 123159329734856) (lf 1103503966308384816) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712130743) (lf 7010510430214329516058) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 963880281621315656) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 1117015860944044096) (lf 12685107373) (lf 12685107373)) (node (lf 12691900403601495457864) (lf 7010555456314998652936) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277077) (lf 792723701350400036) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1116978477548437532) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 8412697198885266473044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876195) (lf 6789122472035066576908) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 8191246178216592326704) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 936849883469054008) (lf 155655)) (node (lf 125906229502117) (lf 9150593952646429409308) (lf 125906229502117) (lf 125906229502117)) (node (lf 117661167575234) (lf 1008923972731666518) (lf 117661167575234) (lf 117661167575234)) (node (lf 9003074083391570215076) (lf 792710506137124876) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112161729912964) (lf 10201071627) (lf 112161729912964) (lf 112161729912964)) (node (lf 8707709976289488486540) (lf 900818889976905780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 1103489670912180246) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 8191291198819703324692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777044238822162438) (lf 94568201060396) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 1035930175722225722) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569875) (lf 1103503967784779846) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 999883786651680794) (lf 1941693) (lf 1941693))) (node (node (lf 121506572181645) (lf 1117009266021957716) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953509409) (lf 8412670170690432434248) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101305051) (lf 882780299661443080) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 7305739406784581795878) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3227993) (lf 909831584239665214) (lf 872488965)) (node (lf 11879637157) (lf 1080958476085624876) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852101) (lf 9150666047623862812768) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846534) (lf 909804096448970764) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288604689) (lf 1080962874132037643) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678124) (lf 1080962875072053300) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854109071898083468) (lf 1103483074513403936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1666396739890462770) (lf 7305703369191469744150) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715631349911) (lf 837769596450062390) (lf 101715631349911) (lf 101715631349911)) (node (lf 1405158271937331252) (lf 963880277192015936) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 52232775721031) (lf 7010393326728413020168) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7231979448788838760480) (lf 3187075) (lf 3187075))) (node (node (lf 1827007) (lf 123155503890528) (lf 1827007) (lf 1827007)) (node (lf 14161633475) (lf 1026930674659786824) (lf 14161633475) (lf 14161633475)) (node (lf 52232909938767) (lf 5903624713299868942348) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 936839987864404006) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 999906875724726340) (lf 13221601413)) (node (lf 32438613270563) (lf 9150611975841031946284) (lf 32438613270563) (lf 32438613270563)) (node (lf 110514274869385) (lf 1103469878763061256) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 7010483405318030360596) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 8456241163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1080963973643763766) (lf 12550824099) (lf 12550824099)) (node (lf 44535388905489) (lf 1103496269055787046) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023543) (lf 1071939182068957206) (lf 2023543) (lf 2023543))) (node (node (lf 10404368996933625331722) (lf 112160387203136) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1414164371814629402) (lf 1080980466318344256) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48934106603593) (lf 693629115311538184) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 936836690403262496) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 9150395794262824747036) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 9150593979034708475980) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 675616915825278988) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227961) (lf 909820589123387434) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13490135177) (lf 3359091) (lf 1071967769371279434) (lf 13490135177)) (node (lf 97318390292645) (lf 837768495193604148) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 134699570364428) (lf 14698504387) (lf 14698504387)) (node (lf 1974509) (lf 7674674278363839266836) (lf 1974509) (lf 1974509))) (node (node (lf 117110136316053) (lf 136347898544139) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 9150593966940080570422) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1103490772705525816) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 8191147086930162090010) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10477894764999764770828) (lf 1080973871933161544) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12684992669) (lf 125352782102592) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 792708308187611144) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 855774095059959844) (lf 3227927) (lf 3227927))) (node (node (lf 55528894341157) (lf 8265042150715703230492) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 1008922873220038740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 7674566187574735667212) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 999895880608448560) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 1071957873766629432) (lf 286739)) (node (lf 1368103) (lf 1035913684658733084) (lf 1368103) (lf 1368103)) (node (lf 126458200121538) (lf 1080981566769725526) (lf 126458200121538) (lf 126458200121538)) (node (lf 61029942616103) (lf 828739304229896204) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647185) (lf 10201579531) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 9150539922645040398388) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 1103503964563554326) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 999880488116797460) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282175639) (lf 1116987275789402156) (lf 12282175639) (lf 12282175639)) (node (lf 135801968320663) (lf 900822188511789114) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531272257522515988) (lf 1103503968053215306) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438225983) (lf 6789149504627947126816) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8117414157133615939724) (lf 1026938372986011734) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806208975238511067168) (lf 8043744296414825070664) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101305045) (lf 891787498916200456) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 8191183122324250886182) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 999903577189843006) (lf 1409392645)) (node (lf 11879637129) (lf 9150485875051465343020) (lf 11879637129) (lf 11879637129)) (node (lf 48933166948361) (lf 9150621013826612281444) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720617126) (lf 76972793987084) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1543675923) (lf 1080966172666970123) (lf 1543675923) (lf 1543675923)) (node (lf 16107577516) (lf 7896044233139708969014) (lf 16107577516) (lf 16107577516)) (node (lf 7449747535) (lf 134700912541728) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 7305766419586253045782) (lf 2007219) (lf 2007219))) (node (node (lf 101715094446217) (lf 954863186761908278) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297269) (lf 1117002666804314176) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976631495) (lf 5682263782215928414216) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260675) (lf 855771897110446112) (lf 3260675) (lf 3260675))) (node (node (lf 1297071879269613584) (lf 125354527146084) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 46734412161093) (lf 9150666034429723279432) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913288357932668993614) (lf 6493920523659648335884) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3178801) (lf 1071947978161979430) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3359079) (lf 8191264204709729747014) (lf 73735)) (node (lf 11611234467) (lf 819754092523339828) (lf 11611234467) (lf 11611234467)) (node (lf 936859236700815496) (lf 1103496267042521096) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960203) (lf 8191075026037589147668) (lf 16040960203) (lf 16040960203))) (node (node (lf 10182981046450943836164) (lf 1008922871206674443) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339638579237) (lf 7896107283534492270646) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901283135817486237712) (lf 1103512761730449446) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147447) (lf 7010483408616565243930) (lf 8121147447) (lf 8121147447))) (node (node (lf 102814874558611) (lf 123155503644736) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 1008923970718318656) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882121) (lf 6789140484234552836104) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 999887085186564128) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 7896026204447548293148) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 9150621000632472748108) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890896033) (lf 7010456379322219577356) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440955) (lf 7305739412282139934768) (lf 3440955) (lf 3440955)))) (node (node (node (lf 352267) (lf 3408249) (lf 1071971067906162768) (lf 352267)) (node (lf 95119232770189) (lf 963869282075672628) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1103478675661520916) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 7231979442191768993812) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136283269) (lf 85772108038172) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 1026920779055136822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151171) (lf 134702523285560) (lf 5839151171) (lf 5839151171)) (node (lf 8120901689) (lf 7231979445490303877146) (lf 8120901689) (lf 8120901689))) (node (node (lf 1279039888305586188) (lf 963882480644571212) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956091) (lf 1117024657037197376) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558295504352788506) (lf 828737104132898824) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 8191246171619522560036) (lf 3162395) (lf 3162395))) (node (node (lf 11611185315) (lf 9150503880653881835548) (lf 11611185315) (lf 11611185315)) (node (lf 56630687899719) (lf 9150621005030519259220) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 738667310608580620) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7231979461982978293816) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 7674728344649111994430) (lf 1204357)) (node (lf 10847144912192639614982) (lf 819749694476828716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 9150593986731289870426) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214755541699262988326) (lf 855760900920426508) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9961593105863934033926) (lf 1008900880973791243) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228243499) (lf 9150593965840568942644) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323533) (lf 1103483074110750746) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507124990128) (lf 6789140491931134230550) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14429642899) (lf 900818891721736244) (lf 14429642899) (lf 14429642899)) (node (lf 9076626847213796245654) (lf 963872583295090746) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 16442523736) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040481) (lf 7305676353091263610912) (lf 1040481) (lf 1040481))) (node (node (lf 1319063) (lf 117657945751638) (lf 1319063) (lf 1319063)) (node (lf 5033746499) (lf 8265123239698251857992) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 909801898499457032) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 855775194571587622) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 1071961172301643838) (lf 4630683653)) (node (lf 12416491657) (lf 8265105209906579554348) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 1117018060370149476) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 675621313871790100) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 117653516058635) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 6375989319) (lf 1103489671851704356) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 882787996242837526) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635278484) (lf 1035927980054724662) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416622745) (lf 1035940071326974016) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 666607517547266056) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 882793494874718240) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516209168) (lf 1117024659184746608) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97926681115943860034904130) (lf 8265096220299510841420) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14967070935) (lf 7305577262904345001996) (lf 14967070935) (lf 14967070935)) (node (lf 3309873) (lf 792726999885283370) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3228009) (lf 999907975236354118) (lf 1122313)) (node (lf 1417261) (lf 7896026217641687826484) (lf 1417261) (lf 1417261)) (node (lf 114362699776136) (lf 1103463281961631756) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040878251) (lf 747678907909849108) (lf 16040878251) (lf 16040878251))) (node (node (lf 117108257235091) (lf 1080983764853276683) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387137825643986964) (lf 7822338321638029361206) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 132505178579145) (lf 1103483075587145776) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798647) (lf 6272631660065350516762) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 136349643374656) (lf 14698111123) (lf 14698111123)) (node (lf 855787295844221082) (lf 117656200593472) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769417) (lf 747672310840082440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326223) (lf 765702102512386084) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 837755301054070812) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 8265105231896812109908) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709957996704) (lf 693631314334793740) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162431) (lf 8191210149419573297200) (lf 3162431) (lf 3162431)))) (node (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1080962874132135988) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104460) (lf 1103490770289606676) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676909) (lf 7453367392674450538516) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230218758660702340) (lf 1008892088639291420) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 9150666024534118629430) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 1103503967247908926) (lf 14430150867) (lf 14430150867)) (node (lf 136905708437688) (lf 882790196339834906) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86322065875085) (lf 1080976070956417100) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672815) (lf 8265060189303468556360) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066955) (lf 7231979435594699227144) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 936838888352776228) (lf 3293467) (lf 3293467))) (node (node (lf 125906229436579) (lf 8043744272225569259548) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 1117009264277127252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134550210374361710628) (lf 747674509863337996) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293511) (lf 8191210153817619808312) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 891813888269008952) (lf 155653)) (node (lf 15369412773) (lf 9150566931048665137180) (lf 15369412773) (lf 15369412773)) (node (lf 127007083520195) (lf 8412724221582542372950) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099008066820260036) (lf 8191120057635816423436) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552966797) (lf 100065759117323) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 8265042163909842763828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 1103478675795738646) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194343) (lf 7674755343157132083220) (lf 16175194343) (lf 16175194343))) (node (node (lf 1252047976952643590) (lf 85772108546076) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 101717107957911) (lf 963872580610555962) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 134703328591940) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 999883785980543002) (lf 2007261) (lf 2007261))) (node (node (lf 103914654638221) (lf 1026937273474383956) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356228145) (lf 7896161336625625464904) (lf 35738356228145) (lf 35738356228145)) (node (lf 999920078253801626) (lf 855758702970912776) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 792724799788285990) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3539285) (lf 8191246185913173721150) (lf 1597603)) (node (lf 15503646887) (lf 900814488306450476) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745223) (lf 9150612004428334268512) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941351) (lf 891789697939456012) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731785) (lf 900818886352863243) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 9150620987438333214772) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 134700510019610) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 8191102048734865047574) (lf 811091) (lf 811091))) (node (node (lf 84122774184073) (lf 1035926880543096884) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136309) (lf 1116994970625966138) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002017000365523092) (lf 5682227753418909384712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 925793) (lf 8191147090228696973344) (lf 925793) (lf 925793))) (node (node (lf 1826971) (lf 1035951069798908000) (lf 1826971) (lf 1826971)) (node (lf 13624729795) (lf 8486529204579442917448) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701915) (lf 999873891047030792) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 891803991590617126) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 936856480538820676) (lf 13221568645)) (node (lf 101166882275464) (lf 9150593961442522431532) (lf 101166882275464) (lf 101166882275464)) (node (lf 99135754527523827993837576) (lf 1103458883646619656) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454227529) (lf 693635712381304852) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161207443) (lf 131948912050187) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 1008906378532094006) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 1103483074916057126) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 936831191771381782) (lf 2007269) (lf 2007269))) (node (node (lf 32437539397651) (lf 900822190256619578) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 1008922871206674496) (lf 1531963) (lf 1531963)) (node (lf 1108007568553853078) (lf 675614716802023432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178765) (lf 8781541979780278698016) (lf 3178765) (lf 3178765))) (node (node (lf 123156108116120) (lf 8412490002516081475612) (lf 123156108116120) (lf 123156108116120)) (node (lf 117111478853827) (lf 9150548943038434689100) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338129) (lf 666609717644263436) (lf 6510338129) (lf 6510338129)) (node (lf 3506485) (lf 855777394668585002) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1188989885118226438) (lf 3285391) (lf 936859779073704010) (lf 1188989885118226438)) (node (lf 1351106279510458404) (lf 819754096684089396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12175256455500754599946) (lf 1103489670241091596) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857723052202) (lf 7010591491709087449108) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 117108525703317) (lf 126452293746699) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 954863185017077814) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422757064) (lf 134701986414640) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577781975) (lf 7453250302382673575962) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1008916277895102536) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 123153758814272) (lf 12685107357) (lf 12685107357)) (node (lf 12691900407449987498056) (lf 7305703361494888349704) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326229) (lf 828752497295687716) (lf 3326229) (lf 3326229))) (node (node (lf 29140078338083) (lf 85770363207708) (lf 29140078338083) (lf 29140078338083)) (node (lf 7822338331541218279556) (lf 9150566961834990714964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789635) (lf 7010483400919983849484) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 891809490222497840) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3539277) (lf 936849884542795832) (lf 155659)) (node (lf 125905692565637) (lf 1008892086894460956) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457260597442) (lf 9150611998930776129622) (lf 126457260597442) (lf 126457260597442)) (node (lf 1099008066820014244) (lf 792710507210866700) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112161730035853) (lf 123155503644683) (lf 112161730035853) (lf 112161730035853)) (node (lf 8707709974640019669132) (lf 9150503893848021368884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1103490770423824406) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 999880487445659668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893331) (lf 900814493675225132) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669463) (lf 1080966172667019322) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 134703462809670) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 7305649331493499338784) (lf 1810621) (lf 1810621))) (node (node (lf 6936696433977169445004) (lf 116558434123860) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362543153) (lf 8855392028460266979400) (lf 4362543153) (lf 4362543153)) (node (lf 14832853205) (lf 882780300735184904) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 7453313359374526644262) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 909831585313407038) (lf 1409359877)) (node (lf 12416508069) (lf 1116987273641459756) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 1080987064327864416) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846502) (lf 8781559983183671934988) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436088337) (lf 98964502642699) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 1116991672091082804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465227) (lf 1103486373048336416) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 792716003695263766) (lf 2023669) (lf 2023669))) (node (node (lf 101715094462601) (lf 100065759199286) (lf 101715094462601) (lf 101715094462601)) (node (lf 1405189058732695606) (lf 981894675969933376) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 52232775720983) (lf 7305541231908302716936) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7305766425083811184672) (lf 3195139) (lf 3195139))) (node (node (lf 999903581619568790) (lf 1035953268822163556) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15235375299) (lf 8855473093253559795784) (lf 15235375299) (lf 15235375299)) (node (lf 69825364451415) (lf 6051198665889813790732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 936839988938145830) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 107759119564868) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 9150620983040286703660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 1103483072902791176) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 7305631310497920057364) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1220629) (lf 954873077803057159) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1116992771199598646) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 134701315194918) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 999881587628425238) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404369013426299748362) (lf 116558433779776) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1414162721943142426) (lf 1117009263874179136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882133) (lf 8191047997842755108872) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 999887084515426336) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 810733703289798684) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 8486529206778466173004) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510288929) (lf 6125012663782550487052) (lf 6510288929) (lf 6510288929)) (node (lf 3277113) (lf 936842186887659562) (lf 3277113) (lf 3277113)))) (node (node (node (lf 109961364447364) (lf 3391859) (lf 999910174930747466) (lf 109961364447364)) (node (lf 103915728511147) (lf 900818886352961588) (lf 103915728511147) (lf 103915728511147)) (node (lf 119860459299010) (lf 134699570495500) (lf 119860459299010) (lf 119860459299010)) (node (lf 1941733) (lf 828743701202665492) (lf 1941733) (lf 1941733))) (node (node (lf 99516339626117) (lf 774704908015599644) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 1008906380545622070) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1103496270263746616) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 792718203792261146) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305635348) (lf 1117002668952191048) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 851282596235411612) (lf 1080990361923141696) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1558297154224275530) (lf 7010591485112017682440) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 7305793448880598712356) (lf 3277079) (lf 3277079))) (node (node (lf 55528894275589) (lf 8412616103305648078876) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172896167501956) (lf 8486529211176512684116) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 720652912099065868) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 96764003287088) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 999900279326097464) (lf 548883)) (node (lf 56628540203047) (lf 1116978477951549468) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1117010363788755030) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 7231979437793722482700) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 85766202163211) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 954862085505450036) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323589) (lf 134700241584150) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507191877809) (lf 693636811892932630) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429659287) (lf 94568201568300) (lf 14429659287) (lf 14429659287)) (node (lf 7010591510958326464662) (lf 7822338323837052616762) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531270608053633044) (lf 134704133767248) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884494345342271550) (lf 7305658338692754096160) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8117414155484147122316) (lf 1035945572240769110) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 8265105225299742343240) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 8191246156226359771144) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 828753597881057318) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 104460584681534) (lf 2483134469)) (node (lf 12416508041) (lf 900814491930394668) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 1035953267077333092) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 1071933684510818316) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 102263037575179) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8264979114614571089974) (lf 1466419) (lf 1466419)) (node (lf 5302214727) (lf 1103503965234642976) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 855766398478565398) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349897) (lf 963870386016665654) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639129) (lf 109959619084352) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 5903624711100845686792) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 7674728328156437577760) (lf 3318163) (lf 3318163))) (node (node (lf 1297089471455658000) (lf 1080990364607578214) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 55530505183301) (lf 1080973870188331080) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195735) (lf 6789068428839538032652) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 999890383721447462) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3408231) (lf 909835983359918150) (lf 188423)) (node (lf 12550774955) (lf 7379517383576880857140) (lf 12550774955) (lf 12550774955)) (node (lf 936859236700815496) (lf 134699301928968) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960171) (lf 6789140490831622602772) (lf 16040960171) (lf 16040960171))) (node (node (lf 10182981059645083369476) (lf 116556688949259) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339638464533) (lf 8265042165009354391606) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461298487312) (lf 1103489672254357546) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800663) (lf 7231844337501482516506) (lf 8523800663) (lf 8523800663))) (node (node (lf 120407060603027) (lf 125354526933056) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 1035945568885194816) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 738665111585325064) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 1071944679627227168) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 9150404801462079504412) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 9150666036628746534988) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095056) (lf 7231817308207136849932) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473723) (lf 828759094365454384) (lf 3473723) (lf 3473723)))) (node (node (node (lf 614411) (lf 3449251) (lf 122052770775128) (lf 614411)) (node (lf 103915460059277) (lf 1008905279020466228) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 1103483073708097556) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 7305766418486741418004) (lf 16175177933) (lf 16175177933))) (node (node (lf 6641530511650192507012) (lf 900805697582202908) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 8855473083357955145782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151123) (lf 1103512762938409016) (lf 5839151123) (lf 5839151123)) (node (lf 66527500640313) (lf 7305766421785276301338) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521223397525) (lf 1008918476918358092) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 131949851967552) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765570287405265141786) (lf 8191183105831576469512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 891802893152731172) (lf 3195163) (lf 3195163))) (node (node (lf 12148056227) (lf 7896161312436369653788) (lf 12148056227) (lf 12148056227)) (node (lf 56630687883331) (lf 1035944470984310868) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139018789) (lf 738667311682322444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 7305766438277950718008) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 882809986475393086) (lf 1335429)) (node (lf 10847144912193109417990) (lf 9150404810258172526636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 9150612001129799385178) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118569510) (lf 8191210129628363997196) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1140957193) (lf 1080958476085461003) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1008905281033994292) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 1103489671180615706) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367919390896) (lf 738672808166719510) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118209782145171) (lf 918833290231250996) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1008908579568877626) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 134706147213400) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040449) (lf 765699903489130528) (lf 1040449) (lf 1040449))) (node (node (lf 1564833) (lf 1008926173499752538) (lf 1564833) (lf 1564833)) (node (lf 13356277955) (lf 981894678385999944) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 936823495189987336) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 855775195645329446) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 7674737355146901635140) (lf 4630814725)) (node (lf 12416589961) (lf 9150548925446248644652) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745161) (lf 9150666050922397696102) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 675621314945531924) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 119852807749643) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 900819985864589366) (lf 12282405043) (lf 12282405043)) (node (lf 7449731143) (lf 1103492970386636836) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 891795195497594902) (lf 1859763) (lf 1859763))) (node (node (lf 828746454143238280) (lf 1080963976328511542) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 1080976068271767616) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 666607518621007880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 7453376406470775062560) (lf 3227913) (lf 3227913))) (node (node (lf 10805813401) (lf 131951596912752) (lf 10805813401) (lf 10805813401)) (node (lf 97926090784102505085681668) (lf 8486457149184428113996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160269373654) (lf 7453151215494289850380) (lf 123160269373654) (lf 123160269373654)) (node (lf 3375413) (lf 7674674290458467172394) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188959098322862084) (lf 3260777) (lf 108858631192646) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 8264961099116549947444) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1103466580496564236) (lf 1663051) (lf 1663051)) (node (lf 16040681643) (lf 6789167512429386874900) (lf 16040681643) (lf 16040681643))) (node (node (lf 99516339626131) (lf 119855223881739) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112755220) (lf 7896125297933001785398) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 132506252353741) (lf 1103489672657010736) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986667575) (lf 7305649328194964455450) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 10201579584) (lf 14698373275) (lf 14698373275)) (node (lf 846779546229620890) (lf 1117012562409111616) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103972048137830297584173128) (lf 8191102041038283653128) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3178773) (lf 8191120070829955956772) (lf 3178773) (lf 3178773))) (node (node (lf 12013887651) (lf 900805692213428252) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 8412679184486756958292) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709823778976) (lf 693631315408535564) (lf 123709823778976) (lf 123709823778976)) (node (lf 3244351) (lf 855780693203468336) (lf 3244351) (lf 3244351)))) (node (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 1116991671687970868) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495237412451287052) (lf 134700107235348) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 7674728321559367811092) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230220957683957892) (lf 1026906487148806172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638441930775) (lf 1080963974583681078) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698586323) (lf 1103490773510832196) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437688) (lf 891797394520850458) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914386186389) (lf 1117004867975446604) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893935570990) (lf 8486421118188385828936) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 122610245001371) (lf 7305766411889671651336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 999889283538681892) (lf 3375389) (lf 3375389))) (node (node (lf 12148121765) (lf 8265105201110486532124) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 8265123247394833252438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603336999258325028) (lf 6789167508031340363788) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 882806687940509752) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 8781541992974418231352) (lf 286725)) (node (lf 15369281669) (lf 981870489130188828) (lf 15369281669) (lf 15369281669)) (node (lf 127008023060679) (lf 8486511197877514797142) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008066820260004) (lf 765688909446594572) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 94568470126724) (lf 102264782405643) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488486564) (lf 8412616116499787612212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 1103483073842315286) (lf 114912724082829) (lf 114912724082829)) (node (lf 16108085478) (lf 909808494495481876) (lf 16108085478) (lf 16108085478))) (node (node (lf 10256777044238822162438) (lf 810742501127651372) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 1008908577555349562) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 1103496271203270726) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 84669375381530) (lf 2007229) (lf 2007229))) (node (node (lf 121506840682637) (lf 1035944472729141332) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356228129) (lf 8043735289215570313288) (lf 35738356228129) (lf 35738356228129)) (node (lf 990912328639266970) (lf 7305793433487435923464) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 7010591501604692099110) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106663500726404) (lf 3178841) (lf 891817186803892286) (lf 106663500726404)) (node (lf 127005875298467) (lf 918828887084367916) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 1026943868799320160) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 8191246158425383026700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 918833285130780683) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1035926878798266420) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132620) (lf 1103472079396962336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 747680008495218710) (lf 811059) (lf 811059))) (node (node (lf 101715094462613) (lf 1116991673835913268) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023607) (lf 918844280247222336) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653250196) (lf 5903588682303826657288) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 925761) (lf 792721502327144480) (lf 925761) (lf 925761))) (node (node (lf 1564823) (lf 1080987066072694880) (lf 1564823) (lf 1564823)) (node (lf 14161600707) (lf 8855464086054305038408) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701911) (lf 5534689831825006821388) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 8191246172719034187814) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 8191291225207982391364) (lf 10000375941)) (node (lf 101166882259080) (lf 1008900882987483180) (lf 101166882259080) (lf 101166882259080)) (node (lf 99135754527527676485877768) (lf 1103463281693196296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500738633) (lf 6493974571253223391252) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013756563) (lf 136347495432199) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 1026920777310011446) (lf 12282388643) (lf 12282388643)) (node (lf 53331750395977) (lf 1103489671985922086) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 999881586957287446) (lf 2007253) (lf 2007253))) (node (node (lf 50031738724379) (lf 102264782962746) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1026937269984591936) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 675614717875765256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 909815091565248544) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 963882478899740748) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 882798991359115306) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10268778629) (lf 3309935) (lf 999910174259609674) (lf 10268778629)) (node (lf 1351106279510458380) (lf 837768491032854580) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13758980291) (lf 1103490769752735756) (lf 13758980291) (lf 13758980291)) (node (lf 129757540335786) (lf 7305739396888977145876) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 99516071190661) (lf 131949851967499) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 9150548930943806783542) (lf 103916265447589) (lf 103916265447589)) (node (lf 131956429430988) (lf 1103486374658949176) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577781943) (lf 765696604954247194) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 1026930676404617288) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 1080989262411497536) (lf 12685058221) (lf 12685058221)) (node (lf 12691900407449987481672) (lf 792708307113869320) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3162391) (lf 828752498369429540) (lf 3162391) (lf 3162391))) (node (node (lf 55528894275619) (lf 7822320292945868685340) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 8412724220483030745172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 7231844329804901122060) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 909823887658270768) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3457359) (lf 999900278654959672) (lf 286731)) (node (lf 125906229436549) (lf 9150611967044938924060) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 1026938371241181270) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 7010591487311040937996) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 125354526933003) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8707709976289488437388) (lf 7896161325630509187124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 1103492969447112726) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 81370840498196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834835) (lf 954857689203769388) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 1116994970222854202) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 1103512763877933126) (lf 48933972254741) (lf 48933972254741)) (node (lf 134156258083004) (lf 7674584212968361459744) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8117288054694580748428) (lf 981902376712224854) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362543137) (lf 9150539933640156676168) (lf 4362543137) (lf 4362543137)) (node (lf 14832853197) (lf 7453376393276635529224) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 7674674288259443916838) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3342681) (lf 936853182003937342) (lf 2483101701)) (node (lf 11208532105) (lf 94566456229932) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 1117015861346893920) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071983720075411622) (lf 936825694213242892) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436219409) (lf 100064014286859) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 837769590544482358) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465223) (lf 1103489671583268896) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 8191147084731138834454) (lf 2007267) (lf 2007267))) (node (node (lf 88520954912905) (lf 900819991233364022) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 1008916274136809536) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 630578720528236552) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 855771896036704288) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1080989265095950436) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9150620998433449492552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364418639) (lf 6124985642184786214924) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506477) (lf 999890383050309670) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 1071964470836396100) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 9150666019036560490540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455598217) (lf 1103489669972656136) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044872) (lf 7674566191972782178324) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46732801187861) (lf 1008916274136809479) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 100064014368822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192777) (lf 1103503965637296166) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 6493974574551758274586) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361555) (lf 117657945423936) (lf 10537361555) (lf 10537361555)) (node (lf 105016045559979) (lf 116556688949312) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348809) (lf 693629116385280008) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326221) (lf 87967910264864) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 6863008536317934354460) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 8855464088253328293964) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212113) (lf 6272586616372495335436) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309881) (lf 93465468403754) (lf 3309881) (lf 3309881)))) (node (node (node (lf 106507) (lf 3506547) (lf 999913472794493008) (lf 106507)) (node (lf 97318390292621) (lf 918833285130879028) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1103472078591655956) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 8191183112428646236180) (lf 1941709) (lf 1941709))) (node (node (lf 117108525670533) (lf 810733705034629148) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 8855464076158700388406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 134702523154488) (lf 6107603027) (lf 6107603027)) (node (lf 8121147449) (lf 7305739400187512029210) (lf 8121147449) (lf 8121147449))) (node (node (lf 1279039888305635340) (lf 109961364357192) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 1117019159478976576) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 7305739390291907379208) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 7453376408669798318116) (lf 3293463) (lf 3293463))) (node (node (lf 10773132750418740527108) (lf 9150485866255372320796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 8855464092651374805076) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 7231862344203410636812) (lf 1859779) (lf 1859779)) (node (lf 3260741) (lf 1071953475720118320) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548899) (lf 3260753) (lf 1071957873766760504) (lf 548899)) (node (lf 10846928735012479320070) (lf 9150395803058917769260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 8412724223781565628506) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 7305766414088694906892) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385031) (lf 1080949679992307723) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 8265105214304626065460) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 1103469879971020826) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 8191075027137100775446) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782161559) (lf 819754098428919860) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 8412670162993851039802) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531272257522401300) (lf 134704133898320) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040505) (lf 7674593220167616217120) (lf 1040505) (lf 1040505))) (node (node (lf 8117414157133615890572) (lf 1080981568514555990) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4765294659) (lf 9150548940839411433544) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 891787499989942280) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 8781478932684030279718) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 1071961172301512766) (lf 4630618117)) (node (lf 12416589989) (lf 9150539918246993887276) (lf 12416589989) (lf 12416589989)) (node (lf 57730333810761) (lf 9150666049822886068324) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243941) (lf 999876090070286348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 112155286831115) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 8412553067204515938358) (lf 3691421747) (lf 3691421747)) (node (lf 6375989323) (lf 134700912672800) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 8191210135125922136086) (lf 2023635) (lf 2023635))) (node (node (lf 6789122479188201341064) (lf 1008906382290452534) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 954875276826345536) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 6789068426640514777096) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 882793493800976416) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516209168) (lf 1117019161626607718) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042054213) (lf 1117002667207360584) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321435) (lf 7010429357724455305228) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 8781650069469870669862) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3178857) (lf 936857580050448454) (lf 319495)) (node (lf 12550758563) (lf 7527091336166825705524) (lf 12550758563) (lf 12550758563)) (node (lf 110514207752328) (lf 1103503963624030216) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906463915) (lf 738671708655091732) (lf 15906463915) (lf 15906463915))) (node (node (lf 86321931657363) (lf 117656200593419) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387139475112869924) (lf 9150485880549023481910) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 101553901350691461298454544) (lf 134701583630378) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800631) (lf 7305631313796454940698) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073885339) (lf 126454038577216) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 1080981565829988416) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769429) (lf 6789149491433807593480) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 6789149506826970382372) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 819740902544556060) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 1117004866230616140) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709958095008) (lf 7305604284502109274124) (lf 123709958095008) (lf 123709958095008)) (node (lf 3506491) (lf 7305766433879904206896) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155085) (lf 3506553) (lf 130849266532440) (lf 1155085)) (node (lf 130303739125901) (lf 1026919677798383668) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 1103486372243030036) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 855765298966937620) (lf 16175177901) (lf 16175177901))) (node (node (lf 7822122132367603810436) (lf 954848893110747164) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424645268) (lf 9150620988537844842550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586627) (lf 1103489673596534846) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543862660726840) (lf 855768597501820954) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521223397517) (lf 1026932875427872844) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956087) (lf 136347898544192) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610379350219) (lf 828737105206640648) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 909817290588504100) (lf 3244315) (lf 3244315))) (node (node (lf 15369281699) (lf 8265096193911231774748) (lf 15369281699) (lf 15369281699)) (node (lf 56630687948871) (lf 9150666041026793046100) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603338648727339076) (lf 6789149493632830849036) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227975) (lf 7674701319752812838968) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 882809987549134910) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 819749698637578284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1026940570264436826) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 855760901994168332) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 819754091852234763) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 8855464075059188760628) (lf 4228243495) (lf 4228243495)) (node (lf 130305886822541) (lf 1103490770692259866) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990543024) (lf 6789149499130388987926) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14429905047) (lf 963869286505037876) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 9150611983537613340730) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 134705073422430) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 991345) (lf 7305703374689027883040) (lf 991345) (lf 991345))) (node (node (lf 1826977) (lf 1117012564556841050) (lf 1826977) (lf 1826977)) (node (lf 13624713411) (lf 8412724213885960978504) (lf 13624713411) (lf 13624713411)) (node (lf 8265136760400524181660) (lf 936823496263729160) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162411) (lf 8781505954281794551846) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 891820484265033796) (lf 9463472261)) (node (lf 101166882275492) (lf 963864886713696300) (lf 101166882275492) (lf 101166882275492)) (node (lf 99135754527527676485877828) (lf 1080990362862747750) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243913) (lf 6789095454835348815892) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161191059) (lf 123151745286155) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 918834384642506806) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 1103496268921569316) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 891795196571336726) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635278472) (lf 1116992773347541046) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614280857) (lf 1117004865827602496) (lf 136901614280857) (lf 136901614280857)) (node (lf 999917328870719638) (lf 6789077433839769534472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260681) (lf 7674737335355692335136) (lf 3260681) (lf 3260681))) (node (node (lf 15100813469) (lf 136349643423864) (lf 15100813469) (lf 15100813469)) (node (lf 97926681079912863791333380) (lf 8855392030659290234956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 828755795830571050) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3309929) (lf 1071965570348023878) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 8486322028001467220020) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 1103469879031496716) (lf 50033081294923) (lf 50033081294923)) (node (lf 15235375275) (lf 765693306419363860) (lf 15235375275) (lf 15235375275))) (node (node (lf 117108525670547) (lf 1026943867054456843) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 9150503894947532996662) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353737) (lf 1103492971191943216) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 7453223280784909303834) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983818403986) (lf 918844285347528776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855786745484361882) (lf 119855223881792) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691792317210438565960) (lf 6789167505832317108232) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195157) (lf 765702103586127908) (lf 3195157) (lf 3195157))) (node (node (lf 15235113123) (lf 981870486714056732) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 9150548947436481200212) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 8781343810401557757964) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 882802289893998640) (lf 3277119) (lf 3277119)))) (node (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 98964502741044) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920055308) (lf 134700107366420) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1957999) (lf 882786896731209748) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 1035913686403563548) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772698647) (lf 1116992771602710582) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916739) (lf 1103496271069052996) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 891797395594592282) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223348365) (lf 112160387612748) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719620923899950) (lf 8855355999663247949896) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 120410684874907) (lf 7674701293364533772296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 1071946878650351652) (lf 3440925) (lf 3440925))) (node (node (lf 11611185285) (lf 9150548916650155622428) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768226848774) (lf 8412697199984778100822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727093284) (lf 7010528436916257636364) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457353) (lf 7674737348549831868472) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 909828285704781880) (lf 548869)) (node (lf 99517413499013) (lf 8486511165991677591580) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 9150593984532266614870) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099004218327990436) (lf 7010555458514021908492) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112160656171140) (lf 10201071623) (lf 112160656171140) (lf 112160656171140)) (node (lf 8707655931444491223180) (lf 9150485879449511854132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849541) (lf 1103486372377247766) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 936830092259754004) (lf 1974385) (lf 1974385))) (node (node (lf 1252047979033059334) (lf 819749700382408748) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 101717107859607) (lf 1026922976333267002) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 134703462678598) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 1071941381092212762) (lf 1941725) (lf 1941725))) (node (node (lf 103914386137229) (lf 1080980469002928212) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356162593) (lf 8265096218100487585864) (lf 35738356162593) (lf 35738356162593)) (node (lf 999919527894007962) (lf 7674728314962298044424) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 7231952430489609371686) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3211609) (lf 8781541996272953114686) (lf 1089541)) (node (lf 126456052375714) (lf 954857684640202796) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729259986953) (lf 1035951068054077536) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 891789699013197836) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957257) (lf 1026919677798285323) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 9150666023434607001652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854107422429315212) (lf 1103478676466827296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 765694405930991638) (lf 679987) (lf 679987))) (node (node (lf 88520954929289) (lf 98966248079412) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524816023605) (lf 954873077803057216) (lf 66524816023605) (lf 66524816023605)) (node (lf 1761367) (lf 6789032397843495747592) (lf 1761367) (lf 1761367)) (node (lf 794689) (lf 7305739403486046912544) (lf 794689) (lf 794689))) (node (node (lf 1826967) (lf 1117015863091724384) (lf 1826967) (lf 1826967)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701903) (lf 5682263784414951669772) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375405) (lf 891803992664358950) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 936856481612562500) (lf 11074117765)) (node (lf 1400875) (lf 8486529189186280128556) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1103464381204840456) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 6789122476433113088020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161240211) (lf 136347495432203) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 1035927976698970166) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 1103490771497566246) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007221) (lf 82470352125974) (lf 2007221) (lf 2007221))) (node (node (lf 10404224881745549475850) (lf 109961363914816) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1414164371814629418) (lf 1035944469373550656) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287348821) (lf 5903651732698609958920) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 936836689329520672) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 6715425576528734748700) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 9150566957436944203852) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510338081) (lf 6789077436038792790028) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 891806190613872682) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490004101) (lf 3482023) (lf 111057654448202) (lf 13490004101)) (node (lf 1351104630041640972) (lf 9150422829054728552500) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698520779) (lf 1103496267310956556) (lf 14698520779) (lf 14698520779)) (node (lf 130857051963562) (lf 7453313349478921994260) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117108257235077) (lf 136347898544135) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 963870384271835190) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430984) (lf 1103489673193881656) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577650871) (lf 792718202718519322) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888187405) (lf 1035937875659374664) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 1117018059967332416) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 8191147077034557440008) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7453340379872779288612) (lf 3211543) (lf 3211543))) (node (node (lf 29140078338053) (lf 7896107269240841109532) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670170696942895236) (lf 9150593983432754987092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892579) (lf 7305631306099873546252) (lf 1892579) (lf 1892579)) (node (lf 3178821) (lf 936845485422542896) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 101162049798200) (lf 548875)) (node (lf 8412526040113556504708) (lf 9150620974244193681436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200129735) (lf 1035945570495938646) (lf 126458200129735) (lf 126458200129735)) (node (lf 61029942616135) (lf 828739303156154380) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385041) (lf 131951596797963) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 8265096207105371308084) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 134700241453078) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161841) (lf 1071938082557329428) (lf 7584161841) (lf 7584161841))) (node (node (lf 118207768879251) (lf 1008900884732313644) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322663) (lf 102263037624378) (lf 135802505322663) (lf 135802505322663)) (node (lf 1531272257522516036) (lf 134703731114058) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523735103) (lf 738678305724858400) (lf 8523735103) (lf 8523735103))) (node (node (lf 8117414157133615939732) (lf 1008923974476496982) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362477601) (lf 954873080621727816) (lf 4362477601) (lf 4362477601)) (node (lf 14832853149) (lf 7674737322161552801800) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 828753596807315494) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 936853183077679166) (lf 4630585349)) (node (lf 12416589991) (lf 7822320301741961707564) (lf 12416589991) (lf 12416589991)) (node (lf 57730333745221) (lf 8855473108646722584676) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108012517094375590) (lf 999876089399148556) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1204243) (lf 102258876825611) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 7822257256844736544822) (lf 16174686381) (lf 16174686381)) (node (lf 6376005711) (lf 1103492970118201376) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 828744800714293270) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349909) (lf 918834389742878774) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 1080973869248479296) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232641372183) (lf 630578721601978376) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 8191210140623480274976) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 1117018062114979940) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 1035937873914544200) (lf 1613893) (lf 1613893)) (node (lf 12913153249393756520526) (lf 6272559594774731063308) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3522861) (lf 91266445148198) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 909835982286176326) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 1116987274044571692) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114362699792580) (lf 1103490769484300296) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282196226605860028488) (lf 720657310145576980) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10182836931262867980292) (lf 1080976068271767563) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 7822320307239519846454) (lf 1482805) (lf 1482805)) (node (lf 101553310987325458780586000) (lf 134701315325990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 6789122479731647971354) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 119856968712256) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 981902372551442496) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769431) (lf 8191075019440519381000) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 1071944679627096096) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 819740898383806492) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 9150611993433217990732) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025113761) (lf 6789095450437302304780) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 1071950177185234986) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 3252619) (lf 114356189331536) (lf 221195)) (node (lf 103915460059301) (lf 954862082686713908) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 1103473178103300116) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 828743702276407316) (lf 1941677) (lf 1941677))) (node (node (lf 117110136348821) (lf 819740904289386524) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 9150611981338590085174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 1103503966845255736) (lf 6107619411) (lf 6107619411)) (node (lf 8121032793) (lf 828746999737548826) (lf 8121032793) (lf 8121032793))) (node (node (lf 1279038238836817932) (lf 954875281389813836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 126452293746752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224209946) (lf 7674674271766769500168) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326231) (lf 891802892078989348) (lf 3326231) (lf 3326231))) (node (node (lf 10773348923200854310916) (lf 900805695837372444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 9150611997831264501844) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859747) (lf 7305649320498383061004) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 999895881279586352) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 7305793463174249873470) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 6863008545114027376684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 8486511200076538052698) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798918) (lf 7453340366678639755276) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647215) (lf 85770362912779) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 9150548929844295155764) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301325) (lf 1103478676064174106) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507124990160) (lf 720658410730946582) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12282159251) (lf 98966247571508) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 954865384040333370) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330785941) (lf 134705073340504) (lf 121510330785941) (lf 121510330785941)) (node (lf 1040497) (lf 747685506053357600) (lf 1040497) (lf 1040497))) (node (node (lf 1319067) (lf 1117010365533585494) (lf 1319067) (lf 1319067)) (node (lf 5033730115) (lf 963880279876485192) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 909801897425715208) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 7305766428382346068006) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 999903577860980798) (lf 2483200005)) (node (lf 11879620745) (lf 954857687458938924) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852041) (lf 1080989263351119972) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 6789077440436839301140) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 116553870213131) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 8486340043499488362550) (lf 3959857203) (lf 3959857203)) (node (lf 7449731147) (lf 1103483074781839396) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 855766399552307222) (lf 2023603) (lf 2023603))) (node (node (lf 720660063086346376) (lf 1026920780799967286) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614297241) (lf 963882476215304256) (lf 136901614297241) (lf 136901614297241)) (node (lf 122609976533143) (lf 7010429355525432049672) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 8191237162221244547104) (lf 3178761) (lf 3178761))) (node (node (lf 1297089473536073744) (lf 126454038773862) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 55531042086981) (lf 7896161338824648720460) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321431) (lf 7231790286609372577804) (lf 15101321431) (lf 15101321431)) (node (lf 3260721) (lf 792726998811541546) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3211625) (lf 936857581124190278) (lf 581639)) (node (lf 102266125508770) (lf 7822239241346715402292) (lf 102266125508770) (lf 102266125508770)) (node (lf 114362699792520) (lf 134699302060040) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040878283) (lf 6789149498030877360148) (lf 16040878283) (lf 16040878283))) (node (node (lf 99516071190675) (lf 1008926169741606923) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387139475112869908) (lf 900819989488533558) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123709085556937) (lf 134701583761450) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798679) (lf 720660608680460314) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 131951596798016) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221098) (lf 1117010363385823296) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865737) (lf 7010510420318724866056) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 7453250307880231714852) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 837755296893321244) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 8043744303011894837332) (lf 125907571875973) (lf 125907571875973)) (node (lf 1013431976714698912) (lf 7453178237092054122508) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522875) (lf 855780692129726512) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42334217805837) (lf 3187075) (lf 1071978764487688286) (lf 42334217805837)) (node (lf 103915728511141) (lf 1035926877187342388) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495239061920104516) (lf 1103489670777962516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676941) (lf 855765300040679444) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230220957885309074) (lf 963856092365504540) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 1035927978309894198) (lf 1499191) (lf 1499191)) (node (lf 6107586579) (lf 134702925807678) (lf 6107586579) (lf 6107586579)) (node (lf 16712122612) (lf 855768598575562778) (lf 16712122612) (lf 16712122612))) (node (node (lf 103914654638235) (lf 1035940074682630220) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823216705591) (lf 8043699260418551283784) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733373595) (lf 8781478916191355863048) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 8781559996377811468324) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565667) (lf 9150539909450900865052) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1080980467258097748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727339044) (lf 7010510422517748121612) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260743) (lf 855785090176237624) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 7674737351848366751806) (lf 1335443)) (node (lf 12282290339) (lf 837764092986343468) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874311) (lf 1035947769519194202) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 7305793435686459179020) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 837768490630152203) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 9150611980239078457396) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132676) (lf 134700509888538) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 7305658333195195957270) (lf 974931) (lf 974931))) (node (node (lf 963870386017198226) (lf 981883685014552628) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515577) (lf 1026922978078392378) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 134706147213416) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991329) (lf 7674638256163890004000) (lf 991329) (lf 991329))) (node (node (lf 1269911) (lf 119856969007194) (lf 1269911) (lf 1269911)) (node (lf 14161584323) (lf 9150593976835685220424) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 999873890375893000) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 882796792335859750) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8191246189211708604484) (lf 10000343173)) (node (lf 96768164659336) (lf 9150566939844758159404) (lf 96768164659336) (lf 96768164659336)) (node (lf 99135164195684672269221896) (lf 1117019159881777254) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500755017) (lf 7010456383720266088468) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403111059) (lf 125351036977163) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 954863182198341686) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 134701180977188) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1108019663920054450) (lf 8781541974282720559126) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 828750302635262088) (lf 100065759707190) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 112158642372672) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553951382) (lf 7010438362724686807048) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 8191246169420499304480) (lf 3293449) (lf 3293449))) (node (node (lf 15100813465) (lf 7527046286976412385308) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115941660810297348) (lf 9150539935839179931724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018385) (lf 666609716570521612) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 8191183124523274141738) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205138888510980100) (lf 3342697) (lf 999907975907491910) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 8855256909476329340980) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 1103472078054785036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248842) (lf 6789194534027151147028) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 117110136283283) (lf 123153758814219) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995749) (lf 8265096208204882935862) (lf 103915996995749) (lf 103915996995749)) (node (lf 1080987069898653896) (lf 134701986283568) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16712130775) (lf 6789149501329412243482) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 954873082366558280) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 1080987063388209216) (lf 12685107381) (lf 12685107381)) (node (lf 12691900407449987498068) (lf 7010528434717234380808) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3227925) (lf 792723700276658212) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 1035913683047809052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 963886876946251860) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 6493974566855176880140) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 891809489148756016) (lf 3309887) (lf 3309887)))) (node (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 7822320306140008218676) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 1103466581167652886) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143398363182) (lf 882786897804951572) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1237015) (lf 1080949682677350428) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 900822184887844922) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 134703328460868) (lf 14295916691) (lf 14295916691)) (node (lf 16712106168) (lf 909811793030365210) (lf 16712106168) (lf 16712106168))) (node (node (lf 103914654638229) (lf 963886878691082324) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325111) (lf 9150503904843137646664) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867210) (lf 855758701897170952) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490077) (lf 6789167522324991524902) (lf 3490077) (lf 3490077))) (node (node (lf 15369347237) (lf 963856090620674076) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 8486484176279750525014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 7453250294686092181516) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 891813887195267128) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p33907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c17742f58d8e0bd2176c6c705d9472e36e90dea1671b1c85951c9874610228e3c27f0e191e763ce824ca38b45f402d51c380de02cc0b08146a38317b401251bf8cda1c323d5c7c10f3f219c3d5418d8cd21a720c5c18d0e16062a37bc6df0ded085e02a87a1042e1e7a8c9c29301520e1c153477780e20d143bb8146a2eb19ec24f47a380aa0bfc8ba4777849e1e8c3bb47dfa2721f6e41f87de8f670a7402a87db23251e6614880a505fa1e623cac4d9093d1dc643b8770842f21bc43c878f0f2a1ecc0f782170c6a0aaa8dec02107d146ee0108019089a0f9a8dcc725036d46de05c8024a36b008c1f451b3821a03228b2c1990a7d451600d806aa117010c845475580aa085a04cc755013144be02a82ff225d275e8a2807c939b27341ba89d68fb745943ed476190c61d828d8c051224946be1c381b0a35b137434e486b8fe21cda429c61710d6214a898d16d036d44be8978098a2030a5c88048038fe61d3e43c880280bf014404c874f10ee1cdc02f800510f51fd604c913102051d4e04c874f0ea621dc43787370fea017400383f6a35710b426751a989b61a728d1c06f2345469e1c389daa34b0bfc3cc51a3816a0bfc08451a1805201f28cfc0a50972184c39747598eb202628cec5270811466e04c874f10ee1cdc02f5199809202128cbc051020546562e29098a2071cec409472f884e0144397487ba206085a435c87b10d61aa28c4c0512311464e1a2837aa3231cec3da518f892a021a8c6c39b0811462e051806380a2018a8c4c02d00b5461e05182910f314616312840ea3070144017843300b946061c382aca223171426a479980a244e441f8799042a00440029110a273014439f876d227144be897821a8fbb218c3ee51138132444c0db517f8ed21dd288bc0170132445c39547a5907e1e923f5c86f0fd51fee3f087faa28b451404c47518ea2026284cc09909aa42643a7517da2a606c28bdc715186d45e6028809b00f201748bbc73b0e8d45d605a810084970d1412551738b4230928b8c071049545be0cb8194a2db1da43c347a390c61e8a8b5c8170fc21d328b4c7a5107e1d2a8a6c27922991cce39988168eaf1d5c04c481b90f6206a8b3c2b705ad430615b83488f3b1e7486082a6a2cb21bc3ca9100a2c70adc16a516185720ddc1a4515f892a02223aec75d10f21ce251fca3f0b5628ea8aec1a50631456e1518242a2b321dc3ce51578e4228b28aac86f0f29454e3c3873b90de1cea084c053013244c408447cf90fe1f3a89ac79f226a0aaa85cc03f21711d1643c8744a1fb43f415551518e9e02628a7c5f7220f1aa48838844a29b011c042513b80e201540e5913b049a1e4c8a5c8790f3d4526225806aa25f44bc3ca514780aa44ea8a2c74f10ee1d0a895c09f04c20aaa3c8c03d01091cd601e803f03251cce04c87350eb11ca63c887990e521ccc39b87f92255450e3a980988e5f02643a787530e521cbc39b87f5225744ac02f514181320fe43a9913f90de1fd289ec799107e1fe289dc1cb042d44e602d8003020144de3a2913590f21eca899d131013144b689680988ed321bc3b450ff81520e2487f51318ed244be4378752a25b1d5485a81008f731ccc3dc512b800e0fe2894c17d21f11d9643b8764a24f014c01680a3224b016c87dc09921f61cda891c8630eed448622383e4a23f1fc43c1510da21a1e4288ec389054d446e43b87908ee721e43b947f190ee1fc288cc0990ee6445e43c8750a22b1e0c0d95113a1f61e0a3b5c76b10c61e5a888c10100b6443e3b2910d90ee1cda885c785221321e43ae510790fe21a2882c7330f31440e3cc80990e661d5a880c1cb042943fe15390fd81321ec487dc8770e9d43e60228084a1ef1b141e685970a3943ae87587ce8df71b1437d50f583ae076435f50f3822a0c620b5c14502d51ef643d87bca1e31b1c15d82eea1df42c401247c790fe1f1a876c6c509f21664071851ea1d721fc3dd50e98d8a0af407482ee905f13b4288477d8efa2076439881c8ef720bc43f877a8df31b0437c50e78ada0d24872c83510861f52871c81921c321fc41750df8d821bda86ec77d0f7f21cc3df50db8d661ab437b50d98cda1634233849ea1af1b0c30187070a3943562a490d389d6143a868c01900420f8a867c1d1039e0d6a866c1cf04de095a865c3a308d5432609090c7816e03ca862d0c51b36107c6c850c5a17a36742118d8ea1870aac3c890c190ee1ec285fc36106b51f6643b87d8a17b10d420e8d94a177102c3718408a17304b403550b78fee42d6431876aa1670d7c15e82eca16307440e986be8a7b1b8c205853ca15f1b7c2dd50ad8dee1b7436f8410a157164c25250a98d661ae429f46fd8dba1bf2853c021073e0e8407d82e30d7d429609782e901f920e643b8838a1470484850c0b701e9427e2c984a8a13b28ac1b08b0c8dff1b0437f509b8b9e139a84cc877101d150e2a186b50a79425e2e6870ca12b1b1c101860aa12714fc29e86e3212142261ce9088a123111c847c39b08154236225840aa1171134035508988fe11aa843c44b0811083622584e683f308340fc8024a10b166c386508383aa095a423c87b108d42062c9870ca0ff1af435a833304460c6283ec1a1062d41ee31284cc90fb21fc43e507989fa13fc01244cd83aa089a263c4c7099a2f2221ec3f10879) (ReplayFast.packedGroup 6 0x11c4130807d25ab44dc1555133a266041a969c2bb06ce0bba198c6e106621be2968c33d05dd4b3e7c782fb1d414b362ee85f6a29f17748a752cb8b221c32964c5910a394b1e37086f881fb14042c040f781fa006407b52c58d72180a961c4fb21ed4b0627d851ca57f19a438652bd8746102a95dc2d90d4a17ea1f5c6710d390f861f0801d07d54ae6024848b256f0e741f152b5a1be1acc30252b38f8a0b52958c4e30ba54abe419880708f54ab62c584fb0a3d4aae40d88470bea1a8c28752a9876e11ea2b9c5ab0ae54a9e0aa8192a54b0f6429152a38dce0c5a950c4f90a414a7e0ce85d2a53b13742ed529b8d721814301804f073e0f8a94cc4f90a3d4a5e15d82f0a52b43ac8b352938dce045418b529184a642fa947c5e10cbd4a362c684670afd4a2e0348458a5131b9c08a853ea1af0f4c86b48318bca009240ec831103a1442943c5e50bc60092942c4fb0afd4a0e1b0870c84cb0a941325281819a05ba405c80b0f5e099a93fc5e10c0949f6129835691c7201c419434b856e0d2a460c8c10e36238a93dc1ad0bb549e627685708ff301543fc913f220a450c0068754a4ef01cc25b8842a4eb16342c252738092021a938c7450fe549be1cc842724db497c1fc526b82ce01e2934c293070e0dea933c02f014a10cc02e52658bce197a931c293070e1d5c3ed837aa4c316540ca525f90d6017292ec03d010d496e33d84a6a4b30bec080525780f2483c0d9525585fe0402929c5010b1216cc2bf5251873614dc20452078cd6481a927c25b039244d2926c52b0209492e016805ca38317bc8e05249804202ec05e8411248f187431086bea44b072c14b8345049e1e848aa9224a48b1c2434b52438b321c32920c3a7074a1afa91fc36705d948f62c9849ea21b44343aa47a385fe1e8c3b58214a47742b41f1428789f2147213dc27b030e1e4213ec27d050d48e63498684a46f071c8c4910d042944f689e8218a46b0aec1765233895e210a918c05d245f45dc03d522d809602dc174812501e548ae3368664a4531d9488a52278bc2180a912c2ff22011a5634a870ca44717742fd5221813600a402d521f868a0a643b89159243e0044127521f868a051a90ec0f501fa02ec176521b8d0a179c332521989f243da90bc5c9099d48561ca83f683db00c40f65213809e0f8a908c1b300f6483e3a2878483db097c0f6520da15a0f9a905c02902c64712904c2fd2399481e2f08664a27b44f41fe52058ebe1d1a901c6690cc9480622684e0a3ff018c88184cea3fb10dc2e4806323f7454c0d95065a0d212f483251f98ee20522888c73b0ebe1da4888805c868f0adc1a351f788ea01ea8fac5970a3d47ce2e481b2a3e3040c85a8016a3df061c38641898312125c04351ed87360f8a8f5c02307c947a6360870ca2db170429581b322da040a861c2910c221a2c8618754a3cf1d943ad51e58a5e04128f1c843222947862f981eea3bf007c10751dd8a1a03428edc10322fe05228ecc6650bc217bc10751d7873610428eac343028d474e2cb870ca3a342c410751cf80ba443488051c78e7601728d5c6c70d820d028d1c7310f750a1e24c808885070a1c3848282a343136434e5135851e44d4126519f830602128c0c73b00c545e60b0802b238945461cd83e4a2770e6c1f3479d80e2096c0e4879ca22303442a48102a17b060c0c2870ca15b0e841cf86be8f8f0a048e3477780b6443c8e642d38f8e1eea0f6c1c905a609340f6878f0f410c6e0b280b30eed0c4e18986b70635429e10d90a5a27a0fe24ebc6f306551e76147879c90ff01b44eb487b80aa21ea43cc04d214d21de148919e8e53015c394453d8a7a14fa3bbc2990eed092e038824a90e7029c8d5486f895e4442436c293230121a614e91a290cf01b48bc48658d8242b2431c06d2341218614b913a90bf10dc85e485d8096429202dc05100b50186028806080bb014402e414780de051a10ac055042901f6036807c849b01c4126414980de05220a5c06f02950fee02b83fa87f3015c1fc407980da01e2230c07308c10fde02b83f687ff015c1ff43fd80ae0ff210cc0550431087602a821c8437015410d410380a6040a082c0530209041e029810688bf01cc22f407b80da01ea127c071049d118e03984628def1b0437b484990e62122396c86f0e5921664378858905321bc41447c990de1f223c7c86f0f1d1d7e437875e908721dc8a8480190ee21823f2c87710011f8e3f287e28faf1f943eb47c58fca1f123d7c7e50f5d1e063f28780906b210c41a482190862082404c84310111ffe42187fe8eff210c3bf44bf90ce12fa403c867100d1ff643387fc9097219c425473190fe1cc2428c87f10a11f863f0885e90831f84420482d8fc220b240bc7e1102d1fbe3f087ee907f20fc432483d907e21723e6c83f0f9920ae431883c901b218c41547cb90c61f2a3c4c8630f111cae43c872a8fd321e43f4478d90f21e32354c86d0d511cc643486a8897f203425f40178e62005a396c72d002d1cae3958016a38b028c02891c4a203015488051cd816a04060298100a31f01248c746fb8dbe1bea874c35f21d11bf636086fc8c0b1b0c30242f18d8e0bc2179c6c705e5147e362851e8c071b0c301460b8d86182a303c6c30c0d182636186088a4b1b1429245218d8a148228ec6c50a39148e362852285df)) (q (ReplayFast.packedGroup 6 0x235aa00c7170e4a2322467d4010cda19a446754018e4a5002a02c2c30629500e7d68880a80319b445a4fab8cd23eac454525f8d6a437a7d5c71711553e9e1af835681a7143406947538ea60004007925e9f4310dc21884251f563e848488fa6a7ff0f9c6ea83e4a7fb1aec31753fb8bc219ac30246678cce19829fcc6bd06314fde15e835f06b14f661ca83faa4db096c8c94729a4da1ca29d1c04b01f53b467688ef4a72b033448c855712494c7647a88f30aae240276bd3d9263a3b5a862c5910a3d30c636b86cf0da630fa4bcc9ad12f20edc4c34bad8c8618f43238c30950b2eb4862485f975a367442f8da093d72a145c480cd13d52eb69d19394974b18d4321864117592e8e5d38ba517454bae01492eaa7eb184c10c8797216a041a4e1c1c7053a08524e0c03f016e048c07a49bf937e270c1db89c0a7e713ec2c053f18d7e42b49f7c5eb0049117e1cb846f08bd4bae04d92eb00b54e7e2ca8369273d4b9e01592e6a7db073411353eb84a60a129f4ce5f1a6a08dc7295099852602b43489098a7cf09b48cc53758c2a4dd26a2c4231a894f962cb8522a7c705d404353e189da143a9efc7930ea94f76341862ca7b70d3486653d982ce05846ec53d78d6a1af418e53d58d2a090a9e9c52f02054f4623f9089279f4ab41f153cd846a18129e5c43319f54f2628580d0a78f028c02d53c382ce4f0a9e2c07103961caa9e1c09d00f54f06018816501a14efe06893bd8ebe1dd29ddc47300f5351e018809d1a8d4ee617f9186a76f098403e53b58b5e21043b747338e66134a9d9c1c704294ec641187c505b54ebe211842f1b094eb69d6903d087641029d6c4310866416a9d5d3a91a0e10c467d53a98836109c212904aa74f07a416d93a5a65a17f29d1c425084e10848375147852e451a9d0c0290eed36566ca84171b154e7e33a870ca73b36446c484191b414e6e6298423189d4e6619f80f2a72f0b9c3865395a72a10dc21c905aa72b415421d90569a77108c69d53938fee44fc85a91430016040a952c5df0c09481635c86b30a81421636390849dab0a748d246318f7a0b6a316c6310d6618b26eac5972531351e0b392049a6734cc76a81651bcd34ce0b381611ba934c627c85972549349617f829d2265348e6918d331a42058c6984d239a4634940b28d469a47059c0b08d22a72307a42fe520580f64814068526d802a0014936538f8ce2180a9c6c02f00ba4e2e1de93898fd21ce29c3c5dd0be949c6938807aa0ef19e438643378dc20cdc37c5061a5664b327dad19105553eb619f86fe9d473eb42968ea28ed708743b581049f6741847d98fa50c1e3ed2830d07720be184483050778c26185483b538585fe3cc29c1c35f0e1942161b39084a703163c3865323a646459a9bfc5df0c5d4df639e87f708420fdc003805ca6f7196c32e86288e531ca43aa5379872a105c1fb5377838e4dd614f8754a6e703e407993718b3214729b7c4cf238f471c409536d807a01aa9b5c01d00464da683c8520a2d32404478832711d9448e24587a5873a11aa3bcc0b302ca0522125c34504ba092c0a38003002245a2125c77922461e943a4824b000a01e29b3c38305594d961b19084a6c715a40a55169851e45a29b0c0530ead4d7e1d586bea6bb15ec865535b809a115c1f24921924223ec0668982a6b3136c1f24907920e01dc477477b8ef605b23bec0770ef94d5e27c93558dce1afa9a9c41108a94c9e37083350df11a86373853e8d3f1a7c3509326a6a316542eb534f865e4b4a9a6c04501114d2e8669206a693119c25353478bbe180a9a2c6390bba17d423b93439012213295bc6050c06013c95b53418dce14ea99fc3690cf6020c144533d878a0f5c012477d82e21df428951bd803246f299dc04901194ace959884ea21b443402e533989ae176a354c6a91042143a99bc6710e194cd62cd84a4a6671a0c34c53319c8e38f40b18db2a65f17dc996c84b0f814cae15a82d6a653164494c53278a224c9616b93238f8a208a98fc84b0be949be0148de3896649ba6e8cde31ba13b4673a81651c31378e98f8e4902ca378a6e8cdd11da14c8677a8f2d02c6386271fc02900ba45dc4314dd19c7e059c6e8531f82c2058c6da531d82ca37aa98dc6df0df1460e8c19319a21e040298bc0490111076e0ed81dd0d7d200e0448369010d118e259839907fe200c23153158c2a0ff2794c0b50fe93bc679481631de14c4e03984b510854c4614e9142a61f027c0548d24a61b039417a50498a660e942084f37a09216fc2e48f36a09341242e28f34a61709b4044530984d24c1e0e78256a60b010403553038e2a1c845b74bab8c8a19045d54ba58c7618fc31b8ba4a6034bf498087170e362dc2980cc410e4a2dd297fcbf90e362d2a97ec71d25f71c543908b72a5f3100401252f788e211bc6db4af395e61c94563525fa4be0fda333c6670cda11aa97ac56325e720b43a04ebf9d7a3afc3088e9ea2e3096c8b852f18ad2117a8b4c25d22d14bbe02580f8a2d301e48b49170a5db189411352d780664b5a975d17700f1477601c91dca5d319b433052e7814a016a972c50d0ab91d76218850d0eba0172971c0b1016a369a3aec75d01a14b8624c80890cea13923fac0530fe945fe0a3917f02054b7e0278024a5bb1bdc1a052db851e072412d824ca5b312ec30783f8a5af) (q (ReplayFast.packedGroup 6 0x52863c88452a93f19d49414bfd8b462ff2960c58b258152761ec851ca93716ac2d18c06a8431664a105499886a10bc211903a980716ac60154978b1613ec28e92ad292b0e7402683e4a92717940fa8604a68f19c49a35491967e01dc516548f8642286aa46c6e30d7d522e06592aca91319c41d554878ce21a5aa42c2af0519520e27684eb18011df6066877c96a31c7c390854b16a1514ea3794329397514c4e55481976a1c645cf547f98721c6c5b3547d809e0f9a955c3b7255550161119404a8f701a422b54798ba65052a3bc07702e151d635586ad0c5151ce3908a27168a2d1c55f81e90c6e0ad41919060a8e314bc6e0532589ba176228ad3250a2951be3908b3ea87350e4426546d846a1a72a35c2b50db21cc2a34c639154520c6305860507ba20c2a33c2b505a951962ab855513d1518e16194318dca0c6279bcf372861518626d85d6a8bf136434b545d856a0c8416a545b856a0c840f482d4a56707a42ee82b506424acc2fd534388f64d0c2fd5459898219f434d5457808e0232a2ac6eb24fd514e38a89c8a8a316248f4535f87524d7a8abc71522ad513e2a585551805513603b847aa897137434b544983d2511e03b8266a88b1f1416c54058dca501279bc71f1e6d510e0669441a86a4f0639093c0a877213442787c5104250ec16c543f855e0a12a1ec047010d50ee3538512a873208428a54378d9e2d62a1aca130e362782a19cb3d0e362f52a18ca130e322822a17c24524ba0a32a16c2af0d39302e6118547181550ae2a589faa17f42fc0d08356a8531c9c38c88c8a84f06642a15425835e2682a11c2af0d35508683c851d0a3e0e7406e8024a83f16ac2b551b78a3a147c1ce91b697fb16945fe541d873a1472576c32315d9506e05c80f2a833065c2ea530fa61e1c6c38a8b5aa61f2d743908c20a4ff4c3c38d927ea61f2d343908bf8a08b4c3c8224b5f96be1c94390872718512d7ea0c871f0e3a2d7aa0ccb710e462d829b3c59326cd5056a0a94178e3e1c8438a8b62a82b505438d8727185950565ba871916c15046a0894138e423a22a08caab0e3629ea799d4110e3e3ccaa08ca990e4e29eaa07c503004950362c991e8a817208442643ab87560e7430141dd83ba073c3025407879e4d1a288c8710f7a206c16b86a70a214fae1bf8316a78b1b7431453c384760a32871c0cd12052e0e2a7855917052a1628286be90bf2a1442f450f89da49e4871850e980b16ac60253c18e2a278a728c0cd11e139367268e50a76f1b0498053b18e361c845914bf797ee2d3438b8b4897ef1c6c3928bf69c9339249d6c71b0e4e2fa2724cb430e322d32615cb410e362f7a5b9cb730e4a1c9c6154b7396e61c6438b8b5e96e72dcc3918b62963b0dc458e4a9b9c922a6c38d8a72a1ab0ed486a53a989ae174a9bec31f0df14cae190932aa6df013c254536789b6174a9abc1970bad4d3e38a871d15514d261578894985730ac38d8b5ea267014c89953458aa615544f653158aa615545d350dda1ba0b6a988d3b10a294c3e393928f969a49fe38a8b4aa4d71c545b44e498e4e1c6453e4e459c8a0e0c7244b958aa615542a38b94a4af154c2a38960a3fb153c4bf504597ce1c545f44f378e2a282a799c715153539467278e870b8a3a2a726ce4d0b7e172479b850d1ca1393672690450b823cca8fbc5550a8e2a5a8d0c5530aaa2a1a8bfca7b1d131c5453e4e4d8a1a3a242e08e4ca23b029c9b7424b8526092a867c09d24ad3e9e05391fc81a700e40694fa188763e827bbc0a726f93d9e14993669eb70ecc9a24f5780aa4c42771c0a303653b76054911c8f470a743d14ed98cde4faa715c0b32781385e01993b69c0701549e24dffa7524eb25d5c58d26912386362935691b312ec98a48cf8c6e2eaa458c0a123ed226e05a917e913300c4935457389de15ca44ac673234121be055886e90db02a443648678052219a22fc4ab08bd218e01893c28f4f029498746558ce249fa2e1c09b10c515be15e8fa688f319ac94740e181c24d3a0c4c04503110d4e7d5806f00e601b403894010cd219bc335889b11c207a413387a70f9e502445884790ade37fc6eb865306a638ac2e18e168adf11e433494010cd623847d588cf00da01cc038866f113607a413387a70f9e502445890e108da01bc32a8ee31eae2254023859f011a15bc0aa88d88cab11e433494010cd623847d5806d00e601c4337889b03d2099c3d387cf281222c4037865304aa3d6c7bb8edd06a63d9c2e1c70f11c911e633494010cd623847d588cf00da01cc038866f113607a413387ad101211e43d390e100de195476c8dcd0b86167c2bd856f11b1170e260806d00e2501c70185c311313b6632a8669280219ac4708fab00da01cc038866f113607a413387a70f9e502445890e10e1201bc44a859f0ade23642bd8ed9219e3d6e023820e912b01cc03688cf00e2226c13387ad101211e426087a70f9e5024458877f21c211b4037940711322254a0588d90b8615ba44ac06f00da01c444a808d02da011c2e28f5a8b8f1cf43c485c70365502e384870702aa160435e835aa81301bc038834aa80f1c1c2e948dd808e022246bc06d00e601bc0d18dd691a307a41334899919e1c1c039806d00e219bc335889911ba07a413387a70f5a4384404847b075e0edc468851d00de01cc27484fb0ae2) (ReplayFast.packedGroup 6 0x568e2768512ab3f1c6cacbd59724fd24a61b88928ab0f19c42f092b72b0d47b633892a50bbe088cacf820523d9247e38d891eab43068c2c2559f8dca18baa4dc6c30ce25582574c11302792b3e5678ae89833013407c4c01a936300460c4b2396462dd2acec19b0315566e012815129650eb628183aca9ab1b9ca6a559981c607042ea81a30315565e598854916ad05de2d9959502ee17525a0cb410a96155c59455958b6603f2ac9c7150e42256aac8c3632a81563e07192acab1b0fc4609558b8d061982542c6e3150956268419530ab0f517432a55858ce21812ac1cfbd1fa609747075581834606a41ac4f599eb23edc704825f1ebd3d667ac825b04c238027accdf104ba3d6250bc37506e2285aabfd15f26a955261b78a62aa6318b4a9891c882a7054caa453558a024d52a55d531295555f69848660aaf719c499948b1806a22c2abcc2bd05dd55de1ce8024aaeb040c0058842a91302c40814adfa91211aa1d4c3a908d52b3e56f8559159d55ce0d38136a30f3d346d08feb1d8e461c7d74b2396460dbc57e545d8bc219c433281cf2ad53cb615d935486033e647eb8d7f1e5a461c75942d3a8ba0b4c1804ad3829e1602567cacf15a6155456a556186c65582a58c11103554576aab915c92c32584a5855719fae3da412d8fc09ec73f4c7b1825b1f7935b620f84391ad955be3738a84aadb181435d82ecaad7095c33240db81b60092ab4c2bf058200928afc2c52ad1290e024915e8aa728c45218553146929160d3813c9483291452085a1147955a61638024aacf257c2aa8962a2bb2c341bb8aca980316946004315a2ba0c520a6c14d01aa06ec0c552578dce141416386be97d3166483c802501ba147a48fd257123e2fa2ab2c1152512150cab1c5030815558638685952829557e37390f2aabb020c99a555b822a0c4aaacc6bd062953364ad89bd064e249a558c37106ea2ac2574cae915c10c061ba832106015296a528b311696154c5b054a5a94a155c2aa8b2ca4af2ed45fc85531859247e2ab85551741247648f85ab1239266e1b78944931b26344cd85ab131d3f6692b94cc9e5f267c2d089989e473c8c1c183891e5d3c8e7ec83851e451d4e02b8752960301341f180f9057642b255fcb0106ee2afaaabc37506e22ae2231c56908c555560d38312aaa7163c0a78584aaa32d6c2d18b60aa9f16548f4554d817602f435f554b8cde1c3292dc59b24b555262848580aa8f16dc08e8544aa8b16d42ec4a5194a20ddc53255438cde0da4aa0c5950e1954fe4c5896d0a922662a9ec94b128e15244a6553b966615445ac5539a64e4c02a9bd5370e4a1c6c4dd553792ae1c5c4ad552daa5a2622a9ac4db037a176aa99cb33064e2a22a5bd4b70dd60c8c52b4bd780d204da485c90d0aae242a5a0cb270aa22d025c2cb850aae152c5c84b8597ae15445c2448389061c32a98c6e30c5554be4cc871b129954b64b58549132d54ae2008456aa53256439289b8a74b4e9416a55278a82069c29d55258d6a1472a91d25f2189548638d8aaaaa3f07042ed551d87361032a8dc243260a08f261dc6391875546683c90c4aa2f21c437a5509a9fe0bb2514c7210e3a28a25a7c4ed09d62d3a5a4c71d0e422d225d9c3b72a112cbe5d9871b165d54562ca85daaa2728ac38d8a4eaa232ed4a87c71b1661543619a931aaa1738cc1308f7ca7530dfc1ac53398b2a4ea40ce9338aa130ed45bf51a38db6468ca2d550796961c945fa55058b32147a5edc54f17b5540e37186bf27df17a49f747958ce60f343ca42218bd608843174a398b5628e2a80c3c70a4553b642487bf05b60b5406586a529da148aa7fc1f304020092201c6e5044617a4201862ea9fb101422754fb8ce612a2a7cd16b099d53dea0593e0a9eb152c4c754f38ce64d92a68d4d10f752df61db83b516f953c604c882b0b5d468e15a91a2a3bf012c8ef54ef86761be2a76c3af0bf526362d185a5131953ae0f4939104ce1ebc42752cd8c724b32a74c1e928cd539e34e823708a553969208410a9c70edc9f094e1a81617f2a36d46d0dfd537e270869ca9bb063c0c894db808a03e2a6cc6d729af13ac35454cda99a257aa67d4cf12c5030e061811ea9ab140c35f54d3a2121fcaa68d0e10ad9533e2a4898ea99b15344bf54cb8092064aa64c6b70df1531e202845686030ad418054c58ce24a92a61c6710c1511de23b8807103d530600d802307c552fe021823ea97b081430554b7864e2afa539c5550aae258a52dca73064a296a5f4cbe90ab22e3a574cae90aa62b52a54c19921255296a528b42a34346845438a990aa62a428d0d4a92342156453f54a99506155c54754a58ab22c9a56fcadf0aae2b4a5ecc9a712d6154c4c4493d927a245448b83251249295e5488a6f064a295a5cad4a529512e0e5ec8b95170652daa5dd06f1e9a171483954b9a95e0d5a5eccbd9297652e25eccbd917ce15445c354bb8a96155c5c954ab881218b249ed4ab127a2562a5ccb9f0a92301aa5bcbdd0a9a2e32a5ac6cb0da21b3457b54b3a95e0d624b0c54f0ab22582a58c9630aa2263aa57c2c905960092787cf0f070e3d7aa56c6d10d9e2b0249ec327064224f2a55c323064e24aaa54cae906422d82303c2050c0d529e068910b03654cde3619336a94b0c8c1938ac2a947102431754078cee501aa0fc4ef283d)))) (q (q (ReplayFast.packedGroup 6 0x32de36086c5131214340e6821f0d861b0438086c72cfe5a6c223869d055e08bc49e8911196e24940f489aead371b043638341127a339ab4cd6910d561abc113811d0a7e16dcb4a56978d821b144c456958d825052551c5551345248636186c10d8a1b1c490969315462402b49c641136718dc4d9567f8d861b04b3f89b90c6a26bab48c6ab0d5e1014a9355c586665712b47c113026d5a36b4486ab0d5e5a34089853ead1b5a2c03480cb0a6e067409b4aa38d821b143638aa30c6a2fd40668aa695471b0436286c717e20334551568b8d5e1aaca9356898d821bbc5ab86c12d0f1c6c6095685838217540d19660ad071c0cb40c4dd253e4a72b3fc6c1136957c601c95f0acfb14b42958d089e5f263479789a8a4871b141b49242acf749d4b3cc1a30afd47ae00d91eaacef0114046567583fe19e4302549d8b2e5272adfd5bf004959ce28083a8893b1b0c85e849d0cf24c5a6a0c05100a6015c6a0565580a20294147809885970d8c1ad82dd059603e2508d6552311281e5088719140d59c627c86e7022a1502b37c6c50b161c32a53c0b1294d58262cc9608acdb00f4044528989f24a22b2fd3290b22496e026851c9d9f179c92d4dcfacbe373c0b28eceacd719dc305534d890a4d32b34c0b9017a1602b33c5990a4548d61969234a47b136c91e56658d064992b31c2f9271559863828703031d597e0b38dceacbb23c4480832511dd556638a895aa7170a7410d520f8d6a5562853c613053a429a110c6e3044258540124b0996de2c241bb8ac69da7095c9fa8479041d392e29694889c8700bc1cb84732716379604d805c8eb302ac3ac4c958b2e149262ec3b30be9316e62e8c9502ce316a62ec16502c231726e9cdd302ca05846f24dd39ba6059c7694de19bc236e2720cdbf1c86058c7274de19c96058c7204dcf9bc205846e741b9813a059c431920f037106d60da87890f6d0fbe02b83ef1085596e00f80f293771c744dd5659816a040a748c0b502913a06748852f1d0135166a28d40acaf10ec2128ebc83b7076c12b5655a3220a9ab29d653084a108c6a656539a92109c78256518d2a138ab27c1a90ba91ca63098728ac9b14b42ae564b888e4632568c02900b91b3e36886cf15a159262c895730ba9591e03b8910970328cc03b8b80ac7b0064b1e434985720d22b22c7b910d9590e3b98784ac8317fcb0d4e03852e380ab1fcdb11b561e746d7563d80420f92912cdb51b4a369c6d692251b5d58ee480871d11fd44c68988100ac730a3c15656378b6e1752b1ad08b0bb558ce3f7874cac630da4337954ea3e702ac8f950c7807e431ab17c03f01f121ee1d184108c9318449bb879b0fc219223fcc7f907f2003c00a887aac5b25340d788f6abd3256c4d481af1205485e20e9216a7bf19acaf44e039c064f7ab15c7090d3958a62339274ac4f0494b12c0b7023d2956b128abd064e2952b12c325064629b2b11c115027958860528fb500b9587e02791b5041d58760d38540ac37013c107561186725842b0cd569004a035c177561786be0bcab0ac5e9080e18bab09c4dd08b1584633882032926425430282f10742013406b802481df03bc969560f8d7a1adc29f483b8b5e05243b9883aac1b1b94b05c5e70c55582683c851cac0f1c2c28f560588d215fa872c04f2aed15b6872856c964b2e0438d8b2485a71b5416956038ad23b7a57acaf516da0c845514017872e00ec00b519b80a2466ab00c02b0166058405181492b4e0172affc52b291157f625c9378abf712b42969378abf312cc1cc83f6abef111c92855f581660522918c43108e648c2af9c5c11dc51d76015875cabe30e5420b95ef8a1a0eeaaf6c485010e007423555eb8cde17840ff8604abd3178433055e78b164fcaaf2c2ff1fed4e8604d93a0abc71adc35a85810e160d62af0c1e50e55429625d81c7214906c605181b122a60172aefc3d3271d57760018102ab2b0adc398558b8a523a8293ec36124f93dde2568f76a4b719a4ac540838106496a3cac5970f293b661b08ed89c2f027c70b4bab8cda2eaa44cc09d113155e62c4959482a7163c0a953f586be55e210bc291042d4e4e29693f49a4b0154692512d80a644b2251c05327251286251870709414dd617c89c2a14b18548529374abb710b4017805c9e5301bc79455d9808243baaebc2af03f60912aeac5910bb5574e02690d101e9574601f806aab9f0d940fd82ecab9b180ca49933cab9703348b355c986ca1c32ae3c04d07c557160349535822a04ea303c2c7058a177c201933d0c0e457a91dd23b0b3654d4a0a539d9bfe4e72ae1c11b08161502ae0d07320b2109c6cf55bfa2be55ba531ca63159a0c8c53e55bd821a0c62a4dc6b50d6e03221eec67107ba52f291dc67129261b0ca4d836903fe0abc3058605051a1aec35985e300922fa491d55bb8dca088ca5155b995fa2dd41908aaaab6f178c1e58602ab6356c4a0855b598262ed42a48bf8aa8f1b9caa355b38e2a5332529c32514a556c638a872106462b32125c09f0495296e5ca8a5a959f4684a528321159d298e192832714c552dea5b8a56a4df026c93755af8ce20f7ca5e55ad83420c4aad5c31304521814ad4c6bb0d660c5aac3c06b0481526ea4d86710bc2180c30283cb07be07d45f4549ba936561aad3c7730e7154b6a9687152a7d56962ab854b172d) (ReplayFast.packedGroup 6 0x374e3348dd29d2f0d141274dd38c4a199435d83a703b2102c11386f7023a4a8c69dc22f1a1b46b4a0a4cd180460764ac283e8998f0e5496c4b898a5a041a5c0c4ad0b92107426a4b4f9a3e342c30a8cce9673013c1f44b25813638fa58cc04501f52c5e02680fa96231b0c362801b23692bfe14f805e95cf029c21b8ae3a38e135256bc52d0a523242559c1a101912a2654486110c263432544ccd10c1e331a519d16b09a1288e02494dc93df5a9420f8439189d277e1ce83e693bb056c9fb49438d06582a499c01307ed24c60df85d8925306fc2ea4915925224aa133c6c115ae19a413390971622437a47ad0e3124d125e24b84e0903b3a5c9c28f1684cf099c86f471389da20742b543ef86e20dd455942e7814a493a135c1e91459099e1338ad70cd21ad435b86b30dba1b8436f8b112d8e136c2e786ff0352068c2da826b0cca0d743d2846b0042007440183ef05ce0cfc9b943ef83160cfc03588f51a663904035953f122a250c6ff8d3a84d72b5c58886ff0d6616d40d181a90b9e136c36e96c70dbe1b8435a82670cd21c4c1f7869304d6197c3d2846b067e0cec11d80230042007412b937306c623d47208dd12a7e54f41ba96cf1262152449948f591ea4e7447948f591e623d42a488f6922b374c286841712bd240e2f98b8887df2b5c58881a307de173c26d871303163eb436f826710fa3904476c8f10e36240a43ed53f0e3654f2389c80304e6006c12b836301151b265718b1706de2d3225fcb1915ce0dbc5ac43ef8dfe099c17383ef06d20cfc07b43ef8cd2099c56b8b110dfe1a6437086dd099a1acc360833f05ce196c33480f72b224334ab59145047d099e33490df15fe2b5c58886b30b6a06a426d86dd2d8e1b7c37086c90d6a1c2c2cf86690d0e1474844865f0cca19f4349870b0a3a147c02686ff05ce099c921826f27f60f94010939884cf1334123870b0a3a147c026880305ce589c065831f09820cfc845823f03c243341b183ef164a099c544871b14d5099e16d87c10f3e12fc4f78a331702099a25fc71b1446511c4ed43ef87de12fc16d8914897f1f043cf84bf0f821e7c38d8a19157a511c4e743ef9a820fbc49387130e3629c2389c91b120a245c49188ed06ea0fc403b8e1487df0b6c3e087bb0f3e21f41f784bf922625f4a23890287df1c6c3898379129224243cf826704c601b404f82ad0f62210c4ef83ef097e01dc22e89dc93bf2ce403b89de96231ad485784e1034658a256bc6690d3a437c37f86b5033a2b5c57f870b0bb642bc0d185852c52525c11a93fa95ff1b04386966f0b2242ba4a1cdd112860ddc4964ad78d8219a4b68870d0d3a1a5c34186ff21be08bc36f86e10d6e5b24b63859f03525b2c2c4954f0346560457f871b175e2b5c58889ef17360dbc0a28ecd1ded2bfe5998abb164e2bfc4ed8b2b06ee0ae45a790e7828a439ab65d6c92d955b460ce96c90e16176cb6556cf92da1c6c4a356cda9fe0bc2b65d6cb16661c9c5d056cb8e361c6459656c98cd21a5c34196c70d3a1bfc11d885ead8f103c29a90dead8b10ac82a56c3a56e0f82b60c4870aea1e92b5fc02307cd523627c948cad7b16540e0929cad77088c1214ed780ee03340b84e419dae3902a2fc2af041d445e339945e9de70cec37e4ee18052193c6f287e10e813b3677986131dc13786277946a9bbf377c0b28ecc8287050c88b4d339a663782b5cc6710d314ff635b93fcad6f1f843cd56b59b5617cc6db56b382c606ca418c67710615ac633b8602ad5f0abc33a9332ad5b0364087813aad5706841ad428b810e0a2ab52cc572d4a34528bbd1770b855aa60e09440ad4f1c0434e56a58842342ab51c71516b15a7e8c882ac980f02c40824b5196a2301ab4bc6a505a946863f8882493774684b4f87152d2e4684b4f85550aae26a44b6968313755a8643595f8ad3f1b04b4ec9bd2d371c6c4ac5699890a138ab4bd1a10d8a262c36086c50e2a2622b49c5dd2d23441c2fa568d892a0f82b45c5bd09c95a262ae871f0ac1593e3f887e6a23b12bc88e5271814257e42389270953f1b0c36086c7153e033450655db814e576a8d0d3b70e065a548d094b7837e4a728d0d6952c9e468252bd4b714ae2b841908b4aac9f1c0cad2c1bf2c6d567e3808698a62b1c845a051a1a3421c5436086c52b3d468636086c5182656945ef4c23837e593a2a9c6c70d821b148d086c30aa607a45f79315184554d61999534ad0b08ec09c567fa2ca5a2aaabc6c30d8a33f46288d052aa3010c89d54dd8d861b1489d4cb78b6e174a5fac7032d0926ae36186c10d8a2fbc5fa864317192486b44968d2d2226ac38186ab0d621c1436086c50d8e1abc65b89212cfe549c8b29693003e0714b4b853f023a06940cf835929ba03f41a0893d195233bc67295e92aae5542b4bc6ab0d621b043638537034606a418e8341127a32146618ce50f463262b49c6ab0d5e549c20080cb0d621c14b4b8537034616e4ac081a901920c74b4956978d561abca9384010e061ac4382853f023a06940cf811906b203f4b49c0252d2e1434b4984472d355a4e03386ad0e02116434e83d1055e432cab551658d561abc0ce916492435a0c49081bd2d171c0cb1b4cb7ad2226acb458cb72d3126ae361969d2d3e5a0cb4989ab0c7626b2b4fc555154618dc4d0569d8d861b144c286371305)) (q (ReplayFast.packedGroup 6 0x2c2605a806f225a46c417d802d1a752c1e690808f05420a546da8db1034a06840d48da525c637041148dab005a016c39b876515871a248cb46f39e521a262958dbe8cff15e4333464d8c9a18945908db88c9b149c0118411161236e2324c62508210aa6255839708c1087617d8da4821306645838da502121db43e68105033636d46e18233046236cc6d882fb070608364eb8dbe821304140cd8db5032e4b8c10e82fb046636ca082c1051b5a0aa40cc819b032e4892082cdad1b8631646e286110c92010c6df867f024e04cc0348da51b660bf40848d27086a108c3cb8dbd1b7242d4848918d07361b8ca5585270d721aec08280af27e104266e186491b7e19fc0998db30de636b40938da505fa01a40218dc50c2204246d581c726ee1e6c3f093930c9a192c6dc86870d1217c41cd8dbd07ce1024994820c8cff36fc0218dc300d6422c2248dbd158636e2084cdbf1b8636b46e28611053e08dc11c8db11b661a2c08446499b8636b46e28611053e36dc6a48dbf085e192411b82391b6236cc084c6f30c9a215488d96630eaa042433f8db49a9336dc6e18dad0c221a2c6d8823b046e36cc6d596b526ee1e6c3f08dbf0ed710bc379864a8c9336acb5a86488553066c6da8199053a06740cb8da51b820bfc971821d0eda1f6c3dc9105276636ac11c81cf1b6608dc6d8838304360dec30683430d0a095c3438259055108769268dbe821302a46d4808f04361d540e38dab047236cc17c800d833636d2005c05305fe002c8a1810922aa004410e400b801600343b54d3d895e465269dcdb3045636aa69ac797216a041c08182ff25c606846da4d27853e4ddc10d8dab05fa08e46d94cd19026203c3b4957498e746e4437486b8526210a1fcc42707f221ac0314c19a482421a5ecc3a3210d2c8e85692de964306a4a384b1f80220852584c52d1b7d2b0e56184ad00ae2c8c0078b0916420fcc0ce819b1b8236d42df90991b6208ec58f8db30ede1bcc416856296432b0c2568b2107f92c8e56184ad16120fdc590c52d03323692584cac3095a1fdc89f90b510262c7c6d88b0916392c7e11d819d033636cc0cc8dc11b6a065c6d292e305f6479258ec0ad0d221352584c5bf160f06746e04aff8c261d5241fc1971b511d5e11b8daa8cff1a2c308800d0352370425e829100aa1d5c41f867e95ef184457f8001001a4432562d1a51b492b0e20e8dbe836b0e1c0da4ab58352174a539c279148528865108d890842410a510c4150836366a50fcbd92ace29cc2ac8980806f189401b841110f6397a01bca1f006e06a40cd86f7264a505250fc625257a397c205406780ce116250ec2ed21e2012c07a4a199b9e4cc250bc8f10e4224024dfc3871e35266e58e8b6692432c24590836f15ed24565788b6906de2c7a2b7c56f158a0ddc583456f86ea0dc455a453596120dd41b88ab68a6314c450c8a1f06ee28b2298ca17143a0dbc51043d18a6214d487a431b85ce266c4ad40378c4a374c95e887b0dee00dc90c90cb2582162c2dc909128f10b9e48a893e806f18946e983a3257a21ec334865705ce00dc18d801b044e0cb408e82bb25450c6e3128dd307464af443d86690cae0b9c01b856f0dee55a418d92ed27da007c1e8923f05e203d40898069027a06fca0a4905a2ba2c8a268cac306ee2c121e8c6251ba621ec33492bd0dee34ea18dc3a32ad21b1c08e8f2d2afe4a8cab785312ce60cbc8429367038605740d542e78c0a4e3c1eb93ed0456134203ec361217d00de3128dd310f6149c95e86f7074600dc0d3819d0b7214c429a90cb09b222541178231027a11641e8831b25da24f400f90f5183231cc1738cec806f374c312887b0cd24af437b807d006e343243fcb4b13c2033453d41bb91ea262a01bc6251ba621ec1178037023a583c95140378462374c31292bd0d261164117822910f6195c37b92ed0036007c0eb8cd108da122c01b8113027a07b40dd80fa806f149c209893d01f2241401b85c3a09214e435f4037806e39a46d98d351ca6396c053825f1c7d00de01b8dfb1f763efc6ae80310b7e447201bc5c31ade35ac6a88d3d1a4e35cc14c803700a6097c05084af10fd170e01580610e6e1ce43b287452912371c74c825f0b85241663982e7924233c203ecdd30746189443d92bd0dee1a1c17390cb09b22254114822f046211b4209845909160f4403e822709a3047418dd15f254501f600f821f00fa306407d8113037604f203ec1ed127a383c7de807d1cd507b6089813a80fb00c403e8d711aa635fc14c81ec80fb026c6f287390e821d1440b807d04be3de47bd84af09a10b9e6e9862510f614049468ad305ce0abc87192ed27da006c043828285cf18946e9887b0a022b4c9468669257a1a1c04591450d3a112c84890e325da4fb400d801f038a3d6407d8905022604dc0cb8e55063638046968e0905ce37c218dc31b1f8a3b940b289be863745ac6a4831b1afd45ae04d92eb226a059477349059eb2241472ace5d1a7239547308dbf0136493a482c90d11d6033448251458c4a374c43d8501251a4af4349822904624514976801b19a211628a2c50121c704743504ad38b1e2b4a6e9c6251ba6104472fc3a72405391e6e78e4692930e141c38dcf1cbd246e4bd891b064e2522857d2f71cf53a0e8578e8308e636f2857c47508de36ea766c23108b1) (q (ReplayFast.packedGroup 6 0x12d40f1c65b1b7507663b29159012200346d681e31b6a07646e081a71daa36920f1c1a5034206a46d292e31b82465c25a852710f636ea0ecc091012e00346d684b51b762b140cf8da70cb636bc0e58e9682871c1c34e400d88c61d940068db1046208bc6e18d21050636cc31381e31b6a370439e8789028636a4051838507f206da0a1c199043a079a006c00d01520294007cda902123482006c463001a36cc119822b1a42370c6d5805103c6189c39f8dc10f720a0c6da8293262636ec0078da5033236a41c3926d041a36bc32d8dc4801f00346d98233050636d41498d2103c61cfc3dc8dc30c4e370439d8051028608ac6d584630ee21d9425b81d91b8a36a40cb800f25c60a9c9e9825b1b7241ec6d7428388c61d940a181a5034219fc6d292e31b7212dc0818dc50c9a4bb2007c199032e066c0f38da51b4e4b8c6da837306de040c037814b0b52450a006c00f07120e0c0068da8801f118c40087650286003c3da87b70e7621643c481e31a4204241168da91b8636ac0db85bd0b5a36e4141825b1b5e133483d860d07a116b633f8db50c4616b46e04623834e068c6d292e324b116b60848da907f317046df42838b7a370c11681090546118c400814318b20a0c306862507a316b46e284b71b4a06940d38db51b821c4425e82950d010a0e1168227099a008c141840b08224234034844907a24a84726890c801f0c7c15181430c46003c6dc8245039a4bb46e1820d1b89003e3118d2103c61cec02884630eca050c33f8db505261dac9f68dc30c1a189c6e084b92286003c1fc476b863e0a8c122462388c61d940a18109045a36a46e18dab041a37143118daf20f636e402b867f1b6a196c6dd80730e5f12cc435467f834a06840d48da525c64f4c6e0446382861cdc3c187b110aa078c6908109046608c41168da91b6636c46d58389015206dc2de8463099a36bc311c28f04b63b72231cdc3046236c41198db3021236a41c480a9041a3714116860d0c4a188c6dc85ad10da58e46da8daf034a06840d4937b1b4a369c6e08dbb0a5e118a2d6c6870d2236f4273844d1b7e36dcb5a876a841b0a5469d41e39b86078c6d882291b5600b41fa93c700c236a421381991b72369431284b71b89078e052867f00c5050e11181431a42078c1148db11b8602942d6873724ce018c6db8439084e08346de45ad8286078c6e186271b8234841148db1014a08ac6d9805105ee1f643b283f303ce36d46d48293070607641be8da5023a04444a688890b5a21aa0f1c1431a42088c17b8dab005a370c1fa87370eca0fcc0f143f580b601840538433084e36f46db820da12236e20f1cdb5028636ac0f18db11b8608bc6d98d21005a0bdc3b281e71b520e149e3873d0f9608320f3c199032e079a0f1c1431a4200b417b80a500b61cdc3ec876507e636d40f18db3060e370c6d2877703b220fc6d343f3834a06840f3c7db1b49078e0528383052628441bd825904b6079a0a1c2f7021208cc11881431b4a04e40f141e79b5e0d0c84141e39b6604246d48db10712370c0f3852703c6041a0f3cdb3021236a46d8838903ce369c0d18dc10d1225320f3c1091b520e248e681e38eda1f341064143845a08cc94b822305ee36cc0848da9046236c41c480a91b5631640d2819f061a0c4408e81111b6a369c0c58887122e253447894e5111225541498db907ea0fcc87f926303c6079c0a14627834e06a40ce8da503b236a225bc627033612dc6d446279b6a0a843138109046208cc6d48dc31b6236cc1c3868b01520bec15687b50f621da43ec91cd06fa369c38887de8c4f1cbc0378da7032e189c6d4472f9a4236d415086271b52065c0ce8da71b8212f4397802d1b5608a458480a51b611cbe0ce8dc1097a065c97182a100a644940528db1045e370c6d99259216a1cf4030867f887636fa313c1d91b8512de0d081a91b4e370403784b7097a08c41198dc31b6236cc14a868b01520e249b087b9055912de0d48dc1097a06846d38d2101462c1c37941d98cfe36d43978d21014607646d5802d0eee016c6d3873703461d946e08689020d07660ec8dc51a42028c6da86271b72109c25b80631b821cdc0d187650fb747346d3467f83b2371469080a31b6a36c414983870cfe0bdc89c87db0f7249a48c982ad0686096434390830d0a36bc31283451b7258fc6d384b70fbf068c6e0467f9a4236d41c3829301462c846d5802d1422096c6d7907b099a36e4306865b1bc636ea0eccd21014636d458381d91b4e068c6e087110fbe36c4345867f10da0bdc3da8b210e7646246d547df9a42028c0ec8da703462c1c6da87df0e5f0bec39747df9b6a370438880a322721f6c1be83850e5f08bc6d9467f81460e1c3ef837c8c4f2c8417b8d21014606b407f8db50c4a08a41158db11b6604d489c838712aa1ee43e6832b0c763d9a25bc0a3084e14bc25c8753052608a46d841d9960e348403781d91b72183c25d872e83b306b407f8141035601bc583867d1a423164693802303b207340ea83d11b561044313912721ea12dc33f8dba9a4f02d46da8b071a422c2425884b71b7a36ec6938dab005a1ddc02d82fb0e7e36cc3dc822f1b620e1c69dc68b0559349e1d18d2118b22c8417b91831b6e013c84884472aee457c30f956f08112c860d680ff1b6a08a41158db11b6604d41c382fb1255) (ReplayFast.packedGroup 6 0x104c00781d91b7200346d68105034236d414e82ff0126183420792bd0a4e36ec0399132820b017c690800d1b5a04141488db1042a00346d680010826017c6908105052236c411b8dab038e369c0028dbd021236a42e284af03b236e417e92090eda1dbc88288410432183420792bd0a4e36ec2b485ae820b369c0028dbd095e003c379405f800200146de84371b7d00060028dbd001e00042578dc100be0a9c690405f9b7e00346d680051b7a00042578dc1035236d40d38da505fe06746d481a325c6003c2e4800b83c644c2000c0051b7a017c6d480011b6a06940d081a91b4a4b8c6e085c51b7e14ac081876f102e20b4437871d0ac500060028dbd001e00040828d210016017c6d4800d1b5a015414e80990f12024c6d281a71b8217140f3c1b703c70e1c1c282151b61024e0068dad000a36f4007800b053a44ba005c0051b7a003c0068dad00de024c6d3819f0342068c6d28db51b821a24005410580be36a40028dbd001e0a9c6e085c500c61cf43a08789102e31ca02fc0051b7a003c000800d1b5a04140cb819b1a42369c6da806f053a017a007c0a70156003a000c60d03b236e40028dbd001a36b40008d21021236a40f384491b8636dc6df86110b9237140f181d91b7200146de800d1b5a015410d887b0a4e087404c88431056203c267846d2196159c2dc85af1b81087600682971b59086e0028dbd1b763a0c1cb84cf10221d3c23041e783b236e40028dbd001a36b4205840f257a00741cd83a50a4e36ec250806b00e64bdc0898da51a4a36d40d081a91b4e161c6e0856916ed0006000800d1b5a0a741098db5096e0fca000cdbf1b86118c000821c83c701c403981e31b5d07660f381d8841b105490a41d9800a36f40ec8da5033236a40d38dc10b8a36fc2ec841d0a52258c0898b9283cf00146de84ad03b236940cf8da700de00346d68055033236a405581a51b6a0a748a1913f034e37042098d3d0d0e36fc29483fd11b218343428dc483b336fc0028dbd095a00346d6852d03b236a40828197033634846d38db5014e21a20ecc0051b7a02ac2e4820d0ede1da440b878723722e02002c1e71b620014690823b03b108360068dad171219fc10641d983b2079c6d880051a4200346d68db3043636940d28db526ea1d5a10dcdbf000a34840848db303b2079c6d88dc3001a36b407f82fd027208dc6d581c704324e4c1fc8db9003a45220ecc1e71b62001469081091b5200346d68c590f2e1e6c85a87cb0fba1fec0ec821b1b4a08ec6d983f524120bf46e08da70202041c0d080af0a4e14bc6da83131b720a741c2837b081e421c1be83290686008c1d28711059e0b349238dc4843706946da8dbf0f2e1f2c0f38db11b86001469081091b5200346d6823b1b660be41c289d6842b08ec6d941d99b860014690800d1b5a104c225844d1b7e36e46db861327b214a429681d91b81079e6e180051a4204246d4800d1b5a0a4405481e70826112c2268dbf1b7236dc30983950ff2086c25c879b1b821fec0d383fb0a5a36920f3c0051a4204246d480a91b8600346d681e709ce138c2de85930b5208542d686231b6a0e1c0db87870f920cac6d98239025636ac6d282ff13850cae17c96630c760caa311c1a9021217522d6c1091b5202a40068dad0f2e1e240db8dbf07120e1c6d98db5025606a46d28dc10a5634d22d4c1e709ce138c2c9800d1b5a0a446e180051a42422c03593052d6a59ac00e80271b56071c1fc87550f261e340f7825b1b5e19b4253865b0cba3714a55868b185d0fe630686130b51079e0028d211b861a1c1fc81e7042a422cb5a94c312c916a68468db8842b00346d680051a42370c1fc8dab038e0a8c11e81091b5202a41488055025636fc6d282150f6a21b46da81a10352369c6e0806f0a56450c69a821b096a1d546dc8dbb0c1a4af210ac00d1b5a0a443b49155042a1d5417f860d0c2636d46dc81a1081e4b8c293810287f304246d480a9001a36b414882391b660e2415687b50f6e1da43c481b707ea0fe46e043f58352188c6da41e79b86001469081e707ea53146df9091084636e21fac0431b7e108c6dc918d07364ffa0f3cdc31b6e10bc6df41d9834e3692002cdc3001a36b40ec80a31b5206640cb819b1b4a369c6da82ff03ce1e8c3b690b5000a441439e83f50c1a4e2a141c69309cd005617f8613084e14bc8538015227907660ec800d1b5a0a0c6dc8613084e1fe414e8db50cfe12de887806285070a0c6dd807303b236fc231c00d1b5a0a9c6e0843b00c61cdc39d87651eae36d40d281a11b4a14ac9718102850700346d681d90506104c2238db7005e118c6e2821d052f0a5c32d8dae843b00346d68055224a01bc6d3819f03420872231c29f15ed0a0e1d1800d1b5a4af485d860d050636dc017843300ba1cdc88d91471b5e179c32d862a8507472495e847f09c2138c99486690bce5b0a0ecc091050637141538dc1097212d46dc8dbb03b2104c21992bd1b6e11fc34184e283b30a0c6e28091054e370425c8db903b20f4639b8062854f00346d681a70352369476a8db48507024404b800d1b5a12f46e081a7035208765628db48437025c0068dad0c2612e410d8dc1034e06a46d2820d85fe36d20ecd11b0eca025c0068dad03b218348a38755043636bc008820d1b4a0bfc6da81a915863702106c1a71b82))))) (q (q (q (ReplayFast.packedGroup 6 0x174c1b485d50332066c1b2903b20ee2514854960f0a8603dc38482a705ee1b9c18e94d511ea1c4474581651c5e57b432f4711a076149c1b487111d1e3b240b280b1180e38cc3b395ed04e61dcc8348fcf068a4d8a4a2d0a92c1e150c7818ef50e220a9c78386e7063a535447ac62508161374342431ba0ee40ec1b4836506c21c2c83d85b7131217540cc819b2c1e42a44cf8945028a3bd418d92a311c20c7c47a898aa10b13e496450818826017283dc365124d41de1b486f72881418627c9093259123d647a9323105d26263859418924b262448080cd124940ee3858fbb1f7d3f6626e93009f7f1bdca0a4a69aa9229a27dec36f069127561b8836f13a92a2e38c895094ab08cc18e491594aa2a2c59e832115b90a6614e82991efd23fe4d28957035e23fa29ec50101fa067c29e456f8ade24527ddd5790b6650627dccb950b093dee72784109ecf03140ae4f61980230827aec0d901ce0092561c02f15852e060558b809eaf1b14a464f2d80e25952794c0a500c505de2ca8176855311bc154486f8d5a21ba106c4ad0419125e2e68496840f0d941034edd8b2e540274cc123218d3a5e339923c9ceb074cb204ad181362b42734c6e32c29397e29495fc9cb70584afa4e598b164a1272ac17d110d394e33592269c9f19a4b324e4d89f2597a71fc5910a492c068688b009c0b02c48884e0386c6566a6fdc6692ad537c604f92d69bcb1654acc4de38d8e3cb25cdcb91173616945cc4dd3a76a52226e7c44709c1371e02590ee9b8b0274b594dc3889636fa6e0c29115fd36fe09895d09b7b164c2ed4b1f8ed2455458f92549b1f012c01280f325de083c1e596089b0b027c96a8078998f10646634a218d6a4fe2261c4c31442109420e84171b0d130e2618d85086210a46c74d85a07610dc6c244c3898640f26ddc5910ba521be35986bb10dd36e62c9867709ae0f3c24f4d918bba18dc2a58d909b6f0e6c8904d919b22434a6dac45923ae115a6d9cd9121a936c6071813e9b5f19ec9414dad9a4a4b226d5d1ed268d36a636292ca9b4f164ca304da587c241326c8d31f103d35ce2ee86390c2d06d605481b48987130c82a4af985d603da553d6bf041d298e61081451425297e5318a79154e0c9452f4a6394c62b241938af894c70c841918b7087ff298cadc4213813600a402d87370eca1fc4036805109724f4c29791250026041c10983fe9abb1b8c2a0432f865e586407290f09aa32d3406689e29a9316e45694d3d8bc248ec69dc3cf271d2eae233967b0a1203d40268045175534e6342865e9a6b3f64a6789809a4f165c28e4d258ba652a42ea4d21856e0b62639c1cb1c053166a6482ec8a2f1b0435a8517272e1be261dc66d26c930be335860a985b00d41dd963300f52ef60f488470f7a5a5c2fb42f385e61ae4b144b8ba382480a0dac1b510d92df65be8b8b07662ef260bc6bb058e0b1499e938e97ff0adc9d24bad879e59aa5d2c63720c11a86350934102364be25d1ce751cc238e469c8e4f277239625cad67902b92dde92084089643006c00f80f49063007c01194c110620f9a584c04d24192c1e17492ee924723f44c280cd12452bde05293c707125a7a571c4b90b8214a41fb91a10ab92b5696e811e958b17cc0309389077d2b0e2188aa3abe6454c0054a5ba3e6442c8ee475d81661d72508c4b525e1275e0c88045031d270e0288291224923c605e940e907f0ccc41f48d98a3e233e35e84fd09fe5b32200c4010dce13e436283d50892457cb56955f21ea0092443c045010d21be920840c90d7142428381f890b31b1cab486be907f1b8c11190f32ab6045435e81a90a7d20465588ac09003296c40047df980230b210cc219175a1f7c322863f185d1f7e5d687df186920065ca8a988ff32cc456a8321150d1f7e2f88bad18751f7601182568fb719cc84046558cd2195402792268fb319d40fe94848f9b13e427e95ba8f6f19a4b328ecf21964dea3d8d5cd29264a1c99e94bc8f47044416193ea8f370edc2fa479787b64f923bbc683222d1db615d832f01ca0bc23b5c2bb065e4a4a3abc369031d1bce38595a48d13012c020813a8d030aec197955e8cff088c18a464d86ca07ec91a46278042007407946239546261214bc2971c1637cc12d8e048c372ffc2d28c168b6316c44d389890a8e265a2d8c5b129ea26022d8c55523f90c5e35a86bd062d16b636190768b530fc430d44c3944210b46c844b78cea19ec27144638d8e57221fdc3cd19290fe635986b521ad0fd63af80d087e73ebc17f8ec686fb02d48ed437b82820d2a195c66f04a61992179c4672455081e10380f105e50c3633d955c85cf19e40ff92a4854f0b9c18d837506ee250214bc2971f72097c7b0429784c209747ae424d8342567210ec6930561086e055923284332e8c4678ba517610856242808a83cf1ac438641e389164c5a0ecc2bd2c2d075e2e285b0821311fc2714105886e16fc571409983ae0c3411340938cde0a3202fc42725b1003e25b8102801b4d8c25a91188017028c02e400585360932000c00d1b5a00146de800f0002017c69081091b52024c6e081a70352068c6d28db51b4e4b8c14e82ff00de44b4261800a812700146de805f1a4204246d485c5095e003c0068dad00aa024c6d281a5033e36d46d3829d00de02643c481e6812700146de84af0002) (ReplayFast.packedGroup 6 0x164c74049e593ce2792319c63324c92aee15a8ba494d71b142cc91b48ef71dec2b84a53828a53424a3d141128d1fe652987f8832745bc0c94a5394a62aec1918a6a94a70c9c52947cd8d721f326f2c5991bca038c0e08a0b0bb617540248495034643aa48cc91911e5279e4f6854b13cd44963639124a38f16548dac363257d24660668918a3630edc4ae51a5857a0ce4ae74e818cf6118a36bc4eb0dae17743544633a39218ca71dce811c75467e9559516a3330c8c4964b2da9021c8438f8b2ca32b01248cf51938e4a2c9a5c8c5691721079e1b081e683b3078406581d8a313163423381a10b052ece5c68bb3174d460e2839605004945d61b192a6a2d7470435f516181ae54228afc58d237d45760f994ff0bda431a8a4c673213d45161e38d2681b703ac06d514192d60c944964a5394a62a1a104c209051936ce1da85dd1b6544e635e90c4a26f162495f5133895a0fda81cc56708d5409e10193fa802b12e400a4f9da0723e743099026a1d7063c401818a9d6b43ac75a51318cf60a32887d10f2cb144be33a8462a25b14bc7645127a1d63aca892c35f0fb544862c8929ca23b09541ad4355809a532a0f3c66f03ce4a420edc6bf06aa076a873c4ef21cd44663428660941716642924a018d8a553428c8dc693f728044fd85ab1415445e92e87910b2645d277ccf391df2058473f5111ace64722886c0770001442e021806aa0db41b494c8dd50e0e4a941f2506d87ce0f8c33b92a49c8f1064b624c25a096416c20a906e9293374461289491c8d3c9682c906d083e41ca775cb4116ae15245a540ad815a3baa6ebc06d00e6375a2bcc57907513bae0558f1c8f9302a41c481b70f0e1f241944a039426280c2d589fc9c173c9470581631dd5441e3738541240a1af487951058cea46b287fd0790a4543d626e9414a1e75354adf4fe18a5a14ac7f050eba1d614bc2959020a1d7408c2969030a1af015c25d9140a193143457143bf8a1a00e41df50c78d7e141e28485068eaf07042ca87568a0f141c0124b3b8e421c7459d4f538e2a21fa78bcf531e82185478b50bfa53e176a853d3a3162e182224dc49b24e53ed617f919305262c7c3da4e459cb6569c7684ddf8a5a003a612c94906da0e0c6ef8e44930f152c4c34bcb8a1203225ddc52b2cb12dee5bd8bbb076a2f2a4ecc0a51f6a499a4e6c9cd04fe2762601cc03184942762d185a1172d3a9636291d280ab014c02a8ea4a13305642dc80fca0f7010c1f450778a0214fa72ec0011cba09747304c41987e310431a8c3890c30974430503b8a5a57e27ecc19f03153da685b96589da300ac9e34e1786ca07ec17a4d7392c225aa692c7072a3d34860f48ba4996f164c26d8c068f370edca1c879a98bb14a42958eb0980f12948cc849e96bb1c2cb404aad94c617748834a638c72177462e49e386d250d24eac1990bb5250631c83f10dae1c24422884d10a21ffc6b99459087923167d6894a802f1bdc00b94148fa34cac8758fbc89ef13e428e908f2ce10d260349622863b385c89b912a85af13e494c96711eba0e6c28e416ba2be00942f788e0802f0da41b280170dee05ac39080cb2652504438d8bf9019a284a0b5c31d002e05ac1b782b90dee40ec1b4836509ee548419082d70f761f3c531834889ef1c8400b431d802e0c7437b871b0e422bf227ac5b721c50c7627a870b0b6e175437381990336583c111831c89eb04741d086e70b6e150c38585d30a7e1374ab143a18dee4c020b5c6f702d50d2e010801d01f505ae1b093b1002f0da41b283610e0a09644a08e4d2652421437b83a102d6005c65b89d4802f0e8476887050e160d841b283692076005c4a086f72652032c8428e4d09f2142c2de8527069627845ad88c7118a2dd40a28cb71a4a2b2c8ae96750b3e45842b68b670abe1f443ea84f709ea209c3df877f1a4205bc01995e0869705ac378801682d70d844a08ed107422ab4382870b06ca0da481d86f72652032c8428e4d0e12096416b87bb0f9e301c0b589e11ed22d6a0b5c2d70f861dfc3dd87cf0e2a278c5ae816b028a06b41a585db048e42243324aad85660ad415b88e115593da65ba81452182457465bd25711c203cc65b915e8743250437b83a126013a2e2059204874342149948e4d06d20d9438583a11d16432405b85db253a4a1c9ac4e8b8d6613e47454ed186ca1bdc8bf4e8b8b6e14fa65bc39b2ce1276e38294c50bbe0f2caa68dc692831bdc4a04989833217524a0d27f002e16dc38585d50ba640ec1b4836506c21c1465b86f301ee26240cc819b0a86583c85489410dee3f644ed8145272a38f437394d5063a088c2054e3d927a0d0471e4cb78e16174c37b8b5b0aae3f6459549db93c2155c4ed48f591ea1e1a2b6c56d0691005e3798016980f427438a8b0e94c71c6c5314a65959a1c5456549c7938e0c9c4e949d5955a2994191909c939b09fc4e649cf80de15a425a94f0928b07c40fe80248497059412548f58ed2596213fc9d504fe278a388d0d1162d0c6e720944084ff0ddc4e7401786d20d9400b932904fe1c2c72680f3016e32dc0ce906084ff1c2cb1b40178b6e0d941b480f7063641dc81d852706c21c2c38289890ba617540cc819b128a01bc3888eb31da2014c05a96592bda09cc13f918f216a40a47e08f692036072400b47118e0a0d8418d89890e16)) (q (ReplayFast.packedGroup 6 0x13bc4294d959bfe3652801c4fd0a3935b66b690028a9b269c2a68996a0174e24a8450039aea402c2109002a9c347b41774bd3a9c23fea262c4c517a5549e01491c490a70fc442950a185da0bbc02590a0a9c335c420d8ffea1ab0ed4a7090d4a9a3534417a55218dce045483b514989b642fa082c029095e0412560c327158144a6423881b0bea1a8c2894bb9837e36f25dbd6bd24752a3600b966e947b36f48949148946f28dc2a58a3c95030ce410190b294ff29fc2ab8551151929fe540854b14fd153e5dc854f176d547e0598c72952b07046de4a8f952a2a342a78a8eaa2f13749455503ac22080c35d9584aa031bacad854f5a5fa503c74054f1a20a4c02728ce51129544be2c4912ea9cb1c5459f54dd8ce242529bac6c726e9509647d942512a5520620683a50a392d9604d8b64a7131af4a405161857a4582978c5df25e1474e19691d29f7716247dd41d7895e075a57ac0ab15e94c7e2ca951ea293136c8a451758b1e45d2918c5b71261485e2f193889baf01bc6eb4edd89fa3b72769c1cf1da5381619f8138975716345d54ac5805a2b124e1c0a51385287615d8a1c99a3014c6684105814e04125b2c035246126d60158e04842f071c10b4729884e1ca2418c01b106126164c289b495eb12b490b4a5d94ba2bd24f9c7210e3a2d945de8a288aab4c7c2aa854f13e55346026921ca99f19d46d454cba15a52fe02683e8a97b0ed41d9896e9c2f385cae780f10d7a4514ab4493b8e3a24eaa38d47125912c4e1da83b3162552ae2c990bea9431c54a5054a98aa22532a50ce810aa2266249dc93b064a255aa48d491172e152c5c754918aa2155c5ef548d880e5062a40c2bf23da1e5cab4547989fa5422a38c3d5078647b4a8c546180d24a2ca9583e8a8b309e404449b3823e589427f90c4935b26cc4d6516186720d7c8b093f4a89f04b42ed4987930e265254ac5550a962a525b5cb6b0c6e30daa23c4fd259150fe09f80b7027950b631b8534980719d4a164bfd97fa300aa1cd105282950d61b4807f0fb14b5688294169243056c2c245358a6a24824c8c6371321301611b845897b7513c5ed461b8c36168c60246238c4618dc96a52d78e0e42fa3cac67309b248642cb83cd25ae1e52563c87b2941297652e8323064a29da52ecac7064e2972a15c24527da090a075c4f92a4d036e075820103e6036aa0cc6bd2a4d03ae1b3923f05ea03acab440db86ce036cab482ee925f06a40d28542920f241c497540f8dd64ffe9269414a7f3164485f46898d12083a9f7c3b7167d4fae39096a2a7b31c8438a8acca58b19dc9624515819a14525bdc3b116f54f1e045910ca7434a44956467b8cf63a927fec0e32742282a6b7c4231af535b66b68d6f084e3ff29dac4f90b2e45147ae92989b5b16dc6d653a5864a254a9d0c709038234945219260a4eb1f6ca0a42898a0e056493a428586c219d403e828505121ac49cf943ca733056cabc4bcd87622f329cbc71b16c92bb6322926a953b2bb454e5395a7de18aa9c9c02126a54e2eb36819496171c84585538987925ac29c2d54d01e94dfe023804b03293f062ef937f0736528a4dfcfc1137e3eda9bdc50526254dde283857ea5f7080c91a4b338e3a2ccc97d52e3840a07d40125213a54a524c10280249b5741e46d542098cf20822599d2e30ce2505c59991ad182e484cac991fd25d5484e33887b10dca5314111823524254dd61b39540a6cb1c84a4893c09b573d748624b33a5c6505c6d586712b6e2ccc2ef95bb26c713e427a5213822e0c626d5d41725c62ccc37293470bbe088c6d583c92426528a09ac1bf0269484e5f285df0ce2136c94d9213080e551a9acc41108a54cc603483330489495e36185e124ad3b167978ec4978315542a58bc09d8b38bc6cf8ec527423c0a549ca93064e2d3278dcf1b1bd6097479053259c5e3c0c0b18f4aa64704441bf8312a63f50ac4fa53138dce570a97cc8fd035e268a909c671271e484c30252f789c20faa962c3d9258a5272599c7150e422cca978c5e31d152cce5b7863f16654b7e390863725bd4b8e971926b8e4249aa4c2c9850a96264a975c4dd28f6475c94552e38e4218dc92392df8e2a2dba96ec4d90ce6165c3ca83cd26924b5e43d94a10951052e059814a9db30abc76c52d5934215544c152cbabce4aae0cf92a7832e04f294fc5890e19305631f8c329807300c60a4d498a023522948c4fb0b164a167dc80b90b092f9633486830d2d2f6e5ed8be4a4db1c2434c5269808a0a328dbd25b236d47b607891ec8bd7165c2f5851f0a3a0f1c7ae45eb8b2e13f483c8f5d07b614922f4c5eb0d7217a47ae851ea4b7496c28f5265a6ce06746de52638e0e1a6292cce4d07ca421292ac04f297d44161579104a49f26642a5898aa49b13746dd819d2241491e97e923d84461b944a152338336069409e522780ca09025b5c72116d5489638483589b6307046d8520d81720572904c87b08a526964d2854f132947f61998069037e588a529ca5322cd47b606f8024a3cb0b1cade517b8e3a45ea550caa1064e2da28edc1110625474e10f81f304811db6100876c8a07140ca8151b5817203d28d4ce812a2145be33991a89b5b13e42c88daca0ef16cc83b47b78dc61eda6dec4db1b792e4e5cd85a30b562e4a740c7151d01450633a8369287d3a063908b3293cf) (q (ReplayFast.packedGroup 6 0x393c374444197a6388217ed0e90dfe0fb49fa80cb0dc614e492981bf246204f4260805923521bfc93f930f09da0bf42ab82ed0a26207c3fe8441087e18e4a3f443f96da1c6c61f42fd905e207c3fe8445087e2bb4263408d8c7e19145f5405580ce07ec54090e9162642cc8b0802327ea469415e8b370d8e2abc37f8ba1044e2f4411b812d02463094374935f23520f842de808d059e49fc02a8eeb0a92155cb43405580aa2bb41768f351ff63ae47ee8f9f05fa1f2202ad06700aa3d3482d8faf1fd6403c718807309660a441c48eb2984b56042a14bd183f617d40334ba1a1661a0c31682290cd21a625b5c7152a1d24ee5b594991276411c20e904096d730947239043083e40f249dc429082e415a2fad23316d507ee2fa81fb18b217d4a0a89e70bea07ec49d930085db0bb42638bee8beb2abc37f85f504064b3a2facaaf2b121b1c3ed8067166e56245d08aaf184e17d426e946125d517d62fa8a0fa4d651fa2fad1a900ce56245d083e1155e1b1c95f8589184e2cdc04683810bea259c93f83b52039259e322863905da384c5e88a4b00ee283a2fad1a90a6a259c1b886c90bea0ed4a7b930e984f56245e78aae97a7510438d8a2b00ee2cf25e7c669274a2f16341944a8a7b16cc29e4abf8e2e4e5a557c6ff26011b26482855706e31b2455f837106ea2aba5d0c0e922712cde100930c9627019c7d69414935f095c91544c787620ed45e742ed87660ed45df42e3898e55aa033c2e32b121bfca7893012b120bb4171806704060b8c17695892602019c4d784dd17ca063411b8db4935f0b8c17695892602019c10081f309ba1b1c4d7818d0fb60fa4602406789ba53440338ba08c7718ec6204adb9de65052176c2e305da07cc100958915b341e4a3849699f863f6c12e8e1c92cf15bca168904928f309c7a8901307123fba49dc2af0cea50ba367c9a7035e2562176c2ed057e1af4171947105da1adca77941485c74e74171461f882a407217ac41f08324062177cbc515b60dd459b42e38dfe0b8c15e93f522e642cc100820303e6573cac486c705de03d490e895d01720d641ad958121f2066c2ec861f08120bd451e92bf0b1211ac72782270dd2553432c8d95128e259c80286ce85eb54b40cd84e312d24624b1d8bd3264a24ec4ce42efab121b1c2c8959885c70b8c0fd95d725610b8e17182ef0d6e1be417182f50402080c0f9900b2a920b8c17a820323520bbc100956903e6402c1c095890d8e2b643ed82a7135e54b480d8ff7297a24da56cc20323520e0456c8c2f054e58ec6cc952d1625366635b948d20ee583c10c8f6721363be46c18431162530be160811f05625234a1542e3a0160b8c10194d1185d0b8e805921d12ba1bfc8d4900b243a0b8c0cc819d0c3e10246ca461f8d8e42a2171cad92352402c90e83812b121b1c9808dbd01160b8c153861f0b1217349068d992a5a42a6b0790a90a865424542840a9b334c847fb461f9b7a1b1c6cc8d950816187c20442e3a0162c8485082e318652c4e80d8d7f086640ca56ccd87235117d62ee85f514c60ed45898ad906de2cd2958cc592601402eac4900b227344e4177500bab12164436380df28f21474805959b033a4afc958559bab12164406f94790a3a402c36392bf09c6176aa3cc6bd28f1402e1e3900aab334afc9805291a92e4a42a46c6b72919562637f9414a83314d431c856ea6434c84b2e53a59d9e179c72786832b1126be01085ed01ea0bbc9fa86b71bf60e8ca0c4937935e4e9449b520b8042162c7dcc4691f7145ce0cf81a506b1446697c89549ec335fc20d90209867095c767953e96d70af495583588c772dac31d8641186530768b98c1c9e13095c88c446588ca48aa613c5bb1e5e38d46d18f5124163c2260fc71f1351186e30d8c1f0b42303a600c61b184d1f7e60087df1ec2168460954bb9d8e416ca5d90730a5e263a9d7c90f0e32244a9ced30500d600fc17a4bcd979a2fb29bdd085215a4962857c02126f53d5e842839b24b1293652486431499187e363824500960b8c0f985030c3e090a746c1990a8137fe05a800e9b3359442ed4d8b8ad236626c4c1a51565361e6c58d89087610bc21a8d869b2b4e746ff93af1b29092e7f58f051f9a40cc746824b1c613a0e2f38503950a140c0124e799d0642bc73c4d9d8bce3d5a6c5cd891b1610c42148d9c9b17362c21b90469217242c488557580420f9aab7c51d0e0e18226cdc13926d936266c48d9b085610b46d04d9b9b3610cc837556b97622dfc2658b9e87e740cc1f99186aacf067c18946338cd21a0c31954e197862f542d58bc69ae706746dd4a3f947e293a4cec997133a16ac4de454d8a9a35ca5c9cd73172616ec8394961aad253822a6c9610a99558e2cb84a6aabb15a45fd554987c20f9c1ce866d004217b4332825701ea4fd2a9fc22704814016a9f86110c264012a9fcf890c1e3e529c2d1c10cc125a64b4871d12d54b3e338956c9b13412c82184391b11444e02693849aa7354c7bc84211edd257602683e68d9f54b44b5896512be2574367919e9e6f390479b4a179c82285a759c09d22250be696782f92bca3aba17cc2fd05f23aca967d2cf1f31464605282ad2322016aa9ec40f27394876010801d01e92e8690e82f4973736849108e3097272e4c5cd909d174154ae015802900014e2605181b690a7) (ReplayFast.packedGroup 6 0xaec14b8ba101e2037c8e088e097430ce414b86e70e2648d415d833b247e42cc94b92fd1642487412b8baf17422f3433186b91642095c01bc037023a4a8a01bc1a9006e4d02331c66908d6198a5e6cde32ce637ea5d7c2bb06292e8638585010dd62db655892a3033e55e4a0a4b13a52e48d438582bb247e42cc27d920b23da087c5d0429786720cec94b829701e20aec91a870b25fa1bac5b68023043e0c5435a851d16260f925d0cab10626069c5bec19f2bcd2db619c833b252e0a5c06f80f1238248d497e870b216641e456dc025283a37ea14bc713067248d438582bb067648fc859929725fa19a4590921d04ae52fc14b803f04822b6c58486610cc611ac576c6b9156256a40cf81a70b012b6e208845309863a0214bc33b06724a5c85982bb247e1c4c5908257243a59dc91a870b25fa19a459980f5016e2bb456d846b1bf6198cad4821d033606a414b85d5275d2b6e3858ada963706a41894aed86720cec94b82bb247e1c4c07a92350e1659a42da941688a7114c118818c8e270ce491a833b252e0aec91f90b325fa1bac3b680d70d021c4c0efd1c108ca087c0ef8aed1617136ca0a4aed8e1619a4922865b180d11968e0846500491a063b682bb0d8e1a0410f91c121e51c4e19d90b30d8e4bf419c82bb252e48fc91a870b0eda035c4b786690e26008c10f85ef15da11ac581865e95db28dc5764713867642cc36392fd06720aec94b923f246a1c2c3b680e901ae1c4a584c21d04891c4e3348257270a25bc0128b8b26be116c3898a3715da2c0e10e823c95db174ca0b4a378352476a389d677241a032c599830f06222b6c10e8297048a04b40d5859f0e261c5451b4adba17e505a389c6eb261e1c4c93f496fa38225bc35a928508d2009410f91db156306840d4858093bf00942348b8a9373581c878454b96b2152c5a646a1803202f408d93130d4206a4951498783e6141c7dc94fe92df431c10f8314878f1c241e3935f010a558a379d209093d134638e8b0a86770cb419cc6f309a2015419c833b1379134638d805506720cec4ac80550672556225fd08524fd0fbe25f83ef09a12596a4b93a0926f36a4a0a47fd8c725442379c0550672564a367c4dd25ad14f62c892c924b6454215ccb0f05722b3228bd6ab06ad0b864c389b885bf162429e42bf8d9e240202ac055057e2df455742c1843a24dc22942bf85be2abca81805506be2abc16f95890dfe46a4384870b06ce0d9428b82bf0f22019417083e105820e0458186f3081e2ac404690170846406a170c4db213e277c60342bf955e0b7cac486ff16061bcc37480550e160d7c1b383650a2e0b048d483810e12103c3fe83e115da0afc36382e116111bce02a82df0de65622408d0b91b7a175417683e10346384c80d8ef113fa1b262a489f6858346a41b889050d9215bc38a83b527b21c849d286d1161e14d440882b90bba1aa4276930f24a611a429e42bf85e21aec15f82c108ca00940328c3291b318e49c3451785be03a402a870b11b10bd611b94de85bf2abc02a8b7d0dfe25bc557851712ca0b7c17a805506ca0d9c384941509b62b6c3c8804313be42aa56dcaaf0a2e259416f941509b601541af836512de0bd43848dbd232a42ac1ce83e700360804619496f8dfe0bd4557851705be0f6c76e8adb00aa0d941b387090d8e505499484db0dd2233cab486bf0d2e195c65b49658406561435d82f085bf2abc16f86ff12c90b7e17a8adb22160b7c1f094c1040654fa16fc6ff05ea01543848aaf15b625bc88591eb2a7e1b1cb1e82df1646145ca0a93290dd125be10195af16d90bd637f82f492cf1c6447c42f5955e0bd44b2cb1b00a924de43d841100460e9c6fd42f5955e537437f82f49217257c8d8896485eb2e8428b8adb155e01541af838106ca0d9c8d49415054e242c26d8e97257a0bd2485d1a9054e0e045d787911216259c04689371fe1242e3c883812066407473b8e1d12164c74286807712dd2ebe8d482a707021ff45d4d2bd08162dee0118444811b0bb4046863f16f52e8628b80550e16149228bc055155e145c5bec6ff1635145e37f805506ce145c3848adb05d601345b68b3700aa1c245578adb05d6145c0268b6d282a0b843858b7d229247aa5bec0df009a1b1c6d686e9215a00925b6d49300d654fa59bd21d12b9145e02a8aaf0e165624b4095d100aa0bac1b3851716422b6ca9f451780aa0bac5578adb0e1603c4ac496810a2e42148d4806b2a7e008c2068d9495b72abc02a870b16065a0456d4b1b8e162c4eb40941496070154557835f06ca4e92576c20304020f841f3839d196d2bae09f819902752a0684590be8ffb2a043fe8f609563409480e841720652a0680b8d79084a406a417d0b90bb520462b7853528320dc46d982fc8a2f1c2428b92c88a47233c29147fd8862105c6bd47dd9e563f541c48ff28513119c14447c987ca58f4abb85ed1a71015636380552b12165495f8aae8c3f1bfc2d8461b96fa2f322fac6110c1e3e5a17ac5f505ea405c215901e8beb409430f902e81b70e8c06d44c781b617b4232c7dd08c912fe58d8b6306de2baa222c5ed1bf50bf625f881106ee2ac458141fb975e2ed431b8ba880ab01540fd8b13224a2aba033c61b1801015603381fb00aa01a42fa40559626019c0fd916115020af436380550746490437f8aaf05fa)))) (q (q (ReplayFast.packedGroup 6 0xf8418896770576036c36387c9175224dc06b91c1128e095c0128dfb270a4d7c22d9511282a2584187899b102224ec49084c1087e3d6ca19499b9612130a4b0ca370ba61a4c11e494780aa24dc91a870b043e474c4e08313035224a4a0a493780aa48d4385920d0c9a59dc17b952d1642487407a8257016e198c0358b09217e2a02467c46b1bf51f2619d8055246a153638588cf16bd0c4606d833b00aa0aec94b8201264e5a7418886b90d664704086907d23650c462a6833b00aa4a5c0f982bb0c9a1b1c6fd831126be11aa188c33b00aa4a5c06d93272d3a1f24116831102751f26612969c8a9b0cec55745238676015415d86c70a46151406f80f12382251c37093ff0676015436382bb0a8a03c406f91c1128e1b8498045458676151402a45238676015415d86c70a46037c07891c10a9a19a499389470f920bac49b4947862a1afc10f90788f930cec02a92350e161934813854d0a4603c406f91c10d6a1f2456d4921933630e23e4d1eb0a39153629180f10676015407480df2382409c15d80db0d8e1f240f9840f20f21afc370821912421f7c2dd84df0a9a3c945c949218b22233a3e4c0550c9a48d438495870e27087c784452386760154326902721e24a5c384870b03e6080429187130f91242e97d87090d8e2c0484a428b84a20a2a06dc0db0c9a0ce2478c6eb2b0a4c02467c4e3217d036e81380da8f9737ac7048d2d1bf237249dc8e1881b70cec97e80db247a01522a2c8cf1371131e9b1941486b71b9c15d86c70eda1dac08a81a921e623c401283a70a8905ae2838ab081df131c10081f301de0bac72380f481df1b1c10082bb03e643cc35c80e117524d040d3920481b7036c37592fd24ca5052070c4d9040207cc15d90f12c5608a4232811714422acc18940db86720aec19d80ef01b60d7c1bf956706b1036e0b581f30402036c19c833b25fa19a4070871306b60bac6d4941681c34bf4a0780db86760ce40b580ef052e038459986eb01b654b498283e11215036e19d833902d603bc14b80db27ea4bf433486eb1a1a19660f98669046e1964a5f91bd21ca17b432f86931b69196611b866908aa11649a9887b074e0ca610e865e852f08040f982bb0d8e1b9c87983190bda046ca7f40dba5fa05ac0f9820115d603bc070833916660cec37582970652546c0f986690d0e46b406d85b12cda4c1c6004329846e316411b8455185e4d4a14bd2fd02d607cc1008aeb01de038419c8b3306761bac9699457052e546c3348687235a16c412b8c00852f08dc62c9309046e19a41609393270903be070816b040207cc97e866906722ccc15d868706761b1c114822d052e03bc83c945706520d7c6d48961038617b447086bf061e19642dd8f2f1c6a404c7f78f51206e368c014829315ed19662c5846912410ca60b5829706720cec11480e116660aec97e86eb0d8e0ca43738de326f650521add0f10e1643fa194d08301de515c1168229040207cc1ad83290e160bac87f83e52c7a26ba194c66921e236a4194435ba0f219a48d689b9065303bc0e180df13be48342dd8f2f128d0a5e0b5822d04520ce4070820103e64bf43348b3305760cec37586c7059e31041af93f5065243cc8e080b906b6196414b432986520f8462c432985ee46b42d8900f1fd602245cd873d0f960ca41c1837f206531060b58229067208040f992fd05761b1c62090f30d7239dcb158e131752551c2704e778d8e05ac1008339057607cc62090f306764704723d0f10d8e0aec87985ed0d41384e0b5822925fa378e33486eb1a19287687882bb0d422872620d2fd02d607cc1008aeb045a30cc22a8c4098b354b4485d53d1216412a06dd35308aa111406d921c81c3038419c816b25fa0cec3758c59196f4494a0a4c59840207cc65b8c591b33119408691e52b5a526a65bc20103e608b45e98c5981ae11925e9c1110275038619c868102d608040f9833b01c203a483c89b88e270f94b1e957708891a0615d876b022a1a0406b85051565038619c833b18b24c8c19d92fd18b205ac0f9820115d61c4c6198bd304ae0ce4070945716661a1c740893b043a4c5460047138e26035c0b5820125fa19a4983938498b31c4c0b582eb06720cec1168c5905764aac9d449dd86fe277262cc16b045a1c4c06b82eb0672038410081f325fa1b1c57590831866309c620cd951d01309e9758c2698671044617c87b0889309e95f89df0b391c4e19c833b0e263096088813903360c4a600cfaf1c623f347f5809f0396097489a4bd380d20b041214aeba37a0fa44d7d0e508891c4e19d816b045a2baa1e3d4e3167d0a5e114869882d74bf419c82bb06761b1c94b9235247e1c4c14b89af0dce2f4407880df078e05aa5e8c2bb247e42cc91a92970d8e2c8412b8bd317a22c84373870b1802195c8799113008a53ea5e9c6690cc2491426c8ba9023a48124d7c2970e260ce415d833b247e42cc94b92fd135e03c406f92dd08ca2e8610f9586950316ec76249af852e1c4c19c92350e160aec19d923f21664a5c97e8b330dd62c8412b8ba1175e1acc4d792e910f62f4412090f9138253ec1898a81033606a42d894ba97431c2c5d08bd30cae2f44600c70b0cd243e42524bd38dd62c2c9224ba19642095c9748ba117a31364ae88b0897432e8459b8895046236d25d0d0f929f50a5e19c833b252e) (ReplayFast.packedGroup 6 0x1c54a37826b055e441474084c309d319a499944c3806e504ca5a87090e420adc5b78a63155a213c27487c522ce032c8628d5084d719a401b836b1b521bec38484c30e4209aa384c6eb27622c3a37dc03728251a86111869f80d20902340c1e900ee37b233fc06909c519ae0f480771be5198e28f925b0a3a58f407941fb8dd607ec3228c148a9b0bfc2a6420986ca082232cc4fd22890fe61fc90de8c9b276c9a34401880259c22cec03723a115b62098eea8a9b0a7458f454588662b12291c715037514460f48aba89870adc5ff8ba509860edc0f98bf28a0311ac19544c7a65a4e42261c3b707662e3a23bc3b70bf9119638e87211692434c5aa4453aaee4dda222c5e111e111062f0866b0f4a19921ebc7150e42152a1bbcd5114f90d9e37595b2865b1baca08927f065a4f021add2f12b090cee5a0832714fd0ce607d813e83271664076819286630454978432f87ae0f14701432d819a1a7c28886f4863345e478042eba2ee488215ec25506a2032401242bb8aae4f82144c5890b0108065df8077146907ce3348bc483bf0ddc0a2856c81e319c48d640ef808e516206fc0df179103966058bee81c3007420840df8a8e2f0a06dca0913ee151c4fe40d797ce0edc5e44037867600dc19c82bb0dca19fa01bc339264e4c0401b8cb7006e035c98094150ce64dd206bc33901ae037c980832d0c9a00dc34080ef17a1035e98080370d8e036c06b82eb24e9035e06d803726020ce432682bb246a038406b80e503bd038606f930127f60ce491a870b01b6193401b94152d022cdc51e40db81be00dc9808339065a193406d929703e608040708ba908ca03c46cc822d17a503c69328289038654b42dd87df20b23d2c4ac92f9132e0fc44b540df8672193498080370f2a0cb42a280df01e203a423281f31741095eac68bb4840708a48b74055a21608fa01bc33b006e043402a4037806e0d9c19d86c70b2a4afc0b58054821b4c9ca0a4037867600dc08689dd00a905ae9639300821b00dc19d8055057a043485981f304021b1c87991c102360dfc951410d86760c6408682570b3a1c1c0b58037057a0cec9fa90b32b9e080c98086592359095e0b5833b006e42cc0f98201065d05ae01b833b21660af4ae794570406036c12b805502d60dfc85993f7033e4aac160c22d0625095e0868591282905ae18783e12a5a11044de410d8d8e00dc1af9598806f0cec02a803705820c64086816b04ae0cc4385858b1642487450e43318676015401b8319021a0aec2808b6c86334c9c02a410d806e04342c49414852f4bac980410d821a1b1c1ad86c7021a0cec02a82bb0c9a409c01b82970662532c1609235175e1c2484184450d72199443d8318888b0aec3638aed0d7d0cc608686c706620d6e17595988663043419d8037052e015432690270d6a4a1423494bf10f61acc16092350e120cc418c83131382090218cc3190e250cc635a8ab0821b0cec02a9297006e036c10090f10e160aec4c38331021a5a72198c15917950b0619d8055264e0b02178c71b13fd0b0619d80550c9a00dc1608501260250545d4954682d70154878870b252e08040f986e705761b1c8ae811b02d64a8a14bc0df01e20a5a160c2c105e2035c19d80550c9a00dc3b6833103e64c0498389de86630b0417880d70676015401b876d05761b1c91a870b12dd0bc619d803705820154878870b252e1db44c382bb03e6141c0ac91b28583036c19d80550c9a0b04a9682f107c20c3c4de83312cee1102198c2c10676015432680db05e226f418783e12a5a4a5ca2b844085e30b0419d80550576080c97d82f10e12574c30486b312150b0601b8545204e4a4214bc58b00aa261c589403786760154993803684af01541a4819b0ed500de19d8055052e0cc416086811642487401b82eb143900de19d80550c9a0b043738331052e1a0412b9083243a2c8436382bb06b6532c01b923526022f343318445161227042259204888b3b34b15435b852e00dc19d805505820aec10192fb0e121814a4987b10bc61a8214bc0db0676015494b90f10e1200dc16095c5052e08a4686952884af2ebc02a403785820cec98d833b00aa193416086e706620d6c9808681243a2c8415d8baf04ae198c590921d04ae233c35c803686b70cec160931b06760154326929705820cc41ad83e101b64c043408297175225ac1168d9486b70cec02a82c10dce0aec10182f1175e087c22280d706b5111619d805505821b9c19882030576242c178433185820cec37d833b00aa131c160432f95b25052188c7fd087d0c3e1768bb285830cec02a9327061e0c44291833b00aa193436382c103e608041759301065e035c9838c2685830cec02a864d061e0c4491a870926020cbc034876d01ae4cc48e991c1004a095c6fd8661073a0b02197d30106760154291864d204e0c3c1888b21243a52fc46786b3175e30cc18cd0f508a50c3e19d8055264e0cec02a80db0c9a409c291830f260207cc18882eb17520c64197844508b60f84065951105da24ec260927f2866520c23b85128633036c02a864d05d607cc1f082bb243a42844de8319045a36545b5431986321acc467430f8676015432683110a46409c06d9235061e006c00e803f04ae0cc420583e10a9a198c58484c32a210c3e19d805506620cec02a92350e161c2432690270a46)) (q (ReplayFast.packedGroup 6 0x128421e85dd05a21524a6c44c5a47a1112232c337006e504418f80e1026a0f1c2228bcf066e17c4253843f2a2617740f4843d022a5484932930f061e13b42fd884d1042144c06580cd2d5204e221ec43f0942119421e8b6a894f0cdc93f44a1ad0e2d5a232cbb5182630fc21ec63921a90e2e8e4918d094d0c5e2f68e8a84232a648fb8a9083e32f541db8bf8826b0f1c222843d063e0f1c222821f066e03846f285910be21c7409a8675055e07c41088223184604440df89290346131418b925d045a4b241468699075e278c33e843f0ffa10fc7059387071621145ab8b3110a230c42d441f1855e07c412180650942546210fc069098904d61e3831f08ca087c27b84fd20f23d74032813489ef0c7c07083c708ca088c2f88de50b22022c19b8037218a4b2419284c5046204b42ea81a3062250cca0894411c1619ac1c58a2a898b04440df813c88cb17c401b846509421c249648325048112866f28591006e04b474c8b1b0ba911962f880370b22431429284fd064a489c1f24445866e4c02171c2e3185213145d8425784ae30fa1e3c337282907f6111943083272f042a740e1806e0d9c01b86f1063e07f407094171666064ca9083c70cf61bac98092650b350f1e39087150dd64bf4a08927f145a4c3c54a81e9078d0896162821f2abd064e0c984f7276a0b14112955e832743b40c9826a81c300dc3788619088a07f45999417248e1284740806925d603841d784648943128492387210e2a0ed4389832689431c5430c8a9281c3135c2c986f308a2349443d84a101c202123bbc0692d764994158476d8d9650da30cc4450dd6505c21e9300888b00dc30c941703fa2ccc37884450eda4bac5a48b3b076e11923b6c6eb03e64c02222c6191d02491c39086170e2a1bac222927f0e2736445ac4465a69e28a4232940b27211bb6a8b806905625aea30cc037282e16440fe85f1063e1864376826b0e2652dc97e47138b220c94964852509fa3d740e6870982222882376c5910382038c9c58db08c33505c30c8b5d25f918660fe94171bca0dac13585f1063e0c9496486b50f4507f601b81fc83e3087c0f8823c83fb1bacad9924703f9100e372822323ca100c4a286a083fb505c0fe8017063e4bf433a82af220a1a74ab281a9212e1ac494944458e2a0c9a0fed41725fa2ccc2f882af220a45bc0fe81c11bca4e7c1f08cb51a06338c1c486170c3107f6a0b92fd055e45bc8828b3303fa0cec2cd41fda82e4bf4157916f04d607f40f891050be21b142c8949f12ca111227bd2190b2e13da0c9d28903520674aad822d2c4501fe03f81928cf7045483f84f4864f2a941938b6e8c331c54a994617876a0ecc59a4135822204d22fcca371b4d166e37587150e421e5459f44458b221b1495f907904de431428e80d90f4a2e2a186d2fd0dd62c2c22292fd08860abc99f866d061a196c34b4445a5fa111426d9416888b4bf401b84448103166c040936e8bd3083c0e791d88a2f163c0a99182899301a409e44c38992380a221c2730e2a0cb6375803707fd0bce1d785f884e700dc13942b9a04a18547cd42738dd64c0413986370c8a0d2438a87211d021ddc5b74273a5fa1baca0a84c3069219b4375859304e60bcc22194b5065a19ec00b924d1d02145c33e930f0e2a1c845b782b916b21774429451789b6508a196c4c30e2a1c84196444389b619b4341942285e70d84129949f0d62145a139c4db0b2619b4233844321b21294024827305e605645c544c38dd6130ca0a44c984aa52e2261c34909b6111638a8be50985110e2c6846722be1abcb3d443d8b2e4522200c5a513f10d2601b834885770ed415d43498e42540438a8e8904d6078437593d9282a4c0415a8ba516de13a40f98e4f0d06179c1149530864b47acb0d426b888a09ac935429f853e557c1118348853f1af427a426b8e26505c38a832504d61e6c3b686ed0de21114200831f0dd64c0414f86a125d50a7e22287090e42164459982f71d020a7c37282230bd218bc3e6853c853f2d645b785dd14c60fc4422884d10a21ffc30c8617087a110c14f84c10992016491b840f1aa5100618f908508021c723cdc7210e2a0c9413586eb0de21e6c372822312864c023cdc03704d62ccc3758795a4fe2dbc2ee83770f351db638a83250dd600dca66476b876e144a38ecf572ce10d2608a92930e3a0d2c0d4819b0a860d24205471d822a4a4c0cd8138864b1c4c01b832489a3522c0b7432584d6134459986eb0e2a0c9436294130e424c04a0a93c10b22527c51693650e124e9c9c894eb019621341238809218a513435c845b24051c2637583b30a223a02192c26b16661c54390832d0649134639084d08a234ffc98044d189a219bc28887150dd64c04a0a8da9220a0abc00b96af1d0254ec5ac8b6f07662504531451184d613445998715065b1bac5a69301282a0cb488285571d01134638a836b0e1213443758a7d056e14449808bcf2829134638f84d1160a19a46d4470984d62ccc38a832594fa28b45a68377076e4e9a135d41704d64bf2191c32506462b02192ca71064a2962135c6eb006e56c4135864525be07cc740426b8e1209aa389c71528dd1c2676c87150e1207cc2f38e4f0d0654c4274808b045e4d9470847098e2a3b6401b84c28a232dbc6908a2c89871bac39093d928222dbc2888a2c84d7) (q (ReplayFast.packedGroup 6 0xe742f0957f182e577c86f85230d7e431c284857d039a073c0fb93d727be1a4c088819925de16c40c5824b1c822ccc23289c48a4721ac42c410b8216437ca0a4517809e4c5ca1e81f70a2d072e7cc8d7f204240c481988771fad042e17286710bc2577c72993fb042617c429181f5088e4f7435a844d0826013c3d290e50a2e463c0ac85812bc6153c0cc811902161ba437581cb0d2655f20e5c0b70d0e498c32d82a71ba2072a2a7c5430356526c374885d0dfd148e11481cd2af6089a172c6711ca617849fd87a52d8613ec10995e70b160b921e2c5231fbd0dc67d1852b1d3d0b960fa91b6857b1afc85880c521c9084e72987a50af64fec02781e12d820e741d785e10af21a1c36185f1033a069c2da85b91b9e1384209844d2bbe084cb5c86830cb64cdc40182bd27da0f1437590df0dfe1adc172835d0a9e18641b881cb1ba20cfc57c461982be072c1b8c2fd06e2151c1f741cb8e3a34a470a8df71c0e37f470e86130c32072cb5b8dc08e3b1c746bd8d611b06355c6af861310c11c764338ee112d1153e18f86eb08261a1c1f987cb0a9e062c065871d1dc235fa38ec37107de1c64988866194d229f22a7c33f01ee2e8c720896703750f1602786e921624394aa690eb026e16c479b432f966607f215ec6c3182e1afc126c6e12829084e72993fb009e178433886c30d261a54330826f219a0104a5782bd279a291457c41d58bc24e3a0a9c195032202e4b1741518e161c1c9e1414d8bce1a0c7278ecf029a54c40ea8151274a50d4a1041518cd21b143759560829b07cca0b40818de2010433984d901021a842f08d3a828f153c5fe8c0c8083051c3508041009e1bc4b0986f1028e1a840258047260e00748ba8041009e505437b846b1c9e4d4a0a3c6c30ce2051cac89306828f1bc436185f10826057c0e78e530bc20f1499e80af0e3a2374223844d260e0d0c1978151034a066c1bf892f049a06a40a6954d02a611ac0a3869308f1051e34384e90dd24fb437582130eee193c42b87e10ee61d040a38f2f1dd23ca46a547779e5e3fbc6d18ecb20be1e9c6ef42138eee193c82d8e311b4241cc7d782131d8d1dde42b88550ee6051c77d8f030b363a4a38ec6710d3a08d4ac4471381c224f2378c6f10b2a4c1c1b193370d4206f49bf46f18de25052384c40b1b291bce0708a5c8de31bc498386710d8253ccac886ff046a4bda378c6a10096011c98383630de206f493046f18de21b04a7984e08de30634376c2350dfd1a860e78037041d1a260f492228cf7005c146869509cd0a06023880311ba0a0484b466ba92256d2325c0a505221ca230cc4270c95181e255846f10e517e68768dd524e5166e3b287f10a5e12e449993d28a9f2ff460e44838a463fa2240c4810905148e7f08ead0a523aa2290c9a9126a0dd44a844c598ba3ad2253d62d131d10062e0898e871b0064aba4367a4be1482198c61324dd0a5e35a8296864f03847578d7105ee39ac97380b126310a7e7c484b91f21038601b80e0844b148c49242038b46100208bc62726d5038608b95eb044a038499387150405089608b95eb264e038410fcb670e36080e5508c38822f0d9c101810d022e1bac070831f0cf60e348fe90af043e2edc222421f844a0454932826b0d120cc4338829e84070d9c086831f043e04341c68367022e1bac18f84c5094e2edc207820301162ccc38a83270e423a049b28b5907e2389a262c11701c249aa21ec5911b5641e41e5851c871b4bf408b436786ce045a16bc4d7295505ae0d49554822f045c2cd83c702d50a7e16b81150d86429ca9a8065004a441c1cd8602822f166c18f816b0ce20a7c2538607022e1ec214fc59b02d619c4086829f264e0c7c1c692eb235a137421e81bd26a206a40d395aa887b153c2d4438d8b3605ac14f810d264e0c7c91d8619040650442508671087a48ec93f808b2a2617e4a88838d2866510421f887f098917e6a89951109d650cca2083b10ef9080e9fd81bf040617e230cd2650b53246c488916901ee24949e3429f8b36043418f92c702d619c4a4995af2b6e36ac14f416b863e05aa16bc59105ad166e070932728fd153ea03854e83fb07f4488454f89ae36e433b83cf158e427a262c3f100ee0ec400087111c3d07f64bd80f7124a022c8868900822f045c0fe43c78ce2524c36185e1078e131227bc67129260f7490b8024898b19c4a4993fb24ae51748728e52894f1b949a382231f81119649280f71cb9111638a8aa0887b21bca8e86028807142497143c78586180c302804f21e50d56abb84a4866f28d406689c4862b1c6c60443118c4e3b7209ac59901da0d54b3340e181c21b849be40e1826a038401b829fad36533214bc6bd062904d61e38337026a17c418f829f06220a5a14fc29f08060b0c1bf927c8807100c14f82c3066e04d401b80e1063e10f41bf9292887b49fc222843d28d22a1a21ed27f088a10f4518863914951116a088445087b07a421e4445946228ec6d98a4a88070a7c18f940504460694a31429f863e17c409a83c7053e0c4419b8297a3fa0a5a188c03708061a8437687772c3d0a7e262833701c20c442228465078e0cdc09a80e10be20b44187829e85a30abc8b7429f88ca0b441e3831f026a11142f883e1006e0a7c681939e85a3038419b951101c204d426284a7066e00dc1da843f2822) (ReplayFast.packedGroup 6 0x11346aa84130772373c7c48f8f0a361464026850b1f16251c7c884e512d2149c4b6d5a10b7525a666195f913261fec6fa874110063ca434a8f80928f0e642948ae313263c4472a8df48ac346842b046f989c20ee6661865907723e2437c83cd009a146424983d92122592c85d8ea5002e1674120908b01b208f414193948df319646618f871a4e4b0435a86bd09f21be45bb8c1908223554a038947034e06947c8920f12d1251e35a86f909f23a74510896d128e3c424b6c19d1f2225a63ef830d028d0ee67c7846d0a1625b478889691f0e105c1ca8ae31f2206a40d181a706263b7c74e80b50a5a040c3b3876f0fd220b41dc830d0ac125a64b68f111f1e142c23f8f8b073226344cb8d55084a25a24cbc1232115264e2128978931b11fc7c5896d1e223e3c2858e9d131a26462118f92931b14b41cc8ae32bf23e443fb90b5034625beb2c8ede92db3e3c4b78495079a146423f8df51f1625b485c81211aaa3a744c3c4250a5a25e6b508ad092db3e3c8458d55084a065c0ce819912da579c7c89093131925be7c78f87033a065c0cc8f911dbe3a742958f691cbd25ae788896995c625824b3c50912cb14b42948e9d12c3069c7c84959932626444cb494788263e3c236850b005e002c39b87390eca1fa41dd8013232e14ac2dd8f90928306040e1493f81de090249ec1991d3924ee32d8f7e926f06647884935814228cc03d49339aaa10dc7c7493188563e4a496c165123524860cb8f109237065c76f4919895e24460ce8f90921711d461648f1806e03da07cc03701f1233e23a94f9116121be05a8e9c90d73e0478891a71f092186b008ede90bb00dc07d485789563e2a42ac5272bf11f0e2948f8e8ed7058c76f46a3886a3e4a340c167245252222d4cf8f0a4710ec7c943b183463b7a1bdc5c11f210d7663e870c85f3091c1bd42019232257a0b8d52d05f235b4496414381c20b6a082c1051262564a082c143020a174c383946c820b050c0f081050ba616242ca8dbb26ce17640b885f1061e504410089f1178e2efc27680cd0a26208c3e281bf12360b6a100d4111b764d9c08281710be20c3c0a181e10ba616541ae820085ff274c0668ae08403080417f876b0d4650ec2fd42ff971a0bfc42787c505b60b6407082b515c10bfe531868317e1080640f882310961f1495d4171a82236ec0a181e1020a174c2c4859526ce0bfc100817124fe03344f883b113d905c60a181e10ba616546dd93670bb206b40b893670ba604140a181e10b2a17640d685a916fe27b4498852305b61f0c3bf8ed703fe28c22d4d367040217641d881bf12f508062e9858904022d6c38d8c20840336ec0a185d30b2a4d9c2ec820106bb510c93f420183c216540d6835d1046568c0b8c9f7098a0b6c3e1877f02e207fc10044c581c2295a1aec1e1035a1e043e282db05b2038415a81ff06b90bfe1878a0d18362fbc27680cd0a26208c3e282db05b2038415a8aee83fb13148934143a7f604146dd936707c2050c0fe8fad0dfe08ec6c396ce83fb174c2ca936702860abc04581051b760f842c4830f03fa432c49880f7124a39fc73e8e7b1cf210d45bf41438286174a0fec93b29862a1c5d38b7f13da28c41878680820b24c42e9859526ce041413585890e0e36ec2ec80f703fa46b4882844f08b2022c0cb8199219608c411d819b0dfe0c4c49285a91c7a39e47338e6d0ad22f1a0fec5d30b2a36ec07b9367020a09ac20987070bb246b488282a30332066c0fe845700b208c411d86ff0b52249473293e91cae39ac7368e6f1cc638dc29684b9038e184c17f913c83fb174c2ca910526ce36ec082826b073621940fe41058ba6165438587071b764d9c34385d910aa453442b804f126208dc22b839b032e2ce443282350e2606640cd95ab29660a9c0824857980a21562e987072359214e1d78e5312f10c8e0708323152e2b941908b5690a3422c09c88118092422c2268495231e290c06a80e307c24a1cb3a427b807a09f42e79097100609ec26b968500d51ffe2bd846a8ffb13843e4d39f09c51e9e86d95848f4700dca08479b8036596a3cac6eb16660d023bed2ed004619223bbc0e1153a30d238ec0a322fa462a34bc3ed0d2e08c411b90051eca3e4c85290148d2f35dc3078d748c331e143b987870ed202d4b2c81490a4e16e62b385ba8aab02cc2a7c56910750cde19b8a148a4703848cc896a8a2f4c1c9fd4509972e1c6c59444038bce393c8e493c4875714a42978ec684ef1084201424d8e362b22105cabf186d044633883ab08d6042c08883ea83ef082c0fb8024822309dc126867107560442232c71b127d04060588100880754ac02e42778ce2042cac286570d2d093633885e10c0a178433883ab04ee1c2c12684030b01036e2aa80da86bb274c50d947715b90b9660f89bc84ef042c3388be52cde4adc10982371f7e36d2082cd6b1ff238347fa81051fed09362bd857527f619c408593370d2e195c13b865b271e0e7402780370b72069c1258ecf033a03bc361836b25c608d40c595ab2a9a1bfc374424ba95e0d72109c10b0ce21a5c32b938f0c0a1e9402782130b1215ec9ab42138b6a0a240fa8506821719c42f08e5327f6084c3d2839d02161374b6195e702230564971410b9ca64fec3d2821305ca145c085824d0221037e06f8bbe8223394c9fd804f0d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e9c78844c9927a0f461bc815f1f1a3e3c00384130a561e2c6aa83d10eca13240818f1100062a8a3c5cf8f0a5603fc1bc815f1f1a16fc2cf81071f0e001c20984491f12150c4b9898f025a3c421bccf8d1f1e16fc2cf81071f0e013400380e906f23c448518e9d0a5613241e88d55089204b42a1898e87a3104c1e844c98eca2eec48d43d1814e0f421bcc00701d20de447881ad09911dae07491b50ed623e21bcc1071f0e03a405b816883af460440941079f1e3e34003841301d2251c7c885bf095e268478881071d3a266c6aa95db15861d040af881701aa21ca083c0ab095e16fc295878b03ae041c76f80b5177645b43b7815f102e035426741079056035426781a1102633447c2876906f2041a415c15f02f2233c6fa478b815620ac42088150f16133c4c681b29343246c4a38f911f1e3e340cc8e9d0a5616fc1d78007082603a45dd876f216a20b439e85632bb63554096898f1f2653f47298622928f251c4cac19d1e21251e4ca8946933702dc01f812301f1265600389951aaa18660348f8f1f1a03a401b80f72c5e057c05c91f30c323b7a4cac0ff1f1a3e3c2e480ab035a03a402c95db027a1cf43c481b302be23c24c6c15f01a925de8c08d5492eb3da41064973815617142cd911481ab11b423a88871be9001e06a800712d33e3c48fcf87089f10bc7c940d5965a4c6c06a427f8b824bd400540d59f1e03a406a400781d2001c7c78b8301ab3eb469a40078a4e03547c48f8f089e3554212891f08da09fc85a89671f1a12b44b480a71e22001c89f881312e3133c2df8910800f11b406a8f89009a03a4afc83f71f16001c95c805d1bea1ce40cb87451dbe01ecb2c815f21463a724b4c4ad084a2bd4409913f0e760fdc003800a92cf125423f8df513263e2a48fc0d51f12109407495c7073a3e2c4c995f91bea1fdc72a92730f123c440af91f309c23e32227c04d089e01aa265d11f2bf1113e0748f8f1f5a247ca52427f8e7a10947bb8ad11f1a12546fa40d5809a03a4661913b01aa05a405d908f0bbe2a14aa686dd17063e3a0b4c037162d0356074804d22760e6c661816901aa17fc85d954c81ab0354ae8824082d303a4026816922750886026913b017205a61cd83e30cee484c20540e98196142c13f8f8d1f1e08842278f8909963a7435189671aaa029c4b4839b12e2258c07480e3027a2a0c4f481ad233a1574412880d0eca1cf4b2c8ad1249643740b4497184fe3e344a0c9411f1d25a64b38d5504fe3e347c78221089e3e24351850b1f0e25041dcd5db0e82205c39e880d0aba181c29383b892cf09fc7c68f8f04421a8c85c803f00d6038c4b38f8f1f1a3c442e48f930dfe2e7c59982731ca62e724b3c27f1f1a3e3c110844f1f121a8c85c8f110b9200fc03580e301b214641cd8f9312ce08dc37f8b9f166609cc9fd8b9c92cf330c11e90bb2bb1132e7c7827f1f1a1a8c7c7827f1f1a08842278f89034e3e442df89630246259c6aa84cb2391259e7c58f911cb22e640cf960289973e3c13f8f8d086e113c7c482210a16149c29b8f910b7e258c2ae8121104a20a478888390f0e075c38d9388889f3e3c13f8f8d089e2504265444f889e13e47c7827f1f1a10741f682210a821b7c59644cb889e149c7c7827f1f1a1074110850b12c61574091880d1eee3552227cf8f04fe3e3420e822112cd0ea6568873d0e821e2440b83a90a5214b47c88e9d03323c442e48dc515ea3b7c23887ff1f150ea6568873d101a1cdc3b289930aba3e2c2e485bf1e223e440cc87ff12de3a721a4d6591d390886110827f28f6088413f928b0442038c7c9827f1f1a0f3493984491bea104c6aa8ad10e7a20347c7850b06923e442df86ef0ac90d260ce8a4484433e4c7c7827f1f1a0ea422783d30442132c22489691b6a25044d089a70c822ccc1a4814d134925a637e8db489973e4c7c7827f1f1a3e244b28971131e132c4ca86ff27ba25624a3c1a71d39088613f83a9089e0f0c1e9851b0a3201347c984131f1e3e342858527263608844b98f8908ae00dc0798e991aba251c4b48f8b213211aa4b9d2731bea149c20984491aaa2b4439e880d12821572110d31b04fe0ea422783d31f263e3c7c6822108ae531c4a389731f1611c46fa8e551e2217244d089a30c6e269a4b9cd492195088606e931b0a4e09fc1d4844f07860f4c0268f9308263e3c7c6850b089208847c4894712d23e2c6a4846a92d357e423887f71bea203472a855d0b923c424a3c97512f618dc4bb444f9f1e3e347c392c1089e432c7c5846f12e625062e484018b7e244478843a9a4324b0c1d443b9a3923e2a13fc3b909c210047c3827f1f160e5c1dc850b08263e3c4a080e901c6221c6fa803508e60eec3f387ef0fe21d045688d5508963a647c4903b1d392506200827f1f16250496083a89283104c7c383970a16149c14381891bea00d423983bb0fce1fbc3f887412bf22b447c486f98896355213fc27f1f1d0ea62dd8f2f1f2109fe1dc84e10802142c960846b0752432c011801d072614747c4942112ca06246fa8f890826115437c8f1115c63e440d181a9034e3b7c7c283131d3a058c13f889a8df304b44a04401877214646e78f8f1f121be4209844d0786251c844896512d23e44af38197033e4b2c7889093080125a66aa87ff1dbe06740d38f111d3a028c6ff49478df2) (ReplayFast.packedGroup 6 0x57c0038cc30112088413e82792616425c7aa8f7f1f2200ec0e48e5f15c61fcc285872b133621ba110c2590b7a330c7c080a903661e1c89f878f1cbe3e4414090971eaa09d401d8f7f1f2607248f0417b800637d40be8f11008a057c003817b092a0a5c11088111aa908867c485bd014606cc3c387890e7608847aa924b084a3e3a110ca43092a330c539827105023e047bf829f1e590606236848b10ae133a0bdc0031bea05f4a8a80068007001c0c080032a2900d604d837c8007088476f817b03023c440018d55006a3e1c02680071f1e026c0af85bd04920a5c7c4842506fb47ec568437b8f1206ca14bc4472c964c6c6db923b09c50926014809b198611b4249807b212e1d247c887892be508860c08f110006355400385bd1b8a1e1c39d85a915a1060600180351f0e057c00381731dbe060449e41d58f4a3e2a0d8c9331f1906060c085cf1f223e3c5dd87670ee63a442b3856921123e2a0c0cd551f1a3e4c085c0290872090c568846d08e21cdc7c587711d2203e62b387a48007001c07c8003000e165493d4107836614b41e887828007001c01a8f87020e057c2de844d132e422c85c8e9d01c63c440d987870ed2000c7c4839b044246744b74003806a3e1c4cb8e9d02be001c2de8107089a42e478881b30f0a1d143c387692116038c7c785950a5a040cb2c80031dbe01ec0bd846d07c24cdc2714107814202747c68f110382422a01ac007006a027407cc1bd1e2100d67c783af000e165401a8e9d01f2041c6aa899b024642144d982970a39041e76f80070b7a10c4568873d0f12371449b40f9806a03a60cf8e9c806b03a4293852d0a563e247c8803502be001c2de80f908da041a07cc007006a057c2de80f9020f01ec3a487890366265207cc0ff006a0ebc0af847508e63e347c58bd90b9e432c8e48d551e2204f4960841309ba06c4392885281d3001c01a815f01f21fdc3a480e9116201ec7c48f8d08da11cc7c590cb0ace041c1be8ede820f432c0af800719864d740b9817b1f223c4489b8ac30df2138a07cc15f000e16f485a87892cb206cc76f81731e2103a61ca8417006a16f4afd8e5f07ee57e47c68f9109763e2c2e78f951e22433c12c821d1f02097449d4007998603a40038413020e03e47c3810b03aa057c0c0846d090a37d401a82431aaa112c4cd8f8f1f123a74296824900f61d1c3b496591dbe05ec2404249800e041c20981d502be0604236810b090a37d407c8f87006a090c6aa844b1f123e3c074899b1d3a14b4048809d26f23c443fb8173216a25ba121cad1013648ba0c0c10703aa001c07482431e2206040bf8f8f0dfe0924225812d0b620674a13424989ca330c9ea42439f1e03e47c380e9000e041c08581d506f6172c7c4839500ae37d404e8f93006a01b40af841308aa1bfc4cd8e9d0a5a090c2a181a31dbe02d4b2c889b23e21d9c3b787450ff601e496c824912763e52121c0e90486001a2e5cdf502be104c2258f8f1aaa2b44561873d1f221e249ae8edf0b963712108ca8f04210dee0ea861f020d0756085810703aa121444341d583aa355407488f100d2001a121c0690b61075600384131bea2b4439b876500b2041c07c876b003e006401080b701723a7476f96590a4e0dec01b82430f1613940ea945e8f17001c209805901f211b45928259041e501c9a9476b81d20dec265c03727450dee02c824082173e3c1bd8df501d2042c265810706f637d430fc04525c2062466191ee899702dc01b8b1886f73e4c074810b133603e40038d551f0e3e2c1cb841316ca026c239815f271a17cc7aa804b21463c440b18379833e3b7a085cf8b01f23e1c00384131f263e3c0858045007e012c6fa8d551eaa17cc721410b9d3a041c00380e90216149c295852d1f223e24225837906f60ef60ce813c86f748742d886fd08210de66aa8f8b01f23e1c074815f16ca37d40be813d0c3d042e74e8f8b01f23e1c08380070826042c2258f892bf21fcc3fb8745216a596476f837902be05cc0bc8f111bea00d404e93ba86f3001c209810708963e24afc87f7216a596476f80f91f0e03a48da812d1e222e2408182f700060de4236847324ba37d21bcc007082657e43fb880d0fe61fa407c8f87072e0ef4139856303460dea085ce9d1f1603e47c38007082603a46aa802f0216048439b87652cb23b7c95391b4824301846aa410b81f23e1c01780070826057c5b28df502fa05e47888edf221e002a07cc107000e104c074804d089a111c7c78d551f1203e474e852d02163e2c4bc95f91bea1fdc8c790b502f225ba085cd551f123e3c74e852d12ce0e741f484e502161bfc0cd892f027a16c207cc107009a03a407c847f073a13941f481a5021503e67c580e9000e041c07c80b7088e3e242268d551f1e01342098121231e03d46fa89790a5229147c8412181d2001c08380f91e22111c7c48f8b089a35547c7841302be258429484cb2be503e605b804d024203e2083cf8d020e3e3c2e483791e2118662388df486f30de4488410786f23e440ce83791f22001c0748f11020e266c30c8e9c87a31fc43b283f70026040a083cf8d1e220de47c881071f0e013400384131aaa0f443c58df5148a1daa3c5c0ab110e1326236848b1f1612ac8ff43d19e22057c6aa8f8f1f4e3e321bccf8f1f1a03a41bc815f07a23a744cd8d550992)) (q (ReplayFast.packedGroup 6 0x135c2e788871e2237146fa40bd8176355409680b91dbe042c7c480af1f0e330c01d95db09621cdc7ca87652492149cb2c40bb825a001c05780bd2592000c478806902163e2405d80210032007c661840b1d0610220dbc0af12d105a62278f8e825b02bc7c38f8f089e03fc0858f89015e000c0038cc302d23b7c09681b71aaa00fc01b80fb0b22421428e86b50d7a3064aea41b79e2202bc7c38003000e16f402c8163027a1cf43c48dc51bea011487c888701ea385c079412d922205a476f8f8f0006001c2de852b17761dbc85a882d0e7a1574285817b1aaa04b4478417b8006001c5688df521f205ec4434169832e068c7c88f8f0a5603fc0858f89015e3e1c00180070b7a3c442ec81b71aaa04f4017816304fe1cf4406855d0a1605a407a815d1756012c13541b7807e112c284908510b905a607b80f5009642ca0b1c02f0015042e0578f871f1e001c2de84170216142c0b18e9d0a5a593441287650b3659641d88f9082c7042c057850b1f0e0e547c78417033225aa085c003000e058c0858df521f205a474e80b702f7279c58c416982c6000c0038f8f015e3e1c20b83ed0a5a05a428484d71f1a11444ba88f11dbe04b40d185d882d303fc1f68281000d042e0b18f8f015e3e1c20b83ed000e042c7c684d702d20b9a0b1c003110e37d40858f8d07da3e3c00385bd02d23a742968163053e173c78883b111ea37120b4cf8f015e3e1c20b80031382355456887370fe2397c4b0416380063e3c0578f87082e001c2de852d242a1fdc85a880d2cb2158c76f826b0172132a085cf8f015e3e1c20b8003000e16f425680d5014200ec2678d551026266c89f95fb1d3902be003810b0b2616240578f8902d2058c0ea4169800e042c2c9851b0006104c01b8710815f001c08585930a361c2c383804d00060e6c05783e9162e07e4ab641638006042c24d8df5000e146c7c785bd09660e640b48d55133623c474e812d0a5a3c441fb809d020e1fdc2518163216a1e2476f8b89036e0dcc0d08f8482d312cc001810b093637d47c7800715a2264c3a08529102e3e4412485cd1f19042e7c7800302163e240b48f8d231e37d40bd8f8b04ea35544b2899284eb09d40858f8902d23e347c78007089a265c173ce9d0a5a1424140c5b70a8509d60858f8913223e3a0bdc1691f1a042c7c48f8f02f6355421281691f1a05ec6aa839d08fe000c8c78df502163e240268f8f15a21cdc39e87650f12203413a850b07d24fec0fc80b701723a7476f852d2cb107e60fc80fa84eb3e3c00385bd2c9a157474e852903323e440d182e682f70e7423f9089089a422cae3949701b24b8c9fd416982163e247c78003095a10740b482751026203c39d817b1f160a046fa8ad11aaa266c74e852d07a10a06245888684eb042c7c4816904ea3e3c20e84ad0982001c2de82811aaa029c267846d08ae571a173cedf1b8a3c42140c10b02d213040018007289e23c213ac00304e300dc1a54249800e16f405382490c32133a0bdcf8f083a44fc4b295f882d33e247c7841d095a000c00385bd02d20e7432c8f8b24e637d4050847103ae133c6aa881304e244fc42a41698a163e247c7841d02d209c46aa80a702f6029c7c7841d095a001c2de8249099e37d423683a884e3142c7c48f8f083a12b426080070b7a2594284855d0dfe0f341e988251f261fc4afc83fd1f1618344ac87a5025a55120b4c50b1f123e3c20e84ad0982001c2de85270aba209441487f1102657e47c582710b6605a2138d4270bb105a6235912308da37d405084ce821701347c780070736042c6aa844900d646740b48f8d0d4648c4284416982163554224839b009a01ac09180af000605a400390870b6e4182085c10b1bea02bc0268003198601641388f8d2c96424437181690a3209d4236949d05d609642ce824084eb02bc001844702d21464848964b0dc601346db84e30c9a4cda138c10b1bea00a402c80af1f1e001c2de843715a21d0440b81d708da11c47c590cb04e22b9c343839b0b7a3e4c58e8f81056225141204271895e16d47c841d79f1e10dc5688741102e1cf43c4809b000e16f426784af1f22068c76f8dc512323c42085cf8f0006463c7c6810b1aaa029c21b81d70491042e001918f000e112441740af8736013400180070b7a007c05780b71d3a042c6fa90f9110e463c7c68221233a040c3b788170492355403585eb07ce0b9c20542498006463c7c688871f1e001c2de80a7086e0602110c4130892355405384c8821702dc74e80b91dbe0e6c7c78221082611242238d551f263e34568810b0e6e058c3b28f1117762442110c0b71d3a02e476f80af1f1e001c2de919d02061da485a87870e7a371478890b91aaa148c568417d99861f1a0bdc977102500ee00180070b7a0354aed910310e5000e00380031bea00ec0be9514807705ec7c380031bea05f4788800702be16f401d8d55005e028c0d987870e7601740bcc4311f1d00ee0018df502f23b7c0c3804502be001c6618f8f0076112c03581231d3a08843e48088844302d42de8cc3090a12647c590971f2215a429584b5107500ee7c7817b1f0e000c6fa81791dbe061c02280070b2a330c7c484170076121426b84991f1601ac84b81231f22160c2a18529172100ee0bd8f87072a3e3c20b8057000637d40be8f1102f23b7c0378187008a) (q (ReplayFast.packedGroup 6 0x17e01a80131aaa08dc7c0809f089a000c72b803119863b7c02f825903fe01e43a3874b02021d7c3dc86871c560aac285828f07c23dfc248826f2a95017e0018e571dbe02cc3b887f1006a004c6aa82371f02027c01b844d009e00c403a8cc300be11b4248849308fe01ec3a3875f1c56142c0678aa682031a3c59740cf8e1a47549a5405f806e39d411b908b089a013c001867f064a138433881f5087a0f8cb61839b1f163e24afc87c31f2206740d4818b10d5004e01a80031cae00c402c824315a2219c23687370e7209643f887650ee244248ad8f8100263b7c0598e2b019e142c167961f043a000c72b80b327be475498440139f02096402780031cae040410e8f9527be36dc7c4805f0726004c9e48b38820307840018e57048e056406782630f521efca33810101d105660018e57016203a201ac0031cae00d40588e9d01ab02cc1bc403584ee3e340018e5700623e3c140839d036200d46aa824315a211b439c910901a2142c06a8241009e115c1f140d58006395c0188f8d04ee3e3c14081b1006a355456887392212033c16780d10a161cdc3b8886704b2090c236839d21960904b0f85670006395c971877902b23b7a01acf8d04ee3e3c14081b1006a000c02180d50892472495e8b2f05ce12246ea913b254a3e4c11b86911f010b9e1ce93cf219503567c682771f1e0a040d880031cae00c47c482e708da0354068875b0ec61dc4416834b1f2214a42df855c86970e740018e570ffe1e9476f85670ef103567c48f8f12ca3e341408277073a0b9c236850b12823e4c83d80d51f1a3e2425682771f1e0a040d880a109aa204c41486ef0ac50b9e7c68f89095a09dc7c78281036202840018e57006201ec3a68817099e2bd420041b1883a06c47c442819f1e3e3405080031cae00c47c5847100f61d1c3af80d10d4609dc0018e5700623e347c78f8b08e20a046aa80430a16028403d874d102e12ac03a84cf0a8e49c47c4839b0892102c1f383e30dfa19dc99a9344850310dc12142779f1a3e1c4988f8d1f0e000c72b8f8f11621d1c3af80a10a1a4774009890a806b3e3405080031cae00c47c780351f0e10a428688b112161d1c00983f4806b3e3c3438f8d0006395c01880351f1611c425586a3126900d613b839b1f1e1a1c7c680031cae00c40d880351f2216fc257893515ce11b46aa90cb008611249e7403584ee06c47c78f8d0006067478885c9006a3554021844900d60b9c09c42779f1e1a1c7c680a10006395c01880751f121074256893508da11c47c5839d06963c441b996c10ffe15e43d28edf0a3e159c1bd8d55050209da1bdc39d0336044483d43739f1a3e242568f8f083a1a1c7c885bf09aa203c2cd893c869702842e48b8106930dec40a42bd883a3e3a0d8c00303620d2c7c78d5504921a8c7c641b18826472429392bd073a000c72b81b11dbe0dcc1be846d08fe1224243848b00863e346fa806b00620594050929900f60f9c3a392130ed2043c1a441b188260e7485d92bd2392000c6618395219644442bb85e7057a06c47c6810909c2531499483e083631304209800303624a6402183e2872b104c8e48527257a0e74001846d08fe1224243848b1bea0e5474e81b1017e4a64021921307cd0e560018e5729121d9c0cb874510c63c421becd550696104c1b9847f03610dce95e91c90bce432caf380fd07c21c1c95b434b882647247c784371f1a422423f857b2af21382173c53723910a060018e5702ca02cc8fc873684eb3a7413a875f0006395c0588167035a0a047c391dd1f1d0a060018139211509d60018e5702ce02743a3878710c606cc23684730b7a09d213fc0031cae0274a4486810ece16f43a2886308da11cc13ad2011f0d09c60018ed11cad09261ce8043089a4f420ebc0031cae02cc74e81d71aaa028c4da875d0eea3e1c0a481f98ace42220ebc1ad000604e474e8e570166422c7c391dd0eb61d9472596591f12149c5ec41d5815246ba0dbc0031cae02cc25c85291076159c8448f8702f7397ca6991dc825b06a47c880031cae066c78881a101523b7c0b085690366590c72d410b80860f8c1f38f931f1a499459780d58d223e0411b93fa800f001c1cd80d50892102206ac0d5000d03d6236847107c601246fa40d5873610247c68d55014e000c72b802b0826017439b873d0eca1e247c785bd0006395c05e8f910bb257fc49e40bd8006395c0ce81a31e223b7c0b081b2815f576c8818606800f000c72b8f871f1a3e3c0038e9d016202bc78885d914b602ee0b083b0815f001c74e80031cae3e1c7c7850d033a06fc7c8852b12fd001e0cc8006807711641dc4007834e1762001c007000602bc7c380bb1d3a02dc05e8f8d01aa042c4e08d5503ae00ec6fa84af008a3e448518a4501e9042e2c889d4817b042c7c480af1f0e001c66180bd025a1644842851d0d6a1af460c8b771aaa104c0178120825b02ec74e80b7015e3e1c7c7800313823554218817a817b042c7c480bb1d3a02dc0578003000e330c05e81b7081242ec8428533138204b20dbc10b1f1202bc0018007074a4b24138412d9b8e090205ec003000e135c4438df50e7a1e2405d8e9d0b7a06647888dc506f102ee0858f89015e3e1c7c78003000e16f4096802101723b7c0db80bb1aaa00bc05e8f8d02421cdc39e87650f1259645dd919d1f22) (ReplayFast.packedGroup 6 0x3c42062c0031cae02cc413882522121d948ee95ff02c224dc74e4079803e37d401d803d010a3e447c780031cae3e242948079010e11b4242848b1f1a3e1c106964f2be101e60428f911f1e3e24294829f0076000c72b80cf1dbe02cc00f8df502be05ec7c3848b04923e342df80f9107500ee0428f91019e3b7c00f8df51f1e116c6618d550076042405280a31f1a3e04788848500f203bc7c48425018a057c0c28183036e1a54b4540c58a52000c72b918f04d63e1c28685611cbd02160a7801f1bea000c72b8f8f09163e1c2868039090a3e34214848f08da03a40678edf016602147aa80c523ba1d8c3f78f930be60f02062c0031cae3d547c78f870a1a32547c9860b0be62c540a290d917c102160a7801f1bea0214246817c810b000c72b801f1bea053c2458f87090a3e3464a848f08da033c76f80b31986034c042815f018a42f478840d38006395c7c7850d007210a401e80471aaa3d54aed87390fd244241e080d303d2243434f8a2e829f000c72b80cf1dbe02cc00f8df51f1e053c7c38159011602240af801d23ba11ac3ad856723f105660018e57029e3e1c0678edf003e37d47c78159003a00f42358d550ace10c4b00899482b3053c7c3801f1bea021c0af80c51e2206140ac40c58006395c7c780cf1dbe02cc52d80c51f1905661b48cc32a95053e00f8df519864c5cb60927302030da4aa540e9819e007c6fa8f8f0006395c080857502b203a4286814e82b304042ba80cf003e37d40018e570072053e7c3848b03ce4c5a074c3430006395c06780e91dbd04061a180cf1dbe007c6fa8f8f0006395c8918f8700721434074c995016605849df91c2819f04040678f8d003e37d47c780031cae16fc0a7815902ea3c4405581b301d21e1a0acc14f003e37d422d80cf1f1a04247c785bf0b3e000c72b925d091612347c38c950a1a174c4fa414f803e37d422d80cf1f1a04247c785bf095e000c72b815f24ba11b42458f870852053c267881301d31da4aff80e8829f033c7c680ab124104266aa80a70075033e00f8df508b612140d18f91019e057c92e8d550076028c49040cf819e15f400f8df503463e442428f8f15a6065c92e918f1e2235545618f86819f007c6fa81a31f2212147c780031cae57b489190cb08d605d47c38f8907263c44286841715c5007e00f8f11019e3e441d8801f1e22033c7c880031cae059c01a8f8f018b069c0eb401f88b6007c0848910803f3e3c0018e5702b20e8c00f8f870a1a053c84381990a4e3a740cb8edf1c56479cb2c401f8746000c72b8cc30492112402182e7006a472495e8dd50912059489d8edf2426177c00f80c50a0505667c48f8f0006395c0a782491f0e14340ac8e9d033a3e4472f87f3221238ac1bc41599f12000c72b89112bfe42dc72f414f8006395c4968034819f116c08480031cae00c47c7809d02ce17049088035036611b412487871f0e44fc72f8f890896033a084cd55013600ea067c3a32392432c16f84e080f301e47888cc3090a033c2258d55014a24fc7c040cf890a432c8e4969909c219a494f90bd002e022a03cc3a3014602746aa8df508964234b4c90bb128500ee7c78f8b0006395c6aa802b00f23e3421b85bf00ba1cdc3f880cf1f0e143472f803b1f11033e7c780791f1a16fc6aa8437095e000c72b802b00ba1d0440b84cf08da1e942b38d551f1e3e3421b80031cae00ac02e87370eca57fc74e80c78006395c0cc819f10c23c4203cc59f1f1e000c72b8d55005601e406384e10826017439b87f10eca57fc74e80cf1b9e3e2414f8f930a520ff40d290050ea63e1432d8298819f3e3c0018e571f0e143472f8f8921964ab40cc8f11027e17044c040c78006395c015846d090a11fc6fa8f870862090c0b3816512363c4203ccf8f0006395c6aa807909ae11fc64a84db1f0e10c42869193165d01e62de859f1f1e000c72b8d550056016c39b873d0fe21d9441c880d2bfe3a7403c8f870862143472f855d0aca3e2429390cb0ace3e4c599819f1dbe0a2472280c3037e3c4203cc5bd1f1e000c84492ad00f2137433496c30bc20f8203cd0890ace167c08484471f120a7c29485ae80273e4c03c8d550026090203cc259006a000c226804300f208f415884db27f60f848f5951880f300d4226908b00f2010c12c82371f0209747bf86a10c021a6400181091da501e62de80350006395c03c82371f0209747bf865b1f1604b40df8f851e220e1c0dc81b508da1a1c33f407984b22c0a009c01300bf10ec7c74013806a000c72b8031009e004c6aa844d046e3e0402f8f95052a1a2c6c28b2f04b2097493692631efe4cdc350405f8026355401a82371f02027c845844d0006395c018805f0e8601e403d825904ba11b47bf867f09c2196c37885bd1f1604b40df886a80bf00d40098d55046e3e0404f844d075e01b40018cc30eca017c06785ff029e139c27084f708fe0f2405f80c7018a3e2c74e86bf1b12014c85d8f850e5e3e220a7c141006a3e0404f80031cae00c42de81a31f22065c0cf81a11e2221ac74e8f8504ea0e1c0a795ff294e143c59540cf889a062c0ac83e10926033a0acc44d0316000c0ac418b892213842c883e0819f11340018cc30e1a033c0acd2992c9614247c487c30203068c7c840cf806e113402783e123760f9c23f8023073e586c6d783691729)))) (q (q (ReplayFast.packedGroup 6 0x14c74e40578012016402b4053800e3e2c0cf9603018d00ee04780090076355402980579aaa3e1c00281ad0006395c7c7813f0b82143421889631c7e257a029c0031cae00247c38039000a104c02e873d101a3e3c2e092e48077001c7c580091f0e0e5c00280031cae00ec209844b1f1243247c7403b80763a740018e5701aa00ec74e80571f0201e47ca82a100a501e60038f8b000a12d40018e570506067c2de8edf02c2153a02bc29300a706947c2403b812a001c7c580091f0e0e5c0018e570072001425a8073016252248f887670e9e00446aa827f1bea014c01d8f8080a700f40038f8b046e3d540e48f7f261611b4230403b800a001c7c582931f0a04b42e08f8e802342d439e8270801300140018e5700a63a7401d9489216a1cf40048ed11aa900260298e9d0006395c002803b29121da43c3800900ae023c0d985bd0022104c0038f8b04fe37d424a84e080af00140298e9d0076000c72b80b1000e3e2c25a81ad00e61fd404e80a31bea21446aa403b8a4e14bc01d40538012001c7c58005096a000c72b8f8f0b82014c0cf85551dbd014e29385290077592c7c440119f1e002400280031cae330c2e0800b1aaa113400881b3013a37d4009d18f092a004a008c7850e8a00448c78cc3092a000c72b8005001217040058d55089a004e3fe8a42802306b40018e57000a00242e0800b1aaa422c09c8df511323f64226801313d1002e015800b22a63b8a004c0031cae057c0b3918f1be900160d680071f16000c72b8f91000a12cc2558f891f1a00440048d550056002c39b876500763e1c223925107363a748ce9488807706b47c880071f1600142598f8909563e340088f8f0006395c0048d550056002c39c87e90a1a0e5c1dd845d2c020ec2004c1ad1f22001c7c5800509663e242558f8d0006112c0048f87034e00c60018e571f1e14340d680071f163a7409c80b126da034c6fa40119f1e000c20985231aaa247c004c03b211500167c78f91035a00142918d5500123e3401a80791be900267c780050a4635542098f91035a000c004814f1f0d00267c7844f000b00147ca80c51f0a3e3c7c880071f1601cc0018e570012355401580a30016056439c873d05260a643a287891f0200c405e81a31bea172476f826d1f1a05843ae8a431f0d00260028f95018a3e147c78f91035a001c7c580031cae02a4004801105263e0411b81a3034e3d5476f813901660584029908b1f263e1c2f9839723ba0efc3f7876280a7000c72b8f91000a3e5405481a31dbe058405981a71d3a3e3c0d68f8d006a172452d8df5020e3e1c07c8f8880133e3c7c881ad000e3e2c0018e5700a6002402b8e9d1f1202ec7c680351bea03e47c3850d08de03a205dc0571f12014c74e85371f1e000c72b95f7089610247c3936b0a1a232a054cf911f1e06b40018e57198602ac04e80a91f1a37d47c0803d0d2609f40d38f93046e04e4428827b1eaa182c9b68f8709ca17cc1fd850d130500467c880051f2a03147c28f8f0006395c05d80071f1601cc3a8874510861e0c0188df522861fac8f181d523e616f47c08f8d050611347c980111f0d00c60018e5702ce00d444c81d504b208747c04005818a3e147c881ad000e3e2c03980031cae19f415080051f0e05246fa8031013a059c01a816902b2355484581392bee3e2402b839921ae49dc34b878303aa3e020acc05102b105a60018e57029237d40b3809d000a3e1c0628f8505423e3c7c880071f1601cc20981691aaa014421291431f1226d49288e9c82d3104c0a48df5006a000c0028f871f1e3e440d6814f808601ac09c95f713223e220a4c0051f0e3e3c7c881ad1986052420981691aaa01e47c68a43231e12540a74169809210dc2128f8d1f12463c24a8296829303147c282a1000e3e2c03980031cae05246aa80510056028c0acd0fb001505260028f87018a3e141508f8f1f2206b40018cc301f23e2402b81491f1a290c8c78495089a053e1b484b7212e13820a4c0071f1601cc05585c90eb2478c40b810982be060493940f9889249446cd4005818a3e141508f8f000e3e2c03980031cae0ebc28680cf1aaa0014029800900ae3a747c480d31bea05a4074846d08de49747c68a0b0896232a074c0071f160e5c0018e5700720eec3f6876101a2036e0b0837881a711cc6a340059f1e113c0038f8b00e63e3c0628f850542033c6aa80031cae14341d78f91000a02ac04e80a91f1a37d47c0803d04fa3e4c00887e70fe2331c7c4844b046e125c7aa860b0a4a240a008c0071f160e5c0018e570a1a00e41df83bb0be611b40778f54800b001c7c580730542033c6aa83970006395c286803922861d4493b875f0fd6452c3c183bb08da11cc6fa803d24ba59b40af825903aa47747c08011261600147bf40cf80a210c405190fb02c503160d48f90810b02cc76f40799f1e000c2098429083a4db47c38f890077494409c40358006395c0b38034803f1d3c2dc845e800f000c00f8df5007600f403c80071f0e122c22482e6800f001c0af80790746033c76f80851f22000c72b80b3003e37d47c791dd0eb61d943b895ff02923a742b3846b090a3e3452d8936800f01e400f8df5007600f40428f91019e3b7c7c780031cae021c242848b192a3e347c384290b7e1434062855d0aca149c29586eb000e3a7406d819902c2) (ReplayFast.packedGroup 6 0x8a40f08693054600dc9e680950dfe4934975805301ee000c11280011cde4fa473383311cc9025604786710bc2180c8eb885f011e19c42f0860323ae025437f8105217e06740d4816b034e16445228170812b038437f87f8811f00dc04a808f08f21a4c2db8104811f023c9cc8ade812b55ec07880950d8619c40479591006e1bdc2f08dad07d6180c94d8711014e50ac05081bf0681029e2db908b0226424a050d42b2d1e0d0204ac6c3011e178416194d526aa14041e3408f8bc24e3c2f095851f7617842209675260d021ea2094110a2a49fa042c70d0d620d5a03cc673180d017e363938280af4ed41884053806e1c4a01dd36d02a500e60708a5e806b245c38d892680630fac11b8671271e539c1d39358803f27f41f889ec8027008c00e820e80134fb411580e11c1d001e9d68b42800b04945834003800a3c44018846d003e3e1c0048013088e3e340038f8b08e237d4939839b009200d46aa84130006395c01580a700ba1ce4884815f27c63b7c05980d10a1612741f44031806a355400984130006395c0158009003e3e1c2238f8d014e01743a08817000e3e2c2558f8f000a25c4788401f8026104c0018e57006a3554015801f0e72018200fc0031cae3e3c28680351aaa001c7c58397002600ac2098f930a8a3d540028f110fd244241dd846d08e637d4a1e815f02ea02148ee4013806a35540098f8702f2007c00180132542395c7c38f8f0a1a257c01a81ec803f00147888031003e2442018c01312d1007e0018e57006a35540158121000e3e2c00f80131f0e0e5c0028f110e6e1f94508891a803f007c7c68009081200740098f87000e3e2c661846d08e600c46fa401f800e3e2c0098f87006a355421695db015e1cdc39c85bd0fca007c22f909d1f21004e004839b233a00d46aa8cc31f2600e47c6803b1d3a004c6fa805f0006395c05880351aaa2b4439b8765020500e60028f11127a00d46aa8f930872000c72b802b014e017439b8765291100d600480071f16000c0298f8d1f1e00e4021839b089201ac8ce8f93086a142401a847101ea17e46fa4035801200e4224839b233a014c0018509006a4ca40854035806a015c7c84035801200e42248f8f07360014788804300d6049c74e919d0a1200dc0038f8b00a63e3425580031cae16fcaff8a831ba62de43b78dd50ad2205c4168b871dbe133c2b180cd014200d4a324057800a265201ccf8f00a63e340038f8b0006395c7c38039072e10a4237850d07761f9c3f282a880a7002422580051e22000c66180532c964244021908b0736049c02b83e32276124c97894930a060674b0740579baa4ca42704053800a3c4449e80530006395c7c78f870a1a001c7c583970072002422580051e223e4c37f842f00ae37d423983bb0fce1d94aff891080af497401b8c95171a2ccc729827313d5014e0018e571f1e3e1c28680071f160e5c01c800908960014788815f00a6049c0e08e9d09c202c423680d10ec61fbc7c9842f0775014e0018a0b1cae3e3c7c3850d0012112c227895e801300147888199001100ee0028936806b05d46fa40099d3a00247c4400b8b9e1382004cf8f0a5a000c72b80071f1652243b787fb132257e2002c00500123e3401a80ab0b8a37d401d8f8700a611b4939815f03661e1c02b80091f1a00d46fa803b1f0e014c2369273009202241b4800b000e3e2c1cd80f507ca16642d640538012002c0028f8d0b8a167c0d680531f1e176435188cc80a700140048f8d0b8a02ac0038f8b096a01cc029821b0e661e0c8dc4053801200d46fa803b1f0e012400580051f1a171405580071f1612d42cf80031986014c74e807900ae023c7ca829505363e047bf808727ce1a1c0af834909a5015e0048f8d1f120af40038f8b073244fc0048f8d00ae44ca047c39b211e1024371861d0a66216435f90e3023241b4a5781d1059901e600480051f1a171405580031cae1e1c06d81b280a700240028f8d0b8a02ac03c80530ed21e1c8dc40538006395c058803b1f0e002c0298004810f002401a8df505363dfc13682b080f3000c72b8009000a3e342e280ab000e3e2c25a84d310261da4aff8f8e80a752249e98527231a3e2201dc00b001200d46fa80051f1a17140038f8b096a000c72b839708de02bc6aa8931006e00e41d780ab099e204c40a87eb0f120eec0d980cd02be445c541400b800a00247c685c50156001c7c584b50006395c209800b1f0e00e41cb846f099e204c3f595ef1f1d002e0298f890826002401a8df5000a3e342e280031cae11246aa800b044200ea029c413001200d46fa80051f1a171405580071f160e640298f871f1e14a489987f7227e1e24409810923e5014e0038f8b073200140048f8d0b8a02ac25a846f099e204c02b913f226500ee0af927280630044270808710065502008c499096e0222004c011000e3e2c0048f87000a12d403980031cae3e3c0678d5500763b7c01880071f1601cc0048f87000a12d400880cf1aaa000c72b850d072e104c2258ae31f1100c60cf8030807702cc0b0856923ba4ef472d401180123e1c002859f000e3e2c0018e570076149c0088d5500a6015c7c48409081e0e947c7803126d61bf4286819f1dbe161c2b48b8517c5015e3e1800480a7112c03c4011800a0044029805680f31f0c7c440538826000c72b8f8f2bfe)) (q (ReplayFast.packedGroup 6 0xe6c076c11d0a8102f616a8a9a8093053c076932911c217b42f78d9d0dce005c27c86c52a0a4a848fa80bd02362c8c135802507aa01243ec81c30bc2137c99382bf043204e205ec0ed09f24a8447086e70d8a052405e414f81da238408a95c50179052608683d522d504e61718f4881db1b9c01b88e10bde17b408680ed055e543498040ed802e13e43628f5d22d603b433786271b8e49a4079412d855e5a9a086c10d0a0a13d2090cfd11fe60e1c79340ef8a4e27ec2d280ee8083030c02086be8217131ca7440eb821603aa08cc3e107ce0124898410b8c4e102a075c0eb01ed042642f951d1b0d041e59c9352820b00dc554410380064c0207ccc0f0e362d4a07ad3f9038503c69f5855129ea0f5a077c5a1140903a6320843e81b723ac48481af121d0356860816122cd015e58c8057110d034e14781c922e103468d684dd0dfe472c11d8db4819f00dc1a04087810e244c38d8908810f19d40438591019e0da48f440cf8b2217c416882cf018f497c33140878d824e7c2f882cf2d9e0b441f093270dee021c38591cb081e36549b687d900d5021e37b85f107c25b3ca5e80f70d82527c1538381203a39c431c808712450316423912903b217f2060c0e1138d01fe1b4807e817b179c18b40bb81c22452058c0e107fd023e375808e8083030402040af8862058a055c0e106590236209808c8153038456740a781c22a72050c1ff0f4d00c637b80311759027e070880080630f3ca0384d90061026e62b8d0b0836340a04ac46d04d5023e029830c810f1a0c20140798b2636ba02fd02b1d6e360c70e9025130e40ca020c303023d007e4a5871b1315005617f8a60801b14ac82f40098bc61822001c00309b60fac15780090006164c36185e109b646fc01b938f07ba521c0de83c900f20dac0cd8197001900262f080031a761b0c2c991bf09b6369c0048037055e4e3c1ee94870792099c0d48d3d034601e41b5800d8cb6092a004c00309b60faa001c655000619c434e85e10c060ebc9fd80f12af6023c20780090e1616542c485910ba2173424d87a507c6003418f822b0472007c6eb8041012a017c0d2809b013e0d6415982c3002a37440e589e5017610ec2129024802b021c33580151a4634cc2128b6a802b27942b68375002a274a04fc5e127f659d4a2e409b84124fdc5bd409585d21c4202fc1372a5a285a020cdd721a2437c37080370e22010402f8e0510f9017e19f811e8083437c37086b71c8201040d28359139a072a020ce0511d9007e9fd8239045619c42f0860321a24a6c22086c3033e05740d0832b03b6007c37480370e22381443e87cb174601b448382010376072cae083751ca2247200fc5e10ce2180c868815d065606840cf85f10d0e4c9c00f83332a59007e17b91870f960c0459980af0129003600180f10ce2178430180090b22434494d858908821e9434e85d10b2a4fecabd808f0d861bfc006819f02ba068419581db0dd20384189822d006e04f4388952d014d003633880030d3a00242f080f10dfe180c2c484410b2a126c2e685d10b224fecabd808f081e0034070801f00d6574ca968a191ae2403c7ff842711e5007ea58837f03fe145a006c0030ce2178430180090b121e9434e85950936375c07886ff0b220f8c22085cd0ba24fec0f0957b011e103c36184cd0dd221e4006813901fe069401b831b0cd6010421f95971292280c00f8f232001010619d8b4114fe286416989e5002b15444e8400d80a601aca968f8f201a403c7ff8fd310ee35c2004c0030ce217849fd80f12af6023c20786c30be24afc40180410cca4d2c0ee826f27b60d0cac8834f06a2028435f805f00124c9c26693270dd6375c07885f10d0e16f437f8fad131208e400680152d9e027c21d8fa12cae109404d8ed52049027e6a080a9016202ec6a2809f0526450c055852b0a9a356a05dcd6f1b0502ae05582ee816335a42118d6281570a4c04f936121fa1ee403b82f1055902a605484230972368a054cd93096a363200ad6cf002a389c2128d2e802b108c21d8d2a801b375c0e580a9001a372400a8e2e801b003404ac0b11b3d00366a08095001a12e42978ea11a86192c755400d9fbe3aec8278efb0526027c05a800c812b142404a8fdf209e031477d4095aca6109c6ac8d971aca0a7405e4009812a103c34385bd0dd203842ea8199037e01ac6a080ab01760c24004900d1ffe3fdc7e990071dde3abc29780c5852602f604f89ce81575284a8880ab133a38d42118e248177375c0e580a9166602bc6cf8e2f0163570477040af947e280ca7080771b9200566968e23002a37e2054cf051fd6419c7188faf1d8e416c839809f09660eac434405f8d86178495f8671008219949fd934b069e000c078957b03ba028435f869d04de017c401959127b6180c04785cf04ce069c37480e1015210f4b1a80bb01620c2400480af201d02eea50969c81630fcc3e580af966602ae4bd9647120102a617b871101520ccc11582392a5a0cbc8c340a981c204e4a969635014f0c9c7e940a1a0f24a6a04ac5b50b05010600186710bc2180c07882132d861e940d481a127e5000e2f0800300824e3c26e81110f4a066c2c481a90bad010600185e10ce24fec30182132d8616446d493db27be1a4c55a40039c9e11e404786710bc2180c8eb93fb0cca09a4020823701de) (q (ReplayFast.packedGroup 6 0x66411781a51e9e3fb41c3903482db3df43068fb1038e1d5488d87371da2058a0b4cd1b04b202dc9a68dc71c663df41308fed045e250c158414f897212f482e9011096a41a4048809704b2104c223904d005e017439b911b029e02dc092934d1c6605a47be82611fda00dc1178fb127660bdc56a416987460ba49778d8f2582073c0e98666829f12f425a906904b23a3c0a7816580e638cc04e816383323d3a0a7c4bd0122104c25c905d088e4134017805d0e7e20f483a8f7d0be6053c7f682a50e42193a0a7c4bd1efa024420984b920ba111c826802f00ba1cdc88d84b520d2404404b822f1f62071c9d9875505ee183443d85390226437c067405b805212f47644029896a096402d814f00523aac760807b8cb63a9c12e825b1b9201cc74d4029829e016c25a802904b2401c32d95831ec601ce023816a8053053c02d84b500523f940d29029070e06647a24029897212d40ac8091012e09640b18feb0052290c0b5848511ba06947ee801b0cb63d7cab884331f6e492c0e4873702da01cc7c1402982c612e425a815904b2167c70480290cb63edc7ac816902be05940488097016e069409282e91b1e2c1c7eb81c5039a3e0c0b6874300f611b45be90ca82db456488d824f06de44020b4d22d02cb39840cc809d1e41058e25c84b502b2058c1d18165090a05b20b2c3a30cb6059412d816902db05b40b88e19070e06646f54171860a05be43280ce82971dc40a5416d825237ac1c381a51c31052e2b3819f034a376470c8345029505a612c88dd034a55c40cc8f0e82cb06940cc89be82c712e425a81590746196c048807504ba3d647e686570ca205848658005088e013cb6190bb14020b9a002c0751eb209747e292c124ce1cdc3b881631cba02dc00241638ace1de40cf8ee482c301d47ac825d005211b423f8fc524ce1ce43a2807b02be067c9168ee502ca39720acd04f1fbe0564711825d0cb63f1a0acc25902d6011c32d8f6f04b63f1a0a9c15f0429053e02d84af1d863f9c0cc8f47070e0694816405b84b208742578ec320de096410e84af2012016c5998333066a5a7202dc4af04b2087425c9055096a418c8048091046a3de401681991e8e0e8c43281a5033e033c8168f010cb604947e5805b1d0e0d1439b87712385027604e81670b8e3b42039c30725d901c635c920280df03b41da84c480db01b4390806d0e2a2322036c06d11123eb40b0406d80da01bca01816080db05847d6816d02c201cc392814f00da3eb40ac406d80da01c446887ab28b5053e9938fad110501ce01b81611f5a00d2037c14f02c2054c037807300da058c46d889702d2234c93c88370f024a040b788911156032c1b2833d29924b420b4d42902c6237c0a98897029e236c037807300da039c46a84ef0ae21dec41b81ad0f0205bc065817082c750a40b1871b1179058e0b180030e3650044614163829e058ca14817502f61c6c037807300da22fc0b4817882f70584360806f00e601b42b98833100e05ecaa585910e3622fc95488b682f701bc0398573106e1f5c1b283610e362284a0488ae82eb19bc0b0806f00e61c6c45a940d06c2005c0ba88b90faa20d42b94179916e039c45c41638e3622ea0a7c17b02c605ec0a788ab225e5004472414f82f6058c0a7817b11660d84167816106a651420a7c17b02a6225c0bd817902c21b040be858b255a032c0a788ab06ca552a0a7c06f029e1f4407088ac82fb05ec037806d11a606043ea877f250205f20c0c17b281205f601b88aa82f3054c037806d112600dc0bc417ba85219bc0b086c102a601bc036871b112622f42c4928308c622bc0bcc8a128121f543bf928109a222da0bac8af116a22f4a0489e7114105c62c895d51c7e463c84488d70ba9054e0a98161918e1c6c474415382a605820b6c727111505ae242808882c350a40b04169a4f20edc9574163a852237a0b0c8bd0e36237a0a9d631006e0d4c0a985952a9e06f42ea81a30b2a17541b191cb02c2061cb3681a7026e058a0b0c8c100de01b40388dcd1bae420c32d8dcb1bba18446ed4153a672054c4508fab1146553c1b1889f02d22294932816082d301bc0b488a72396230453188450f9e4c9c7de889c82d3000c0b0c7251151054e0a98fad06c605820b1c16111421c6c455416180da01c44448881110a50243e9879f11a209940acc88d0006223a0a9c3532a9d053e94a940882931dfc0b6407f89fe13ec27e804900fe009208dc6eb006e1c7c04f41158d8a287c67640f38cf207dc145802481db111410f40e78dee015e00b8fbf299e4c02024c0230cde17bc1288152808b19bc01b8049058a0b1c08d804500ae00941d1967101d9015e08d80170d8a015c28d954a80af03cc94481a900ae045419980e70779015e079866f00921aec02282c5058e009408d90ed075a101c01b80171a72015ca4240f3808a0124163866f006e046c076d24301e5039e11c82c0808b046c33786c5009a012c0228e4d01ce48642cb867b0951039e08d8045002e1f64024866f0d76052400e84f901ce11ac32f80ed080a1a12076c6e701d9039e08d804d01ce393401f96cf09be361a08dc66f002e59bc0a7811b09f21e5c99490cb25420f548478e4f0dee2d7a0a9c46b0cc9053e37384f901d905263378a8c827319bc921411b80920b149b48049058a0b1c01286e709f2) (ReplayFast.packedGroup 6 0x313a0c1c1790102064c0c18cfb085e341a0c4c18500ea0624685819382f2058c3818701071647242078e4f09c506260c2807502f202040b187030d861b143808d151a160e2c1f08d03085234620c2c17901020614213841b0842109468981831a05061603a8179010206140c481830317340c20b8d18831305e404087030d861b143808d1518ae10540c38d02830b01d40bc80810e061b0c36287010832107c0c28cfd18a2061e1f0838d1062010c1aa418582f20204211841919fe060e0bc86c30d5a1b1438083e108fe0ca2072cbdb01c9060638a80aa82fb1b1c3ca417b93621c6c4a94179ad2a5a0c9db41758d821b1c0b6809e82e30bec565416f8d8205ba0abc6c10d8e05c40ab87190161055e35887050d823394677958102ad05c635887050d821b1c04f8ce519de56041f7416fa82e1f7a0b6c6c10d8e0c8c2d280b082d31b04029416588fe0f820b1c6c12cfe50520b0c6c10d8e28540acd48f1455055ea0b8904829f013489d4121a2ca2ba2040c08123510466164911c817f155c05f41078026041a06fc19301bd044683390730ad23c12030d43f067100c6a3e8118803300dc09080610352069c0d186712926000c1fc86f700623eb43d885bb02220064283955301ee526c86f412184ce018207cc529225903be0fe80f9029e3e72030c0610ce21bb495a40a18fba04841c183851e39018603086710006028496294de81430184338800329be028437f8671256a08e434e91cb21be1acc9c790910006018437b8fad1a6a570435a928d1e5d032607789fb040627fa050c06101033eb4b6740618ce24ad410286ff1f5a4c9c01b80a1082622541fc87b102b2055c03080f701020b2a030c6710d3a472c86f86b3271e42440508a430dfe1adc35a92b504721bdc7d693270dd6000c2f88687019206940cc81112bc6007c79781610a4201843278e3520e6368c835905f0a8e264a030c85b0fc21e243a080611ace348c0ea8d4e80c354ac03041619c363604770903682b302841c0811128b9054e38b8b6e829f17d415c414b86c6130a08fcbf71c9249fc360814b00062d1408f8b47006e4414168939f14de2c9c1f086171f5a03dc72886391cfd052e001814b118a2d2a0a5c037168a047c5a386370dd6289c53784c5177a51cc4388044823f472c947411d8ce2181400182f481fb27cc9a740bf8ab2001a022c7150e421c7c5b192fd1666038402287210e2a2d643b686f5023a152a022d2fd0e421c5405f8045169a03f4ac9404580062da459980e1008a4ca48428a2d01960ebc9d3803714f902fe3908b3301c21c5437a86cd017e2dba08ec551249a3a0207ec5571d021baca0a930109ba48c205fc83f12b501b603689c2813301b48cd409180da210a03dc06d0e5901ce4dd8cec80b7179c319404796d24fbc5a64041849a2bea015c20720f100a6375930e804f4c3c7d6899e800b0964014804100f6009c10e84b5000a401c7f282590056011c71482611eea073c0cc8f45006e027474280b7024a363a023c6531a1e06640cf8f451dfe45e4742818923de43e2015c259240e3f2412e825b1c523dd402388dd0cda00dc2f44005812209640028cdf0cb633543ce825d197e01cc6344005897212d40ac83a304b2196c32b80050056016cac18129024a54ac0cf8e41238a3c6a02dc05900b5025e7a9837680b701cc11f402b8c4a192404c85c2800b194432b865b097212d40ac80590b3e00ac0cc83a3000a3edc7048f592b063c8404e8e5d016e06940258fd7004a07347c1819f1dce1ecc17b816e80570e8c12c8215090a01cc865819f0b1e03f4324823e800b167cac180051c6200ac23f8e2124ce1cdc0cc8deb00b6067c6ec405b9c023d648bc8e5d034a48b470c815f243d00ae7008e311eb20964865819f2bce00ac7108e5324ce016c39b814b1cb90016048859f04ba3f340b090cb033e0014af3802b888e5b0a013c07b008200a425a84b9097a024412c859f20ca346c04b905d1fda009c25e90110b3e12d48328129024a3d3c747809d005638cc0a991c4804f40440b18027017e02dc78391791d1d009e08e82f7060e0c0c1858fb1004e1ae43159048804f1afc8b585e70cba009c95e8fcf0826473a08ec3a304b2067c067811f1e0e1b7c29991791d1e4d346e3950a812f12f425c905d097a01ec2cf84b520ca00a480883a3097a21941178199033e3d3c78391791d1e0494067960d023a21ea03dc4bd1d9212d476084b91d76010412c8097247201ec7554097808202442cf860d0c42189404b802b1d8e3a840b2814f082610cc888847f1d71059629f91c90826053e02e87372236451c0a7409784b238e49a68dc9012e3aac12e814f8cb63a9a04bc2590439016e58382e923bd010601484af1d8612d425c84af097a0964804907120c641541d180410a6614e402d80971d0e06640cf83191e8d025e6898259016e371c7bc86570d7e0b7432d8fcb04be38b487c94db03c64dc202dc113008312e42579055096a418c1d184bd20e2402402c91c910f6069432484130c4218748168fa908b2010409481251e8e3a1c38e809d02be38b4245933a8083344c0cf80411e020bdc3d9865b1f9500a625784bd005241c401484b5097212f404b825900b641a4808905d0746053c95e91c9217614cc0b48e8f02ca0e8c95e90bb239214cc0b48e8f02da))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac0b293b70d0e00b409d805919b233bc0ab8ca9022a137467685c1027e111c67380af0e7e06943dc886d19c904fe362800719da33bc35586c10d5e33a429d852916a10456040815700b205ac38186c30d821b1467685d50862109408a8ce719d2053c09f4157833204ea090c6c10d8a026c5c14059827603840b48165276e1b04363805909ba027c0d2812102da055a02cc6c10d8e1b1426293b700b21b0c0408179030f0f840c2ccff030715244dd4179a76e059401686c10d8a1b1c26d80a919be1b1436086c702ca4edc26d80a902d604ec02c819902f202dc67f8cb1092a2c5c1c48c6902be549a0bcc13b02d2066409f4059805a01640378895010104ee35586af0a7e04ea037c6c30d821b14363806e827b0984175413b8276345c09d8cef02d605949db813d1a12592c0bc8d00827b2b5c0c2413b82d605949db86c10d8e04ec642813d0306322c56b832283073214b258c8902f310c404084d900b104f6647813b82d64edc0168701027614ac2978ced01c2337c683879919961df434c413b82d605949db86c10d8a05e40c18175170604f409d841309b239540c28c6115a21cdc3b28bbb032e32620c2c6c10d8e0c8a0bcc17903071b04363832319d905e636186c509ba136c1f080810d821b1c218832319cd05ae62a816b188e314c29589ba82d705940b58c53276e026c0bac6c10d8a16c426e952c82d705ac62a81650e061b043628129024a314c62485d5188a17044dd80070a4e14a42868b83189e111c626416b98a6026c625816918aa1c0c494817482cb4edc0b1c02d2d4d03eeac9969c81d31b0c36086c5153e2fba041c6c30d821b1c0418b66817f18d407440b381021b1405f8552814f02040dc918d0137149c4dd408383d229ea03eca89169d01860cf8197026d016e36186c5088e44ea02cc6c30d821b1436380ed098a0edc05d402d82f2058c01680590102018403e918d0392313202cc16300b205e403e8409003a4724381870100d6016c0d786930cfe0e2c136921a80b708ec0bc823700fa058c8c6840f23920fb40418061005a020438186c30d821b1438086c7093e026caab8cbd19d617cc187805b014d026e0bc816300fa46340308081086a10ac67f407d8106018402c802d02f21b0c35686ab0d8218bc10c82af0d2601f46278d05046e064c0c3407d80b205e436186c100c20864349802d0102107c03e8c51047633aa041c06100b200b40bc808102c64614118939a80c30184016823118ad0186016817902c601842078c571a1608ec678807d82f202040b186c10d8e06241914061805a05e404081630d861ab435586c10d8a1b1c31794a318ae0e6c11d8d0300de33c202dc17902c61aac02d405980b200b40bc80810d8a01841148231045e062c62b8c4b03660384418953e80c301640bc8163081e016404d817901021b0c360806104322a24157843f0c8a291a030c0610476016436086c71a16347c6678cf10c2a1bca030c02d0d5a1c0432f8c57005a058c0bc91c9189e020436186c5083e06c40b28c5080b3062ca3a402d82f2058c35686ab02d6103c0168059045e18aa02cc179010202cc218816b0e06058c38081850716288c8e481c501061b1c24f84090d8a007415784e700b2060c0df8060805b05e404080b3086605ac0b1870123921c0c0c2838b1446102401086af038a020c358826d00fa2e5413c802d0d8a007436380fb0726103c30687050c4a333c1ae8ca32a3e335a059c16b02f2058c38091c90e0606141c58a230812008435781c501061ac4136807d172a09e401686c5003a1b1c07d8393081e18340de8cd318ee326c31280b318e633120e2c16b02f2058c38091c90e0606141c58a23093e01d40e241bd82d6062e0bc81630e024724356865e830b1b0c362817907c206f20c1c6c100a633b20b5c179010205ac68584251a3105ae0bc80810876109c683409b82f202040b186c30d5a1aac36286c704b205ac009823728fa08a4a51840d013505ae12c8163030606140b5818b2c96071462681790102072e62b81c9885e314a053c647014d07160bc81630316592c0dec081036f06dc0dcc43b0862340a0dbccff036b10cc68c402d805e00b465c418b82d605e4040818b1486026e04d81b383624f2c62741b18832109c626418b98d631942138c4282d705e436186ad0d561b04118823b035e18bc0c5816b18d6318410c86c10d8e1a4c54486f282d700f40b5418b8d561ab431781790d861b04380818b04321a4c32f418b82f202046358d0b1486062a0d7c23102f2058c35686ab081e08743154185830609640bc81630e061c040c281b3036208c411d966d19d606bc6648d150d5a1aac36086c71a0a18bc30986f2836306cc0c1818502f202040d88c511a0a109468941b38306061412c81790102064c4f781b182f202045118d86832705e40b187030e0259b40c981afa392288c24f4193847608c40bc80810d861ab435586c10d8e18bc0c98d0b19d21bcc31c80ec832705e4040841f083a34620c4c3f10de506160bc808102c61c0c36186c50e02319c0c28c6307c20e2c2528c65073a10841f38043188506160bc8081085631aa0c1c6c30d8a05e438181630e0201d412c81850312060c0c3838b07c202040c9842f0856344a0c9ccfd086a33fa0c3c0810e061b0c36287011a0a10ac21c8cfb030e) (ReplayFast.packedGroup 6 0x174095813117ad017600a800500261c0c38286c50e02016c8d58b3313360d7202dc013000a1aac35881a914aa46aa00ac015282d00be00286c50d8e04c407b40158e061752009c02f030200bc0b480050e0a004c02d808100de1c0c00a81c100c2048c2ed85d50352017403181a30321018e36186c52d190186009802f02d22fd400ac05b0d821b1c01786c502d2131400280650102038436186ab0d5e018c1c6913b162e018409385410646152463d8d07191e005429782fb1a2e06a467b406180b600bc03086c1002636f4980406380b61b04363802f0d8a1314040806f030a0202030c6c70d821b14262808100de1b0c0c3405d81c200b43608cdb195a322467a838902e1004e02d802f0d821b1436380a9282e00bc0b4800500b6019407086c30d821b1c02e80ed00c2004c0b08cbf03d23cca030c0810d861b0436286c700de027c67f872307c200e424a812c80bb00b40178169000a016c03280810d861ab435587050d821b1438086c718d20174146822d1a3201bc0768cff0c7244ec317843e80bb00b466f802f01c2004c65f826102c1004e02d8081005e1b0c36286c700260f9c0378cfe80b700bc02c8168805f00bc018800500d233b436086c50b62149c039405980d20012018ccf10102016404080510062339a028c0050d861b14aa8402f805e1c0c85f402f800a01446788ced09ae00bc0168cd90d821b14b3f867f0d1e0b82028c005010233c40288ce70086016c02ccce9084633b2028ccf1010200c62178cec805f1b0c36086c502c6137426d808119e20f8467386830119001e016959e800b059400293b709ba5a52002c051006200140408007084a10dc9db802f09b63412028c005014e001a018c1210009001e040800703963132003c165000a4edc36186c507c2136c090400598a600b436186c5000a001c66f8cff07c2288c1cd846d18d251f409e8cbe800f06d4040400581021b0c3628005000d00be04086c30d8a001e1f093aa800b02049d58d070102108400293b70e061aac3578d1309b611fcb0e896c800b4edc38186c30d561b14357816502d600140408007005e14ec9d583e108fe136c2bf816e805f0014040816b02ca4edc36186c5005e136c1f081b6805f0014040816b036e001c002816b02ca00b436187050d8a0f8424a839b2c962574a3e8031001e02cc6348c7b013a4594658400f824232fa003cd17000a02040b5843b1a3900169db802d0e021a649db81650d5e1aac002853b001e05d426e86c1000e136402c816b005a1c0c382870108aa0ccca0b802f0f4a1f7c6708d091a3a33e468880a5052624142598729010a333434184cc805f4edc0b286af0d56001429d800f02ea115426c8b110d861b148de87030b02114c0268060801f001c002841302d601440168d1719be33dc68380a5052612e404887371e51001e0028007075e1152003c005082605ac0d2819b0342003c6478d171962341c003918a801f001422a93b702ca136438186af0b021e9436186c5237a1aac29d84dd0826016418f816b09821c1436086c702ea084406f813701962c5c0af819100ea11f440287bf22ce003c6488c8d190231fc64585c10ad22b5c5fd400f805a59f444d8c971942327479480078b361cda002c41302d605949db802d088e0014003802f1912340466d8cff0a56029400781a1016a326a017c6ab0d5e14fc26c84dd0d861b04362802f1a3234740578c92805f00b435586af0a7e136426e8703033606842c090cb005e33846418cdf194e325c66e852b0b825572017c4d90e061abc2c090cb005e1aac29f802d0e021a6493387370eca01746478d171a1e327c25a91cd00da0bdc3be8cca80bb1b1426e84d90d861b0407280df076e4112003c6ab0d5e001429f8165088e4edc26c84dd02d61b0c36086c500c6001c6438cf5015e33da003c6ab0d5e001429f93b7005a1c040b28699088e01640b580071912336c67f80a502ea3b54199877d1989001e9db816502d6111c00280630d561abc29f84d909ba104c028802d0d861b04362802f013234646498ce30a56039406f80a505260edc02e8bdf000e1cdc2d3809081334edc0b2816b088e001403186ab0d5e14fc26c84dd005a1b0c36086c50132320c66f80af8a56039406f83b7282e2f7204cc16b005e4edc0b28447000a018c35586af0a7e00b4380869909b2137420986870e061b0c36286c7014a0a4c4ec809904b212d4341810710f632ec2bf85f3028d018e35586af0a7e1b1426e84d90d0e00b436186c119c2345c6808cf9052603940179191282e1c6c0f84005a76e00b40b2844702d61a1c0d2800519c2340468e8cf924ce1cfc3dc886d033232ca002d3b70d0e05940b5805909ba018c0028199195500169db868702ca05ac02c84dd005a018c07f8413063e02bc01780d719be02941499621000a026206bc0d7033232d206bc16b276e00b438081650d32136426e841300b2035c0cc8ca681af00bc34380a50526499c04c873f096a20f434180d7025232bc4dd852710f5035e36186c10d8a0b9431185a701ae193a057c447033232b2031c447082600b405180af19b606940318cf52c8a1cfa057c02d015e337c68c9267034a1cfcb228cf6815f00b436286c70b8202bc561800715361cf40af80cd0f124e2408a8c71070e069463a41158d8a1b1c09280f680b3)) (q (ReplayFast.packedGroup 6 0x254135836900dd025637580952601026615d9454812b003c157916f282d015696a800e808f15fc003402dabce001a007d2fd008e455c01b8095001e03845998bbd2825003e04a800f0be21bac01694172d7a19a40f9805326ea504c02a9156812b17c44388045005a505cb5e959280ab1ef45de81e929d22ccc31b9163156d011e02386fb03d2455a023c0370886011443887bd108e2ccc07086eb0bee1a9416a9410801f505c00783630b2a017497e400fa2ae110c59986eb001e014c0228871177a1e8a007c0550886003c2f8803701c22ccc022887104d6505c5dc80fc801f00dc02a8443008a21c459980e1008e078438a94170e42047c0078a7c8123001c52085a3147101560238363282e1c842ca811f1ffa0152023c6eb282e4c0403687150a161c8451680ab0dd64c04a0b8443166601144388bbd2822031489285f10e2a011a047c36d029615ba03ec54901010046008806b80d64c02008c2cf00a60704070859528fe00441b180b100d207a40478b0d15960adc36a9301253a020403e93a50de501f66f284c50bba18e48a7807d09da0c8c0bb8006811f0b3c046c71b016101a6070815880230c7c02981c10b2a176c2ea81a3148a06444eb806900220152037c67500dd02260f482da810b3dac1308e1e810723dc27788ef11ee23ec47e82b50db65a4a03ec3b50a92535a03cc0791f5a253203cd6a316ad0006000954280eb0004080407380024a7a037c001270101b600091c680d700049cf406580022dda031c0010fb5017600092be80b70004ac8405980024fc202ac0010e1900ee01d925f21ed01461c080ef05fa0fbc29a85a11f6500f60008c3a80770b5ca0a40318002043c29c90ee805f1634003402d8e4249ac221802d005e563caac402f83020204935811f0aae00bc322830d233e5392017c6cb0da22b32016c08124d61914003802d023e155c15d882110ea1c540558acd0da21bd2016d26b088600b40719558805b49aca0b84431bca00dc000808124d6505c22195430c8a505c99494ad0dd6014ca5486f510e21ef4423808f088600b453180fd029a4c0a016cabd14da53a4512402994d6137a013c63d010100561d9924d0101001e003801500523eb45ad4015800e253a009c3b50101003e3de88470c620b5406586a505e638fa003c71b004d001603c8001801e026c003800502ca00042259475005a1c0434c806902d2003c36086c505c2261403e823319e633643458cf0800f003c00080050d861aac36086c50d5e00540098007005e010c845913b025651d42a0823301e201f421f402f802a000400286c30d5a1aac360802f00620862017c015000a020400780010d5a1aac68184171376342c2938031081d004e00a8001000a1ab4355802f002600c6119862a805f000401687010d36020400786c30d8251d410c8d0b083a345200ac0310102003c36086c50d8e02a426285492cfe0c8a007c001000a00b436186ad0d561b043638d1b19be003c0038d1904321a2c314862b00a208b41198cff197e33b42f98776800f0004003400f800200b43808699005a337c0008d1b000a1b0c3608d190d16003c68394750c1e10fc03489ac801f001468c86c30892112c67f806902d233b411c8cbf001e17cc8bd401380a20204000802d0e021a6c38186c30d821b1410c92bd1a3e338c68a8d03093e1a3430d400f805a1c0434e86c30d82337c65f8d1319fe1a442f98c3480031b0400a969d00b2004c00287030e0a1c04040802f0262000463d835d084610bc63c805118ed000600a86c10d8a4bfc0178013000a003c016800104660964098812b00ba020400a86c10d8a1b1c0c18cb119be323c6658fb519ee0684b30838f10fd003e11c80048003020400a802d0d861b043628001001e292451a83b50306346467f8a4d00c65a9a007c05d000a004c01781310e061c140008791031e00f40448081002a1b04362800f010600ec05981831b7a541a01dc1a100d9003e0408cbf001e33044dd8dbd0a9226aa000c005002600bc098812b00ba020400a87030e0a1b0436281950076000402a8ca518be32fc0b386c9137501563828005002600bc098805d0e06065400a80e9025600ec04086c10d8a1b1c0f48a91139229ec62d81a1030601b2000c02d18da31c413080008077020400286c30d561b0436286c70d5e292451a8337076a31ec63b8549008644ec2a08a3a805f017400a8013000a00b438187050d821b14363823926da00ec492802f0466015402d405d802a004c00287030e0a1b0436286c7026608e485c806b26da010c02d8925032e1cd202dc701005a1c1414687030d861b041ae8c6d18e231dc00085f304c2292200ac013000a00b43828701002a04cc11c871502fa016c9b6828d18d6338c66082611225016e0028013002a04cc38a805b00ba1c0c2e98c1e80bb1b1400286ab0d5e112c68c853b249d016e0ce80158d8a1c0c38286c7002a0174065871500ca06ec0c7819f00b5019602c806480db00b467b8cdf070e32c2032c6c30102019438a86470c8a07ec3418c3680cb020468c85511375017600980050e061c14380805d010201940988c7b0aae0d7436186c50c8e191431f8bed0d062faa032c081000a00b438187050d8a1c04363936d047200ec04a802f18e20004636823306ba31bc323806185220c7202ec013000a) (q (ReplayFast.packedGroup 6 0x19c4adb86f701f6012c2ff811d0816021409b819d0a85021609e80090ce256dc1ef9299007e1bdc69880fb009617fc385923b021e40e404280f328b9012eac2811325e1002637b80fb00120a1c1e580d925c60e84025813d06b5012e08986f701f5002609e84f90e0e166428d804b2ade002435985e50bbe3d748f680ea8097050c05b851b0e0e012c9438602828704f497881430dee16445af41438a364e3a09ec6f70a2104d69948b5e8207040ca0a40c1812a0c84060410d81fe116c727406da82a01b49804085804a095481c866480c30d8c2cc8061008a001c08c8135010a2fa2082c4eb0a25033e0018a0e817f07a4997808880b3004c507404f80fa004c36b40438132033403f40419b46362c6a6401d803a472c020401da602050c0268043017e00740df9648803b01040a1801d2c96041402c8043009e033c117813c819f033c12240bf82860f6c086401d82860f6c00e8041017e13e401f925a8287050c001804121ea2c2c8f5963d2aee393a0a1cb0b021b43d42704047807e011a02cc04121ea1f340a18b0b04461b94086964b1f824ff4b1e8058821b088c73483e5298a0434971414384461f341ed83df020a14f46e741058c5a1a4c92a40bfa072393a020c0bf0082505205fc041017e1c6438d8fad12a102fe02080bf1f5a26a205fc7271f5a256a033c045007e147a020c14307a6010403380bf020a1c9401b8a74820b18d4392803714ed02fe26e80bf006e29e205fc4dd0e360412033c4dd017e1bdc033820b0e2e3eb44d8406780ce1c9431a815280cf019c7d6895680cf548c38d8c11187a1774065932b0f7616446f0814d00ce175205fca0f017e02cc38d863a829f022499686888083050c26e83d32a7213745798041157e2bc2020c6350081050e0a18fad029e000c0bd805502a9053e0a7815592aa1c6c4db414f804e015427183d9041505362e78147832e00b20a1c13f00060f64271413f81fe0154507413d8dfe03ea06bc41301ad04ee209968881031054040412d883e0202095c41d010104a620d8080824f10840404125884a0202091c4310101048620b8080822b10dc040410987e20202083c6430101039e2b3815c800f161400340c988ce001a048c15b000d0216234800680cf16d4003406182aa001a01fc58b000d00866f28052801b003411d86fe801b3eb48458527264e00dc00c90df0dfe0d9c96086b50d6e08e41198dc3007e589c9b98d270a3a4b249b8808b004202e4235870b001a0db41ac82a6801b070c29385bb00c20034073806722324c942968e94801b149c2dd8007078a0034048808501923db47b885691db503260e182610be650946f34091838616ec06d80911e7d018629385bb0d0e03242418a0701ce41447b88fa5207e3894239806081f340cc2968eb681cf039c30983ab1d9614b4839400da04a416c75e81a90019039e751852f2b1501be07380f900de3afa07cc60f0755039e07c8ebf0a564172037c3710a56184482d406980d201ba039c3b30101018e0008a0e80b704240404057856e0ad404d402ba6a600aa000d30100ae50547dd800080af50540738081075e0ed425f400180025054073808100c649fc02b926500e5015ea0a9329019619a46d48057210a001c0008845109e43843d787c500b6136c9b38dbd0b3e4654855845b0ad61a9c16c87a280b7505402b80f10cd236a4726908501ce17c407487a524b258f45bd8b8b06be016c123941128925102031c0070cd20004a0a80e7010217c401b941100c6033407d9441001e2a5402d8073109e1f148b180e5a76202f2039d2cd0f6e03fa031d43b2b46005e2fd88230d4a5112000d41501ce02042f893010cd20404078801700ae0004039806324fe510400380e50f46040407880cd2b460abc274881f01fe212c46c40e7a82a00dc98084dd020e50440929265022a039c842812301e20ebc07f8689109e1f1416d82d901621a9c38d8120824b032c994927f019a03ec98f94408247448427c84050dc63a32090c5dd0d122114427946b0f8a050c532411bad7a03ea08ad27f01d20edca1d85fb03e6177407f4107a60250e4078810183d21e8a002d415055e001412982848023027c38c80b4801f003c0084069801e01a207fc00f087d03f6007825681ef003cacb40f1801e544a076c00f094103a6007943281cb003c17640e3801e241206fc00f11cd035e007855a818b003c2af40bd801e2c3205ac00f16c102ce0078b70815f003c59e40ab801e299a054c00f14c1029e0078a2a814b003c527409f801e2dd204ec00f15f9026e0078ab88133003c5554095801e278203fc00f142501be0078a1480ab18e4040400fa82e4bf4001800e80933bdc81b85692055011627d800680571c24040400fa4d6003c01580e100de046a015c00f0dd6025402a80990d7a026c599804510e2211c3de807f04d607842fe85f7075e1a94024802b20f2012c16a8e3f1e6501fe02a8099012a01fc007409b80aa026404a800f00fe110a024d2c10091026602a8095013209ac2cc8075001d026600780550272078402a84431666011443888470bfa0ebc96484431666011443888470bee1a943de8037017901560078055282e01be000844280ab4bf4375927f16660114438884700aa078423b8721012a539202ac04510e2206c02a808100de0264003406f801e) (ReplayFast.packedGroup 6 0x1ed40f781072255018e84092f30275017e004801d0021016600680092a3a520202bc71b14a10016002800080a7472c000404b80021b3c0684047a64e000201ecc2b00731bdc0004029807a00a2017c36106c6036a015c02f000d0086010802b1af6048c810402b824204a46bf4021a03635e40929016801f0034b1280c30a3d00362c88b7300021bfc0048707001a1a74007823b0021003e0008707001a1a7437f823b0071003600090df0dba165c2cc8021011600642c880430386002401f85b90dc21adc3858037008e00341d7851b211600740fc800f22e600d4041952f1c7600ac0b395e90b5638d2015cf411ea214a47a6400d800200dc010804321be1b742cc85910012045c015800d00f21c9c18a404780020024b25811710c90086000859921be1ad401086fe80873eb400040398002437c36e80091b69008601080010b220cfc19a803f0012437c35985b90072592c845918f03f20074195800f8702003c0cf82a7009100e66018b7280430004004851d26e2349c01b8031067e045c01090df0dba00ac92e815080631bfc0004021800208e486f86dd0055005600083f90032137a008c00121be1b7402d400f854e017a002c019018d00060818057282a00049808021000a0054071836d0022003c00482af247a103c07d8333037e0282010c005006e4c04000859100ba0dac6f280fa802b00dca089301004200540008de500a600140088047141e03a438d80730062012c5ff8bcf027d00c60358020802b001400a4021800a00dc0089411276200dc008808d000a00dc98080010b2200841b5805c80430044980871b01be283c02380e900e65104000800901da0adc15784e901fe04fc61885dd17fe4e1cb4881e503d6211442784f309e21f3c3f187c500f603541a387a125b60e4200ad3b10021001601b941100220234507800503d201b402393010022005407480730e3601fc04e92b3011203fa00aca0f000a07a4000806d008e1644a2080e900ee01cc02c8247289253ac3d4813f0f9a53b2002c00501e1004601b803922fe03ec0088095013e00540028047017a0adc000800900f2008438c80b50b22010c862851d0196525406c803109de16ac52940438042004404a8015000a02f404f8001001201e400786b50d7a011427f80650b56051407390e71dda0ccc0714039802a00440028037007100869809415220a0052008c01500d6004200ad415002a01b402380af141e0004010803722fe018c039804280c74c049268000802b00dc5078047015e5054053809500ee00048bf9301002a018c12394490f521eb442488090d12043423d4063808e283c0579415014e45fc000809500ee4c0400a80fb011607a400780091d9e4bac2078def064a387a02cca0f2602000400a81e91d9e03fc2ee814f2686032c22d80712189011e02c9414807300e4023405981f62ee49804043817a0adc05381e905aa1f04425868900b203fa007c043001e04e4000400f808601b407280010a224c040008009001e03f4021806d2749003e38d80f100ae1e8c50781e9001e010c0368001001201e408480ff00b201cc980807d015d01665ff8107274a02ca02bc5110001003e021800100a6003c01b8de51e65003e021800f2829010e01b94112602505493280010012010c01b8039008e0014034832301824c0404280ba808f03840558063017900e60008009006e0c8c05880e10686038c01c80470b56030402b90e680730d0ca0a8001008a014c96490c501b200c401f925b2aee00dc0588009007247ac98081f325d500e638b92650071010e02193010002002402c8079282a0abc882810909d203fa02cc0432602000400494150e360abc88284e901f9010e02c93010086025a025c0a50096283a04bc07f014a514c5078001282a005408080090112493407e408980ee0222042ca0f0002505400a810100ee021407f80899c9e3b3c22d824710165132021d30100b2283c000800901e250540769441020203a400a8043010a03fc727845b283e238ca26408580024934084404380ee0004a0a80150b220114021845b000e050472780ff0bba04242fd9121109a06b40a440438002505400a871b289a2014021803722fd012e0f4804a80b3000401d800926025054076810900b203fa03ed41500b3136c5f2404789de026405589cb015216ac0ef4043807e0114a7640178b2e002402280c912da032400b4031807e021200bc045008d000e27586d30e610006980800100b200dca08941524fe1c6c0188003016220644118a0f0f9e1f1400b93b1000a01b407880430111005ea0a8003141e572c8b3916301f6510406581e103d203c48a082f90ead000602c8037023e027c8bf8017017a0004076941509d61b4c0018a0f0062206487087cf2b2a177407f86831c9e07cc767845b01ee091ca0f834701921c3c6d24031a82a0004076809b21a601f4a204017823e0014018807909d6029c01b917f00b250540018a0f00da07a404b943b002e144a02cd41524fe03ec1d780032a2e016203ec11b00f9026e0668104810b2e5400340638642026a002c0052601012e01b809880634c04000c001019e5052004c6f700c61bdc004813500124a841ef80091a6204f437b80fb009617fc08e80850dc600c40ce9572806304f433895b7009613e429f80310a750216004813d1a62)))) (q (q (ReplayFast.packedGroup 5 0x3a008c00d089a0062007c011001d0066039851c8023010c153400f8702003c00880190036014c2858591033201646b985cf003a019c29281f9032e008c0228020804740a481885691de9008606288250eca008409290231d6257fc73940219b0234fcaff8d36803b014c02c800b0041006600883810046006c03d8019004200c400e8d83206604948124023abaa006e004800f062a01e2008c009001e01e4008801b2baa0c5200dc02b011d00460078381001a002428580710d6a147c28e80750022007422690331d6e360c79880d70146209403187652bb9003e1c08009001e008c006804d00ea006a026c00d00e21ad428e8447003a0132011c00f0702002400680710d6a01ac28e851f00b20074011404d81f24092011d02500ea03e2010c03100410066004964b288e01fa007c00f1ae6003c1c0805303320064015805900460116026910a8033003402980090a3a01142dc801903f9003e1c080092baa2dcc034800d00a6003c038808f07861ad428f807503fa21ec7bd400f80a6002402c81fd0086003a034cb73070200242dc8045007e014c033851d003219a4034802300ae442a034c0530d3a012c034407d80021c6c38c895300fa2542047c071001a5492045c01901150146021803480570044006801b80e6147a008c3c30012014c20883c300120664015800d07aa014c008844d00de011c0cb808f01ea05fc06e819d1b7600940cd801b00a20174342408f833a00b2044c089017d0236044810a806336fc0184087811253a203ad627006101be119803080af04c4018404d826600c2025c23b0061012611c8030805704bc0184011802206740a3401180160f0c01d9039001600ec1e18077009a0ebc004935b003a067403881970d6e1acc036803700220224065800d00a605fc03a8be902320e040248535011e015c0a78530802300c401b812f032e066402981c30f36012c0cd8685044e34e4912806e8017002c00083d92172002402984e300b5002e00480532172016c00590b90a3211fc00e819d032e0104015400b806242e401b8519025e0034a4a866302e6001c008800b003a01060888041024a021a008c00921720042045c01d08a9022618f8030810f414c82f85691df9021638c895a8107003428f406f870201ba011c083004604540958d7a810735f480f81252059015e02b8660804735fc09390208037008c00d814a80df03bc29a82fd00de3eca00cc00d001210448eb900280030064000407f90ca000203ec087000101eea91800080ef0fe40004073a4be0002038d0df000101b6370800080d71b74000406980021bdc6da4065806609843c991550f1a) (ReplayFast.packedGroup 4 0x26003801100924db4004840f001a003c00b84a7223200540848f731c4e3f8c13080db005e024a00bc007002201249b68009081e002c00d801d1e1a3c7c79e8de900de005a00ec007002201249b68009081e002c0078343025a379c7858f1d015a00cc130869100de3c4c10b8291038e034c6f890c31e323cec32d8f428037001c0088009081e002c7a48f410102442c79c40179e2a0a440e3806515fd0056013805511fe0004a124011800e012c008818d16e500360078a6b16e5001e00b8043001200dc0038073001e003492d851f00b616e400a80292835005600b800d00b2005c00380730012147402d805f002a010200bc0091b6a002c00680730a3e0024038806d00ea147400381f90b721acc0078017003206ac901834d00b900660219536802f00ec272800d00e6496c28e83c30a3e02e40128071000e07e4359800f04aa480a003c00f000e0244016401588fe0054a4a4007803201cc01f800b001e002400d835f003a001c43d81a9034e005c010807708aa36d4038925b0a3e0f0c045806d0496032c32d84cd008600d40119119103a24e2011c00b001e3c5ca12802f0bba0222010c00909c2016a00ec091001d006e00795810d6e01c200cc061001d002e02980730012003428e851f00565474005400f808e003c02180850e4e)) (q (ReplayFast.packedGroup 3 0x17740288007056a0064021800d09d6151c00780030e361eec4a88087220a2422007c019008601444ad89a9220a468c489400d800a010c00f400b800a0004003804300a2007c00c80090bba0ad4021800b12b62a2c00191050f76021c484400b8012177436c871b09d60ad402191a30d52244c1db934912f9002601c80432a5d0006000804302f5001e021804708ca24aa000c00100310016029800b001e001c2c880710baa1adc00283632b0100160219537000e010c00480370b22002c6de80048013002c00380430b224a74a9b400780e6001c0048057010500260088007001a012c004400d80e600c484593e509c1) (q (ReplayFast.packedGroup 1 0x14400382b50002000c002804f0019001600480050079002600480010006015402880070026023400c804300f9002602180391331000e004800b0002) (ReplayFast.packedGroup 0 0x6e014c001871b008600044db40038002014c02189548003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33907 : (runProg 6 (evenMask 217) (s33907,get4 s33907 0) p33907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h79 h84 h96 h108 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33907 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7751,(R u1 Z4 1)⟩,⟨(R u84 Z904 84),Z5029,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1793,Z5794,Z1793,Z1793⟩,⟨Z2605,(R Z6978 u108 108),Z2605,Z2605⟩⟩,⟨⟨Z291,(R Z3983 u12 12),Z291,Z291⟩,⟨Z1121,Z5354,Z1121,Z1121⟩,⟨Z1952,Z6174,Z1952,Z1952⟩,⟨Z2850,(R Z7156 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4749 u12 12),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1364,(R Z5511 u96 96),Z1364,Z1364⟩,⟨(R u121 Z2121 121),Z6618,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),(R Z7388 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z691,(R Z4861 u12 12),Z691,Z691⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5662 u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R Z2344 u125 125),Z6853,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3458,Z7578,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7778 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R Z5234 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,(R Z5837 u127 127),Z1825,Z1825⟩,⟨Z2656,(R Z7012 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z338 7),(R Z4263 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5407 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1972,Z6282,Z1972,Z1972⟩,⟨(R u57 Z2941 57),(R Z7223 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z573,(R Z4793 u12 12),Z573,Z573⟩,⟨Z1395,(R Z5580 u127 127),Z1395,Z1395⟩,⟨(R Z2186 u108 108),Z6713,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7440 u108 108),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4883 u12 12),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5692 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2402,(R (R Z6879 u108 108) u116 116),Z2402,Z2402⟩,⟨Z3521,(R Z7610 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R Z7801 u116 116),(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5291 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1841,(R Z5872 u127 127),Z1841,Z1841⟩,⟨Z2677,Z7061,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z427 65),(R Z4451 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5434 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,(R Z6394 u116 116),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7279 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,(R (R Z4813 u12 12) u96 96),Z599,Z599⟩,⟨(R Z1443 u96 96),(R Z5608 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2239 u108 108),Z6757,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3359,(R Z7472 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z797,Z4927,Z797,Z797⟩,⟨Z1738,Z5718,Z1738,Z1738⟩,⟨Z2461,Z6898,Z2461,Z2461⟩,⟨Z3568,(R Z7656 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3818,Z7831,(R (R Z165 u12 12) u20 20)⟩,⟨Z1088,Z5325,Z1088,Z1088⟩,⟨(R Z1894 u53 53),Z6062,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7124 u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z478,Z4683,Z478,Z478⟩,⟨Z1320,Z5471,Z1320,Z1320⟩,⟨(R (R Z2078 u72 72) u103 103),Z6522,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z3048 121),Z7323,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,(R Z4840 u12 12),Z653,Z653⟩,⟨(R u126 Z1535 126),(R Z5636 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2266 u12 12),Z6830,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3417,(R Z7520 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z864,(R Z4989 u96 96),Z864,Z864⟩,⟨Z1759,Z5762,Z1759,Z1759⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6936,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,Z7715,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R Z7759 u108 108),(R u1 Z9 1)⟩,⟨Z908,Z5040,Z908,Z908⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5801 u127 127),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2611,(R Z6988 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z3999 u12 12) u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1126,(R Z5362 u127 127),Z1126,Z1126⟩,⟨Z1956,Z6202,Z1956,Z1956⟩,⟨Z2884,Z7164,Z2884,Z2884⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4771 u12 12) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1376,(R Z5516 u96 96),Z1376,Z1376⟩,⟨(R u121 Z2128 121),Z6642,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),(R Z7395 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z696,(R Z4866 u12 12),Z696,Z696⟩,⟨Z1623,Z5666,Z1623,Z1623⟩,⟨(R u126 Z2377 126),(R Z6859 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z7590,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3727,(R Z7783 u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R Z5244 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1829,Z5850,Z1829,Z1829⟩,⟨(R Z2660 u116 116),(R Z7023 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4303,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1204 u20 20),(R Z5416 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z1976,Z6310,Z1976,Z1976⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7241,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z578,(R Z4799 u12 12),Z578,Z578⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5589 u96 96),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2194,Z6722,Z2194,Z2194⟩,⟨Z3318,Z7453,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z4888 u12 12) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1703 65),(R Z5697 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2412,Z6886,Z2412,Z2412⟩,⟨Z3530,(R Z7623 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R Z7812 u108 108),(R u65 Z68 65)⟩,⟨Z1028,Z5301,Z1028,Z1028⟩,⟨Z1848,Z5970,Z1848,Z1848⟩,⟨(R Z2689 u20 20),Z7073,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z436,(R (R Z4467 u96 96) u127 127),Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5440 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2043,Z6430,Z2043,Z2043⟩,⟨Z3018,(R Z7289 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4827 u12 12) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5614 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2244,(R Z6775 u108 108),Z2244,Z2244⟩,⟨Z3376,(R Z7481 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4950,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5736,Z1744,Z1744⟩,⟨Z2472,(R Z6913 u108 108),Z2472,Z2472⟩,⟨Z3583,(R Z7674 u108 108),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3833,(R Z7839 u108 108),(R u84 Z187 84)⟩,⟨Z1103,(R Z5339 u127 127),Z1103,Z1103⟩,⟨(R u117 Z1914 117),(R Z6086 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7132,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z482,(R Z4731 u127 127),Z482,Z482⟩,⟨Z1328,Z5492,Z1328,Z1328⟩,⟨Z2083,Z6542,Z2083,Z2083⟩,⟨(R Z3069 u127 127),Z7350,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4846 u12 12),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1546 126),(R (R Z5642 u96 96) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,(R Z6837 u116 116),Z2310,Z2310⟩,⟨Z3425,(R Z7535 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z882,Z4995,Z882,Z882⟩,⟨Z1763,(R Z5773 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z6941,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z7727 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z7765 u108 108),(R u1 Z15 1)⟩,⟨Z917,(R Z5050 u127 127),Z917,Z917⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5815 u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2620,(R Z6999 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4047 u12 12) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5380,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,Z6222,Z1961,Z1961⟩,⟨Z2897,(R Z7170 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z525 79),(R Z4782 u12 12),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1387,(R Z5531 u127 127),Z1387,Z1387⟩,⟨(R (R Z2159 u46 46) u58 58),Z6662,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3231,Z7413,Z3231,Z3231⟩⟩,⟨⟨Z702,(R Z4870 u12 12),Z702,Z702⟩,⟨(R Z1627 u30 30),Z5672,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u126 Z2386 126),(R Z6865 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,Z7594,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R Z7791 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),Z5256,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1833,Z5855,Z1833,Z1833⟩,⟨(R Z2664 u116 116),(R (R Z7032 u108 108) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4411,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5422,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u7 Z1987 7),(R Z6334 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z7258,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z586,(R Z4803 u12 12),Z586,Z586⟩,⟨Z1424,(R Z5596 u96 96),Z1424,Z1424⟩,⟨Z2226,Z6732,Z2226,Z2226⟩,⟨Z3323,(R Z7459 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z4893 u12 12) u127 127),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1723,Z5705,Z1723,Z1723⟩,⟨(R Z2426 u15 15),Z6890,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3545,(R Z7629 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,Z7820,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5314 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1866 u108 108),Z6010,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2748 117),Z7079,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z462 u12 12),Z4563,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1290,Z5445,Z1290,Z1290⟩,⟨Z2053,Z6446,Z2053,Z2053⟩,⟨(R u57 Z3022 57),Z7298,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z631,(R (R Z4831 u12 12) u96 96),Z631,Z631⟩,⟨Z1481,(R Z5618 u96 96),Z1481,Z1481⟩,⟨Z2250,Z6796,Z2250,Z2250⟩,⟨Z3384,(R Z7486 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),Z4957,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,Z5745,Z1751,Z1751⟩,⟨Z2495,Z6923,Z2495,Z2495⟩,⟨Z3593,Z7690,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R Z7845 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5343 u96 96),Z1108,Z1108⟩,⟨Z1928,Z6126,Z1928,Z1928⟩,⟨(R u126 Z2809 126),Z7137,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z486,(R (R Z4738 u12 12) u96 96),Z486,Z486⟩,⟨Z1338,(R Z5498 u127 127),Z1338,Z1338⟩,⟨(R u57 Z2097 57),(R Z6562 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z3090 64),Z7362,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4850 u12 12),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1557,(R Z5650 u96 96),Z1557,Z1557⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6844 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,Z7549,Z3441,Z3441⟩⟩,⟨⟨(R u84 Z891 84),Z5010,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1773,Z5781,Z1773,Z1773⟩,⟨Z2560,(R Z6955 u108 108),Z2560,Z2560⟩,⟨Z3642,Z7733,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7771,(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z5209 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1821,Z5821,Z1821,Z1821⟩,⟨Z2637,(R Z7005 u108 108),Z2637,Z2637⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4227,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1143 7),Z5401,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1966,Z6254,Z1966,Z1966⟩,⟨(R (R Z2926 u116 116) u128 128),Z7205,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4787 u12 12),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1391,(R Z5558 u127 127),Z1391,Z1391⟩,⟨Z2171,(R (R Z6694 u108 108) u116 116),Z2171,Z2171⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7427,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4875 u12 12) u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1672 1),Z5680,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z6872 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z7601 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R Z7796 u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z5278,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1837,(R Z5862 u127 127),Z1837,Z1837⟩,⟨Z2669,(R Z7049 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),(R Z4435 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1995 7),Z6370,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7268 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4808 u12 12),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1434 84),(R Z5603 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2235,(R Z6744 u108 108),Z2235,Z2235⟩,⟨Z3352,(R Z7466 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z784 u12 12),(R Z4901 u12 12),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1733,Z5710,Z1733,Z1733⟩,⟨(R u79 Z2440 79),Z6894,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3550,(R Z7641 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R Z7827 u108 108),Z141⟩,⟨Z1076,Z5318,Z1076,Z1076⟩,⟨(R (R Z1870 u108 108) u116 116),Z6030,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u117 Z2758 117),(R Z7103 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z470,Z4639,Z470,Z470⟩,⟨(R (R Z1313 u30 30) u58 58),Z5454,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2068,Z6494,Z2068,Z2068⟩,⟨(R u57 Z3033 57),Z7308,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4836 u12 12) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1496 u125 125),(R (R Z5624 u96 96) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2259,(R Z6814 u108 108),Z2259,Z2259⟩,⟨Z3390,(R Z7508 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z853 65),(R Z4978 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z5754,Z1755,Z1755⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6928 u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3606,Z7702,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z1114,(R Z5349 u96 96),Z1114,Z1114⟩,⟨(R (R Z1948 u46 46) u54 54),Z6142,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z7146,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z490,(R Z4744 u12 12),Z490,Z490⟩,⟨Z1346,Z5506,Z1346,Z1346⟩,⟨(R u121 Z2112 121),Z6590,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7375 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z683,(R Z4856 u12 12),Z683,Z683⟩,⟨Z1571,Z5656,Z1571,Z1571⟩,⟨Z2332,Z6848,Z2332,Z2332⟩,⟨Z3447,(R Z7557 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z899,Z5021,Z899,Z899⟩,⟨Z1788,(R Z5788 u127 127),Z1788,Z1788⟩,⟨(R Z2584 u58 58),(R Z6967 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3649,Z7738,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z7752 u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z5034,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1794,Z5796,Z1794,Z1794⟩,⟨(R Z2607 u116 116),Z6979,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z293,(R Z3991 u12 12),Z293,Z293⟩,⟨Z1123,Z5356,Z1123,Z1123⟩,⟨Z1953,Z6190,Z1953,Z1953⟩,⟨(R u117 Z2852 117),Z7158,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4750 u12 12) u127 127),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1370,(R Z5512 u96 96),Z1370,Z1370⟩,⟨(R u121 Z2123 121),(R Z6622 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),(R Z7392 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z692,(R Z4862 u12 12),Z692,Z692⟩,⟨Z1611,Z5663,Z1611,Z1611⟩,⟨(R Z2345 u125 125),(R Z6854 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,(R Z7584 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,Z7779,(R u65 Z33 65)⟩,⟨(R u84 Z952 84),(R Z5235 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1826,Z5841,Z1826,Z1826⟩,⟨Z2657,(R Z7018 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z339 7),Z4267,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5410,Z1182,Z1182⟩,⟨Z1973,(R Z6286 u116 116),Z1973,Z1973⟩,⟨(R u57 Z2945 57),Z7224,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z574,(R Z4794 u12 12),Z574,Z574⟩,⟨Z1398,(R Z5586 u127 127),Z1398,Z1398⟩,⟨Z2187,Z6715,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7441,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4884 u12 12),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1698 65),Z5693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2404,(R Z6881 u116 116),Z2404,Z2404⟩,⟨Z3522,(R Z7614 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7808 u108 108),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5296,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1842,Z5954,Z1842,Z1842⟩,⟨Z2678,(R Z7064 u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z428 65),(R Z4459 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R Z5436 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2035,Z6410,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7283 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z605,(R Z4814 u12 12),Z605,Z605⟩,⟨Z1447,(R Z5610 u96 96),Z1447,Z1447⟩,⟨(R Z2240 u108 108),(R Z6760 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3372,Z7473,Z3372,Z3372⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4931,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1740,Z5723,Z1740,Z1740⟩,⟨(R u64 Z2462 64),(R Z6899 u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3569,(R Z7658 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3823,(R Z7833 u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5326 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1897 u53 53),Z6070,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7128,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z479,(R Z4707 u127 127),Z479,Z479⟩,⟨Z1322,(R Z5472 u127 127),Z1322,Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6526 u116 116),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u121 Z3058 121),Z7337,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,(R Z4842 u12 12),Z654,Z654⟩,⟨(R u126 Z1536 126),(R (R Z5637 u96 96) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2267 u12 12),Z6832,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3420,(R Z7527 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z869,(R (R Z4990 u96 96) u127 127),Z869,Z869⟩,⟨Z1760,Z5766,Z1760,Z1760⟩,⟨(R u121 Z2541 121),Z6937,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7716 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3679,(R Z7761 u116 116),(R u1 Z12 1)⟩,⟨Z909,(R Z5041 u127 127),Z909,Z909⟩,⟨(R (R Z1814 u67 67) u103 103),Z5805,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2612 u116 116),(R Z6990 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4023 u12 12),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1127,Z5371,Z1127,Z1127⟩,⟨Z1957,Z6206,Z1957,Z1957⟩,⟨Z2885,(R Z7167 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z520 79),(R Z4772 u12 12),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1377,(R Z5518 u96 96),Z1377,Z1377⟩,⟨Z2136,(R Z6646 u116 116),Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z7404,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z699,(R (R Z4867 u12 12) u127 127),Z699,Z699⟩,⟨(R u64 Z1624 64),Z5669,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u126 Z2380 126),(R Z6861 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,Z7591,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R Z7785 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R Z5245 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1830,(R Z5851 u127 127),Z1830,Z1830⟩,⟨(R Z2661 u116 116),Z7026,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4311 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R Z5417 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1981 7),Z6314,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z7244 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z580,(R (R Z4800 u12 12) u96 96),Z580,Z580⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5590 u96 96),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2196,Z6724,Z2196,Z2196⟩,⟨Z3319,Z7454,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R Z4889 u12 12),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1704 65),Z5699,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2413,Z6887,Z2413,Z2413⟩,⟨Z3531,(R Z7625 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R (R Z7813 u108 108) u116 116),(R u65 Z69 65)⟩,⟨Z1044,Z5305,Z1044,Z1044⟩,⟨Z1851,Z5990,Z1851,Z1851⟩,⟨(R Z2690 u20 20),Z7075,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z440,Z4473,Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5441 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,(R Z6434 u108 108),Z2044,Z2044⟩,⟨(R u57 Z3019 57),(R Z7290 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4828 u12 12) u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5615 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2245,Z6776,Z2245,Z2245⟩,⟨Z3378,(R Z7483 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),(R Z4951 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5738,Z1746,Z1746⟩,⟨(R u64 Z2473 64),Z6919,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3585,(R Z7678 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3835,(R Z7840 u116 116),(R (R Z189 u67 67) u72 72)⟩,⟨Z1104,(R Z5340 u96 96),Z1104,Z1104⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6094 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7133 u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z483,(R Z4734 u12 12),Z483,Z483⟩,⟨Z1331,(R Z5493 u127 127),Z1331,Z1331⟩,⟨(R u57 Z2086 57),Z6550,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z7351 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4847 u12 12),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1547 u96 96),(R Z5644 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6839,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,Z7539,Z3427,Z3427⟩⟩,⟨⟨Z884,Z4996,Z884,Z884⟩,⟨Z1764,Z5774,Z1764,Z1764⟩,⟨(R u121 Z2548 121),(R Z6942 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R (R Z7728 u108 108) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R Z7766 u116 116),(R u1 Z16 1)⟩,⟨Z935,(R Z5056 u127 127),Z935,Z935⟩,⟨Z1818,(R Z5816 u127 127),Z1818,Z1818⟩,⟨Z2623,Z7001,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),(R Z4071 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5381 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1962,(R Z6226 u116 116),Z1962,Z1962⟩,⟨Z2914,(R Z7184 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4783 u12 12) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1388,Z5532,Z1388,Z1388⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6674 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3237 u61 61),Z7416,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z703,(R Z4871 u12 12),Z703,Z703⟩,⟨Z1659,Z5673,Z1659,Z1659⟩,⟨(R u126 Z2388 126),Z6866,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z7595 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R (R Z7792 u108 108) u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R Z5257 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1834,(R Z5856 u127 127),Z1834,Z1834⟩,⟨Z2665,(R Z7033 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),(R Z4419 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5424,Z1235,Z1235⟩,⟨(R u7 Z1990 7),Z6338,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z7261 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z589,(R Z4804 u12 12),Z589,Z589⟩,⟨(R u84 Z1428 84),(R (R Z5597 u96 96) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2230,Z6733,Z2230,Z2230⟩,⟨Z3326,Z7463,Z3326,Z3326⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z4895 u12 12),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1724,(R Z5706 u127 127),Z1724,Z1724⟩,⟨Z2428,Z6891,Z2428,Z2428⟩,⟨Z3546,(R Z7630 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R Z7821 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),Z5315,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1867 u116 116),(R Z6014 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u117 Z2749 117),Z7085,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4587 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1302,Z5447,Z1302,Z1302⟩,⟨Z2054,Z6462,Z2054,Z2054⟩,⟨(R u57 Z3030 57),Z7299,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z632,(R (R Z4832 u12 12) u96 96),Z632,Z632⟩,⟨Z1487,(R Z5620 u96 96),Z1487,Z1487⟩,⟨Z2253,(R Z6802 u108 108),Z2253,Z2253⟩,⟨Z3385,(R Z7488 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),Z4964,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z5750,Z1752,Z1752⟩,⟨(R (R Z2501 u108 108) u128 128),Z6924,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3594,(R Z7693 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R (R Z7849 u108 108) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R Z5345 u96 96),Z1110,Z1110⟩,⟨Z1931,Z6130,Z1931,Z1931⟩,⟨(R u126 Z2812 126),Z7138,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z487,(R Z4739 u12 12),Z487,Z487⟩,⟨Z1339,Z5500,Z1339,Z1339⟩,⟨(R u57 Z2099 57),Z6566,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3091,Z7363,Z3091,Z3091⟩⟩,⟨⟨Z679,(R Z4852 u12 12),Z679,Z679⟩,⟨Z1558,(R (R Z5651 u96 96) u127 127),Z1558,Z1558⟩,⟨(R Z2321 u61 61),Z6845,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,(R Z7550 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u84 Z892 84),Z5012,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1779,(R Z5782 u127 127),Z1779,Z1779⟩,⟨Z2576,(R Z6957 u116 116),Z2576,Z2576⟩,⟨Z3644,Z7734,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7772 u108 108),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z5220,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z5826,Z1822,Z1822⟩,⟨Z2638,Z7006,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z335 7),Z4243,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5402 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,Z6262,Z1968,Z1968⟩,⟨(R Z2928 u128 128),(R Z7211 u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z535,(R Z4788 u12 12),Z535,Z535⟩,⟨Z1392,(R Z5571 u127 127),Z1392,Z1392⟩,⟨Z2180,(R Z6698 u108 108),Z2180,Z2180⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7430 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4876 u12 12),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5686 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),(R Z6874 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z7603 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,Z7798,(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z5283,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1838,Z5866,Z1838,Z1838⟩,⟨Z2671,(R Z7051 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),(R Z4439 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),(R Z5431 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1996 7),Z6378,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z7274 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4810 u12 12),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1435 84),(R Z5605 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2236 u108 108),(R Z6746 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3353,Z7468,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4902 u12 12) u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1734,Z5712,Z1734,Z1734⟩,⟨(R (R Z2448 u103 103) u127 127),Z6895,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3563,Z7647,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3797,(R (R Z7828 u108 108) u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,Z5320,Z1077,Z1077⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u117 Z2761 117),Z7108,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z472,(R Z4647 u127 127),Z472,Z472⟩,⟨(R (R Z1314 u30 30) u58 58),Z5455,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2070,Z6502,Z2070,Z2070⟩,⟨(R u57 Z3034 57),Z7313,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u79 Z641 79),(R (R (R Z4837 u12 12) u96 96) u127 127),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1498 u125 125),(R Z5630 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2263,Z6815,Z2263,Z2263⟩,⟨Z3412,Z7509,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z854 65),(R Z4979 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z5755,Z1756,Z1756⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6930 u116 116),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3609,(R Z7703 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1116,(R Z5350 u96 96),Z1116,Z1116⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6154 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7147,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z491,(R Z4745 u12 12),Z491,Z491⟩,⟨Z1347,(R Z5507 u127 127),Z1347,Z1347⟩,⟨(R u121 Z2115 121),Z6602,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7379 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z684,(R Z4857 u12 12),Z684,Z684⟩,⟨(R Z1574 u15 15),Z5658,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2336,Z6849,Z2336,Z2336⟩,⟨Z3451,(R Z7561 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u84 Z901 84),Z5022,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1789,Z5789,Z1789,Z1789⟩,⟨(R (R Z2585 u54 54) u58 58),Z6972,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3651,(R Z7744 u108 108),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,Z7753,(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5035 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1799,Z5797,Z1799,Z1799⟩,⟨(R Z2608 u116 116),(R Z6980 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z3995 u12 12),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1124,Z5357,Z1124,Z1124⟩,⟨Z1954,Z6194,Z1954,Z1954⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7159 u108 108),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4768 u12 12),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1373,(R Z5514 u96 96),Z1373,Z1373⟩,⟨(R u121 Z2125 121),Z6634,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),(R (R Z7393 u108 108) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z693,(R Z4863 u12 12),Z693,Z693⟩,⟨Z1612,Z5664,Z1612,Z1612⟩,⟨(R Z2346 u125 125),Z6856,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,Z7588,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3725,(R Z7780 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z958,(R Z5236 u96 96),Z958,Z958⟩,⟨Z1827,(R Z5842 u127 127),Z1827,Z1827⟩,⟨Z2658,Z7019,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),Z4271,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5411 u127 127),Z1197,Z1197⟩,⟨Z1974,Z6294,Z1974,Z1974⟩,⟨(R u57 Z2946 57),(R Z7225 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z575,(R Z4797 u12 12),Z575,Z575⟩,⟨Z1401,(R Z5587 u96 96),Z1401,Z1401⟩,⟨(R Z2188 u108 108),Z6716,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7442 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4886 u12 12),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1700 65),Z5695,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2407,Z6884,Z2407,Z2407⟩,⟨Z3524,Z7615,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,Z7809,(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5297 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1843,Z5958,Z1843,Z1843⟩,⟨Z2680,Z7071,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z430 65),(R Z4461 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5437 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2041,Z6418,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7287 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z609,(R (R Z4825 u12 12) u127 127),Z609,Z609⟩,⟨Z1461,(R Z5611 u96 96),Z1461,Z1461⟩,⟨Z2241,(R Z6762 u116 116),Z2241,Z2241⟩,⟨Z3373,(R Z7475 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z811,Z4935,Z811,Z811⟩,⟨Z1741,(R Z5724 u127 127),Z1741,Z1741⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,⟨Z3570,(R Z7663 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3824,(R Z7837 u108 108),(R u84 Z181 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5327 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u117 Z1903 117),Z6074,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7130,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z480,(R Z4727 u127 127),Z480,Z480⟩,⟨Z1325,Z5479,Z1325,Z1325⟩,⟨(R (R Z2080 u72 72) u103 103),Z6534,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z3059 121),(R Z7339 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R Z4843 u12 12),Z657,Z657⟩,⟨(R u126 Z1544 126),(R Z5640 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2268 u12 12),(R Z6835 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3422,(R Z7529 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z873,Z4992,Z873,Z873⟩,⟨Z1761,Z5768,Z1761,Z1761⟩,⟨(R u121 Z2542 121),Z6938,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7719 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3684,(R Z7763 u108 108),(R u1 Z13 1)⟩,⟨Z910,Z5045,Z910,Z910⟩,⟨(R Z1815 u67 67),(R Z5806 u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2613,Z6992,Z2613,Z2613⟩⟩,⟨⟨(R Z298 u69 69),(R Z4027 u12 12),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1128,Z5373,Z1128,Z1128⟩,⟨Z1959,Z6210,Z1959,Z1959⟩,⟨Z2888,(R (R Z7168 u108 108) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z522,(R Z4774 u12 12),Z522,Z522⟩,⟨Z1381,(R Z5519 u96 96),Z1381,Z1381⟩,⟨Z2151,Z6650,Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7406,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z700,(R Z4868 u12 12),Z700,Z700⟩,⟨(R u64 Z1625 64),Z5670,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u126 Z2382 126),Z6863,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z7592,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,(R Z7787 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R (R Z5246 u96 96) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1831,(R Z5852 u127 127),Z1831,Z1831⟩,⟨(R Z2662 u116 116),(R Z7027 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4367 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),(R Z5418 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1984 7),Z6318,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z7245,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z583,(R Z4801 u12 12),Z583,Z583⟩,⟨(R u84 Z1422 84),(R Z5591 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2198,(R Z6727 u108 108),Z2198,Z2198⟩,⟨Z3321,(R Z7457 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z4891 u12 12),Z758,Z758⟩,⟨Z1706,Z5700,Z1706,Z1706⟩,⟨Z2418,Z6888,Z2418,Z2418⟩,⟨Z3533,(R Z7627 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R Z7814 u108 108),(R u65 Z70 65)⟩,⟨(R Z1046 u53 53),Z5310,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1857,Z5998,Z1857,Z1857⟩,⟨(R Z2691 u20 20),Z7077,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z459,Z4485,Z459,Z459⟩,⟨Z1282,(R (R Z5442 u96 96) u127 127),Z1282,Z1282⟩,⟨Z2047,Z6438,Z2047,Z2047⟩,⟨(R u57 Z3020 57),Z7296,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z4829 u12 12) u96 96),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1475,(R (R Z5616 u96 96) u127 127),Z1475,Z1475⟩,⟨Z2247,(R Z6777 u116 116),Z2247,Z2247⟩,⟨Z3380,(R (R Z7484 u108 108) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),Z4952,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,Z5740,Z1749,Z1749⟩,⟨Z2482,Z6920,Z2482,Z2482⟩,⟨Z3586,(R (R Z7683 u108 108) u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R Z7843 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5341 u96 96),Z1105,Z1105⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7134,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z484,(R Z4735 u12 12),Z484,Z484⟩,⟨Z1336,Z5496,Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R Z6554 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3078 64),Z7355,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4848 u12 12) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R Z5645 u96 96),Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z6841,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,Z7546,Z3428,Z3428⟩⟩,⟨⟨(R Z885 u20 20),Z5000,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,Z5776,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6951,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3637,(R Z7729 u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R Z7768 u116 116),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z5206,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1819,Z5817,Z1819,Z1819⟩,⟨Z2632,Z7002,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z312 7),Z4111,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),Z5383,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,Z6234,Z1963,Z1963⟩,⟨Z2920,Z7199,Z2920,Z2920⟩⟩,⟨⟨Z529,(R Z4784 u12 12),Z529,Z529⟩,⟨Z1389,Z5545,Z1389,Z1389⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6682 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7418,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z704,(R Z4873 u12 12),Z704,Z704⟩,⟨(R u1 Z1663 1),Z5678,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),(R Z6867 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,Z7596,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7793 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),Z5275,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1835,Z5860,Z1835,Z1835⟩,⟨Z2667,(R Z7034 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z398 1),(R Z4427 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5425,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1992 7),(R Z6342 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7262,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z593,(R Z4806 u12 12),Z593,Z593⟩,⟨(R u84 Z1429 84),(R Z5598 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2232,Z6738,Z2232,Z2232⟩,⟨Z3328,(R Z7464 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z782 u15 15),(R Z4896 u12 12),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1726,(R Z5707 u127 127),Z1726,Z1726⟩,⟨(R u79 Z2431 79),Z6892,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3547,Z7631,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3793,(R Z7823 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),Z5316,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6018,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u117 Z2755 117),(R Z7091 u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z467,(R Z4619 u127 127),Z467,Z467⟩,⟨(R (R Z1310 u30 30) u58 58),Z5452,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2055,(R Z6478 u108 108),Z2055,Z2055⟩,⟨(R u57 Z3031 57),Z7300,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z635,(R (R Z4833 u12 12) u96 96),Z635,Z635⟩,⟨Z1490,(R Z5622 u96 96),Z1490,Z1490⟩,⟨Z2254,Z6808,Z2254,Z2254⟩,⟨Z3386,Z7491,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R Z4965 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,(R Z5752 u127 127),Z1753,Z1753⟩,⟨(R (R Z2503 u108 108) u128 128),Z6925,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3595,Z7698,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z247,Z3863,(R (R Z7851 u108 108) u116 116),Z247⟩,⟨Z1112,(R Z5346 u96 96),Z1112,Z1112⟩,⟨Z1937,Z6134,Z1937,Z1937⟩,⟨(R u126 Z2813 126),(R Z7141 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z488,(R Z4741 u12 12),Z488,Z488⟩,⟨Z1340,Z5501,Z1340,Z1340⟩,⟨(R u57 Z2100 57),Z6570,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3095 u58 58),(R Z7366 u108 108),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z680,(R Z4853 u12 12),Z680,Z680⟩,⟨Z1560,(R (R Z5652 u96 96) u127 127),Z1560,Z1560⟩,⟨Z2323,(R Z6846 u116 116),Z2323,Z2323⟩,⟨Z3445,(R Z7553 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u84 Z894 84),Z5014,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1782,Z5786,Z1782,Z1782⟩,⟨(R (R Z2581 u54 54) u58 58),Z6961,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3645,Z7736,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7774 u116 116),(R u65 Z23 65)⟩,⟨Z943,(R Z5221 u127 127),Z943,Z943⟩,⟨Z1823,(R Z5827 u127 127),Z1823,Z1823⟩,⟨Z2651,(R Z7007 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),Z4255,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5405,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1969,Z6266,Z1969,Z1969⟩,⟨(R (R Z2930 u116 116) u128 128),Z7217,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4790 u12 12),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1393,Z5575,Z1393,Z1393⟩,⟨(R Z2183 u108 108),(R Z6702 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7437,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4881 u12 12),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1692 65),Z5687,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2396,(R Z6876 u116 116),Z2396,Z2396⟩,⟨Z3517,Z7604,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,(R Z7799 u108 108),(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5284 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1839,(R Z5867 u127 127),Z1839,Z1839⟩,⟨Z2672,Z7058,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z422 65),(R Z4443 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5432 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),Z6382,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7276 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4811 u12 12),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1436,(R Z5606 u96 96),Z1436,Z1436⟩,⟨(R Z2237 u108 108),Z6754,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3355,Z7469,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4903 u12 12) u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1735,Z5714,Z1735,Z1735⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,⟨Z3564,(R Z7648 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3799,(R Z7829 u108 108),(R Z163 u12 12)⟩,⟨Z1079,Z5322,Z1079,Z1079⟩,⟨Z1873,Z6042,Z1873,Z1873⟩,⟨(R u117 Z2764 117),(R Z7114 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z473,Z4651,Z473,Z473⟩,⟨Z1317,Z5462,Z1317,Z1317⟩,⟨Z2073,Z6510,Z2073,Z2073⟩,⟨(R u121 Z3046 121),Z7314,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4838 u12 12),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1499 u125 125),(R (R Z5631 u96 96) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2264 u12 12),Z6819,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3413,(R Z7510 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z856 65),(R Z4983 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z5759,Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6931,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7708 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z270,Z3880,Z270,Z270⟩,⟨Z1118,(R (R Z5351 u96 96) u127 127),Z1118,Z1118⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6162 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2825,(R Z7148 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z492,(R Z4746 u12 12),Z492,Z492⟩,⟨Z1349,(R Z5508 u127 127),Z1349,Z1349⟩,⟨(R u121 Z2117 121),Z6610,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7381 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z689,(R (R Z4858 u12 12) u127 127),Z689,Z689⟩,⟨(R Z1578 u15 15),Z5660,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2339,Z6851,Z2339,Z2339⟩,⟨Z3454,(R Z7563 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u84 Z902 84),Z5027,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1790,Z5790,Z1790,Z1790⟩,⟨(R (R Z2586 u54 54) u58 58),Z6973,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3656,Z7749,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R Z7755 u108 108),(R u1 Z7 1)⟩,⟨Z907,Z5037,Z907,Z907⟩,⟨Z1805,Z5800,Z1805,Z1805⟩,⟨(R Z2610 u116 116),Z6983,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z3997 u12 12) u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1125,Z5361,Z1125,Z1125⟩,⟨Z1955,Z6198,Z1955,Z1955⟩,⟨Z2878,(R Z7163 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4769 u12 12),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1375,(R Z5515 u96 96),Z1375,Z1375⟩,⟨(R u121 Z2126 121),(R Z6638 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R Z7394 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z695,(R Z4865 u12 12),Z695,Z695⟩,⟨Z1614,Z5665,Z1614,Z1614⟩,⟨(R Z2347 u125 125),Z6858,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,Z7589,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z7781,Z35⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5237 u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1828,(R Z5846 u127 127),Z1828,Z1828⟩,⟨Z2659,(R Z7020 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z341 7),Z4291,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),Z5415,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1975,Z6306,Z1975,Z1975⟩,⟨(R u57 Z2947 57),(R Z7234 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z577,(R (R Z4798 u12 12) u127 127),Z577,Z577⟩,⟨Z1407,(R Z5588 u96 96),Z1407,Z1407⟩,⟨Z2189,Z6721,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7446,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4887 u12 12),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2409,Z6885,Z2409,Z2409⟩,⟨Z3527,(R Z7616 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R Z7810 u116 116),(R u65 Z67 65)⟩,⟨Z1023,Z5298,Z1023,Z1023⟩,⟨Z1845,Z5962,Z1845,Z1845⟩,⟨Z2683,Z7072,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z431 65),(R Z4463 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5438 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2042,Z6422,Z2042,Z2042⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7288 u108 108) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4826 u12 12) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5612 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2243,Z6764,Z2243,Z2243⟩,⟨Z3375,(R Z7479 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z4937,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5730,Z1743,Z1743⟩,⟨(R u64 Z2464 64),Z6907,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3572,(R Z7669 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3830,(R (R Z7838 u108 108) u116 116),(R u84 Z183 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5338,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1905 117),Z6082,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7131,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z481,(R Z4729 u127 127),Z481,Z481⟩,⟨Z1326,(R Z5480 u127 127),Z1326,Z1326⟩,⟨(R (R Z2081 u72 72) u103 103),Z6538,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u121 Z3060 121),(R Z7349 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z663,(R Z4844 u12 12),Z663,Z663⟩,⟨(R u126 Z1545 126),(R Z5641 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2295,Z6836,Z2295,Z2295⟩,⟨Z3424,Z7533,Z3424,Z3424⟩⟩,⟨⟨Z881,Z4993,Z881,Z881⟩,⟨Z1762,Z5772,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6939,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3632,(R Z7723 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R (R Z7764 u108 108) u116 116),(R u1 Z14 1)⟩,⟨Z915,Z5049,Z915,Z915⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5810 u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2619,(R Z6997 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z305 7),(R Z4039 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5375,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,(R Z6218 u108 108),Z1960,Z1960⟩,⟨(R u64 Z2896 64),(R Z7169 u108 108),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z523,(R Z4777 u12 12),Z523,Z523⟩,⟨Z1385,(R (R Z5520 u96 96) u127 127),Z1385,Z1385⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6658 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3220 64),(R Z7407 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z701,(R Z4869 u12 12),Z701,Z701⟩,⟨(R u64 Z1626 64),(R Z5671 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2384 126),Z6864,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,(R Z7593 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7789 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),Z5248,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1832,Z5854,Z1832,Z1832⟩,⟨(R Z2663 u116 116),(R Z7031 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z387,(R Z4371 u96 96),Z387,Z387⟩,⟨(R u84 Z1221 84),Z5421,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1986 7),Z6326,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R Z7253 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z584,(R Z4802 u12 12),Z584,Z584⟩,⟨Z1423,(R Z5595 u96 96),Z1423,Z1423⟩,⟨Z2207,(R Z6729 u116 116),Z2207,Z2207⟩,⟨Z3322,Z7458,Z3322,Z3322⟩⟩,⟨⟨Z774,(R Z4892 u12 12),Z774,Z774⟩,⟨Z1712,(R Z5701 u127 127),Z1712,Z1712⟩,⟨(R Z2423 u15 15),Z6889,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3534,(R (R Z7628 u108 108) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R Z7819 u108 108),(R u65 Z71 65)⟩,⟨(R Z1049 u53 53),(R Z5312 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6002,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2692 u20 20),(R Z7078 u108 108),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R Z461 u12 12),Z4543,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1288,Z5444,Z1288,Z1288⟩,⟨Z2052,(R Z6442 u116 116),Z2052,Z2052⟩,⟨(R u57 Z3021 57),Z7297,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z4830 u12 12) u96 96),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1478,(R Z5617 u96 96),Z1478,Z1478⟩,⟨Z2248,Z6790,Z2248,Z2248⟩,⟨Z3382,(R Z7485 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z4953 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z5741,Z1750,Z1750⟩,⟨Z2489,Z6922,Z2489,Z2489⟩,⟨Z3589,(R Z7684 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R (R Z7844 u108 108) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5342 u96 96),Z1107,Z1107⟩,⟨Z1925,Z6118,Z1925,Z1925⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7135 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z485,(R Z4736 u12 12),Z485,Z485⟩,⟨Z1337,Z5497,Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z6558,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3088 64),(R Z7358 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4849 u12 12),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1554,(R (R Z5646 u96 96) u127 127),Z1554,Z1554⟩,⟨(R (R Z2319 u46 46) u61 61),Z6843,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3430,(R Z7548 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z887 u20 20),(R Z5001 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1771,Z5777,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6952,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,(R Z7730 u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z7769,(R u1 Z18 1)⟩,⟨(R Z940 u20 20),Z5208,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1820,Z5818,Z1820,Z1820⟩,⟨Z2634,Z7003,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z316 7),(R Z4119 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5388,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1965,Z6250,Z1965,Z1965⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7200 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4786 u12 12) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1390,(R Z5550 u127 127),Z1390,Z1390⟩,⟨Z2169,(R Z6690 u108 108),Z2169,Z2169⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7421 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4874 u12 12),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1666 1),(R Z5679 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),(R Z6870 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z7598,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R Z7794 u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R Z5276 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1836,(R Z5861 u127 127),Z1836,Z1836⟩,⟨Z2668,Z7043,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z415 65),(R Z4431 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5426,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1993 7),Z6362,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z7263 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4807 u12 12),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1430,(R Z5599 u96 96),Z1430,Z1430⟩,⟨Z2233,Z6739,Z2233,Z2233⟩,⟨Z3351,Z7465,Z3351,Z3351⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z4897 u12 12) u127 127),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1729,Z5708,Z1729,Z1729⟩,⟨(R u79 Z2434 79),Z6893,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3548,(R Z7639 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3794,(R Z7825 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5317,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6022 u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u117 Z2757 117),Z7097,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z469,Z4623,Z469,Z469⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5453 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2067,(R Z6486 u116 116),Z2067,Z2067⟩,⟨(R u57 Z3032 57),(R Z7303 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4835 u12 12) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1495 u125 125),(R Z5623 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2256,Z6809,Z2256,Z2256⟩,⟨Z3388,Z7506,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),(R Z4966 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,Z5753,Z1754,Z1754⟩,⟨(R Z2504 u128 128),Z6926,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3596,(R Z7701 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z267,Z3866,(R Z7852 u116 116),Z267⟩,⟨Z1113,(R Z5347 u96 96),Z1113,Z1113⟩,⟨(R (R Z1945 u46 46) u54 54),Z6138,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),(R Z7143 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z489,(R Z4742 u12 12),Z489,Z489⟩,⟨Z1341,(R Z5502 u127 127),Z1341,Z1341⟩,⟨(R u57 Z2102 57),(R Z6586 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7368 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z681,(R Z4854 u12 12),Z681,Z681⟩,⟨Z1566,Z5655,Z1566,Z1566⟩,⟨Z2330,Z6847,Z2330,Z2330⟩,⟨Z3446,Z7556,Z3446,Z3446⟩⟩,⟨⟨Z897,Z5019,Z897,Z897⟩,⟨Z1787,(R Z5787 u127 127),Z1787,Z1787⟩,⟨(R (R Z2582 u54 54) u58 58),Z6962,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3647,(R Z7737 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,Z7777,(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R Z5222 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1824,(R Z5831 u127 127),Z1824,Z1824⟩,⟨Z2655,Z7009,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),Z4259,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5406,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1971,(R Z6278 u108 108),Z1971,Z1971⟩,⟨(R u57 Z2940 57),Z7220,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4791 u12 12),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1394,(R Z5576 u127 127),Z1394,Z1394⟩,⟨(R Z2185 u108 108),(R Z6710 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7439,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z4882 u12 12) u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1694 65),Z5691,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,(R Z6878 u108 108),Z2401,Z2401⟩,⟨Z3519,(R Z7608 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7800,(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5290,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1840,(R Z5868 u127 127),Z1840,Z1840⟩,⟨Z2674,Z7059,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z424 65),(R Z4447 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5433 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1998,(R Z6386 u108 108),Z1998,Z1998⟩,⟨(R (R u121 Z2964 121) u125 125),Z7277,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4812 u12 12) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1440 84),(R (R Z5607 u96 96) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2238 u108 108),Z6755,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,Z7471,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z791 79),Z4926,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1736,Z5715,Z1736,Z1736⟩,⟨Z2459,(R Z6897 u108 108),Z2459,Z2459⟩,⟨Z3566,Z7649,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3800,(R Z7830 u116 116),(R Z164 u20 20)⟩,⟨Z1082,Z5324,Z1082,Z1082⟩,⟨Z1893,Z6046,Z1893,Z1893⟩,⟨(R (R u117 Z2766 117) u125 125),Z7118,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z476,(R Z4671 u127 127),Z476,Z476⟩,⟨Z1319,Z5466,Z1319,Z1319⟩,⟨(R Z2077 u103 103),(R Z6518 u108 108),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z3047 121),Z7322,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,(R Z4839 u12 12),Z652,Z652⟩,⟨(R u126 Z1533 126),(R Z5635 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2265 u12 12),Z6820,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3415,(R Z7518 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z859,(R Z4986 u96 96),Z859,Z859⟩,⟨Z1758,(R Z5760 u127 127),Z1758,Z1758⟩,⟨(R u121 Z2535 121),Z6935,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,(R Z7714 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z290,Z3881,Z290,Z290⟩,⟨Z1119,Z5353,Z1119,Z1119⟩,⟨Z1951,Z6170,Z1951,Z1951⟩,⟨(R Z2848 u53 53),(R Z7150 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z493,(R Z4748 u12 12),Z493,Z493⟩,⟨Z1358,(R Z5509 u96 96),Z1358,Z1358⟩,⟨(R u121 Z2119 121),(R Z6614 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7384 u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z690,(R Z4859 u12 12),Z690,Z690⟩,⟨(R u79 Z1591 79),Z5661,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2342 u125 125),(R Z6852 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3456,Z7568,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z903 84),(R Z5028 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1791,Z5791,Z1791,Z1791⟩,⟨Z2596,Z6976,Z2596,Z2596⟩,⟨Z3658,(R Z7750 u108 108),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33907 ok33907)
