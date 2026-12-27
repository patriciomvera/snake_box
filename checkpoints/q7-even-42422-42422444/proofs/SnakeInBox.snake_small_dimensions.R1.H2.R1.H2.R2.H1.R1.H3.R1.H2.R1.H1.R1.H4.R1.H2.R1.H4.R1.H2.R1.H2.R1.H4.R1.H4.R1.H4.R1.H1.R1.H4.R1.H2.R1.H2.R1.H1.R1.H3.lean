import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s30392 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 88521223381137) (lf 9150566928849641881624) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235326147) (lf 9150621005030519259220) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 93464394334250) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 352267) (lf 3457387) (lf 352267) (lf 352267)) (node (lf 127555698213000) (lf 9150404810258172526636) (lf 127555698213000) (lf 127555698213000)) (node (lf 120410282221763) (lf 630578717843881992) (lf 120410282221763) (lf 120410282221763)) (lf 131407411765419)) (node (node (lf 46732801122323) (lf 1116991672695062580) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 9150566944242804670516) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 738667310608580620) (lf 14698569875) (lf 14698569875)) (lf 2040053)) (node (node (lf 84628054252200188107210760) (lf 1035953265466703883) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639157) (lf 9150593969139103825978) (lf 12416639157) (lf 12416639157)) (node (lf 15101305051) (lf 909808493958610964) (lf 15101305051) (lf 15101305051)) (lf 3211535))) (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 8264952078723155656732) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 9150612001129799385178) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 1044939574134636606) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837765199746654370) (lf 9150539918246993887276) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1495237412451287052) (lf 738665108900970504) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 15906480301)) (node (node (lf 117110136316053) (lf 1116994970222805003) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 963880283634581558) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641372183) (lf 7231952416195958210572) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975)) (node (node (lf 85232590957989897410068490) (lf 9150287705672744402968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 1035944475950366804) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 82469278056470) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293467))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 963880281889751068) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511622) (lf 1103492968507588616) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 8781695141208057757862)) (node (node (lf 1695889) (lf 819738704125280280) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 8412535051706494795828) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 5682263784414951669772) (lf 7449747535) (lf 7449747535)) (lf 1958063)) (node (node (lf 84023517438318590189256710) (lf 1026932871938015243) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 8265105215404137693238) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553853078) (lf 7305586274501646270484) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1810621)) (node (node (lf 1279038238836817932) (lf 7527091320773662916632) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 1053965471529648224) (lf 12685058221) (lf 12685058221)) (node (lf 6510338129) (lf 7453232287984164061210) (lf 6510338129) (lf 6510338129)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 9150566931048665137180) (lf 15503646887) (lf 15503646887)) (node (lf 128106595131529) (lf 134700241453078) (lf 128106595131529) (lf 128106595131529)) (lf 16712016101)) (node (node (lf 10805715085) (lf 918828887084204043) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1053952276047937588) (lf 4228243495) (lf 4228243495)) (node (lf 1513262256791076880) (lf 6051207673089068548108) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 974899)) (node (node (lf 31338296188951) (lf 1008926172358901850) (lf 31338296188951) (lf 31338296188951)) (node (lf 100617327796375) (lf 918844287629230138) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 765693303735009300) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3252619)) (node (node (lf 6375612447) (lf 1008916277895102488) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 8634112166567665778764) (lf 12819292335) (lf 12819292335)) (node (lf 7181492323) (lf 1044923081459892256) (lf 7181492323) (lf 7181492323)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3277119) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 9150593950447406153752) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 8486484176279750525014) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 8191264189316566958122) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 42333143932933) (lf 3244399) (lf 42333143932933) (lf 42333143932933)) (node (lf 58826892337187) (lf 918844286689706028) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314768067) (lf 6789068426640514777096) (lf 129207314768067) (lf 129207314768067)) (lf 1071986469458493610)) (node (node (lf 46732801187861) (lf 1008906381149601846) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405331) (lf 9150593965840568942644) (lf 3691405331) (lf 3691405331)) (node (lf 1531270608053633044) (lf 6789167508031340363788) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023543)) (node (node (lf 88520954929289) (lf 1117018059967332363) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 954875284611039308) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 1071938082557329428) (lf 15101305045) (lf 15101305045)) (lf 3326223))) (node (node (node (lf 1597603) (lf 3440973) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 6863008536317934354460) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 8634103170363527299168) (lf 125908377247941) (lf 125908377247941)) (lf 131407277777095)) (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 9150566939844758159404) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849485) (lf 8560036922513145774088) (lf 121509793849485) (lf 121509793849485)) (lf 13503516619794991923246)) (node (node (lf 6641530511650192507012) (lf 116561655423060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363446580124630417428) (lf 1035937877672640566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511432038939215052822) (lf 7453367388276404027404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121032793)) (node (node (lf 120409073868947) (lf 8264916047727113371672) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 1008923977697722454) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025195727) (lf 7453367393773962166294) (lf 123710025195727) (lf 123710025195727)) (lf 3473693))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 1035937875927810076) (lf 12148056197) (lf 12148056197)) (node (lf 118211393167559) (lf 1103466580496564236) (lf 118211393167559) (lf 118211393167559)) (lf 1908841)) (node (node (lf 113261375783046) (lf 1008889885857349643) (lf 113261375783046) (lf 113261375783046)) (node (lf 1062952877763674276) (lf 900822192135553076) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6375989319) (lf 6272559594774731063308) (lf 6375989319) (lf 6375989319)) (lf 16040943823)) (node (node (lf 118209782161559) (lf 963886877550231636) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 8265123229802647207990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 6125039689778361270292) (lf 48934106603545) (lf 48934106603545)) (lf 16577716415)) (node (node (lf 121506840682651) (lf 8412535036313332006936) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576148511) (lf 1117018065336205412) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287299617) (lf 7453250302382673575962) (lf 53332287299617) (lf 53332287299617)) (lf 3260715))) (node (node (node (lf 1188963496369373188) (lf 3424613) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11208532105) (lf 9150593952646429409308) (lf 11208532105) (lf 11208532105)) (node (lf 1044945627757707400) (lf 134700912476192) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1908937)) (node (node (lf 1812127763) (lf 1053936877918584843) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 9150503893848021368884) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 7453160222693544607756) (lf 6107603027) (lf 6107603027)) (lf 1666396739890462770)) (node (node (lf 48932092846103) (lf 1053962166686400523) (lf 48932092846103) (lf 48932092846103)) (node (lf 7010591510958326464662) (lf 1008916280176803898) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 765693306419363860) (lf 122610379350219) (lf 122610379350219)) (lf 3350935)) (node (node (lf 4228112407) (lf 1117002668952191000) (lf 4228112407) (lf 4228112407)) (node (lf 12752224440) (lf 8412679184486756958292) (lf 12752224440) (lf 12752224440)) (node (lf 15772459235) (lf 765702101975515172) (lf 15772459235) (lf 15772459235)) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 15100813465) (lf 900814493943431196) (lf 15100813465) (lf 15100813465)) (node (lf 55531042021443) (lf 8634085150467459645526) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041038983332) (lf 107758045659184) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (node (lf 90067113590792198824411146) (lf 1008916279237279788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173263995074) (lf 6789077433839769534472) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 15906726117)) (node (node (lf 99516071190675) (lf 109963645501447) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 9150639001836842729524) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 765688907835981836) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7986798679)) (node (node (lf 101715631349897) (lf 1117021358502264843) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576050203) (lf 1026932878649098316) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 738672805482364950) (lf 14832803997) (lf 14832803997)) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 7896026204447548293148) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9150639026026098540640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143526567)) (node (node (lf 385035) (lf 3219847) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 8560054936911655288840) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16040943847)) (node (node (lf 7822230220957683957892) (lf 125357748445284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 8265060179407863906358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 8560199054298754662412) (lf 135804653068487) (lf 135804653068487)) (lf 136905708437736)) (node (node (lf 119859250946194) (lf 7822230218754297856024) (lf 119859250946194) (lf 119859250946194)) (node (lf 855786745484361882) (lf 1117010368754810966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321423) (lf 909809593470238742) (lf 15101321423) (lf 15101321423)) (lf 3244321))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 8412670146501176623132) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1103469879568367636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15638257893)) (node (node (lf 3288473613) (lf 109961632866332) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 9150422829054728552500) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 7231790286609372577804) (lf 14966972619) (lf 14966972619)) (lf 16040960233)) (node (node (lf 963870386017198214) (lf 1035944469373550603) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107957927) (lf 8412724203990356328502) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 720657310145576980) (lf 66526963769429) (lf 66526963769429)) (lf 16510599358)) (node (node (lf 121506840682637) (lf 7896044216647034552344) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325111) (lf 9150539935839179931724) (lf 12819325111) (lf 12819325111)) (node (lf 15101313244) (lf 7453376403172240179226) (lf 15101313244) (lf 15101313244)) (lf 3522861))) (node (node (node (lf 13490004101) (lf 3359079) (lf 13490004101) (lf 13490004101)) (node (lf 15637733513) (lf 900818893063749676) (lf 15637733513) (lf 15637733513)) (node (lf 58829979623499) (lf 134703730999344) (lf 58829979623499) (lf 58829979623499)) (lf 1630363545429098570)) (node (node (lf 14161191059) (lf 918833285130780683) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 8634031088580233429044) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 6272586616372495335436) (lf 14430150867) (lf 14430150867)) (lf 2007219)) (node (node (lf 48929945329673) (lf 1026943869403299936) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 1117002671233892410) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 81369766428692) (lf 122610245066907) (lf 122610245066907)) (lf 3211529)) (node (node (lf 18143888220177) (lf 8412670144302153367576) (lf 18143888220177) (lf 18143888220177)) (node (lf 12617973920) (lf 8265123246295321624660) (lf 12617973920) (lf 12617973920)) (node (lf 15504007363) (lf 90165859450916) (lf 15504007363) (lf 15504007363)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 900818891990007836) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 9150639020528540401750) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 882806687403638840) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552868493) (lf 3473779) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 1117002670294368300) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 6789122469836043321352) (lf 44535388921869) (lf 44535388921869)) (lf 1941709)) (node (node (lf 99516339658901) (lf 981886979388424203) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550824099) (lf 8412553067204515938358) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 8781415867995595816972) (lf 48934106587207) (lf 48934106587207)) (lf 16712130775)) (node (node (lf 828750302635278472) (lf 7895909108658213191704) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1414162721943142426) (lf 963886881912307796) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 765694403246637078) (lf 53332690034775) (lf 53332690034775)) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 900822190524940316) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 1103469878763061256) (lf 1630279) (lf 1630279)) (lf 131407143297191)) (node (node (lf 647215) (lf 3342721) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 900819993112264756) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 8781541966586139164680) (lf 1695823) (lf 1695823)) (lf 1958119)) (node (node (lf 30238650343447) (lf 128656283328618) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 6124994653782087483412) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2007261)) (node (node (lf 15944730714125) (lf 8486313005409049673752) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 1053962172994764890) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708973774) (lf 1044917583902081046) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162407))) (node (node (node (lf 1122439) (lf 3539291) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 8265105201110486532124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 1103486372243030036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712016103)) (node (node (lf 3288604689) (lf 810742494416699403) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 981894682009878580) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 666609716570521612) (lf 16040845519) (lf 16040845519)) (lf 1949928)) (node (node (lf 13745439023113) (lf 1008923973335646294) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 8486529194683838267446) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 7453223277486374420500) (lf 1794139) (lf 1794139)) (lf 25770786912)) (node (node (lf 8117414157133615890572) (lf 918844285347528728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564855) (lf 8486511192379956658252) (lf 1564855) (lf 1564855)) (node (lf 15101296800) (lf 7453223284083444187168) (lf 15101296800) (lf 15101296800)) (lf 3260721))) (node (node (node (lf 13490135177) (lf 3342697) (lf 13490135177) (lf 13490135177)) (node (lf 15637880969) (lf 9150395803058917769260) (lf 15637880969) (lf 15637880969)) (node (lf 99740291233317385788735498) (lf 134706147213400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13355938164155175485482)) (node (node (lf 12013756563) (lf 1026919677798285323) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227842879504) (lf 9150548929844295155764) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 6272613637970259607564) (lf 14698602707) (lf 14698602707)) (lf 1859795)) (node (node (lf 48932092911641) (lf 1053965467167572064) (lf 48932092911641) (lf 48932092911641)) (node (lf 66524279136281) (lf 8265105217603160948794) (lf 66524279136281) (lf 66524279136281)) (node (lf 999920078253867162) (lf 882786896194338836) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326217)) (node (node (lf 10625756950164884652056) (lf 8412679151501408124952) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5033746499) (lf 8486511196778003169364) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 1044925280483475492) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 8412724187497681911832) (lf 10805813401) (lf 10805813401)) (node (lf 13624729795) (lf 9150639019429028773972) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339044) (lf 1044928579018031146) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 614411) (lf 3506539) (lf 614411) (lf 614411)) (node (lf 127555698196616) (lf 900822191598682156) (lf 127555698196616) (lf 127555698196616)) (node (lf 129206375243971) (lf 7453115184498247565320) (lf 129206375243971) (lf 129206375243971)) (lf 129207851638955)) (node (node (lf 29139004497941) (lf 1116991671687872523) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 8412724202890844700724) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 8560027917512914272268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007269)) (node (node (lf 84628054252200188107194376) (lf 1053967664244621323) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515703) (lf 9150611983537613340730) (lf 1515703) (lf 1515703)) (node (lf 14832853205) (lf 909808494495481876) (lf 14832853205) (lf 14832853205)) (lf 3244303))) (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 8412526031313100505116) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 9150621008329054142554) (lf 112713432342661) (lf 112713432342661)) (lf 108203214782563847118798918)) (node (node (lf 918828892453732493) (lf 3408249) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053937981860438178) (lf 8265105209906579554348) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1495239061920055308) (lf 7453223270889304653832) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1957999)) (node (node (lf 117108525670533) (lf 112163608428551) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638464533) (lf 981894682144096310) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 7453313345080875483148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781943)) (node (node (lf 102814874558611) (lf 900814493674995736) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 1053958874459881556) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393488019486) (lf 7305739397988488773654) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3375389))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 981894680399265820) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 134699301863432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076843046387410583718)) (node (node (lf 1433735) (lf 109961364430872) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 8486322028001467220020) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 5903624713299868942348) (lf 5302214727) (lf 5302214727)) (lf 16040943847)) (node (node (lf 84023517546404981246148614) (lf 1053954470104891403) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307680295) (lf 8412679167994082541622) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798001593970114710) (lf 675621313871790100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 134156258083004)) (node (node (lf 1279039888305586188) (lf 7822239225953552613400) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058205) (lf 1117015866312949856) (lf 12685058205) (lf 12685058205)) (node (lf 53332689952801) (lf 765696602269892634) (lf 53332689952801) (lf 53332689952801)) (lf 3326247))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 8412724189696705167388) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325892) (lf 1103475377529241626) (lf 127556839325892) (lf 127556839325892)) (lf 15638241481)) (node (node (lf 10805715081) (lf 954857684640038923) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1117002670831239220) (lf 7449468967) (lf 7449468967)) (node (lf 1513262256791060496) (lf 6272568601973985820684) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 811091)) (node (node (lf 48930482233367) (lf 1008926169741606923) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 954873084648259642) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 7231889370199221420052) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260675)) (node (node (lf 2080595991) (lf 1026930676404617240) (lf 2080595991) (lf 2080595991)) (node (lf 12819341497) (lf 9150621000632472748108) (lf 12819341497) (lf 12819341497)) (node (lf 6913024067) (lf 87966836457504) (lf 6913024067) (lf 6913024067)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3309887) (lf 286731) (lf 286731)) (node (lf 15100813469) (lf 9150611964845915668504) (lf 15100813469) (lf 15100813469)) (node (lf 15235375299) (lf 9150566962934502342742) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229124) (lf 8560199070791429079082) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 954873083708735532) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300482) (lf 7010429355525432049672) (lf 981897982156300482) (lf 981897982156300482)) (lf 1062978719843958954)) (node (node (lf 46732801122309) (lf 1026920777309929483) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282405043) (lf 9150611980239078457396) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 7231889365801174908940) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8121147495)) (node (node (lf 101715631349911) (lf 1053968763756265483) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515673) (lf 963882483865796684) (lf 1515673) (lf 1515673)) (node (lf 15101305037) (lf 6789122477532624715798) (lf 15101305037) (lf 15101305037)) (lf 3277077))) (node (node (node (lf 873787397950718084) (lf 3457357) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235080355) (lf 900819991501651996) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 9150612004428334268512) (lf 125908377182341) (lf 125908377182341)) (lf 135805324288199)) (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 8412724198492798189612) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 8781397851398063046664) (lf 130305886871693) (lf 130305886871693)) (lf 1648378493627121710)) (node (node (lf 7822122132367603810436) (lf 116561655005195) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387137825643986964) (lf 1053952276182155318) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631495) (lf 882782498684698636) (lf 122609976631495) (lf 122609976631495)) (lf 8121032761)) (node (node (lf 102265051635858) (lf 9150359763266782461976) (lf 102265051635858) (lf 102265051635858)) (node (lf 855787295844221082) (lf 1026938376207237206) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321435) (lf 882787995705966614) (lf 15101321435) (lf 15101321435)) (lf 3490077))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 1053952274437324828) (lf 15369412773) (lf 15369412773)) (node (lf 127007486189767) (lf 1103475376589717516) (lf 127007486189767) (lf 127007486189767)) (lf 66527500755045)) (node (node (lf 1187857) (lf 1116976278524854279) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 8264979113515059462196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 666609713886167052) (lf 7449731143) (lf 7449731143)) (lf 16040943791)) (node (node (lf 118209782145171) (lf 1008922873824018516) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 8412697182392592056374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 6789122476433113088020) (lf 66526963769431) (lf 66526963769431)) (lf 16040845503)) (node (node (lf 86322065875085) (lf 8486322012608304431128) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 1053968770064531558) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510288929) (lf 765696604954247194) (lf 6510288929) (lf 6510288929)) (lf 3375405))) (node (node (node (lf 1188963496839159814) (lf 3457381) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637733541) (lf 9150611967044938924060) (lf 15637733541) (lf 15637733541)) (node (lf 127556839325832) (lf 134701180977188) (lf 127556839325832) (lf 127556839325832)) (lf 16712016073)) (node (node (lf 10134659219) (lf 1116987273641295883) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 7896161325630509187124) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 675616915288408076) (lf 6107619411) (lf 6107619411)) (lf 2023669)) (node (node (lf 18143619751945) (lf 1117012563415990362) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 1026930678686318650) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 882786895388868628) (lf 122610379350171) (lf 122610379350171)) (lf 3514795)) (node (node (lf 6375596055) (lf 9150503878454858579992) (lf 6375596055) (lf 6375596055)) (node (lf 104466222612640) (lf 8486466160781729382484) (lf 104466222612640) (lf 104466222612640)) (node (lf 15369789635) (lf 765702102512386084) (lf 15369789635) (lf 15369789635)) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 8264916049926136627228) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 9150593984532266614870) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 999910174259494960) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 1026930677746794540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212802) (lf 7010438362724686807048) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15906726093)) (node (node (lf 117108257235091) (lf 109963646132282) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550856883) (lf 900822192269770806) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 765688908372852748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986798647)) (node (node (lf 6789122479188201341064) (lf 6641530511643681980440) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414164371814629418) (lf 1035940077903855692) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 738672808166719510) (lf 14832738461) (lf 14832738461)) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 8264961085922410414108) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 9150621013826612281444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 127008828350631)) (node (node (lf 647179) (lf 3416479) (lf 647179) (lf 647179)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 1044909887320358920) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1958123)) (node (node (lf 7822230220957885309060) (lf 125357748158475) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 8486421108292781178934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 8781559983183671934988) (lf 122609976533143) (lf 122609976533143)) (lf 136905708437688)) (node (node (lf 1286173) (lf 7896017195049270280216) (lf 1286173) (lf 1286173)) (node (lf 1548475) (lf 1008926176720978010) (lf 1548475) (lf 1548475)) (node (lf 14967070935) (lf 909809594007109654) (lf 14967070935) (lf 14967070935)) (lf 3277089))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 8486457122796149047324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486430125394151096454) (lf 1103472078591655956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257893)) (node (node (lf 2214731785) (lf 1026906483658555403) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 918844287226576948) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 7305577262904345001996) (lf 16040714443) (lf 16040714443)) (lf 15973843176)) (node (node (lf 963870385950048390) (lf 1053958868151468043) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 8486511180285328752694) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 6272631656766815633428) (lf 53332287332377) (lf 53332287332377)) (lf 15973728446)) (node (node (lf 8117414157133615939732) (lf 8264979098121896673304) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 9150548943038434689100) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095008) (lf 8560199061995336056858) (lf 123709958095008) (lf 123709958095008)) (lf 3178801))) (node (node (node (lf 10268844169) (lf 3424615) (lf 10268844169) (lf 10268844169)) (node (lf 12416491657) (lf 8264952087519248678956) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 16442392624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1630363545429098538)) (node (node (lf 10403111059) (lf 954862082686615563) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664260774) (lf 9150539922645040398388) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698586323) (lf 7305604284502109274124) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 48932092846101) (lf 1026943867054456843) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515577) (lf 9150503897146556252218) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 855765298966937620) (lf 122610245001371) (lf 122610245001371)) (lf 3227913)) (node (node (lf 53328528777241) (lf 8486457120597125791768) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 8412697198885266473044) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1044925280483147812) (lf 15504007331) (lf 15504007331)) (lf 3178809)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 7822230220953321111580) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 8412724223781565628506) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 8560172056890246201400) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 3506547) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 8265060173910305767468) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 720650713075810312) (lf 42336231399437) (lf 42336231399437)) (lf 1941677)) (node (node (lf 117108525703317) (lf 1008908580172857402) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824083) (lf 9150422830154240180278) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 909804095509233676) (lf 52232775721031) (lf 52232775721031)) (lf 2023655)) (node (node (lf 828750302635262088) (lf 8264843990133075312664) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105016045559979) (lf 981901280421822548) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034719) (lf 6789167513528898502678) (lf 53332690034719) (lf 53332690034719)) (lf 3522841))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 9150422815860589019164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687948871) (lf 134699301601288) (lf 56630687948871) (lf 56630687948871)) (lf 135805189808295)) (node (node (lf 81605370723245044590002182) (lf 13422878731) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 7527091336166825705524) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 1044909887320686600) (lf 5436465227) (lf 5436465227)) (lf 16040911055)) (node (node (lf 47832447000599) (lf 136352864600071) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 8265096208204882935862) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 6789077440436839301140) (lf 999917328870719638) (lf 999917328870719638)) (lf 2007229)) (node (node (lf 18143888187405) (lf 8633886957998994522136) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548469) (lf 1117012567778066522) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 7305631313796454940698) (lf 1843297) (lf 1843297)) (lf 3211559))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 8634040082585348653084) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147973) (lf 1103492969312894996) (lf 128106595147973) (lf 128106595147973)) (lf 15638257865)) (node (node (lf 5436088337) (lf 837764092583575563) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 1008916279774150708) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 8191020978444014092300) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1933544)) (node (node (lf 31337759301653) (lf 1035945568885194763) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669479) (lf 9150611981338590085174) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 738671708118220820) (lf 52232909840411) (lf 52232909840411)) (lf 3162371)) (node (node (lf 2214846491) (lf 954873082366558232) (lf 2214846491) (lf 2214846491)) (node (lf 1564847) (lf 8634085144969901506636) (lf 1564847) (lf 1564847)) (node (lf 1859683) (lf 8560027928508030550048) (lf 1859683) (lf 1859683)) (lf 3309873))) (node (node (node (lf 7379382255801213173892) (lf 3359083) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101166211170440) (lf 900819992575393836) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813212455107) (lf 5460866824533992112136) (lf 113813212455107) (lf 113813212455107)) (lf 131407546245323)) (node (node (lf 14161240211) (lf 1053941277911760948) (lf 14161240211) (lf 14161240211)) (node (lf 167129056133136) (lf 8265123228703135580212) (lf 167129056133136) (lf 167129056133136)) (node (lf 14430134467) (lf 7305631306099873546252) (lf 14430134467) (lf 14430134467)) (lf 1859763)) (node (node (lf 48932092846089) (lf 1053965465221333003) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279119897) (lf 8412697184591615311930) (lf 66524279119897) (lf 66524279119897)) (node (lf 999920078253801626) (lf 882786896731209748) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178765)) (node (node (lf 10625756950164884652048) (lf 8486466127796380549144) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 8634085149367948017748) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1044926379995103270) (lf 1876069) (lf 1876069)) (lf 3391803))))) (node (node (node (node (node (lf 286725) (lf 3162431) (lf 286725) (lf 286725)) (node (lf 123705863938201) (lf 8486511163792654336024) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161600707) (lf 8265123247394833252438) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 909820588586516522) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 3539307) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8264979109117012951084) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 5534689829625983565832) (lf 129207314784459) (lf 129207314784459)) (lf 1071986469458690250)) (node (node (lf 46731190542357) (lf 109963377696822) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 8486511179185817124916) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 6272640659568023879692) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007253)) (node (node (lf 88520954929301) (lf 1117018059967332359) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639129) (lf 9150620990736868098106) (lf 12416639129) (lf 12416639129)) (node (lf 14832853197) (lf 81369766690836) (lf 14832853197) (lf 14832853197)) (lf 3260687))) (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 8633886960198017777692) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 9150639022727563657306) (lf 125908377215173) (lf 125908377215173)) (lf 108203214782563847118798886)) (node (node (lf 918828892453707908) (lf 3424633) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944579064430763) (lf 9150548925446248644652) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 130305886871749) (lf 8560027915313891016712) (lf 130305886871749) (lf 130305886871749)) (lf 61030076833871)) (node (node (lf 117110136348821) (lf 112163608911948) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869924) (lf 1008916279908368438) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511432038939215151126) (lf 828739302619283468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577650871)) (node (node (lf 120407060603027) (lf 7822194189957278826520) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 1117009269243183188) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913148743045081579550) (lf 828744800714293270) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 1008916278163537948) (lf 11611185285) (lf 11611185285)) (node (lf 118210990497987) (lf 134699301928968) (lf 118210990497987) (lf 118210990497987)) (lf 9076870068535266164902)) (node (node (lf 1695879) (lf 1008889885857349639) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 8633895980591412068404) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 6051198665889813790732) (lf 6375989323) (lf 6375989323)) (lf 131407411994831)) (node (node (lf 84023517546408279848181766) (lf 1117004866834595916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 8486466144289054965814) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 6125012668180596998164) (lf 53332287348821) (lf 53332287348821)) (lf 16577847519)) (node (node (lf 88521223397525) (lf 7896026202248525037592) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 1035953272043389028) (lf 12684992669) (lf 12684992669)) (node (lf 6510338081) (lf 6789167515727921758234) (lf 6510338081) (lf 6510338081)) (lf 3162411))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 8486511165991677591580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514207752328) (lf 1103492969715548186) (lf 110514207752328) (lf 110514207752328)) (lf 16712016073)) (node (node (lf 87970662154376) (lf 1008900883591462956) (lf 87970662154376) (lf 87970662154376)) (node (lf 7449600047) (lf 8265060178308352278580) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 675616913140924428) (lf 1728595) (lf 1728595)) (lf 811059)) (node (node (lf 31337759301641) (lf 1026940568519524363) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802505322663) (lf 963880283903017018) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 7453250299084138692628) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 4228112411) (lf 1035937875659374616) (lf 4228112411) (lf 4228112411)) (node (lf 12819308705) (lf 9150639015030982262860) (lf 12819308705) (lf 12819308705)) (node (lf 6913024035) (lf 6789167521225479897124) (lf 6913024035) (lf 6913024035)) (lf 3473717)))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 10805780625) (lf 9150620972045170425880) (lf 10805780625) (lf 10805780625)) (node (lf 1613893) (lf 8412724221582542372950) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 8781559999676346351658) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 80999653353768227677749252) (lf 3309935) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 963880282963492908) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053955576194228418) (lf 666607517547266056) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1071985919098699946)) (node (node (lf 83417800140907063963435012) (lf 1116992772206690358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 8634112153373526245428) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269653364932) (lf 7305676342096147333132) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121147479)) (node (node (lf 101715094462601) (lf 1117019159478976523) (lf 101715094462601) (lf 101715094462601)) (node (lf 2039993) (lf 981896882375311436) (lf 2039993) (lf 2039993)) (node (lf 15101304989) (lf 720658409657204758) (lf 15101304989) (lf 15101304989)) (lf 3162391))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 7527091322972686172188) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 8634112177562782056544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108608413863)) (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 8486511174787770613804) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 765686706665242632) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1648378493358686254)) (node (node (lf 7822230220957885309074) (lf 117661167050838) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1387139475112755220) (lf 1117002670965456950) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976631447) (lf 7453376395475658784780) (lf 122609976631447) (lf 122609976631447)) (lf 66527500640313)) (node (node (lf 119857237680274) (lf 6715425574329711493144) (lf 119857237680274) (lf 119857237680274)) (node (lf 855787295844155546) (lf 1035945575461994582) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025162959) (lf 882787996242837526) (lf 123710025162959) (lf 123710025162959)) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 1117002669220626460) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 134699570364428) (lf 127008023060679) (lf 127008023060679)) (lf 197919140266084)) (node (node (lf 1140957193) (lf 1116976279532273688) (lf 1140957193) (lf 1140957193)) (node (lf 1062952877763674252) (lf 8412553066105004310580) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449862223) (lf 6789068428839538032652) (lf 7449862223) (lf 7449862223)) (lf 16040911055)) (node (node (lf 819738705199775878) (lf 1008922871206674443) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104703966975552176150) (lf 8486484158687564480566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 7305631310497920057364) (lf 53332287348761) (lf 53332287348761)) (lf 16510730462)) (node (node (lf 121506572230805) (lf 9150404799263056248856) (lf 121506572230805) (lf 121506572230805)) (node (lf 1432179320012783646) (lf 1117019164847833190) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510223393) (lf 909811792090628122) (lf 6510223393) (lf 6510223393)) (lf 3457325))) (node (node (node (lf 9731907717) (lf 3506533) (lf 9731907717) (lf 9731907717)) (node (lf 12416508041) (lf 9150620974244193681436) (lf 12416508041) (lf 12416508041)) (node (lf 127556839309448) (lf 134701315194918) (lf 127556839309448) (lf 127556839309448)) (lf 1925227)) (node (node (lf 10403094675) (lf 819754097288069172) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 8265096207105371308084) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 675616915825278988) (lf 6107586627) (lf 6107586627)) (lf 2007267)) (node (node (lf 31338296188949) (lf 1117012562409111563) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651925142) (lf 1035937877941076026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 909808493555744788) (lf 121510733373595) (lf 121510733373595)) (lf 3383707)) (node (node (lf 6375858207) (lf 7896161310237346398232) (lf 6375858207) (lf 6375858207)) (node (lf 12752224416) (lf 8634040113371674230868) (lf 12752224416) (lf 12752224416)) (node (lf 15369789603) (lf 8191120070829955956772) (lf 15369789603) (lf 15369789603)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837687255184) (lf 9150359765465805717532) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55530505150469) (lf 9150611998930776129622) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731273482311) (lf 127550328864816) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 1035937877001551916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 675614716802023432) (lf 1679437) (lf 1679437)) (lf 15906726061)) (node (node (lf 117108525670547) (lf 109963645501451) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 7527109351664846848054) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653250196) (lf 8191120057635816423436) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7986667575)) (node (node (lf 720660063086346376) (lf 6715317487938654404632) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814629402) (lf 1053954476413370444) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8265136760400524181660) (lf 6789149499130388987926) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 8633895967397272535068) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 9150639028225121796196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805726941383)) (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 1351106279510458404) (lf 9150620983040286703660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854107422429315212) (lf 855758701897170952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943823)) (node (node (lf 1237015) (lf 126457260073062) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 8633995060882726027318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068439) (lf 1044912086343942156) (lf 135804653068439) (lf 135804653068439)) (lf 136905574121656)) (node (node (lf 18143888236565) (lf 8264952076524132401176) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107381) (lf 1026940575230492762) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 82469278318614) (lf 14967070927) (lf 14967070927)) (lf 3326241))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 8634031075386093895708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 1103475377126588436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638257865)) (node (node (lf 3288473609) (lf 1116978478555529244) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 954873084245606452) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 7453151215494289850380) (lf 14966972615) (lf 14966972615)) (lf 15973843176)) (node (node (lf 1253401) (lf 1117009264881107028) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 8634085132875273601078) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 738671705970737172) (lf 66526426865689) (lf 66526426865689)) (lf 135255903944894)) (node (node (lf 8117414157133615939724) (lf 8412553050711841521688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564859) (lf 9150566957436944203852) (lf 1564859) (lf 1564859)) (node (lf 123709958095008) (lf 8781559990880253329434) (lf 123709958095008) (lf 123709958095008)) (lf 3211569))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637880997) (lf 8412526040109193527340) (lf 15637880997) (lf 15637880997)) (node (lf 99740291233317385855918090) (lf 1103492972131467326) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1630363545428901930)) (node (node (lf 12013723795) (lf 981883680853491723) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842879504) (lf 8265105214304626065460) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 7453178237092054122508) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 31338296188937) (lf 1035951068658057312) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339772813337) (lf 8265096210403906191418) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410684874907) (lf 7305793440084505690132) (lf 120410684874907) (lf 120410684874907)) (lf 3260681)) (node (node (lf 10625473221738958618640) (lf 9150539907251877609496) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 9150566961834990714964) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 7453340379872779288612) (lf 15772442819) (lf 15772442819)) (lf 3277113)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 7896017197248293535772) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 8486511200076538052698) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 909828285167910968) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774704907479523460) (lf 3539315) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167055019) (lf 9150503889449974857772) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 8560009900915381501960) (lf 44535388872717) (lf 44535388872717)) (lf 15906676941)) (node (node (lf 99516071190661) (lf 1026922976333217803) (lf 99516071190661) (lf 99516071190661)) (node (lf 6863008549520194945170) (lf 918844287360794678) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 76971719917580) (lf 52232775720983) (lf 52232775720983)) (lf 2023639)) (node (node (lf 1269787) (lf 8412417942723020161048) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 1008922878186094676) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909938767) (lf 7453250300183650320406) (lf 52232909938767) (lf 52232909938767)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 918844285615964188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027664488512300269574) (lf 1103486371437723656) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076870068535266394310)) (node (node (lf 1187975) (lf 123154362793995) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 7822239241346715402292) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 8781695088973470040072) (lf 5436465223) (lf 5436465223)) (lf 16040911023)) (node (node (lf 47832446984211) (lf 136352864723064) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638441930791) (lf 9150539923744552026166) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951382) (lf 7010438369321756573716) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1941725)) (node (node (lf 1279039888305635348) (lf 9150395792063801491480) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1548461) (lf 1026943873765376096) (lf 1548461) (lf 1548461)) (node (lf 53332690018385) (lf 6272631660065350516762) (lf 53332690018385) (lf 53332690018385)) (lf 3227943))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 9150548916650155622428) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 134700107169812) (lf 110514274869385) (lf 110514274869385)) (lf 15638241481)) (node (node (lf 5436219409) (lf 109962706608172) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 1026930678283665460) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252525584) (lf 8559955859918876213260) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 974947)) (node (node (lf 48929945346069) (lf 1053959967663112203) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669463) (lf 9150620988537844842550) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 738671708655091732) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 2214846487) (lf 963880281621315608) (lf 2214846487) (lf 2214846487)) (node (lf 12819325111) (lf 9150593979034708475980) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 7453250305681208459296) (lf 6913040483) (lf 6913040483)) (lf 3326257))) (node (node (node (lf 106507) (lf 3391851) (lf 106507) (lf 106507)) (node (lf 127555698213028) (lf 7527091331768779194412) (lf 127555698213028) (lf 127555698213028)) (node (lf 120410416455883) (lf 6051162634893771505672) (lf 120410416455883) (lf 120410416455883)) (lf 131407411962059)) (node (node (lf 7748434236364146507923) (lf 1053941275965161483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 167129056116752) (lf 8412697181293080428596) (lf 167129056116752) (lf 167129056116752)) (node (lf 14430134419) (lf 6272631652368769122316) (lf 14430134419) (lf 14430134419)) (lf 1728691)) (node (node (lf 84628054144109948558278664) (lf 1117015861950873696) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1405154423445291032) (lf 8412724206189379584058) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 990912328639266970) (lf 8191237155624174780436) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195149)) (node (node (lf 10625756950164884619280) (lf 8634040080386325397528) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 9150593983432754987092) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264581) (lf 828755793683021866) (lf 57731139264581) (lf 57731139264581)) (lf 3440955))))) (node (node (node (node (node (lf 548869) (lf 3244351) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 8634085116382599184408) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 8412697199984778100822) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727093284) (lf 909820589123387434) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 42333143965709) (lf 3162479) (lf 42333143965709) (lf 42333143965709)) (node (lf 58827026571307) (lf 9150422824656682041388) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410416439491) (lf 5903624711100845686792) (lf 120410416439491) (lf 120410416439491)) (lf 1071986469458690218)) (node (node (lf 46732801155093) (lf 954863185621057590) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405347) (lf 8634085131775761973300) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522515988) (lf 7453232280287582666764) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007221)) (node (node (lf 101715094462613) (lf 1117018060974129252) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515701) (lf 9150639005135377612858) (lf 1515701) (lf 1515701)) (node (lf 14832853149) (lf 1044916484390453268) (lf 14832853149) (lf 14832853149)) (lf 3293455))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 9150395794262824747036) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 8486529217773582450784) (lf 117111478853765) (lf 117111478853765)) (lf 128108608643271)) (node (node (lf 139275) (lf 3449251) (lf 139275) (lf 139275)) (node (lf 1053944578930204834) (lf 8265123224305089069100) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 7305658325498614562824) (lf 112713566560397) (lf 112713566560397)) (lf 1648378493627318318)) (node (node (lf 117110136283269) (lf 116561655005191) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869908) (lf 1026930678417883190) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 103367511405016791359471638) (lf 8560117989505461846028) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2039929)) (node (node (lf 120409073885339) (lf 7895981166252251250712) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 981902379933450326) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195735) (lf 855766398478565398) (lf 123710025195735) (lf 123710025195735)) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 1026930676673052700) (lf 15369347237) (lf 15369347237)) (node (lf 127007083520195) (lf 1103463281961631756) (lf 127007083520195) (lf 127007083520195)) (lf 9076870067985174806694)) (node (node (lf 1695919) (lf 1008889888475185176) (lf 1695919) (lf 1695919)) (node (lf 846771849111306380) (lf 9150404814656219037748) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 6124985642184786214924) (lf 7449731147) (lf 7449731147)) (lf 131407411994799)) (node (node (lf 84023517546408279781031942) (lf 1117004865827602443) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93694038668630720082395158) (lf 9150548930943806783542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882133) (lf 7305604288900155785236) (lf 66526426882133) (lf 66526426882133)) (lf 16577847487)) (node (node (lf 88521223397517) (lf 8264961083723387158552) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1053967670552903780) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 7231889373497756303386) (lf 6510288977) (lf 6510288977)) (lf 3195179))) (node (node (node (lf 1188959098322862084) (lf 3391845) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508069) (lf 8634085118581622439964) (lf 12416508069) (lf 12416508069)) (node (lf 1044945627757707400) (lf 1103492970118201376) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2040041)) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8633995059783214399540) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 7231799293808627335180) (lf 5839167571) (lf 5839167571)) (lf 679987)) (node (node (lf 48929945346057) (lf 1035947767908483083) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 981894682412531770) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 765693305882492948) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326211)) (node (node (lf 6375596059) (lf 1053952274168889368) (lf 6375596059) (lf 6375596059)) (node (lf 12685090977) (lf 8265105231896812109908) (lf 12685090977) (lf 12685090977)) (node (lf 15504023779) (lf 7453250307880231714852) (lf 15504023779) (lf 15504023779)) (lf 3506485)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 9150638986443679940632) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505150531) (lf 8486511197877514797142) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 1044928579018358826) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000833945388945089052676) (lf 3342703) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 981894681473007660) (lf 58827831861283) (lf 58827831861283)) (node (lf 1053962173398221003) (lf 5903633718300100444168) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1941739)) (node (node (lf 86321931657363) (lf 1116992771199516683) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170915) (lf 9150620987438333214772) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364884) (lf 7453250294686092181516) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121147447)) (node (node (lf 88520954912905) (lf 1117021359509012586) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 1008918480139583564) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 6272631657866327261206) (lf 14832804045) (lf 14832804045)) (lf 3227927))) (node (node (node (lf 1409359877) (lf 3539277) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 7822239228152575868956) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 9150621011627589025888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407143526599)) (node (node (lf 253963) (lf 3187075) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 8634085127377715462188) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 7453250292487068925960) (lf 990904631520952460) (lf 990904631520952460)) (lf 13503516619794991923246)) (node (node (lf 7822230218758660702340) (lf 123158725189728) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 7822338321638029361206) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 909804095912099852) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543862660726840)) (node (node (lf 119859250954395) (lf 900818891721572376) (lf 119859250954395) (lf 119859250954395)) (node (lf 846779546229620890) (lf 1053959973971509334) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321431) (lf 891795195497594902) (lf 15101321431) (lf 15101321431)) (lf 3178785))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 8265096193911231774748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 1103466581033435156) (lf 127008023109831) (lf 127008023109831)) (lf 197920146923622)) (node (node (lf 2214731789) (lf 1116976278524854283) (lf 2214731789) (lf 2214731789)) (node (lf 1062952877763625100) (lf 8486340042399976734772) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13893198023) (lf 7010429357724455305228) (lf 13893198023) (lf 13893198023)) (lf 16040911023)) (node (node (lf 963853893275631750) (lf 1026937269984591883) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407757334) (lf 9150566945342316298294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 720657309608706068) (lf 66526426882073) (lf 66526426882073)) (lf 16510730430)) (node (node (lf 88521223348365) (lf 900822190256504856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1432179319744348190) (lf 1117021363871088746) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025212065) (lf 7453313352777456877594) (lf 123710025212065) (lf 123710025212065)) (lf 3506477))) (node (node (node (lf 110511187370117) (lf 3539301) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637880999) (lf 9150638988642703196188) (lf 15637880999) (lf 15637880999)) (node (lf 1663051) (lf 134701583630378) (lf 1663051) (lf 1663051)) (lf 61030076604459)) (node (node (lf 12013707411) (lf 109963243479092) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 8412670159695316156468) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 6125012663782550487052) (lf 6107586579) (lf 6107586579)) (lf 2007251)) (node (node (lf 31337759285257) (lf 1026943867054456839) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 1053952276450590778) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 81369229557780) (lf 122610245066955) (lf 122610245066955)) (lf 3178761)) (node (node (lf 1318945) (lf 8265096191712208519192) (lf 1318945) (lf 1318945)) (node (lf 12752191648) (lf 9150548947436481200212) (lf 12752191648) (lf 12752191648)) (node (lf 15772475619) (lf 8560054952304818077732) (lf 15772475619) (lf 15772475619)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 6715425576528734748700) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 9150621006130030886998) (lf 55531042021381) (lf 55531042021381)) (node (lf 65428391796839) (lf 7453367412465659838520) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 1053952275511066668) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 6272586614173472079880) (lf 44535388921925) (lf 44535388921925)) (lf 1941733)) (node (node (lf 117110136283283) (lf 954865381221548043) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 8264979114614571089974) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8560054939110678544396) (lf 1761367) (lf 1761367)) (lf 2040055)) (node (node (lf 828746454143238280) (lf 900805697581842456) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1414164371814563866) (lf 1117004871196672076) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 747680007421476886) (lf 1826911) (lf 1826911)) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (node (lf 55528357404677) (lf 9150404801462079504412) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670172896167501956) (lf 9150639029324633423974) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 135805726941351)) (node (node (lf 647199) (lf 3277185) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 9150638997438796218412) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062970472097415308) (lf 8560181037701221892104) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16040943791)) (node (node (lf 30238247673875) (lf 126457259802635) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424645268) (lf 9150503894947532996662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 5903633724897170210836) (lf 135804116066455) (lf 135804116066455)) (lf 2007277)) (node (node (lf 18143888236557) (lf 8412526029114077249560) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 1035947774485250138) (lf 12685107373) (lf 12685107373)) (node (lf 14967038159) (lf 999881586957287446) (lf 14967038159) (lf 14967038159)) (lf 3195173))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 9150539909450900865052) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486466157489772093574) (lf 134700106907668) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1908967)) (node (node (lf 5435957257) (lf 1116978477548142603) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 963880283500363828) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 666609716033650700) (lf 16040714439) (lf 16040714439)) (lf 1949932)) (node (node (lf 18143619768341) (lf 1117009263874179083) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 9150593966940080570422) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769369) (lf 7231862348601457147924) (lf 66526963769369) (lf 66526963769369)) (lf 991329)) (node (node (lf 8117414155484147122316) (lf 9150422813661565763608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 8412724216084984234060) (lf 12819292335) (lf 12819292335)) (node (lf 15101313184) (lf 6272631663363885400096) (lf 15101313184) (lf 15101313184)) (lf 3244337))) (node (node (node (lf 13490069641) (lf 3228009) (lf 13490069641) (lf 13490069641)) (node (lf 15637717129) (lf 8486313016404165951532) (lf 15637717129) (lf 15637717129)) (node (lf 99740291233316286277107722) (lf 16442392656) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1630361895557480490)) (node (node (lf 14161207443) (lf 1008905281637974068) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842879504) (lf 8634040095779488186420) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 8781343810401557757964) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 48930482233353) (lf 1035951066443415563) (lf 48930482233353) (lf 48930482233353)) (node (lf 66524279136309) (lf 9150539925943575281722) (lf 66524279136309) (lf 66524279136309)) (node (lf 999920078253867210) (lf 7453367392674450538516) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293449)) (node (node (lf 87046200935750735069642768) (lf 8265105198911463276568) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 8412724220483030745172) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 882795692824231972) (lf 15772442787) (lf 15772442787)) (lf 3309881)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 8043591149838238384156) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 9150593986731289870426) (lf 117111747322053) (lf 117111747322053)) (node (lf 56631493189671) (lf 1044936275599687736) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 918820095555379332) (lf 3252619) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167022243) (lf 8265096202707324796972) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104460) (lf 6272631650169745866760) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 15906676909)) (node (node (lf 117108257235077) (lf 1053944574500093963) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 954873084379824182) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1044912086343614476) (lf 48934106488855) (lf 48934106488855)) (lf 2023607)) (node (node (lf 50031738724379) (lf 8633778871607937433624) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 1026937276695609428) (lf 103916399583387) (lf 103916399583387)) (node (lf 105784551419033653416149022) (lf 765694405930991638) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 954873082634993692) (lf 12148056227) (lf 12148056227)) (node (lf 12027736546106338197510) (lf 1103490769484300296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870068535266394278)) (node (node (lf 1433745) (lf 774702701744422923) (lf 1433745) (lf 1433745)) (node (lf 130303739125925) (lf 8264961099116549947444) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 5534689831825006821388) (lf 6376005711) (lf 6376005711)) (lf 1958095)) (node (node (lf 84022336846697872777953286) (lf 136352864600075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 8043744286519220420662) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108003719927611542) (lf 7231799298206673846292) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1941693)) (node (node (lf 1279039888305635340) (lf 900819991233216536) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1548445) (lf 1035951073020133472) (lf 1548445) (lf 1548445)) (node (lf 53332690018337) (lf 7453223280784909303834) (lf 53332690018337) (lf 53332690018337)) (lf 3260711))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 8412697168098940895260) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 134700107235348) (lf 128106595147913) (lf 128106595147913)) (lf 1908965)) (node (node (lf 9731940489) (lf 109962705862667) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1035937877538422836) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 8781316788803793485836) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974931)) (node (node (lf 18143619768329) (lf 1117010363385823243) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 9150639002936354357302) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275530) (lf 747678907909849108) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195139)) (node (node (lf 4228128799) (lf 981894680130830360) (lf 4228128799) (lf 4228128799)) (node (lf 12819325103) (lf 9150611993433217990732) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 8560054950105794822176) (lf 7181475939) (lf 7181475939)) (lf 3375413))) (node (node (node (lf 221195) (lf 3441003) (lf 221195) (lf 221195)) (node (lf 127554490237064) (lf 8264961094718503436332) (lf 127554490237064) (lf 127554490237064)) (node (lf 129206509478091) (lf 6272523563778688778248) (lf 129206509478091) (lf 129206509478091)) (lf 131407411962027)) (node (node (lf 1220629) (lf 1116991671687872519) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 8634058110177997701172) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7453223273088327909388) (lf 14698569923) (lf 14698569923)) (lf 1108019663920054450)) (node (node (lf 84628054252200188107210772) (lf 1117015860944044043) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1405189058262908952) (lf 8486511182484352008250) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 999919527894007962) (lf 891794095985967124) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162383)) (node (node (lf 10625756950164750401552) (lf 9150548914451132366872) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161584323) (lf 9150611997831264501844) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 909820588183650346) (lf 57731139018789) (lf 57731139018789)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p30392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1436382850c8a271c1428943338e0e0cca19bc707066d0cc6383833088ab017c22a445780be115a228c05f08a1394e3838e589c4f100c729480b80ba389a0fac2d30102202a0a6c05b03160532031c1f500c5061602d81851dc501ae2e4806a9ec317d40154f5f81d63d7602d814c900b22bc40283ce9eb71a4c3a142f38d960bca7acc2b71eaf1f943e6c8910f993d5634786da8587038404f809d05861a847a9c3bd05910b0e070809f013a085435082c31c653d4602d818902993d3e3d9888b1e9b1f6417d4ef98e7e1b6a38cc7190e610be616b80d905f11f1e77c87c69e97015410c82b31cd6094a782c6a109591e7e03f879e88b3017c22c48078f1e201a405cf0505251e7e0d0879f05291f2635987528f3f1f243cf47c190be202a3bec0d502ca1df23d0c7a10f813d263a083e8904720344114f47804e10d27a2c05d06b20532787c02908693b36787829481773b3405d425580aa09523c2c78501751e2e445878a9e8319a436d4f2f81023c22786c8110edd204e3ce88129def0fe47974ef19de202ea769c2db1da5207e458881e8eff014405d877f115e1dbc03380051dad16862e085a0902b02ec77b81408f0702ec3bf8783115e227c3b788151e8210f2035c06b1e1a07f27a1c0511e83001c0334f3f868a1df279acf3509253cf625d805107f210fa79dc051087d1dce3b9889f1e731f5c17d4f379062137279ac02301911e263c480ba9e6702ec3bf88af0ede019a798c05102be0502797c66f08f13cb62e18e469e573c2c41a476180a21d82794c77f01753b3676682fa9daf3b5c12a4895916622543744f2784420b3a790c0511e413c9678587d69e4701440354f218062018a770c5c309c11df6028877d10be1f04129800f000a3b823bec0510eee1e4c3be4ef19de2095a404c88b10113b9605d8ee503f91e0600a80bb0f021d7a40dc80d10351e8642f87a09d7b3af47894e4781761384723877e83eb3c340fa4f1f89d616642b0429181020a423fdc8b30ff51f2644587c89e3b08442ec47658eca20e2428c8b310a1229645388a48f0f1e1c05d483d916620f278dc303064d3c6618183949e2f0e0c1f44f1584160fb2789c30306493b260708ec88ed3037c3b44f1180b60d5c0a64f0786063c1a787c0bb0f021f1a3e2c8af0f891ef644f87bc9e1b1ec4785c89f0ee53c2602980bb1dee051a783c3251d6a0e523fcc8b50ff13c163e38ef905ed397e01e8e5e9dfb180c74dc6e91d36219277ac8b10f8d3bc677a87bc8f73082c1f8477b80aa3bf2047c0bb011e1dfc457877a8ed300ec04e476581761da43c4475d8f721f043ae87650ede20647784f038f0602ea3b0c0bb0efe1e0c3ae87610ede2054778cef100cd3c0644f88149dff1f0442f88189dfb087412a4efb87f21484221477d80c6000c09f408d811a0bd43be8ef991621f523c7c89f0f1d3bde3c78ef5913e1e0a779c2f90fb71d943ed4ef1800e10fa764c1cf1d911e36457878c9d97018c05d8ecb0edd3bbe445879e9dbb3b743dc4eed83c604fa775c8af0f711e76458879c9dd308841544811915e2042773c0bb0f3a1e0645887809db702ec76d87869dcb3b2c3d74ee381d605323c8c79111161efa770c13f00c63b7e3c68edd915e1dba74dc8b5112538b67168e9b10fd3b6e1298ed98eca1f0243ec8b310f93b5e3e080bb0eca1e1a76ac2e905493b4e10e82529da303cc0d84ecf85ea02ec766c7d31d9722bc3bf4ec980860272763c24b1cd93b1635c874e9d871c1420f858f0a193ad675a87f89d8308a411586fe9d0f0efc2c98e869d7f067c0de4ebd91461f8645987e09d771c1c18583329d73395401547eb916a1faa75bc70509e2164408d850e9d6b22d43ef4eb389d2141a758c13b0695225e44b86e88f4f1e9c41fc8a7107d213e42788b50f453abe38b874e9d5b03ec3ccc0f90dfd1dae3b587989d570e34399476d8eda213c2af4ea98ac20e54753c85710c62002752c5050abe3a8e41d8ea1916a213a332c7010cca1cc274fc5611d3b1ba44298e9b914e225a74cc83b108f22d44234e9787560eb418c82a29d2b3a3437f4e93864e3a463d387e3914e1f8a747c4eb0ac13a3601280270bf13a2e2c9809704120752744c22f05d60a8a743c207012e0752742c7150a9a04ec2924e3f8dda38fa741c3bf0e853a0617482a09cff0b9c1514e7d8b1e1a7421484ac9cf7139c2824e118032009c2174d2b9a560acc7084e7987560ebc73bc2211ceb0ba415142bb84420aec1504e7387aa0eaa738c5330a5603f2722c4031c8939be2678403092539b6383838707760cc2735c2f71cd31ee445787d29ccf0edc1d74e65915e2012731c3bd0e85398606082149cbf0164071818f00f5397640b8e5b91161e42315c6270c561bfa72cc3b5061a0cc272bc0c50055395611182250dfd14ee390853b00be133c2294e5380be133c2284e5189a2124a727c4d9019139362c584b29c9712ec26f485b915e216a724c58b096d1cd638087348e671c0438b87329c8f22bc4184e45899e122a2a0c5410dea14ea721c6a10dde39062c983c50e8538fe1df8e3d8b261d0a71dc2eb054938e611382a09c6f11c433a48679166219a71ac6ef0d4238ce2c587429c6311c42b24e2f8c72389a716c5df0dd138ae07d81ac9c5313d427b802a9c4f089c17382649c4b1664711c4eb0abd) (ReplayFast.packedGroup 6 0x182a826c66f0d551dc617480c88ebf1d7c3b8481580a62052825c04d005541262f887230dfd411e1de86a10f8f0264166429185a60bd43e3829085270b4c10d82ad052541162658619087d410e0798152a083135422b501d899e407281fc3a51d0140f61e88313075140ee10890398b12176281bc5dd0c0540d627385450a0d203640688649dfb177477e50338b1a174a818c38d0e69046608c8332a05f04841c48332a05b16243a1502b8b121432814c4f90af104ce07681aa825b04cc00c812ca04f1e9c0e050258df2182a811c4f31d854086279850ca03f1a3c3a1501d8806114a80dc601203321a443f49818d2e1b6a21bc981094110b6216801d086d405e3f48324a02b160c279850e9f6312147d85013907a219c30086e30a0940462798512a01f1974305500d89e21442805c3bb04960cda804c87b0ced401e278850ea00b0eec3a1500387760cca800c8710f953ffe214860e9ffb3ad478d4e678536399a7fdc5e90d093fe62c284850aed3fde2c38976930321c44124977834e15e24a8c07f01063f842748853107e141a45ac5ed116919d627985768acf19d42b3885510f6260436b46758ace215443d8674926f0edc3a14567926e25dc2b389510ba1259e10480c892b71f343ff456780fe020c2cb85ab0b5e259c4ad84eb0acd3fd608481c09fe71f4415b495180fe020c2c0858912ce3f844a84ff185361a1a7f7c29b07513fa635986d6931b0c0c1cc49379fd224dc3ab866513193fb611082a29fd7020c0408fe69fd31c5c3ab898c93171d241d546758106020433a49818106020434b868f1302262c7f3c5df0ced19d635186750d66262a7f2c1ef0bb13f8e34d8e629fc313a42b24fdf80aa20647808ed91e06002c12a4fdd8106131c4314fdb81c203227ecc73f0e8212b27ebc5850af93f56247849307fa3922786c43f1e1a019a7e9c4d50a563ee42b882090b713f4616b83ca9f9f00cc7e6c0d500cd3f2e2f786849f9316340ec4fc79e1a01927e2cd330c4234b27e1c03b013d3f060798f509f7f16c42d580c9003e06b27dec4f90aed3eee07981aa896b1a8425a4fb98ae238aa7dbc71d0e9d3ed60c38f5c9f67077c0314fb189f216042d385769f5f066c7ae4fad81da07140d54f6d87f614cc7b64f61835606bc07d85769db701fc02a82e103ca3b6a2fbc5f71ec13eae31786350dfd3ea639f86d29f4f16443a14407880e101437f4fa5903610f2766c08105ba0e447664fa38b1612b27d0cedd04a93e7e2d785d09f3b13c42864f9b9102214c2af4f998b623e527cbc3391eb93e5635f874c9f27061c7af4dd586160cc26e8cdd50c4237427c8c4d508b13e3e22d84529f1b1c742d787509ef33de43bc4f8b8d261a2a7c4c6c90e993e1e2f4860a9f0b1a3c35986889f07016c0644f818ab206827bfc4f11d853df61fa843c9ef71ad40644f79907213827bbc0eb02a5384e3a58e129eeb0ffc2194f7384aa004c21f4f7185aa186c3544e4f85e2393a7b7c4d50a66115a7b6c4d508a10df61be8ed29ed70c0c1c94f698d820322735c2d50c3639ac12a4f378a42051a3c5c8631e6d1d8e3c587629ecf0fec22c4f658c2611627b1c58f0e853d2e72a824e9e773c2c0334f318ece1f7a794c71d0e990df63df87f506f93bfe17882cb89ae0322163c2cb0e7e0b1a77dc6990e853bde13b86da9de30bc40644ee1909a226276bcef30eed0ffe20083ff0dfd22e638e85af0e9922de3f587de811b0b5401ac0d1006a0acc04648b58bd600aa1b7c0d105aa3d2a161c043039e0b0a1b4c3690dee0dba459ceff087d0dfe396837e80d70144035408d80fa0232458c0551dad22be02a8ef08ebb015c3ae453b8a7614f2453c0d709b5227e25f8ee0913b0b5c17d489b81063bda44bc4c51df522460ee8f30911f12f479d406780a2019a034c05100d10196028806484a70154129429381020a4a0d0c07f034110fe02b843e887b015c21e444380ae110a220c0570881096602a825884af015412b414780a6051a0a0c0530281050e0298142828b014c0a2413f80a604fa239c08308e511d6041847488ef020c23b429581020a5223cc08308f11c663808718910f062c7a24881914e225a439c8a710e5212e453884a8fdf229c3f74869914e21a2413c8b3104d1e9645987a490ef227c43b4863915e3ca23adc8af0eb520764578886901f22bc40e4803901e200a3f4c80f0fd11f4640787d08f5b203c3d6479b901e1e6a42bc86310ad2136431884c9087218c421482d90c620b23d5c8630f5521ee448888090572244415486b912221aa3b3c8b50ecd21c645a887a901b22d44384759901a1d62446c80d111d21e6406887890c320344304839901a20e242fc85f11191fde42f87f69117222c44d485d911621723fac88b0fe91ece44587b28ebf22c43af47b791621eda3acc8b90eb1226e45b87588dd32274374489991361ba2449c8990dd11d9e44986e8802b1d9c00a47638ec600523afc75f00291d6e3ad801480c7034c02880629ddb0e440f282dd07953b8e17486b307aa0aa2769c0551da5396607480531dd91836381860c866b1c1c19a4e2f80ba38ba132c05d04c91cc638087308a1f1c14287445380be114a0a8c05b02a1054e02d815280f7016403d414f80b6053a305c7030c15184638186108c1f1c0c30745158e0a1452288c7050a21)) (q (ReplayFast.packedGroup 6 0x38944b451958dee0ea28c9c07d0102247446d9191846a0ada4b1c8e10e7a020c03e808112f61a5434888e712e608d415b87cb0f9e3a8441684a1081a104c4a6850d00fe020c27284f30aca258a819c20b206540c60d3917e91c31a5c4704ff38cc240c2470c8e10d322502470c69911c1250e7f582351fe62212470c69b00fa0204470868f046a250c15b90011fd54286189836a91fb041c85046598cb21cd2335c66b206123c634788fd0d2e23e47f58883105a020c03e869911e2128434d88d9010222143e891910bfe0ada8c8c69711f21a3c47e8feb10fe21a42ef869911e2180444188570e7a01fc041840d082623cc28684e509e6159447a4fb387b2442a1dac3b507513dde0b5802f1f653c360a88f7703350be615682f88ebb3c343ae518f8e3a13e42d98538a05316cc814518d88264172642c5890a1d05ce0b98c84a3172b745cf8109148d4626600841317c5442607d9108a30f17242705185817202dc12991838f2205128c0c21905c2094a7e1c0df1f8545fe2798578a2fb17cc015447387ee125c239517b8c52443273fc2271cfd45e6170833d115d45de0b78064a2eb03cc78844838d2617d42418684a2a316341e291509f6b03ac1a98fb4a2e7087c132517185360b228b7c047013945b664681651a8545ae2a4854d0a9e2ff2230c04108c201ea4a4d16b1296152c4a4516b8aa2151c4ac51138c42444a8b4c59303b1459e2d790e4a2cb13a4282439b8ae606b215dc39b0575458e0ee80d91029341e03e80831a0d45862c284b2a2bf182c8aec6f90a250b0e30e82d501b23f7c221800d0026446a160cec905820b0a3b2c339115d137e3b284dea2b708641295159908a1fa41965157843a22c28aad0b90c0d1dee16d877aa0eb1c9483a47d58d863f2a3dbc7b70fa9454e0088442a2a31a6c3a1514f82c607740fe514d8046005c38287030865452e00f80170e0e1c1409751258e3e44928a4c65712e9451e39787671141451600f80170e8640141df81289c7b017402c827a8c8b1c1c71e46418c8a1bcc3204dbb8d42398a67dc00d088506ee0dd8dbb037233ea0ddc1bb036a33ca8a1c6e70dc2148a85fc703217d45060af8d42a27f1214342513d8432446a89dc0c5004644da837c1e320dd44e63a586d69a771c7469d51378d321a3c2464f0d80260014786512f877244ba89ac5dd0c0144ce1de83f0a02f1a7c3a14d8b9e620c926a5d017206d34ee02f805b09e214fa69bc161190932460ab8c9082eb34dc0ba815f02d634ea69bcd8b1a96059469b4d8b82b205bc6c5513184b21e440a3512f8b0e069c0e94e3d878638f2896c3d507660fb2895c5870e8544a60838f1b0fce210c8505127a1263c6a892c05d00b60f741898370a247017402d912187b20da274cc4e7223e3a64742511f820e40d288ec775102e10f400380649fa3077c7e8511b85aa22c23aec75d04a9446615482a30626445e1db83aaa22b0864889c2e304a944462c8850c9e773cec41a510f8076037c03d510d89ae114a885c71f0e9d44262b881b0a20f0ee471e51058ab60682881c1e301d2051a880c05303d61e1a87fc3e507ce0ea287ec4fb21f7102c37f50f98ae6391287bc0f70a5e054a87ac1cb026543ce21580490c1d43c610985d4a1df0f140ea8fc921db03b40d850eb89a619f4205848c9c6f38dc6dac87b10a9294643887de94470ecc81e45fd8fbe1fa43b388ad0bfa1cba4ceca231b6a26740838a509b6b040c08489f0944726dc511810515dd272e4e5864b139136ce2a7813b19da36d424c8db2a1d30c140cf8e9e9d5f213c0df47318e2e3abc3688730a1cf0ecc3a150e58d72438e38d874ca1c313c486fc7250dfd425e2ef86008dbf1b7c3709096a1bb1c7c1ec87509e2b1cfc78a50db8e7e1cf486cc1d503a6010c05050d7905a21b280dc5df203619c286ac5df10ca21c433850d3878a1a8404d82cc9e8f00647a350d1808e0292867c5df0c06405e80b886e86531f8419450cd9f42019a865c0790505432608290a0a18f0f1c762c71b1d8936ae1e3874e99d70eec1984ce79b5633ac24b8ce69b57126424d8daaa18b2264861c8430a0943064218898a17f1a5c3a150bd8d621b5285dc603217321ac3f250b78602040c19350b586020c9a859c0ff03ad42c62c49006a15f1ab442f8786a15b0f1c1f650ab8bbe180a854c5df214f0a2c33950a588e2157a851c5531d6542462c190909d631c5475850a189ce1524283509f8e2a04ec2a481050a4a3a64283509d8bbe0a2c84dc4710ced42662748553020e425e2839095864e424e3f48844a12313cc2be508f851611c46e4508d8b2e1d42845c28b073219cc844c87b0ffd421e4358600a0f7084483d50858ff61fb2841c211210140163839004a10316bc2e9434b8e1e0c141bb8327116e0d2a83fc3bf20fb080c1f5507b8b5e175a83cc4f90b6615fa83bc047014141d60a484f10a1a14f429f84d51f1d41ce116822f0dfd41c637f822f075d3e3e1fd8f8ea0df03a440a506d891a124c2c29028a0d7020c2628862a0d30b840f68f02a0cf16f42d15065874a06aa831c03f00f5415602d9054a0c31d2c2e8505f89f225da82ec5df0c09416e405827ea0b3126424b8cd09f8f3f1c21e505799b2059c65f505580be1502829c4d70e990d3e0708cd6868f0d1c370834ea0a318e4132504f8d2e) (ReplayFast.packedGroup 6 0x154c4de4caf8b1a43ba651c1e51d9901ae06b806a9907035c88e497781ba0bea4b4c05520d1258e25f90668efb0b543be495d805e45da4a9c69522e125360f3910492671c1487048f189ce427a473c6990db5227e06d889e91c7036444e489b8986226a44bc057112d20962c3882491c3160c8184473897611ca08cc3c30231237e1dd902e911f0bbc82846bb8b0e417a320c387201517161d98e72876b0c341da44378d223fea15dc2e905750c8e33f8e8883970b9c71c40a79a36238c05040638d1e072c03f807d01060c8c67a80811a1e018c34d8e7f1a0e029c06382a5074a1d4c041807d0da21aec26b8d310ace187469640a780c6072c191843711e2029c03e80810106343c34d8e7f017e0a8c152801b1a6510de34d807f00fa020c67a80811a1e00a4151903f086d02be37a8750814f01f40418d2f014e02bc69640b185460bac36c40af80be237c36c86570cd2114a053c07d0102020c687869b1cfe341c34b88f1014e003405980af016210e42e28cff04420a8c12782eb007e3f146418fdf111d171621c8d070d2e1a6c041807d0b8a320c02c88df1f8a159c32b864091bf01f404180812336343a2e2c0a7016602c4041807d0eba237c30e86691a6115d6247848d09e6121e1fe8512864723c434d81cb11c2125403e80810d2e0c8c0608d1b091a00a400e83fd0806093c67e88df00ee20ba191c69711e2018c34d81cb11c2125439e80a7001a002c000807d0102121c2ba85c509a6133c68c8d0d064633f44a98c7f00ce1dbc4088eeb208a444c68b826b1a090c8e03e80811a32344403f8cf11a2a24cc63f894d1a120c8c66481c519f217542e188e7046a25ca499c0a7001a000403e808100ce237c3b786691022411468b45c58396020403e873d11e2238424a80630d36121c2ba913b0d2e1234014801d0192093c2e28cfc91d33e8448e45c591be19a436086d88aeb01fc03e8e7f0aea031c26984cf05460a94014822f0922069c2bc8cef19ee33cc37a89688aeb123c2468029081225dc15344878b8a23c40e5806300fa020468a88e1092a121c00e848d09a6133c68688e918fe00fc01e8cfd19920c8c4a68d08890f072c03e808111e2018c34d869700fe33c468a88e1092a1cf449984d3099e34344748c7f12a633f44a68d09064633240768129035a04c403c8575090e10c4286495384ee1b624a6c2790db123a6053800111d2019a499c07d010201fc678869711e21cf4247848d0aea00a401383fd0806093c6858cfd11be20bc33480791a2e04a42ff8cc90a26267246fc933046a237a474c00d016601f4040876f102210f428d8d1291c7006c00e82a3018e12322e2c8f100c61a6c2e288e1092a0a8c152802909221234269873d0e9a1d4c37a83a50af11716174843785d61d4a0fbc6210eb9072e4788063039607dc39e80e10baa037c05f88e90d36238424a808300fa020434b8437012217147048e051bba170c473894312e5171605f8e7f054637041524437814e00040418081014a006c1518e09195e38146ee8f3b113d07de474869b11c21cfc39e8697092a0284021803b014606cc0538001015e01fc0418081086e38246e48caf1aca071c6ee816b00ca1dd43d985c503ed10de24a80a100360a8c15380c705d20bac24a80a3014200ec022804311c6007483b86d9086e144c37e8d290755238e0d9807f010636fc6518d591bea071c7bb8dd8886f020c03e80810cae19a42b384530bc2238c21b8676904b069c2bd41cb91e2018c47084950e7a253406080df091e1234014801d07fa102420185790d36346c05281cb0a2623c44708495014a1a5c1278824929b238424a873d0d3641dc05180a10036007401d80451ba2124424680c7099e0a8c412c8e10e7a01fc0408697104a238c6de8ded1bd2071c2ea8dd70b8625cc209894c91c720bc499823511c520be3348466904b01fc041807d010212846e38825105e069c3fc87d11f42464a474c8e10e7a020c03e808111d21a5c4c18235056e1f2c3e78ea1105a1284206841312a6370c4b1850d09e213cc4ae4fa180fe02044c64dd1803a010c80884909b871cf42e84d1b817e03041518c9780521232031c8f1192e346c34d8083010201f468780a7015e018c07080df1c0a37746578e0702ee01aa031c081010601f4687807f1b92238424a8001015e028c05081b3038e072c01d8ddd1aca32bc0b580629a37325c478869b1cfe346c05f82a3054a006c6e0c0291a670884060873f00fe020c03e8d331a0e33d41d283ed01c609fc32b86690da2159c2298fc49a67030447084950e7e01fc04180df014a34a46e0827f0cae19a4368856708a63742694c3a51b85346e478869b1cfe325c34b800b0162020c03e91971a0e346c8cf82212082093c1518d31007e01341758c831a5234cc7e7861b1f41467e683904104fe016436c919d89b2466e17580c8a08301f404186570cd21b442b38fc500be410426a85310ee21d3a8cbc8e1092a1cfc05180a100360a9c15182e905d6370c1d586f70e9d370e0e383ec992f23c4470869b092a1cfc0538001016201fc03e808109a212342478029003a102c2018573232e33c405080df1b86325c8ccc77300cd465e03f807d1cfe0a9c15180bf05d20bac05083ab19ee33cc67786f712d31884323856691d31a6c47448e38826238a4aec08312ba))) (q (q (ReplayFast.packedGroup 6 0x2c94180870f06ee12842aa89e107aa49a2250c4e9178211c4250840d24a6179c2f08bbe89430ee48b28f0d10822114421819d10561fa4455925b09420c9c192872f010a03fc118864903ae1cf4306526ba45a0c8c92a83b9217e49ac3ab8b3d17ea300c5e883d506023b1460087130bc2494c2758bef0e3a3a5c0e483eca4a711c4440885324a549ae92a8b9ca4d3080c1f65253a4a638c2933c5972465499627485609bdb074c0eb80e1014110be2748e3086e337b4151801b005210ba191c3b90e060dc481e871f07ba0c4c8d0910b0d7e0c8c2dc852d0dfd498e020827e9cf3496c73c860c8d7716cc35d525fa4be27a2930c5510aaa278292fc5531785496e37d85ed1ce93dde60f84e917f933c656d8cf115a934b692d8d2d1eee2e9292ed2430751496e5ce8bc30a8e2ea292cc0c30959495e1258334a4ab0ee42c890bea4a7157c925c19d2495494692889b50a9e2bd2928c5570a9626ca927d243075549364d5854d1549492e2cb923ea48f155c2a589dc83470ee48e181a3248d49264f0854f1751491e1dc814f06e1491606085b8a4870c6418d802aa48308040ec80df032948fe8d1923287d70f541f5523d8036028274bc3d51d2e0eb491dc2eb0e9d48e6386870f16810dc618983dd0e3e486c1b852378b7213643a7523587520c8c37f523387aa1d428dec697237948c61bb837b138d48be10383eca45b1c0c34e9106a45706742b251e387a2288c392838323c542ce04290b2a4531da4233484b90a6212c742522787fa1242912c84b10a5488e7ae8542a4431a6c49b521f81163a4a810c58320414876214850ca43739fc1d44e75875e39d41d549c986ee0dec4e452198e0a1a642c790e6a42f16242e852158df60ea2909c30106ea0c92906c7e310d20cac90686049d270c0408183751d260702907c88511061eb4416920ea423160c279850d202a0ff402584308bcf1a5c2f386510c1547b68f6905ca41f022c25081c1241b103407f8512a417160c279804d0092144a8dfc697237d37b66f682a2a4131a6c36b520786260ec2861d097218621b28fbc41323ed48162738c0aa3fb1d042e84d1b8d321b5a061d2051a36030c1d983d50ea6465426986c123fa124a061c6990185481668d848f09a60f543a95203820e141a6f6c5ed1bd948060268432a027104c80951ff80f211aa8fec029054547ee04581c2a3f3009415151a581c2027289dc70321cd346e8d283d50d3244ec34d873f0ea6465426986c11a36032284ad0950a1547de08491b320b946c68d8886ca3eb0e2c1f851f386021c4c3b351f18e162b0a8f7c301064947b685c832ca3d7197c36d51e98aa229128e5c3b9034e472a8f3c5df0c06479632486daa3c739fc85051e1a12a23f28efc72b0c05477632a86d2a3b7128486b8604a3b30dcc39a51a5876646928ebc0450149174e10885d2a3ab0c041bb8324a1f7102487d51af882646ba8e9c5470aa230328e8c65f0da5473e32486a30da9473604584a0a39715e48e4c6ef0e85471e11a808b056d47161d991c386260f441d551c18dea15e28dfc40b07fa46f632f860aa377183c306865d085d46e632486d8916f0d2445b90b4a36f42e419551b390da21bc3f4884323660caa8dac247059146ce3738508a363210c28551afa31a435c25051ad95e61d5c57651ab8d460f1c3a951a99a0e12328d3c5e70ca218328d2c3d519e61d442b691a38dee17128d0c3dd0e3e1d42833c4131cf5412618990488f8f100c267848c8187030c8d0906723460edc3e386d6a3470edc1d486f1126e12a416651a18186161449b83b70de20f541d447c789a60bc43e35195a32a1d428cfc54718211f1e3e380c8a32f0ef41f6484f909e3f828c9c7a7206945de38e86fea01702fc060900a96333c6c1938301163145c61de82ce890f00ac0948486a2b32ef42ab89e2a23b06b406080270925441643f8869212d40c607681289c873eb42e940c38186390c81850ef9d4e0e62870c58b0ba142b6013801d025d427e01281b0a0cf008c833506989f600aa833c0c50925417e39085389d6b3ad47b550518a124106421886ca0631b5c26982eb201540be38d8646a0170aa40148492a01315445e04ffb91461f8441e83270dce141a751ce251d4640d27e2c247059d3dde2a58b989e4f13f437f4f0d89d23f8475185049dc717746164ecd81ba1e2a427c84f1fe93a26375874290ab402442a4e4385320edc14b8d070926008c72182cf0dae3b8c36d83b704ea0fa2721cd0701320322683c4d30dad030e0618d069c7311348c742459e1a0662061c0c30b0a38e2061c4811c86026c1e281a51e4e09140614e73931a3ad47894e438b0a069c71cce430af138262f087669beb220443f86769bdb08843074d079a0e16146f6857881870aa4061802a9bdb1bbc2c28e629bd30c044404dd986ee42d2685c88110fd341e23e8d0b1a5e341c23e875305d60aa401080c89baf041c084899a9ba3200c1cc4dc78aa229326e0c551179136fe8ac850a9b7b0bac36a4d33844e0b9c1544d2f817e0aa401281aa9a5b15442a28bb09a53197c3064d198eae27d24f6c54b13d934562198d0d8cd2239a685c585076e0e946794245848a0b3a683c2e920ca007c0644d0583de42b267cc7030e8533de1c5821499eb15442a28af899e71d0c375875099e315445714cef8aa2) (ReplayFast.packedGroup 6 0x143a5aac6f5121b24343a745f18e421bfc2f8917c91ff1a6420f84ac8bfb1c3c2fe45f38be6097432147638b2e1d8a470c8690fc60cb419280ff0dca4a6c28943b5834e0ee41d5870509e623843a490708347165c237855e82331a6425b410d86460ee408688ff16aa30a45fb811916063a5c0ce81a718360ed40d18b50876b13a41ea83b90e1e0c047628c270bc22204929885317ae15842c986990b2e33ca08cc32318520ee4383830d1d2e0f5408c819d034e0ed45018c1b1cf215542748221066a03fc283883b1d4210bc8838bd696ab1d5c47f41a3a3c6068a486c6bf256923fe0868eab06460ee46158bff186a23fc5858e9707aa06740d38c2109d22434429883f24e2282c83f8ec5070a30cc5ad85e10e2637a2486cf1f24ca49a460a48ff86463aac61583b9061a3a5c1ea8119033a069c1da8a0b184239e42a984e90442394c19a838101fe2d6c851922510763054750871d24ce4992086c3b9021a1c7435d890d11fe2d5474b83d524663edc0ce85970b6e3b8c8f190c3155e29cc5538a7f0bbe13a43878e9ea187430c4bc92b4a187177c95a8ec511ee25844848975046a13a438783011eef192c74d90369d3f0c0474f4b55821a243438e83b912962d5247fc10d0d76243438e8eab077230c45588c1f1eee0f5474b923311fe06742cb8b0923c6158411a8b5710a60c043f1832506e60fa25f8c699214124363ab810d17e23b8c75583d5121a29e435d8aa90e3a0ee474b9233033a165c9328853107e49c44d58b4187160fa2486cbf1021a0f545a084e91d563b8c38e83b91d2e48cc8f18fb7033a165c2db856110a61f8c861823507d20dcc1928301121a4ad2861c90125692d0675586bb12d61c741dc8b40a1431ae43694ee38d7642826c5c5b70e992fc63ab8bf099eb441494c4c0581ba0b647674bf1821a1c7475583b912aa2d561ea8b41a4662bd63a785b7256923fe18687071d2e0f54919819d0e9e0ed42cb86a3246a0a1427292991b6a1582086c3b91d2e069c0d1810d11fe2fc491c92c316aa30445518af5168230142ef823506020ddc2748d8a96ab4b0c0d1810d17e248e447f83b91d2e069c1ea854709ce33d48618b550bfa3b1477150c387aa0ee474b81a7021a23fc5f892c319ea139c2a381a3247206742ef85fd14fe2d2411a8ec516a6192c81b90c306e221942068b311d42164c34c85610b2e49622fec30106ee1d9c86285fd11420c942ff872e99eb139c2a38b071d8a2c1432590c306e2103457285930d32496494684ac97e323fc1dc8e97034e04340d183d51d5630c45588c131eee2d5c2ef871525862c2411a830111321d9c42187df11fa0c949258a0891ff0ee474b81a7021a068c7558bfb17fa2a7c5f38bf11676177c91c84eb25862bb411a813d86020ddc6c5410d83460ee474b81a7033a0f5475581b30eae04f4961810d11fe302c60c8aa5168e13a42ef823524ae0c0476289ff182e41fc38983731b1523fe1dc8e97034e06741ea88ff156e30945af82351e3e495c4298a0f0fc649b247fc4e70a8a177c47f85991e3e4954429841310d24a7c59b8a810d3208d48f348ff89ce2aa45a782350e2a0c047628767218a308c4328413206e2f5420bc64911cd04f63ab8bef18062fd459e85df09d63c7c947885320fe4a7c1c491ac821b2be4580890311fe2c445638cf509ce166478f85df0e2a489492a92a910a6104420b813d107e22040869034a5870ee474b81a721430f5418683b51cf2088473641a387aa0ee438f81a3070a4282960d23723414afe2aa854713ed441e34c9106a44b1c5409d9224a51f2fbc5fa89f522d64a3a95ec46f1fcd4aee8498508a4fb49f43ef52b99e620caa95bc7150602226295ac6c1245e0322959c47125394ac6180837523c14106820918ca55f210c8b252ada1724172955c413171d4aa62928560a53b1c54275929c8edb1db443252a78772069c74b521ba18214222cfc78510ba167a850c31324364282952c76710ca42aa951c30106ea041c19352a189ca483294fc3010e2a220294ece9d1c494a6e2068604a533177c3395295846a0adc94a90aaa0e341c473a5297856e4a563e8886ea52708d486752918fc21e5a947c13b0e2a13ac912c5991e3e14969128524a51b13442dc528b9b6a19c293dc5092082425a92bc30106ea426292ad27b24c948b611a91ee909713ac2cc884b1e3d3fce203845886e3104c861432387723fcc191830d245a495485f8371039a495a944c10721294a1e388928589ce431273cc3d5076a4a0c15143718d2e0dc432e8e78a507031c17592819f6e16e43a9527fa44a389208cc389023149f67508560a4f7214c41f9164a4f3011c0eb527789d6166474251e1820e4782191d277064541f61b983c720f949de2c383b9217d49d6268848c86e30ebc1d582e906e1382641d870b1c111d8e351874c821b0c1c3b1810ca01f1a5c807527386f226d2938c10721450c8e19191a38d2e197436d4e97a3463a5a937c6bf0da549b618083b9064a0dcc1ea907ca4d7165c3a6432386462b6c3ab8ae2a4d3165c92dc71d2465492e1b9907e8943157c925856486470c8c916926b09421d5c5dd875724b62cb418084e90eae2f3c1ea8ec5179a1c4c2f09252a4b71d5c5cb44a1a4d648b419184a117853c3610191f4894312845d945e7871641fa250c3b9171e)) (q (ReplayFast.packedGroup 6 0x36841a182e101aa00d46a18107005e252c03390151e1616e46db84c912d100d60d981ef01fe073c0bf8ced0f2e00d4194430b9d5625f402e805b0616231c2a78da506f20cc68908908861734e4755897d0e1a145c02e805b00b205540cc819701fe14644a5894909ce3694321850710760c2c19d87670c3e4524140430b863e016c6d2805d004224241be830b06d20f446cf83311d01190e00f8017040604c228cc05b00b2065c07f8d391d5625f4386805f00ba048447b912312120c041bb8dd91b4a1f7c49785190ece176c30f89750cb61c6c3214d398a2e3aac4be805d00b64c449898d95262a34e46cb8949024223dc1bb9308a62b4c4c988805b00b203fc0cb531387164c4602d805d1d5625f4463854f1b2d1d7e3af8066a61f219c43e9037261b4a64118828505914c2e34d86d49fdf0edc7f75309a24624227f8c6951fe14c1e175907322313f161de8fc485831cdc160497785b225da3bec3410ef94b7e32b92dea51f026c94751e38776478a982c58b0bb149662c3925891ff163c47f4fff8d3a3ffa4a9c3b712a549b62c3926c896316247cf44af89621cf42575181867a4602981c2d70f0e1f6c44e48b38c4222cc8895301806601927e3c00504a9320e0af8c831cb6224400880031f8d41be03f906ea5ff00fc75c52e58b024b92708c04b1c2204aa198c3c104860cc297ec4eb033e158297dc1091e354be61e08742a5ef0fc439f86d6a5eb054c6f1c311066506d60da84971bc53afe75f8e911e354bce3a782eb10aa0eb407c81aca5e3084c97452ef84263da2976c20f1ed134a634b8d289ed31afc7b447a789d2041428387a71d7d4bae1f492e987b60322973c21307d94b962d585d487d70ecc1f55009a0122e8a971c095059d191e34381cb0c8d4b860a5853f259614f296fc6bd0db1037e06f80a0a5bb17ac20e860a8f730efc3dc52db85163daa96cc55513b918de31b86fea49b0efc1058fc8a1bf13a428450a789e6427e27b81b09c030f1467cc6970b2633e2097c04b025d35462f68d509933178485342b585160ad2648d24d156132260ba8c99192232226fec3b924a937c63f488ad0e5d37ae20e84f50a25354634b8d509bcb37f46f282b31a11347684f82a09a0334047008d1d056237c2680cd01055a0acc6894d019a020abc6f54315862a437a936c1a524d9437e27c90dea5af0a2c1c952d584420a9a8b6d16d02de056c64a52d381e63d72968c28b1ce546ee1fe802aa2832da42a88b629aa3006c01491ba991b326c6a8914119194b3e0a0800910c5326e64d8c9502d6363264dc15702b2326a961d2c314f14b36204848aa5971354229510da21a1b62902d2750af92396472920517e94b26683848e996b32d46b952c78e460c5437f524987f64aa2923d24724914b1607b86fe86d70c541b552c395a20a2c5884f278e4a3c9a954c30f062200aa18ac315255149c627c9270a5530c5c01552a7a4c2276c2ab8b9ca4bf497c5d252a58b2238a401581150a1d32d66d3815919694a6e07780f10dfd080610080c8a51f164c25a52718b0e15da58bc30306022c5a651c21d194532be4b380c9012a32ba936c5010af149562c68742a20f0f4c0644fd5878a3cd604a82cc9d1713fc2464e4d974a27a42a48bb088f711ec7264209821a16342ec82090ba111ee7ea847b1ca1082608691070de23a2c10486eb0d320ee44b885b11e6a49540e38e4ca4ab0eac73a9255075d45568aa8324a4d33d7429f5267a086074a92cc1a70af949560108770a4a72ad411a8b0ea4971d242e8490d921a174291dc5df0ce14896451872ea3cf04341059071877241c28f1c38707e146de09d8da4a35b19a436c517d8bbe17f2882c2050bb1430e32b90a38d721b6283fc413172d41c61ea83ec9dc70f547c64e9f850a33d26fbc20b0b1a1762695cd2b1bed3a2e34c810d0772069c74580211ce93a2e2c683b9034e472c1d583af1d1616a43b84db58bbe08d418092a495eb08d473c490d8b6224324e4c413171925c61ef86c10e9d24364b385d891cb13a42758bee90ab0f7c91d83a8876b164428743239406153c606410d876a0c8c4728c2912e20ee408687051d2e0f54883890d1d8a06740d38bd70dee1c746138c1b08e20ea460685e1050a13ac42a498f9b6a38c2472c3231d560ed447287571869261e4e48ac106f226da4bcc54b12f123963ab88e492f3155c4fc49458a962fa2472c3b51d560c8c1dc810d130e1c149618b0b07aa3a5c0d39107121a3b146108bdf0e3a1c7c6198471182a2d6c2f086bb86024a721dac3b50dee1aec4728979121b0ee41ea890c91cb263c08685910d760ed418986f705fe1bf41dc92a715ea0f549198b551f6e16dc75b89452462144c2068e79046a239495a4e79a55a0c9257ad2a70d760ed418686f7077223dc57a498f876a0ee475586bb12fa1bdc73c46bb8eae1aec755898f076a1bdc1dc8e79a54e2bd61ea923315ea2d52679c757162125ae11a91b720b925161dc83d51d2e07141f646bb8eae177c1da86f71d560ee40868cf30d760f5474b92331f6e06742cb85b70d4625ac4a28e538ce237a66da8562928b1bdc91985b707aa3edc1dc84712432251495a496b92d64ad235dc6bb19e70ed495386f716ab0f5491b923290ab215471843b5821a0ed42c883b907aa17141d49283054600845aa83ed038a) (ReplayFast.packedGroup 6 0x13543b8802118f1008e37586ef0a71008601186a3041a1cec1b983e90e061c1c3438e3d049e00840624e3d8d4608341b993951c7a4e4a343c20d002e03161ed939280471cdc35186ed0d0e080c106873b0e721bac16482cd008a027c9ca93930e9a008c8a680c51ca212b29cac73b06e60f6c1f44fbb9f7614f29c9c6eb1b1603229b4c30b0e760dcc1f489f7272531e69b48ef118f14e4e10683db27231bac3778c790e9614f429c88ed89ae3e0a185c73b06e60fa439b86d711da0844106830b1ed123b61ec89f70e0e0544630815b11da26ca9c2c37326ad4dfe76f8142a5b3041450b4907820e1c044ff8203270923b61bb89c491831c1438389071182041c476526188262ba286bc4a321ae181a68cc6e5064933be904810c93ef498468c937f19de041c9c985510e724b642e889f6a5b34d9c3829391254d49869bf8d1919de041c9c9926126ce4b62930c5af26ce49829c9c70126ce27a2677c7010e0e33bc9c98af927222c229c9c7070aaa4d9c4d74d198e021c149c98d190aae4d9c5d24d19a7264dfc38087051a314e4e9c9870526fe1c045fe9367254d4e4e9b393910e0a2e629c8c7391f3d3a6e74d8600a71f2e740848a44a71b0264167538b8a664c329c4c5dd23e54e16380870727094dfe39d937f23eb08448fa5387821229329c2caf90e021c145f7810914b94dfe9b3937ea70716dc7ca537fa6fe1c143808d2d26d21cdc9c0cf690dad4d9e3349366a6ff1cec9bd537d821229a29bdc20d23e94de62d685d0a6ef2fe42ab89f2a6eb26f411a8a0aa6e71c04382870715e627d40818a56a6e315442aa8a04a6df295c0838a26a6db3d740128264a6d7112423553698dd61bbc02d805f0a7d27e62aa89f8a6cf1cdc36d5365941a041c587420f841e176205dc0dd0175394e2388e52a6c70c0c9b0c28b07314d7e1c383e8a6bb0f541d983e8874f0e9c7dc92349f4f1c141e28fa6881310242b78492a6b74a6c0155359877a4d5e1ec83e8a6ab0f1c1c94dab8d4636aa9a9c6c30c794d4602180a4a69f195436c534d8d36487632b90a0961b038c10a4acf8b1e4872328c6b90ca21a5c3694825890a209253bc71b0d8618fa11dca77159e0a2c586421b81aa0b4c10d8031055a0bd43db823aa697035498a53498e7a1cfc0ea53479dae3c829a2c3d922160fbc9a1c20d1ed14d0638285830e854cfe2c0858d0359037e39e8741059900ee01d80de8edb13a42ef84130c0211c43b6533d8096143299dc4eb21490e6e34a829b075a0ea437d80f907361a2a99cc69d0c214cde2c88512a66b0cf49985333982e28342a48c00a6630b8412b532f877e0fa2996c61d255d4cae26581f69a9b0bac1544d49a5d21d426a3c58f0a290f5e0a883d7221506de0db8cd29a8b351466341b79a9a06dc6a34d459a8a06dc6a448b3899622ca994c7b30fb14c9e94d8128a64b0efc0ea42a1a0e60a827b0c3a51ec14c8e8398e80a6431c3c3868b20a63f022c4d5531b835634de00c931a872b0c141ca416d82da34da98ec7db11c534de0f781751a6e322205dc2d901750a4610d82ad05214c6e0138430a63300a4013831d07fd055e0ab816119994c5e1568ecea62b0b4c17d53138b123f92988c0f3029d4c36267840308b14c2630d91150f8621e432652af9fbe10fc938c00d22ff004c458514987fa49d2890c69723a1423626686ae9f8f0ef41f44f53a21e09ea79bc69b1ea53cce77c83ec9e1f0ef45a04ea7890a3f5a741c5810b5615e26eac5a90ba136de08490b49b5f160c8144da786020ddc8f04da5809a3c3c1274da384060efc8fa4da1897613726cbc04d049d3656954802b02220cca6c6c21123c5102e37c85790afa102c93a4d0789a2122a4d2cd07135215444d24d3b95422ac42a989aa9a0f155c2aa8a9e8d6b341c35a868499db0eec6764d3987023aea676c3811ba9326e2ef886b10f64c343014c95809a46ea646c5b324e1262e753856092fb037426e497580a23cca4b4c62d1f1d25861a08ed292b3202c31d874c92970b9c064494989860fe421e492f854a0a841178684923703cc1cd490983d63cda47bc6b30d0d231e2c1917e917b0dcc39946438cd2017c02c846a8c3f3c6c84990348a870f1c84645198eea019221dc6f70dea069c7fb83b913150df60d383b907550da6265821911650d0e340848c867716447414331884a403a194c73f07d10c2e3ab8034818b1c7402f805b09f20ca201ac03512120e0c891403580be017402c80c5125e19a4185846904fe1034755897d006a25641c58387118e23dc19885551a76252a198c301046200d44ac805f064a463c69d87e712c24abc4a543298b66150a185c92f0cd2017402c8280818b017402c8373018906061818766806b017402c8035018b0a04334892e806b00d41c58383118e04ec484404f81ae036c0c040358a2e3aac4be805f00ba016c02c80351b5e25242a788c7009e0dcc0cb812111ee0ddc198404f9d5625f402f805b006a36bc2a788c700b6017c1c58da2806b0c2c1c5830b070e3aac4be88c70a9e016402d85171a720c2c01a8c8d002e007c09481b311ee32546c680d3193622f40278383121203140ef82e103f61ec43d78f0b0f7a218c033843b1f8d0316755897d00b60d2c6d383d5123500d602d8059192a231c1b988bd018a02f41f28215070e0e0c6d388f71212)))) (q (q (q (ReplayFast.packedGroup 6 0x1a04246848f005215b4154922105450bde15682f6a2af146c66c50f79fe6334a866c4d1081141960409156a07f09dc66e8621099609cc66c8ccd0e5a193c43a88111dd640fa822c62109963c043de903f887e3dc600991129edb461c66e8cad1cd709dc63d4cad81ba0b8c9954c05897a335a4bec5731cdd1a9e054861b0ef61f0c446840b0cde062c66a45698c360b5402a82170016004c002821d19920ba415182a905560e9417b8cc10fae3c04785904500ce334c63d856919b613340f382ba8ad3017c26a877119ae038c2608c0503b6330a205c61b05aa1a9a1d0c61b05aa0aec040807f001633246608e6b04aa0e9417482ab0f860a94446866d0d510aee16a805511621e1c89e8ecf042e087442f8cc50556332435482bb207e3a0433683a11ce9080630d85031959062e30d80b705aa335c8c38cd300be133c20182010816333c0c5877119921dec3e18839111a25f435484950cda1232205c1ed03ca336c2b98cc08403100c2678e450926125433684dd1ee2217c41b418b99ae461c6698403099e017c324861b016e0b541288c47040233040ed81e303ce330c65f8cdb0a6615bc2b4930d0316053c0a8801906724b1c12b85ef0f86102c41c849512f9062e071818b0501080630d80b704a215cc66d81eb03c232fc66180f304024194664877b1dbb1f0c44686ac8403038c05f8649040245d414046cf998603940ef8e4f199d140e000800b219903a630984d500be18e466382d50d9e032466b80e318f63b7466a80e90a053b7604184bb0efd03a60718c7b0c72331c3098c470e96333c7b68cbf01d20d1466893311dba3f3a7b6c447089a18bc309805f21ee0ce49988eeb0ede3c8c0338155005a053c07b92c68a07135402f86cf0192038c63d8639198e0b547138533197e3cfc3be8ccf08470f9466640e9997e18e46638ccb05aa184c66b80dd0e96333c0f4805f0c72331c1fe84d1188e333c0748cc10ae643e424984230d8e3cfc06480e318f503a66678639198e0ff42688c4701d2108c358927481d332fc79f80e9068a31ec998804101c611743df845100f6396c28b81550281108e7b6862f00be0ff4211841f089a43dc96380f70ade140a87bc15321ee03d47d54f3f997e415c79f514d83de07740ed8cbf198203cc2b9891b03620ee48b446aba29a31ea2e0c00d05b2037425e80570f121e2c41c888d09c21aac24a83f919aa0fcc33692750b82336a8c3c9770c320b6425e87d322bb20743564f4399960b6425e80dd229a33748ae88190eee3d0c822515d8c32217c356514d85b203749958cc704d63314018919886d309c413b8cc706d23312887d10f198605340798cc103ca0f94667510f83b633041c592d2a1b7087486d911319a5436e10e82e308be09dc66282ad04aa184c80e8cd50cde07d466b465981c60624663906300f6331400e865904f23374826c5ff2611196666c900d209a436c32c8452a1b7334422784af1b022e4a826ccd9203a196632c88b91ac53ff603d845f04f93f167fe8f189eaf130406b8f791e453cee22d917a9b230f1404a81d89ad71a6486d4d63a54e497a6abc5550aae2fda69dcd571ac60ab46b5452b8a5614c476041f581ba07d2672d1730505338667082b1055a3392670cce1055e36424d2c9a51a753cae29b86fe9af341646bc4d819e56360424d8cd69e57127424b8cd49c7b30c42a98c029b43035c79d8cb89aab12f48c34c8f8982323a098c043026132e624b8da0995b0b8c3bf4c8f81ae1384795806499130b7c8264011802210f2643c56b035d05d607c81aa82db05d4644816d190e056c6474ca18bc2067c8454c818bbe04f6387813c98ff16348824c7d89ce151c2834c7989d20414283475f80a21d7a63bc69f1f8931ce238928b0abd31b615882af1aa931863508e408c7b1bdc37d863c989b1784622c4eb23e527de7ab82b48377187465c41b7837606da4aac95513ee31f41568c8093ef0abc1588ca08bff33142ff8cd08a731bf437b853892bb0ecc1d648978ff23c62409c897102625324aacc7f193e0acc65649078e3617bc9a9431d8052009c18e49018d3a182a466c3bf217d1c062c7842922ba3ffa2d4c02709fe06ac7eb43c1805606a4927436f88fa16a42bb430b8bda09047ff42438782090c164416f8b663ca2010c73b00420dcc1f840238b6e4ba2010c90700420dcc4fb873b0e021cdc38386d706de24040b783e9041a0bc472780c909ae008a0b7c7010e0e1cdc36b89bd02de0c2c383870112023da21b7c02106e627dc39d87010e0a23344aa89f526e60dd459e936707d2081c1b78c7292ab00843828701119a255439b88d5a6861b5a466c3730042241c39b86d7020e0424375873b0e02235446689a107d2081c9c192e891ab1bac380820311aa4e0c360820d0191241e01087010e0a1c1c5f7890715f123069308af28d0f038c831430b81c63112010c9f726ce0c2c01086870e760dcc1f483db189a23044ae820727261a8c9c84c4d8e0e2af61bc8377135d26b639b86d692bb1c14383895d06f64b6455e495d8e0a1c1c4d689c302122652343c73b27090dbe19c815b02de31846228363221e418c6368c4d06de31aa23fc47f0d090086185936713ee1bac3778687031214f4010853e8d0f4da44fb8c7718e6311406e895d018b3c944bb4021841a1cec1b983e900be) (ReplayFast.packedGroup 6 0x33642058191199a1cb46638cdf0c360da466291150f8621e4327440b99b201040088cdd01c601ec22e8cd70a36334a1b4ccd9002233746638cdf0c360b8c1b442e1802233746638cdf0c360b8c66c82e106d309cc6658ccd0e5a193c43a8eeb103a4cd412a90af199e15a4336840a85c341346624293843a0b540088cdd02aa06240c88cbf199a0d0412987bf0fea0dfa008c29319a600441b48cce8527498413b8cc50526333c1708279199a332c8c087bd0fae14ec66f865319920ab439182f48a7709dc6628293199e09e466691810f7a1f5c665846192ee335a1b4c2710a76331a008ccd904f233343c88277198e331410c8fc119960b548ad87c310360da466f8c051db6038c0088f7d197e33440c484608f2309c466e879122a6334a3c8c05901c60bb4064865989ae46e2149c45f22020a4a329c4d701c601648cd453b84ee331413c8ccd23021ef43eb87bf1012332c19e82e106d2337c29d8cc905d6038c02c8cd725b2032229dc277198a0ab417a80a9079d0a4e07180590526334c1b48ef119bd0a4e02c80e30ee2332413b8cc519960b6c10c827904a23f0412987bb1dea0a4c3368eff19be19bc66a901d080639bc329853b00824054219453b9c4e39bc27c8517203a184c2018cdf04a2196465f8791198225f429d5101a4c2133c26a84b900b2038c77f8cdf19960b8c13b8cc50432094402a8cd50106336c66b80dd2202334482c82791f82094c3dd87c30f7a207c41c8f0308e6166c7255101998a086412880e308c209e40c48fc1197e094c76c91009ffb187430d8cd31dfe337a7e0ccc50672038c6638055199a0d0465f8fc11ea2062413e8cc10032039c0a884611ffa01fc28b8cd119a6335c01c84bd07ea3e9400a50af81ba335a12cc2e71992020466582ef19be014c16880dd098242ba007c1e900a60d140048f031e121ef40078258801300240059130a72f037416882ed05d2331c6648f6d198a1dec73482f68f2309643c89102a72b07740ef9393997e0d8c667539185a60bda9b9c74b19b54b1607a92c4a59f311c25d84bd097e33546698cdb0a564c320cac517198633640ca85c90a66336c25f81e10b45461616982ad268d458e7a18c7aa213145c2909184a01707ac0f381e1197e33046618fc11f934d4c63d4f2d90221e34796833906c60d5465f8ccd02ca0512796ce2f1016334c76bc6130881390606a876f10623c8c0bb8cc3069e12fc2de9198990f14cc66d491b897e3cb2150c4c119ad072648d8cc705aa0e9488484d505d2311c3a4874b054241cc66f83bd05521a54731856b190e06c476881c91f9239040738cbf198616e4722851719aa336404184c702c6458a48dc3a52212311c1138d3303961a54155891b111e202c7e58e6321f2164c643491b80be13543b880cb188e0d7c1b28363080e1bfc319867f2596337c03b82d918f6415c76b8f228d07017c3414799999a099c6624683874a442426a8771188e246c66a8e270ae6402c29881b10d061e6248dc4d50ee2246c66c504b8cda0aa248dc0cb00a612ec04187850f66058c2e481fc8e47335c1b5c0dd19950d761398ccc86af20d4418878f259d066e48d85731f920ee476840e983be0b5c43140ad99820e3c0d54075829201bc0cd8cd7015a02dc25e84bb097e13046698cd519b6337c98680e9199501be66b818d0292016c25e84bb0982334c66a8cdf08064c3471380750e4618e4037836a8337066c1ac8cc718f605240aa8339015a12e4623819b06ba0d4c1ab8ccf19ae12f46698f231fe61dbc3098eeb266101d625c84bd097e13046698cdb19be100c22880751c9d0ffe1ff904a9e4301746238f2100ca3314016821f006600ac1ff8cd08d5705ec66c40db81b6332c35588351aaa336292fc363198d1aae780894924be1aac13b8cc48d570fe43de827904e21aac6668cc719be46049b4c74b199d4d0e16a9260a5b3086416a84bd00ae037426c84d319b6335404192d9198607847818f0126854b6604184bd00ae4b6440c8f011db23c0c12981eb03ce0ce465f8fc119814b661fc92d9087e187466e53539996037401880670ede20447a18cdf09b2134c66d8cd52687455c4a4530981c60d3c63d803101ad46160a98cbea2eb33748a9d17519ad00460b482d5068208648ad91850f7e1f0c72d881b0022050a1b4c6a306d24c2465f8ccb268605540c88ccd24c20b6426586210682095c3df87c31cb6206c8a98142a687038c2308cd107ea1aac66b53118cda0a4c664530999ae332c66f80e30312118466883f50d550da6071928b197e06241b4846107ea334296cc3f90986252421f8edb19be1884930c271198d3b6e28b926125163b6c65f528b8a3e336276dc0e303124c440a88f8319820ce417882eb05de332c6678cc9198e335c06e821d1db5498626c925fa2ae336a06bc0d700cd493e16b8ccea2eb336428dc0e300b2493c006801307f2335492f917509a6146c30e8cc705de032228dc0e300b212f422085170a3e146c65f8cdb03124c447c18e4f19820bbc6658ccf03ca331c06e911aa49f493c92fccdf230e332a927c0e3097a45d421f843d0c3a147c28d8cc7197e336c17784d91f0545d6071805910323b648ba8f01106a12f426c8cdb0b7a332c8ccc0dd09c145d606482d105d60bbc6648cc7043a187412a46ab86d21aaa2b6c2eb09a6)) (q (ReplayFast.packedGroup 6 0x3d40558c470f0a115466d8cd7097a12ec6698cd50a663eac986445b8cfa1d1437f4455897e335a1d8c72307610f2e336836719910ec666f80f3198207940a58cc700aa01fc05583cb0eaa1e14781885d1e020ec428b845519a618848bf844288ab145c0798cc103ca14cc66d8cd912c6335a1d8c0f3198201fc05581e50296331c02a87550f12208c3c3885f004e1d9466d83b10c42186c6698cdd261a115466a845b19ae156c2398cd0876302ac846866d07611d960a58cc701e6330403f81e50eaa009c7c88cd30c421d948bc8ccc8ecb052c663862100aa03cc660807f015607947818f0b1e021d940a88155031a1fdc63d47658296331c31080f3198201fc05581e50ec91d5607a80f3099a132c2638cdb19a63354738930c87971c6c1e543b181e633040f283c70296331c07a80ab004a0ec21e5c61319be03cc66081e5078e052c66380f701ea02ac0128c470dfe17bc1d8c36719920a8483243678552445c151414b8e46052c669805701e633041d88363199e079407a80f7188e0d9c37f833900fe02ac3aa8cdf19ae12f43c387c103ca02ac0128eed079633241c7867f1a991d5666b86338072458a0a5c3b106c603d407b8c4706ce1bfc0a580270c6608f422c84d50ea90ec607b80f5004a311c13283b119a621d6319863b0dfd0ec662380f701ea0094132863119be03cc66080ab076231ec7a18cd6902711e41c7904a8763337c265805700fe00446618ccb03b603643c387db0c9d02ae16883b111da337c012887501561ac41324147a516051a28dc15704da31ea055c317067223b466f83b110ea02d405580e7188e332c16982d71992333c33f836306ca0d5437f8cbf199a03ec660881318f600441388cc319ba055c28d481382ca0b8c09f4637804e009444786390cfa0c5c793823c87630ec44768cde8a63204c0a343b190ea0b4407380250762135c26c84d319a6336c66a863704ca0ce42988cbf0a422424409ce5d129114c6012887505a218dc1328c4701e603dc1b38363199e4c1c29846378d9a0ec6168802507620aa466482d319950ec6168801f10ea009c00c8025188e490c1d8863104ca0f749278cca8c6318c431b43b1804e007c00c9243071e21d416880e7004a03dc28080fb197e124c6608cd510ee184c31c8cd30762204c9b943b1a22e39fc1d8487784ca0f7488c920690eb21d466346cf89a619f483646c799b205ec0bb8ccd0cf70f94661459f8b7a12fc41c91988a3b014402f85bd097e0dac6238f0310c63c2c4189301114e17fc0aa9057092a100c2678e450ab2167c28b84590a3a054431380190a024b1a28ec0510b7a0dac781859f1e1614749808cbf02aa053a326c1e1123518a6029805524be32fa298c2dd1991138e26082e51e0507d61b5806b1aaa334a035c03f113e336a01fccd10b9200fc22f862918f6337c0198177191d00fe20184cf00be17241b5846d2332138c260849519be1f1c8758e4500d619b4340867b1f0e15bc6628cc9007e08f43638922807f00fc02f8c470a620c5497f8e550dfe223c188824f198e0aac10e81f48c5317240f7836b09ae017c22f86291f1e31ec668817726021dd43d986cf03f917fe1b58cd51b02392a035c05f0bfe117c0f7806a8bff07bc02f85ff00d71b3c03545ff99ba08c402f845d19a217fc3268ccf00ee393a326c5c906d6238c3eb87d90fba21dc3d988390c9a453c2718613197e4e2c6c0406b98f605dc035492380ee032243cc61d04f23372419c0bf09a21b4434084090e8a41cc15182a9076e0b3a40fc081262d1a0e3de8f38880b1a0c43c8cdd19964d0c0088cc301b2100c66a808307f633442028027188e335c2578d81097633642e484db124620cc418881f10c611cc0ee81db0ab232fc6608f6f0a66054c82481b090f31a0c20183fb19a212bc6c08cd70c9200446618cd90b922e3c35385d88d0713540088cc32596114428b853319b232fc3418cc70c72337c4768cd7098221e2476c2d9199521e60ee805306d617241ab84e08d0721e466b801119861a0c43ac2d519951a0e965861309aa114428b8533197e077443a8ccf06d641948378cc90d06330243cccd70022330c26a84510a6632fc0ee85172596184c2608cdf26d221d61a29183266120160088cc302c633623fbc065000e10fa3f9c27902ad1efe13c8ccc85c73b7c791420185c608023dbd07305511e4e1548493071e3e023c8d05718f51cb62ea86a78e7a1b6a329c17919b1193e16c82fa8a77035416b934707960aac1568cc9071e072a28dce590f261fdc1bf8cd8881709ac6624369897e25d2074c0d901d21f4c47142e18a421102165c51d19b10a4e02f80c90ee20bb46648cc71996020410e8ffd01aa1a9c88d423d89ae11620c8c45f19b900e61388ccb230e3372008c03919a600448ba403981c6004401c81910db20bbc476419180721e446678cbf03d2064466f82e504da08f466687f3067e201211ec0390f22333c0088cdd04da333419f8cd902d20dfa0c8c03901c6016417782ca81bb09b4666403999b2335c14981910022337407180590a36334c26b8653199203240c88cc7002233741788ccf1996037401c8273199a0cf444e8e691da500e610e82db19a233142ff8039055a0bdc3db823c85270644663801119ba102c66b851b19a6194c6648293199506460088cdd05c2) (ReplayFast.packedGroup 6 0x3d465f80e7027d068607a8cbf01ce07a409fc13f032320143c8418b803e032407a8cbf01ce009c62381eb03ba078c66d8cc3198200447e980f918f621d422c851720ae4dfc791414b84ca116419c8517220503d605580e7004e311c07980f501ee330403f814b03ee062c66f82f105d60bbc6658ccf1992331c857839100aa08040c88cd30eca336c3678cd5129a131477341918296062c66f82ef198e06441758cc9043a02ac66582550c3a33741788ccf1da60cf466680f319820e448578275052233120c8c14b0316337c1778cc700aa03cc66082f1199e0bac6648391043a332c85781f7018e01fc05580e7004e1eec3de8ef50f3a3c0c14a81a1098619b40c842018296062c66f82ef198e0bac664821d199642bc1788ccf018e03cc66080f701ea02ac62386131f56334c43b87a104a9062e0c58cca832315642498cd48317062c663819118f601440798cc1029642bc0fb807f0156097c3aa87870fb611820c8c0f31982052c0c58cc705da333c1738cc9072242bc14882691989062e85781f70296031c0798cc100fe02ac013818b19b613341008c7b0542334c15d86130c36064422942bba15e44f48328cc519920ba4667917906b90a868578621227a40fc662420183ee01540798cc100fe02ac7818f010f0e3b641008cd30c42444c4578013000a0ce42218ecb0a2e05540a8420183ee03cc660807f0156052c063877f12ea0804309803319ba3e3c668418b8542015485781f7029603cc660807f01ee03d405580270f0e1f6c76c818b199e0aec63d801111c6330a15dc1f700aa03cc660807f01563c0c0a580c7004e0aec8228cd2857714cc22c86130efd062e85780c7017e0ba41d08cc919ba087486d911318f6062c66941f78296031c05f80f3198203dc07a80ab004e007c05480b703ce076c0f28cdb1986333c727801105da337c63d8cc703164cac669418b988e0a4c2998cdd0c5611620a5c0f3198203dc07a8027003e311c0a58cc703ee0324065834b19be0ec466a843719a6332c15d81e719b614cc22c818b0c56337215dc01f03ee03242398cc3069e0d2c66f8ccb0982032c1b38ccf0296331c0798cc100fe10fc15d44738696337c15080f31982076c21f83b119aa0d2c66f801f03ee0324065814b198e015403f80ab01ce009c01287850f0e3bbc42f90650d5e33243368792887f10dc66983b119aa0d2c66f81f70296331c0798cc100fe03d405580270c26186c986845319ba39c47c7845f19b2336c6688cd70a3a31ea21bc34b19be007c0fb80c90196052c66380f3198202ac31084cb086d0ec61a58cdf003e07dc06480cb0296331c0798cc10156131c1d88cd30c4210de21b8cc303b64aba21bc0cb07ef00449958c7a87630d2c66f84c7003e07dc06480cb06ce333c0a58cc701ee03d40558027188e0ec422c86130e361bfc2f7862719ba1ab444487bd04aa15a466543b18696337c263801f03ee0324065814b198e01540798cc100fe03d405585171ce2336c0f3855b0f0a21742d2434b803e07dc06480cb06ce333c0a58cc700aa03cc66080f701ea02ac0138c470e8e1d2c37f8cdb03ce0d2c66a906b0fa60bec665434b8cfa248a0fbc14b198e1c8c0fb8cc9043a12e41b38ccf00aa03cc660807f01ee04d405580e70762334c26a84cf09ae336c2bf8cd519be079c2ad8fdd0cde1e1c3c488b1086e1dbc3cf8ed91046186c76983f719ba19043308aff069630921d8ccd70296331c39181f7199212e402a80f3198201fc05583b119be13642698cdb19aa079c2ad878510ba16821d8c21d097203cc66080ab222618843e190651036079c21f8cdb07f2134466a41f78972052c66380f3198202ac1d881e703b6336c66184d909aa004466f8cd303ee31ea1d8c4b90296331c02a80f3198201fc05587850f0e3c0c3c48eef1db23c0441183b119be11cc2678cd30c423dc421fc4b9087d11ce0798cc100fe02ac25c814b198e01543c28eef0f12208c1d88cdf1e063c041b38ccf01ce009466a843705520e3c4a68cdb09aa334c31083f9087d10de66a8cdf097201fc05580550f12208c7818f0b0f0e217c336843707ee156c66d84d519a6188435443f78972009c00c847908ea0fe41fb849519a63344218845d18f60f2e3638f22876312e4073802509ae13642698cd319b633542ad894d07f2204a1b3c14b198e01540798cc100fe03d405580e7004a0f1c0f283b10e4611cc77783670972135c26c84d30f12334c66d8cd51046156c4a683f907220f2c23c436788e63bbc1d8872301e633041e3814b198e03dc07a8025188e19fc3098fab19a621dc1b38cc890ef079405580e7004e08741c890650ef6068426187bb0ab2335477a84930cda0a521b3c6c306cd19fe01383b111da1c8c0798cc1015607940a58cc701ea03dc43b847310120f1c012867f06ce33241c883cc8cff0154623866d0e8a1bfc33f88a691db0ec439180f3198201fc05581e50296331c02a802701ea03dc43b8789104611cc77783c701ce00946238cdb11da33542ad894d072233241b3867f0cda1bfc23c83f919a614dc11e48ed998223b4491c493091a16142bc48ed80aa19b434088a79946332243bcc4710ee336c26484c519a63354367c23d0d9e3caa43bc7650fef301466947658a6608f2239c3b10e4603cc66081e50296331c02a807f01ee))) (q (q (ReplayFast.packedGroup 6 0x337c0a08cdb002231ec07a8cbf0156014c0a1800f0e46051c0e4878281fb00246698039198e1884391814301ea32fc05580dd03ba0fdc661400f828600e4663800919a603d465f80ab0e4603f466f8621001e333c665939719ad03f60a18039198e03d465f80ab01ce0bc41758ccf199207a41a28f2e8073050466d803905ce33241778cdf010202ac66590af01ea32fc02982ed199e07a43c4882304d2218c3d787870f823c0c3c780c701ce03f46618295102a224428d429583d2145c2dc85bb03fa04ec1e7426980d633040048cd30ab215cc44d8cd481fb03d465f800919a64a2c0088c7b0072332c85780f5197e0bb466781e905ce332404080ab01f900e60a08cdb00d6330407d80f901ea32fc05580e7004a311c39181430072337c318814704ca0ce478481c983d24da201cccd7007231ec00481919e86334a0a1c00919a603d49458cbe8073002401c8cd2828301ac66085970286064419c80250282331c1768265188e03ec07c863121c5050e66781430323002466980e701ea32fc4848795103607ac29080ab199610f4857800d1e11050e0a08cc701ea32fc0f5800919a614840558339067e332c66690af04da099c63d8cc50062019c3bc814312ea206c3098cfa82830504665414780d6330401380250102020c664814719a9050607a8cbf03d6002466985210156039c857814118f6004466182c319ba072466f81910fe620520c8c0250102020c6648cd503221a046a641c9a15e03d465f81eb0012334c29080ab0c4203720c8c06b1982002466980f5197e039c1c783a5199e0d1448488071fa1050685780f5197e07ac0048cd30a4201ac66080ab004e009406e862119be0504040808319923354175814789a61a0415481a90925050607a8cbf015607ac0048cd30a4203f60739057102903767ef9271088501ae66590af01ea32fc0f180ab00fe014c0a0878910c201ac66380fd068233341a28ccf01ba337c3a58cdb0012334c07a8cbf0a42078c2d183e51986170c66b414181ea32fc0358cc701fa0d1466780dd19be002466984c926e503f60048cd3180a332c85780fc81bb1c8c0048cd3099601ac663862101ea32fc0f1807f00a602ac3c387891db2206c06e8ccb0542444c63d8013000a110c09d8eca81bb002466984cb01ea32fc0f180ab00fe01ac6638621115d01ae391814101ea32fc0f1807f0012334c055814719be01ac1768ccf01fa0cfc666826f04da337463d86190ec101ae03f80f5197e078c055806b0282002466980e7004a03720a3c07f01ea32fc0f180ab00d605040048cd301ce009417780dd84ca0ce406e414180121fda035ccd700d61c8c30980f5197e078c03f800919a6014c05584bd0c661e2466f881b05c24dca07ec00919a603d465f807f03c6039c05580dda5163c22035cccf0012334c60280f500121c8c3098cbf03c601fc66980530156039c3c28e5b028e03d465f81e300fe002466980ab067e3334136876118f5002607a8cbf00a603f4623806b0012331c06e8cc103c602ac03f863919be097c31d8613003e1d3435684d5111a0324065878881bb03e407d88748013002407a8cbf068a0d0406e8ccf199a077433d40dd9996037463d80fd00d6184c05590af0a061dfa06ec00901ea32fc06e80f5197e004466181dd01fa01ac004833900a602ac0a08cd706d60644663863904da09a40ab8cc51996101440f89591991064603580fd01ea32fc0088cc303ba335c1b586130012311c1a08ccd04e609e46658cc519ba44f41d0807f19be330431a862f1d59050607a8cbf0022330c0ee80fd00d6007c225845f00ee335c66e80c906d60bc41768cdf19960e8466340dd999e0d1419f80dd198d04fe66b84bf19b503f625c800901ea32fc66b84bb098212fc66a8cdf19b603f4663834526d101ae66b80f5197e064466d806b18f6415c09f81e903c6333c6608ccb03920504664429180660dac6d084dd19aa125487c414198f60dac79187770fb64d2a09fc027027e116407a806b18f6415c1b58517197e039c171814080d7009c09f845919b2114c28b80f5197e039c008845d100a330c66881dd0b9205043ca8839199601ac2ff419186d6009c09f84590a2e03d465f8053015607ac25f819118f600444028cc306ae227a0c8c027027e116428b80f5197e02ac07381910282205472d80010a31064607a9056828702ac4058cc9010225d209fc0f5197e02ac07384b909aa133c66d8cd519ae07ac041836b027e20540c88cbe827f03d465f84d50596336a004c0f5197e02ac0738009097213542678cdb19aa335c0f5808306d60b2c784400999ae04fc07a8cbf0012336c66c81f718f6050c66541f7802210140b18cc28287009c09f845101ea050c72d90570eea0802004c36b004e04fc229861308a213f428b80f5197e02ac0738c4703d612fc784807f0012330466380f910e904fe07a813f1cb61dd40fb8c7b1996415c100d0af1e4503f607a8025188e130425f8cdf19b6223c31b831712fa102407e41f7827e1e5441c801108ba330c66b8cd119b217242ff81f51995062e0c5806683433f340c5c00504a504fe07a8cbf0342333c09f80b703ba078c6618cc1002203e407d8c7b0316331c0fb814381ea32fc073851720ae050a0fbc0ab004e311c22c86131f56095c76e8cde831702a4176818a827f) (ReplayFast.packedGroup 6 0xcf40564003801a31ec00182ef19be335c0078190802300340628c7a801f000c1738cc905a2031c665800d18f6003c4b48cd1006601ba007c0110006332c1738cc9215e003463d8cdd0166097c662901d001d004600182ef19be332c66b84c105ce332404082ed199e0b4402e90af001a31ec00480b3198a087c06d8cd30022336c05b8613089a098c0a98cbf03d20962008c00d18f6014400481ed06d2218c01688310021036e0069162818b031406b40b38062019c3bb87db2721003e10f8ccb001a31ec00182e719920bbc66f80c700ba002466a866f001e3f3c668804d00560fec2008cd30d1a186412f8bca80df42bc0068c7b04d6019c6628777055a3bca001ccd700ba332c857800d18f601440378cdd019212e4059865919a6461c66f814b09b2134c1328cdb19aa0ce40a38083000632fc1b19303199d000e29085311292000c40d877901ad02ce0068c7b19ba332c857800901b6334c31c84d5099e113c66f8cdb19aa098412e81530166051206dc613001a31ec66590af230e337c26986c519aa3cf440c87db26960bf466482ab1cfd01be0378cd3199609ac662800d18f600c406b87770fb642bc9c88cc900ba003463d9353129501be66590af001a31ec316826b016e331466d8031097e01ba059c1eb197d02b68878ccc80df336402ac5bd1ef2035a01fcc87197d004601583fb0806334465c8cd4801b332c66b803f198e09b4008800d00833be41f8403f801a33740088cc300120b5401f8cbf031a010466980550fba20e48cc889f19b614cc0a9806f029d015685782fa80830b5425e861d233220d478087bd1ee500fe16a90af001a33740088cc303ba00fc66984bd265900fe0c68cd90082004466181dd05aa015485780591236336c0fb807708ba02b426084bb19be3354727803f199e4c7441b40ad85aa015472340418022330c0ee82d500aa42bc04180b30016335420184cf19b2058c8cc883506ae1ef428b8f6504a900360068cbf19ae0dac138827704f2332c6638cc5199a4d0c1a0868322b5003666b80410022330c0048c47001a07840ef81db19b6333c66085330a6a334c06d8cd509a245342b9848b03620e8c87e40418022330c004814f0082334c66b80db19aa003466181e103b6336c66084d1033615cc2dc404182aa0044661845f080a336c0f08cd7001b332c0c693430022330c1b58009001a334c22f8279199a01040aa840503fa336c3d784bf015a389c0a98cd520d618a41f740ad8022330c0aa81fd0f5e216c22f840519b6145c2d1404199860dac004814f0a66336466d85d702f212fc46488c51dc900363df80111986036c66a80ad19a20ff402084bd00ae06349a1805906d60024623818b001a17044318cdf0f5e20c426981fd09b6055424a814f1eba43ac18a848a831b004466185c919b1062e0088cc301b6335400480ad19a2016402091bb042e12f49a1818b1e021ef421e851702a60ce41388253198d062e1b587b10ca607f2056c3f50022330c25e934306d633642e480ad199a05e47a781fc815b015c0088cc3001206340a78f5d1e22145c19c8ccf087a205c78087b310123c0c0fd8fd100fe06cc056415799a6331c0c58cc50432055c66f91130f7a1f5c4bb418b85aa015c1b584b900123db466f84d309b2335466d808307f2078c957878710c63c0c30e8ed90ede3c0466e843d22120ce40c58e6a83c700240f081eb198632fc008915718f6252440c881b1db21de4791818b02aa3e5a0abd2d91f91052e66f84d919b6015c1b584b9043e089c6628cc905a6207c805814783d607b49c9414580a2020c16c84b91d9a25d482c802d07f6395a05bccd909aa01740288c471996051c22c85170a6614ac65f905704021dbc3bc8f0b0f1a20e40ab826502960ce46608145016e032401c8cdd052225a4668415786d60bb417382ef199e332466f81e90102138a0a3c3fb19a200cc2018da119a900e60a380091996055c666803902aa3d1482b403984ce33143bb87db0012078c66781f5197e0d64443803903be330a0fac76f03c6333c1338cc50eee1f6c3c680c1188e07a401c833906b60d440a285170a3e43da01cc0cb017e00e4132880b259e33241a782f91985078e1338cc501960d5440581c9a30a33220abc1470eea1fd43248061017e0dcc0bd8ce506720dfa0a3c0cb028233141338ccd02f63c8a0a1ccdd04d633140a0876f102233741358cc502821ddc3ed80cb028603f4667889d1995050e66e826b198a05043bc88390ede1f1466b84bd129210f466a83f31996331406580c1188e138426e85bd092a336c24688332621050601880cb00cd03f600485170a3e32fc1b1815281f70b5485780091e161ef479181a102aa3e5c82b40f5a15e1382073ccd1006601846d08cd501ce11b480e40e78ef220e416a90af099e40749868f8f19a207d42cf8cc319b614cc65f80dd199e039c3be842281cf02dc0f182911981037665f81e91e7d02ae2f4860e80d70fec79d403980a2202c8b98cc9198a020416e80311d95003e02e894b19921dbc40e80c905de337c2638c888013311c013800919a601ac66080f901f6003c25c84cb0992130c66f8cdb19aa15cc22d8492801f335c00780fd19be051c39181430072331c0048cd301ea32fc05580e70282330c0ee8c8301ba205463d887902ad05060048cd301fa)) (q (ReplayFast.packedGroup 6 0xdb20a4c69b0db5051e35b8f7a828b104c3004141877633b40248d3881eb1c3c07a81411f662d220a1c2850725050607a870d0e1e1c2445c874f07b22cfa09fc3c503a503d635c80f481fb0eec07dc38107d103d6386870b0e1e2d3460e8c0901cf16bc86e40dd804e007409440c5a2d603142aa855717cd036e9b893768013002468f8d03055a345a029c05300ae3502062d16b182645ac2a98bee817302e450489f50a8a27fa05cc0b9257e27ba05cc55113d902de3819016816b0efc1d981aa815b3e6410780c880eb0b6c8324067860608d49b1828b232206e419540558212449c285403f8e0e4be201cc41f1a8d00ce2a3906680631034118905c805b499c0c940138d2a0a6c3454011890a3e2a007c69f048e469a006d16d02d205ec0b9400b877e0fb2004c0091c060ac46f9400985660abc6f74007877634e2002c6f10e85000e253907680030034003800519960b5c66782d319920b6466f82d5198e02e405a800d18f6002466980010ede3cb407e8cd88003000c0068c7b1996001416a8cc7000232fc0658f23261205943cc4009800a0b5c66782d319920b6466f82d5198e02e405a8001197e000c06580c1001a31ec0048c470c7238bc1aa835f06ca33347f981650a2e3c84796876e800f039400140058002003463d90570006032c665877301590006002800119a614cc66d8cd9001a31ec665800b198e000c06580fb106a335c25f85bd09c1000666c80050a2e00043b788111996002c66382d5001a31ec00180cb2656337c775800919ae039425e843d000e004c1298339029a333419e8ccf0e96015466d4001801a31ec00180cb001200047ae81551e4500060068c7b1996002c66380050a2e000c06580bd0012311c19c87250002336c2968cd90282019c7918cc5006601d472a83ff19a1000616a800d18f6000c264800103c2330c1a780d70342001c7d287c28003000c065800d18f601440008cd68017001400180cb001a31ec004800b1eba1c941ac8361199a003c3b786ab1e4100063c1800101ad003e0078cd3001a31ec665800b0006004466e802d00723362016c00904c23d72008c6491cca00247ae8359199a0d8c667826b198a33640068c7b00620ce4001817b028614ec66f939500220d3c661400f801a31ec665800900163d741ac8ccd06c6333c1b080050e4a0ce400180cb188e14bc2998cd910ea336c0bd81471e421dbc01c8e6519ba14ec205400b9996001400180bf001a31ec62381490016334c29785370a6633647608cdb04ca223c3098cdf099a0b648ae8e408017055400180cb001a31ec005876f1e45002e001800d0012002c44380e480172044002814902aa145c0058cdb001a31ec6658003019602fc007861319ca09ac40581c91989003e26488110881002e0028517000602fc0068009188e14b429a8faf1d820d3c13284bd1dad00160068009029e000c10680e48007003463d800f19a6335c00184d509ae336c66f800519b216f47ab40058016003c669800309aa336c0f68ccf001a1b1c63d4003801a31ec0029057001e334c0068c7b1996000c663800b000a32fc0f48ccf005a017c0f58cdb1c9e337c1498cdd0ee2332416a90af015a1dbc3bb8eeb0fb6258417b8ccd04ea3312002c03f19ae003c6698ccb0006331c16a800d18f600240a9814f06720554056876f1dd6094c12b80050c264c347b38cd51b423342056c00d18f60804665403f801e334c02f800d18f6332c0018cc7215e00fc6678771199202b4309877b1dd61dbc1e540ad807e333c0058cd7005a003c669805f001a31ec6658003198e42bc0568cbf03d6336c7278cd920ae337c1498f2319ba3e3c07340ad99ae00b40078cd30006331c665800d18f614cc66c8cdb0b7a03ec41a80f4807f002c0078cd303d207b401f400b99ae00b40078cd300be332c0018cc705aa003463d90af0012031466480b719a200cc05689750a061dbc041800b0c263bac42d8cd5261a094c26783390ee2333c19e8345199a32fc7ae814d032902de0628cc9005a003c669805f1996000c66382d5001a31ec8578051016e3c0c0418cd5099e03241758cdf01b6184c28140db801e334c0418cd5099e000c6638f8f0ace186c66e40c5805a332c0018cc705aa003463d90af00a2020478180b7801a31ec665800301f6331a056c03301ad01d60068c7b001205540bd8f5d06a63332016ccd708aa336c6658003198e0b54857800d18f600b406e8ccf001e334c02f84c11c9e337a016c00f19a6002403a802d029d01d60078cd3001201d40a9802d8a6604fa007ccd70872332c0018cc705aa003463d90af195a055c25e8cdf0eba187466e800f19920bac064805b197e00b40568669117502b602888631e0625d43c1876f0f7a0014791813b04a500b60f480ad199d003e0018cc7001a31ec6658cad19be10e40ab800f199e0bc401680ad1f0632fa056c1eb26e501be2b581ac805b000c663821d010212f40068c7b19960b5485780510012218c78187830ede1ef428b8f2304a6055409d802c801f000c663821d010212f40068c7b19960b5485780510012003c4318f030f061dbc3de85171e46094c0aa8345005b053c65f400f897a003463d8ccb0006331c16a90af001207a465f800f04a61f0c775876f1f9a3c8c0038155029e145c7d2400f83d232fc0018cc70672) (ReplayFast.packedGroup 6 0x24b4386819911de016402d88c30a9e183c02f89290b1201741b481290d361a3c34b820b11ba24e44988157046a479c0ce92d11225017e6d39129120a4494489405d817a017c02e801f002e1c1417b88d10c4e0ef405a83b307ce0f8c04e8913036e351476283fb0c3a24d2313c70505ee234405e801705a2053434d8925013e14cc46e42f7817a005c17b460f817a005c07f8107020624a4468870505ef0efc92691510c1d016e1c580598c863aac2ff85bd125a1d5c01a9123120a016c02c41999d5617fc32185bd125a1d5c01a805b0c4e24141c3805980b20bdc461405980b601640cc46278702448a307c14d014116f675585ff0eae16f401a4199842206622ffc643127917562c1901082cf2554680816703c5174e25e843c8b930f1416445c3878a026c35082ce807f1a6c01f45c18bc2062a2dec5af20a916a607f85148b4b19a48ff45a3853e0eba2d0c04b24f1001634a80051ccd167e432886f0ff21f443f480668ae313cc715451f8b6a231a090c1210712147c02c805b032d147e09088df0dfa143c39e83890dae1afc28f456f88de38920c9d043032515a61828303157d156e34e84290b1e457a18bc71d062e14fa29dcf6925d23eda29bcc2905162df229acd33059102ee26080ba8a07140c54c453381160002150c2a10212102a298c56f09a24b32297c3b7075114b671485128173031405c4447888e18f2280c5010a590816102858d027d14b627f802a83d7339c0f58ce9093a36c2295c01309a63fc21a1c4d30685147e3a08f4907e20834778451d9d7a1cba28dc7051ec514661ea851787660ea2285c0c3039d140e2a88a9089c7016401e935a86c70d8c12f44e1951a268c53d8a7102d22842157c0011ad20abc6b844dd89ba13844e68547138913862a48555168d13764e18b390a9e2cf226dcc6d000105ae5408a7906ea26aa069c5ab0ba1019601780d302d6019226bc517248e2f0c2a689e8899f08d40fa44cb87b203ea262c41323620512261d247176112fe259916f095912e608484e70826486a23cc0dd0ae911d60ce8e8288e72b3c37c8ffe88c3424c759445383e6154c3d342958ffa200441f87ab10ae3acc14a85bf24c90fee6f88f1a862f1c741fd831708a5117e2388dd288b7192485044598caa428222acc8b02ce34f2227d2fb1d220a5217ac5af23f907f60cf84e913160e5206cc0d905ea4ca40fe444b89e240aa221cebf17e911068938eb2887f20ec1e38896886f10dc9b7810502062bca21bc9f5134204244de417582ea3a540d5442389f216cc814871d1f75108669b85128817424c195440989f240a40ba9176862f16dc829411f835615f2089c113023e00aa148c5ef052103ce18b80f2880b1a5c8f54403890216a21cdc3b7073510061df922e87ff16046ea43f98d1e1ad21fbc3bf25c50dbe2c0836e87eb1a647d143d787064d621e7c5ef14ed0f2e34788f687631a6c8b843a38b1643c20e7c5830ce905ce0e7817287431c749c143918d1e1f521bfc5890a290db61ef92f286d70f6c9414369a296451213cc2791c990d9e1d98e9686cb161c8e543618ae64a321afc0491d710d76094812d009640820e6c3a5017e06c468e80ed1b2101be07681cd00dd0b562ee864b0a8e0b521adc5b30b06463c3e3867486b31a6c7d34357878e3ac21aac6fd0dea48cc2b885c486a70efc1a8c20707e10d3e35c8fb286833aac1a0434b9dd23f521a0c1b519e62c1a19fc5b51f290b5616a8e7a867b11b47b3846a862b06742be42fd9d8209fa17dc3051d6107de33181f685f31a8449b42f78a9e46da173cf8d1de222e20dac1b515c10b8e2168d7a836b06d4170cdc31e810b6e2c485d285a31c1481642cb8b1617520dac2d10dae0b6c7558b1105a2165c2c4858d0b1616042e78af1144a2b9c57f84e90b5e2bdc2a391e50596228c41e88511cf631f471181b50ac10b6e47d92ef0bb10b56843884085a70ff489b42d185a21cf42ec42d18b5e2bdc34c85b10b56123c573869b11f64bc4108821304161cc44dd8f690192028c5888fb307ae36cc56242cb91f616bc2d88af70e1a1cbc1b982c30dae4bdc978832885871d2c7b4821307dd0aee34f83bd23690a86084850a852b04240de42938c0642e413442918d863f2c3468695039509e613c854f0aaa2e6213cc9db0a8e27720f1c1e319c2338a075c53f01d649a2135c13b069905a609d816884d30c0c19542638d2e1832130c27b04bf0bb4132425d88e2263c33841938076064a12cc7571521061e27890070a1a012c218802708020fec29f81871eba3ed449940ab8d2202aa12bc3051129095611a88670fc234643014253881a03fc4b5421d8a8a419a10bc0dd0bf23a3400d8128841f177438886e884030c0c8aa41fb8e3616c4366874c83ef108499c41f58c96352a0f6c05f249107ae6738da883c702146708d8f056636620f0c40708a104ae00d80250255077656e8ad308262b520eac0e1014507260848dbe808f011c7ba41a1896e161424984ae83371acc7d94195871233aa021c1d50086074a0c8c049008a075a0c6c0f120d1062e3399089072505ee1de869b268105e607681ac82e70384021809e82d3040c1ba817f252242d20b2c6b31f6d058e349913e82af1a6c6b54153a67e1d0a07ac75701ea1cba0a6c6991c65052e359874e81e70f448e280f30706))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9230bcdf70c4d174e5b58b6716e22a0c2e98a390bae2b2438383bb029a183a2ebc23502123acc420884510d61fa4195832d0dca477a2e9cdf70c1d097600a825d173e10fc5d18ba50bae0ef434c920902921a8c35c86491742326c38581b7115218d458f425d802a175c17485d304ba2eec52184c9176a10fc5dc8bbb077a1a642c5920902924014351864915b2326c08481b70fca376459145d7802e0ef421e8d2d1ac60e849bd853a84bb0974526819f0bae2b8c0848eb3088220ec1b987f91f8e0f1c78c45d7877a1c1c30b814d13d2114c5e1425d8bae0ef431686390c66067c3ab8adb021211041b9825c8baf175c21e85308c7318b427483bd099610fc31986170eae2c945e089e1060a1c3c2ef90c118f1185e1c486168c671d5c522462d89d20ef434c858b087e48240a490050d461ae432481b723ea18943168109088218be1bd8377137d18b656f8ab9068226bc385930f06f24892312ca4b143245f451545d79792175c3134617802e1a6446a91328baf2f2427486990b1610fc9049005178e1ae456e918b178a0c0c7048eb28ba700545b38b710ba610f48a045d389d22dc43078b7116d60ef434c858b087e40145b78ac90bbe06dc2fe8b128a6337045de44c98eae2eca174cc610dd6170c8698221087e0aa61548d4d05d21d3a0ebc3c501364a3c0eb846f245513168c890011fcd118663c8105204d10fe34c8fe8887b005c2c586990bb23e7c13c92ed0dad10564d189af132e131408483cf88c209a21b8c10706ea110212ecadb271e3acc21f83e88433389c32341b787b23c5a0d1c2e9125e14c499140159d5600520a1cf85036e0f2a00ac015171a2e5c5b08b89172213a410c81430d72439476282911f66165c1e38b95163a177c3878f9b11021ff40d1864926164b5c54441a38bbe22043fe83710345050e10c84e917222e5c5c985dd0c961c2c0a18b95110222643b381a30ffa210c45086a31f662c7412e874d0e9e165c1e38f9b06e319bc1c9425d8dee1c745c5854718fa1cbc07f837306ee400c5694219860a0c0c58e8ad3040b0eec26541a391021d9c43f8865253242ac142828b04623cdc5444143972e2e4c3858b910bba13a4359868f03362c7418288810ffa050c2cb90e91f3628f423783bf0d0a1bb492a8757171d050e0cd8b1d060a1acc3e4874d078e1bcc0a183ca802b068c861801481cf0c143878880802b005c102801517362eec4e48bb705aa1d5c5d38bb3074214ec2d782130bad0056102801f01ce2e8c5d28ba10c961c2c00a8fb3163e0c1431c85df08e22204449887f10d619dc84e9037050a2a2c046c2311e6d005600b8ba30bbe11c4493892b0d461afc319923b091e103c20a887f110621a4439882d206e188c312821904ba13ac2778015103610f42e984c9093e394c0cf8a3f011a0efc70992b484bb18bc63940e789d2039c5e78bcd0bbe097432483710d46185c7d9930b165a2a641828d0b21390dc62ef847118e648ec2cb887f21ba2cb41828713110109762ef84e90826425c31688650e121c7c3b383051659039e274841301ce192c5e585df04ba1a8c7d98b29060a1c3c39490c484bb177c23884e90826097491d819f10fe292441f8da322ca15544f240e789d2104c073863306e218b435185470e3e1c741e78bac81cf104c5e585dd0e160b5474d8757175e0c145e080e7165518e62758b99117218de3ab8b9c8c6b192c397875706f20ddc5ce89db1b1a2b521e7c4130bba1c2c16a8e9b0eae0c1459288b9164108165da8b9f179213a400f8bc708e208145e2871b0d7243947628fb3079e165c1e38b270abe0c143878853114a1fbc44085db0c6a192431f82510e560d2231ac70f0e5e1d5c1b981fd177a1ee4523420588e213a45e485e10e1618d43518fb3079e2c9c1828257112622043b388a310f6214c41d86771c62141c145819d033e03fc5498a47040a192498542058e5e1d5c1bc8bbd040a278a31ac47118e619c42cb887f21ba22041828b268c6711c480d42918cae0a421e7cbc91b82151c5de88b91755068e5b58b6316ce2dc420984e903462dbc238863316da1ae487283cf0b2e3a92319c41305aa192c5b286318e3a18b20d1cb6309d21acc1e7916510763a843ab8b6911722d9416a8b6d21ca068c1c8462f9102165c18290dd163d18b623884130eda1d8c80d43cf96c645042a388b916c90a4648383cf1c8a0a42298c6f5259a14c47c4462b97661d5c5dd46299792189e3ab8bbc8c1f1d5c5b441dd95c62b5456f81dd15ba0b5456b4005876e00122ffc29b242a004a2fbc6fd24b117d62fa83a51d4d17d634984850e961a222decff9104a1be4008c585090a00447b0857a8adb2e9483f8bc889af16042d586f90de615dc33e81fe81a7160406944c5935e08d44f144c3943208d452343e7802e17da1f1cf0b10410da65908ad7148236dc5cc42f7a70e2e920ffc5ab0e9907e61b08684836f17d4683419989ae130a0a9d2330dd61bd41ea87530766465491f81a90b0215dc0a986990ad902f62d9853c816b1a6472440a9874a06ba02fd2c5029d017634c851a80b7407c08640598aaa0414262403583fe02a40fc40178c86005a00fc68f1fd1005e00b8373006a007c891890506f20ddc4618d8d11dd00d601a8757003f3aac49e4017817a007c00b8eab0bfe1d5c01a85bd0c86) (ReplayFast.packedGroup 6 0x540ee86430cde04b469683d5076606dc1f6815103de085407080bf066a007c1b086d902921b6c3a284e106ce1cdc1d382af086e0b543194361802a0f541d983ed03de0fa40db81dd0c8634b43378275076213841b38d0106c20a8c00d8029086612bc695856d0a5a189a19ac1dd002a19bc1ea83b307da085405f8ec51cc2115c07180e103de06dc1f486430f921d4c91f91950186202c19a81491fda09fa19ac151025a34b413a86d107621384151801b004a00a40d6843322c234ac1b4852d0ad904ae095833483bb00541ea83b303ba09e420ac21107d9077600a83b323ea07721b4c42d17562e448c58d81082903ce0a9871f238a03cc0d641dd802a190c33783d51d8a0ecc1f481b707da0dcc0f782130ba61d3c3a986eb0e12173c0a692210db210b40ea84e10c9209d40ee8d2b0ada1cbc45187e1107a09541b488fd13c519be6fb83f987aa10041fc853b874214ea1fcc3d508020fe421d85d30e9d0fe61ea84010ba62d5494086f307f233ba330c75715b514b63ab852c8cb308441f5c38b07d5194e10985d88c8f3ee40d6831b2469191610980c882a716ac0a94643870e4d72088c58d022114b65d492ab13c22c9409d8dac802f005c2964641802e467231ec01725d5140600b850086bf005c1af4113802e044a173c01705cd0b0e00b82c2831b005c0c645f1802e17c2056c0170159051e00b81468a77005c29d463b802e325231cc0172701008e00b80228783005c1e0462b802e22d2314c0172689189600b8d488c2f005c92e45fd802e4ba22ebc01725e1174e00b8f688aff005c8834561802e4a92298c0172551148600b8cae8a07005c95a44b9802e490a243c017090d120e00b877088f7005c7ed445b802e259a229c0171c9d032600b80c88057005c01543e78d660a6c1f344159aea35f42908d3e87cf050c3a642d5821204144d7411d8b563fe2088c0171219019e2d58e831d1615ea00aceab002a0b540338ba5023a18da033c01505aa16141f38423002a0b541f3843f0b0a1a64802811d022210542298bb117862f3c5268ae309ce177c18181090c3e40d41b98841107621143e687f90ece1fa4033871515324d6459644538eae2ea45e08adb09ce1c342ef8303271e226421ec84318f9105600a82d5023a18a21f3c01507ce16cc64690e5203a463a1f3c01505aa161434c83bf0e86007c1749005023a04446968629082a1d5c5e78ae307ce2a6220acbc115222b6c1f3c28b046a31bc96a8c6a85ab005416a8ba501a618da16ac01508a6007c16a84f90e3a16cc87284230e7205d422d857e85ab105400f8453022234b4314843d06720f641028ec503ba0c0c1f3875725562ea416a862c88c31acc9044453802a007c2298c8d08b71f1c8c74453802e005400f8451077e04446968453087a1c7c1ec8fb3067e4ad221ec45b17622f3c21e8b2d09ce177c42183050e2a226222dc75725562ea45e08b252472139c2ef83052189114e31484518b5640ca21ecb97176208745e1441581a600521f3cb9717622f3452687110bba12e21e7c7070786407a17bc19d20510a862ef828b03150976351923a832b404c91241119d5600545b881110c1e04762d590e0822300545b58b7116c2183c5b1841316e216ac2c090e516da0b547cf8b64816b08c41d840159d56005412e80b517362d8c5cf8ba5151618dc00b86990b1637dc8028a3f15aa067c11a811106e60dec1bb89db268a2c7a088c30303ea3c1c8638ba0816b005c12e80150d3202d408e843d1a5a358c298850302220e8415085511b8e2eec0cf853b041a1b5c35186b3032a2f3a150c017087a34b41d08d630d322ecc522853b033e083436b86a30d662f040cac5df2116478c1818cf0823b02d46fb8da31ac504468a08b70816b02d4315845b016a005412e85d302220bdc00a825d0ba6116c05a81110c2e18cc3ab8a910bae2b6a088c4e9040a0f3c5e48a99149a2f0c596819f08a60c144f48111179e177c145908b07321a8c3fe88011102215c384926b0ac1044600b838907761acc24182a1032a0ccc08e81111b2a0f9c11083ca879f08143138633033e13a40fe83050e1e1d5c54883cf1782177c14580e70ffa0e621e7c19f09d20a841e78eb310761fe43b383990bb60a141e543cf81fe0414801838913c10a8637b86fb061e052c74083ca83fb1d5c59240b5802a09742e9845b0d32162c80281fd176a2eec5478a4315b208d40848303054209a420687e7016a1eac4218085038631f40f78ba70b5e0b2a0fec0150d32162c802845b04ba174c0fe82f797922a6457182f7046a0f3a0fec4e9002a1a642c5900504ba174c22d861703fa118420a85fd06ee176c2ee84410212189452486b309061c6c8b381fb08a2191a230c69903360f6486e8461149611ec7628a1105160214524864b2529105653d85d7145507f634c858b200a185c2748a1908c22ae4387841504220b2c2cb81fd21d20f1c2ee8ec515bd105620a8fe50f4d118600b819f0d32162c802819b21ba3ecc23d82c3010a0e1423084148c2f005c56e918b08820dcc1bd837713c64d14593445b9bee18ac00a8df70d320efc12e85d30c8a116c5e18ae31b4627a492b81b71659116e6fb8699077e191430b875715222b6c11a830308b618b4592938503e9116e274870f0bfa0ddc2ee851d08b62efa316cbbf069e)) (q (ReplayFast.packedGroup 6 0x13c40b2874d2646050a09ec13d0029083e9a683bb002a1a6c28d8461009e039c0fe81b5024200fc10782c30d361c1438e853b09e202fc3db824285871d5c5d4420f833e0c1438784eb070a177c3ab8881171e214c71841b5802a013c09ec3610c65039e307804f807e37dc02780e7027a0a1c00a820f05860c1400f81b5060a08d41bb832503ea1f7c3fc83910e361ae476281ff078e4b6c5dc439197962edc9b184f308e906d60da852515b1086634786b30e3617bc10c839085871a04591420f8e0a16247f18681151d04f6143803f1bee013c07380150e0a16247f184b1264204f4107801f0586067c22d84eb15ae2ebc11a837725a1116e0cf830509820f3c1a08bcb06d308d41bb81f48587286452084c3149613ac640420fa6422ae45158b21060608d427584c1165217747bb413d94e228445468a7b060613ac1bb84c1041e2a52073c0150e0a16247f184b107760484102814d203e039c09e845b060a157c1b48ba717160b0c5d74369860a1c142c48fe3040a0eec80f813d09624c84300828b09960c144ef836906f218a45db8ec5078e3ac484283928c530eec325872f11461fec1c983c726bd180625887050b12081499083bb203e05344f38bb9172a153c1bc84f30b563a0c04590e5033a2f2c325872f11461e940df81ef23c5157e5258a430a4b0a2c265c4f30b563a0c0e7819d08de0e648448fe688b716243578b1d16562c8c161c28b09e616ac74181cf033a11bc9078fe6827b12c499089a3151e2a3454b8a7b0a9e0de427985ab1d0643940e7819d152a11bc325872f11461fec43e8395235648ea073c7051fc6081499080e7027a0b0c5208b8b175e067c84e86b708e2139490742c3860a13ac161819f081f13041c283cf8bbe0a2c1e7438593ce2f2c2a783790bba192c8a342c3947a132c5254289851637d209ec6af16422c74595819f09d61ada073ca11151a2a2454b8a7b033e13ac71885df01ce214a027cdf7002a1c142c48fe3007e2a0c51c804f159208d409e8b670b56439486e82db16da2c4c34881f1860207d209ecac9002a12c45b287050b123f8c01f855909d607c439f813d08b60a1e86e8fb307060b0a09eca83046a1acc0cd8b1306020ddc09e81f50bb61aac5b641f19fc6407c1c2845a809f005438285891fc62a0c2588b650e1a244448a83bb024208140a6901f0d1a273c5898b6116de153c09d808b0bbe013c5b384f30b563a0c87281cf033a2db4237920f0c963f9c91d872f05120a1c35188a311421d4c43387a5104e1fac42383c70c0206fc24f83471d62103c0f8864d1166450a027c13b0a9e1c34488891509d611c40278b6d21ca165c292855e899738b484e445b96ca2a0c5b38ac916de2c4c275823519010e161ec81dd1f650cee382833a807f00fc3134067870a18a201fc03f15ba2dac00a85891bee291c78e806687f70e2c1f74067802a1c142c48fe3152612c45d5870d13c6116c1bd81031e360fec3f287df0c9221ec3fc80670e7e42845e286d51eaa1a8c64c8bc680cf00542588bab0b120c0c382814d203e2e445e3828b26c61b140ce8bb50a3e019a01fc62716d6132c18283bb002a1c142c484b1029a407c01f8bab17222f1c549828b066a291c3628bb509e616ac74190e5039e06745e2846f0bc2483c33b46c588e213ac0cf90ef0ac90cd62c4803f0e0a0eec0a684510416049419a909f03a51b0e2c48c850dea1b0a26ac35900b5078626a81e080b71c142c8805a8d8725c405644c1833e43947628597078e3aa2107c70d06061774325820e86132a4457a8bc0860f195c5f84237a57a073a0f3ceaf0ac9013e27584710bbe1c342a7864b0e5e228c4558867104e214443e88950ed642ac89a849f1c624cec33b923b060e0c2411b840f009e13040f382870f011ade4c7909c879f374437443c38e3a16cc3a8405b8772016a1b0c7050b2204941e183cf007e1d0c086869906c11ad61e382fa8347068c0a1416983e615340b444cb8776132c59346af8776132c51546ad833e49f233fc19d033e19fc5dd46ab8faa1c6c10c46a9870a0fa2348c9cf06f62b22346c9cf06f2132c589468b90ca21c494c4689a6f618f2341d15917911a062c484f3202a3a0c2d58e428cff13cc741467d85163f9a33dc7b7059919d61ea85910416081c33a81c5247e17144ae86f70c821d3a33ad0070a1e1bd45aa4637840e16e432081a712b918d62db80c88b9f0c0c94944998b9e18d424c84971a4118d670b849d1a45173e6928e1d093638622d4c3bf036d0d862c890150a1e145427b84f503620d8229fd2370ea114b65b882af1e0d14860d89324866b0efc926933720ee02fc060833489c316c41ed852088b72f2422bc9e30a9e2eaa216c54f17150da65dd89df0a9e2e9a107c20f1d361fa420685a91e350d862d08430855f0abc57143358b220ed422d90a703a50abe11a8a9881e716448824015802a03cc1c6935c83bb4b9c2e940f3802a0f541d98b4103ba2e9431b81dd174a00541ea8ec517421c2c5cf85dd0cde3b8c0a9864301e62e6413c8b9b15aa2c7c31a84eb23e622820eec01507aa19bc0ee871d02ca496c7db85b3055e0b561ea83b30db6052439b864706cd0abe1d983d5036e14ec1f680e1041a496c2d9871d26ba3edc0b2827507620d9c9698fb9035a14fc013917a83bb00541ea83b31682) (ReplayFast.packedGroup 6 0x157e93a80c28a5b36f415145258c921844306842b0c55147e2149025159d106e20d904e8a273a3494d435f8b5e0d7a148c29113f22fa2267d0d10076029441791ad003a08f2265d0d1007611b2261c4c317d6153c4f944c38aaa151c4fd44c1940615444f844798b021d0a23ac649029111861d983d187a23c5a22dc21507d9114600c80a087f70f641fd40fd846a03f21fdc64907060fea210c8c709a20f3a10bc217264d103e19486d48817175498d88c687f73be41f443cf89e6160c08f80ed0af90e9e32480c904261cb21cac68f21790e4610381d2807b109c236803d0a290e164a28bf6855f049c1574047895a011c2594361a67a143a1afc6a70ba10ce62aa89ae866b0d7c2894315809a498a184c3091362153c57543098a8e15544d942df8ca60322169d0dd09b23eca161c6ad1e350abe08b802a8523153c2a389f084bb0f6435442598e0a482c7a54243878e062a11bc4e70212102c283420f84260fc20fec57f0c2d07e61e380b483af13a495d8f1a837b084498241b5a62606f20d1c3bb26bd052e10883fa82871a6c2e440b58416002a056c59303ad016e23c9274807f1acc34781a30295005675580150e0a00fc05683b307aa48645cb8143153202d402d8a4d011605941b3819d036a2b8c0278b2d1d262d044f4404f87aa0ecc38f90dd009e3eca0dac64301590596359868f02ca052c3e486f70de607e41d54143807e00540569219172e0f541d98bc902f61a6c1ac83d70c86465c7e38bbb08c20b445968ae306e62f3c180847101ce08c416780e11e1e0852073c325219e1f94324887b04ba4c2a056c03f179200545b880e7153206d452680ad0e7e1d041dd8ae3055e0c0c7f48bcf0bbe0a2c2cf86030c921b54351908b2532067c43f8bbb09e64832056c03f036a29340738a99015a2f0c5b88bc9002a01745cb81fd15c60abc1078bcf0336050c596420f8606022c2ef828b056e03cc3e5839910e206740cf8677177611bc848414380ba2dc4347934117760a440a18bcd17621774389859909d643a20fec03f01ce2a640da8a4d172e022c0568bc316e22f2400a8121040a27a40fe8b2d03e62eec0cf884b037e2ec43d4814310f642745e741b5807e039c54c80ad16e22f2400a87050b220efc19d805d203e2e5c5e7836115c60abc0da85a9165906d614580f31ed60f1c7628bcd0b220c141cc819d0e2603f45dd84f30a3e15f4169911081fb0a2c2ef909d08e221fc9508df481e7177c3fe87ff10d21f3443d86052322126c33b40e7807e02b45e18b7117920054382817b0d360ef41ac83d7177601745968b97269a2f342ee80e7232e11845e7847101e62ec438e853b09e202fc070867a81e70c1494e40e796e22eec526934d179a067c1e38395035e1ffc400887b10ae2eec78f8bb10a76032c5cb869b055624ec49f85dd08c22f3c9648471247619dc6e6856305be1a942cd8ece815b00fc5b88bc9002a1c142c484b1050e3f8c5d88b2d15320c140738a4d0cfe03cc1dd8ae3055e02b47628bcd0bba03f45dd84f30b5648343e487fd26c62f3a07ecec5179a1774182871509d643a41e785970f922f3a056cae30e0a16247f183c707b614b41ba89e905b61d2405640f38cfe12c45d885890e0a053480f8b97179e0a2c362839917761ffc2d5887b046d039e01f8b71050e2cb4182801509622ec438a87050b123f8c5e4845101e60efc19a8bbb13d2407c57182af09d60dd45e78f130bbe3cc2027c3a7144500fe01f801524320f54762804f016a039c07e84d50c661d5c5488b8f177e2b6c04585dd0c9608d4301886f26ba1f441b982b703ea0a1417f851881fb190c01f40e7802a00fc0278627016b48641ea83b30e0a16243a18153203e0d9c78a8e2b035a05e4210404f802a00fc32183d51f8e465c1d9869b05a20f5c1ac8ec5009e1d5c1b98b25177e2b6c18081f504620b3c0708cf6809f00541d9869b05a2189a01fc03f009e02d419c819b07b20f5c07e85a90c661d5c5b48a910c5a2b6c5e085dd0c9608d42cf8602816b02d4027803f002a06d4073860f0eae083a10cc46f0629083e5488bb30ad22c9456d8259046a13cc2c18377033a23841078daf0afa21fc10c846f0cfa2f02073c04f016a039c0d980150776017426481fd89e6160c80a9211022e047a0dac01502f61322073c0b5009e00fc00a81b501ce07f430786330e0a16441df901f0eae0c145d98adb09e60ddc184813d881a4442073c17b06b2290a05ac04f007e039c05a833903363ecc35183d7027a08140cf8757152218b456d8bc10bba0c0c845413d8b5218ca05ac0e7009e00fc09e80b50486067c0fe875704b30c145488adb06ee08d410790c71e0d090e0278633007e013c07380b5027a07f46d18abd002a0efc02e87050b22407c3ab8a9117822e3c56d909d14a248b2107ca91177e133c56d40b5827a039c027803f002a1a6c1de83590a3618cc0cf81fd060a118405a934d041e0ddc330420f8d3615649648757077a15645df8bc1171e2b6c0fa847104622d041c58f370152373a05ac69b243a2af4182875713c22efc56d8e9303ea021405a413d809e083c12c81fd003e00541dd805d007e039c090804f027a090c0cf83610ab21c14161871d074214ec278848f017e1edc0d78757171e423c5e04243833e0c1438784eb081d050e35987050e3a))) (q (q (ReplayFast.packedGroup 6 0x15c405e871d0d22165485f80148d2313c4286853d0e7a44e22b8c1851bc63d72219cd811af235da218cca519660ab465843898d321b6c03586d68327009c219418fa146103a039c18f00e6233400a418f80e61cf48f182070c7101ce1c38072824f0174218407380e604841dd818f024e038c1f8418f80e60eec1c48ceb066e063c0c98014831f0e2467580730dfa143439e86db071233b4675830f0776063a24ece6107e1124e2c48e628377387c70d849d1a4d04ae0dd8ca70c3232aa039c3bb071201cc8f183871cbe0cda039c3bb00e60e240958ced070e0a0c0c7c657031d0e261258014865f084c2e9430b880a0052039c41f061601cc2e986d88617107c1c4828306160cbc763801486170e241dd830a8377186c0dd441f8cbe0052185cebb25ea065a160d0d52155098612f83e8831f09841f4404b8096013419b4127a0c601ec0938336813b0a2c55040178e0210a42c7869d1bd612dc02280170616027406084931cf900e620f85711d860b0401c8e35031d15c620f85708a3713cc28d83fd0af91a2611882b68d030bbc3a740bd89f21c7405e46638dc61422330c5470329196e34d8458815b3acc8b280ff0159190e2c2842a8c570ef402e460f8d3e1c0c895460ba5c603220c7c58b260a1744764818f0b56182c257460d95ae151c56a460b9cde11922ffc4290ba917ce06086690679146e2799205118d0b062c4803920463b0c20f85710a3613d490b85d90582394425741ed83da1a422f8c99b0a9626622a8c9b10aa226d22f7c70b0e5d17ae19286e10e5d14d672880c2801f003c123869f0592202c29a866304f90bde2c282f68b6f16bc170457581160a2c68b4571a0563f6486692168ac31d5c581453585920b3c4058f528a07197c99c4391877e0e42261c6690291116e1ba90b6884f0edc2ff441b8bd6106a210c3bf0a050f3e2619332805b164c0164133879e12340998420883316dc34443ff8e0e07b42f8418d8cb6113439085f30319008e0118fb687a7082c2c6924d01da4c92056c40d01590c8e4bc8322805b0efc1c582030059063634883871cda400c124818c874f0c149b04335a042408c1ff863308321232198c1fb0c1d0bf67e1905a85ab042463e4259877a47d210bc70d0e1e2d0a0e7c42700921452092c70f0e162d6207ec5510a962fb201ec4750079015629a827e807b19242e086490c16073c03b860d00aa03f4198833d0b221c14324871d09e23e74803803d083204947a582fd0ac1073e07e8649077e17f428186d881fb182c8d186490c1617041fd860d05aa1a9c35480550d56479439e873f074e085c07e83d506ce0fb40ea845b07a615c403b91ad039e2d540d686f7004a1a020e7c7050a161d1412c923504fe0c6413240fd87f6183430580550c921aa416a86a723ca1cf410b83350b821aac3ab862b0ad246b435180fd0e7a1c1427985ef0aea073c2be874502e917be06e9137079d170635f86d881fb17043258b05155a2f6460e80fd1859085e382871d09e2401c1b082168b83298c5558c291836328461344098bc2422a1c2c3bf06a214ea02ac60b23460152150c5d31f6d015602a82a10c921aba150c3fb0c1a0a841c28055021a182c20483a706e60e1c3ab862b140630345fb912916051026305860d00aa0e14150810d07f6192c1d38373070e1d5c3158bf9181e28148948b04874f192420780770ba646e2150c60d00aa0434324853b040e002c36c83c70d460a848f1875707f618ac6148aab184e14dc2b485c08543183402a810d07f6192c8f187570c5630b4556856905410e16305860d07f61924354405580aa0b5632486d91df21b0435f83a681b7474c1c240558c1a182c1fd86491a1a1aa435393670db21b6c36086bf0e7a01540648077067a1c7492d85b305a9015632180db0cc21d5c3158055133a2fdc5818441183617bc20440558c9629945828bf917b2104c02a46b78e1e47c2330c6430eae18ac330864b14c62fdc606843d160519865328b0517f210f4607462b96fa192c5bf43a7874e175e3a581dc8b930fa47cc85d6866b1c2c33043318d2e16441988425066a1be42e4862a8d5f082c819800b0e961b62356c4e92149036e06d864b0981190e1fd89870c961ab41bb86428d5b0fec4c3864b13960dec56146ab8d323dfc2c7841f11fe12dc98692288983355c26046a980f20e2c20746a7a3c60e1c207807900ee0852207c283050245cc17782ed081d1a9627c926d244513ee27d9268831b063407546918dfa0c44934468d96f2153c4e943d3817e0f4c22d46818546032487f80e482570c3c09541fd876607f233fc757146519ee1ea8ec485130c1414446618e1a1c3c5a245a78b4e485a305c60b0029147e34e851e8ca7162434d87051cc5193608490948c870de44dc411b8716046a319c3cf202918b6350851a883b022c68942af87661c6c1ea836702a648cc323874e8327107418782ae823716441df8eb70236080c0ec819303a518a63ab8b508c4f1c0c34e8e328c2304b400043a39f1a16bc1d185fc823f160408f460f87d2175e2eb83f0887b4bec084843d0fcd183632490a2847b08f47c8874c8c171a5c8f246018426465a2f7c42b21d605ba1f0c3e10d82442a292c429120110ae2d98fbc866b006421585250c924b74381860b0df21bcc19a45c9822a4cda2cdc72525c1) (ReplayFast.packedGroup 6 0x2f5c5558c291836022c2388d3080b30494364804b130e158439788a30fc21d5c13d4009a186016400483d70d9e1a6c79b83b102e60bf414b838b0cd24a9c923801f0e0a1c74278857080130164394805b00b2012c367800907060f647a483290db619a495380dd248d00263ab80090d9e48c408e8a9b17b207c4598411d801201643678405002a19a42658f550b8204741d983d506ce0fb4586821526ce19542f9411d8e4e2c5c1b486cd134a11a45578a85023a06bc2478aa7033e117a004c0590eae1b3c0259251080a29cc29d801500ee19a426580088dcb0ddc1bd89c080b301649a6805907ae101434d844d05f90166364805886d328cc53283691425016602c805b880a0e2c372801480b3430c3ab80590d9e101402d869187060f6419486db089b19a400a405b8d2248c439788a30fc2095450989a908b629fa02cd0c30d9e01643ab804b0d9e2b945108a73011611341c1846107b21c7c86e8fb303362b2c7a483ef0712016c351834103aa0a2c6888d0f092e33d2226c6cf009629cc5108ae50116101400a8669077634d202cc04b0eae2b945108aed160a26d42ee805884f7280c531845b16a1089e36784050e4e1a6c1d881731f860e0c1c58683064619a4235844d05f9065e501837b160505ce1d88fc31e6e44cc7e38149066a09ec0b98657044e065a374c38b0dcb19a4865433986722b52370d1ad242e3d043a583288dbf08441c5807904891b3611a808b1a050bf61de917105fa0b22004c00904fd18ce19783f10d9a0fba2e4c6330dae1cf439f924b0b91191632283ec8d9f0c2c0eec669235a3d0477c873d20c20772366c74120c11b2632486bf9eaa00f231bc5fb0029146e2c1851a8beb136431b405b89a2016a2dec04b1e95108635f8420809f013c8e240f3846a03ca14ac5f50b79073608482948153073405440b381aa02ca363c38b0cd201e4207468b841a0fba319c3290dad076687681d88c0347043a6459b8c0203221cdc29b0736465214bc3d5052e465c23d85578d7e48220f8c23503e1122e009852b09150cd68998fc71cc20384241411f89e60cd4345811f0b35152e382863288cb11942a5855713f91b164cf854f14b518ce34a849288a3104c303431d863a43ea1fed2450c81047608e85b30a150d8e2738180832f0d8c0cb41338c66405481083fd026506c60d8845107a51ac6105858d077e43622cdc68b0ba90376278900706c203742cd81288a4316cc86e43d3841616341e985208d5f0efc895442d885a27621b5c36b0549183e1e2860e8d53042436f8ffb0e5d1a9e2d9925a8d4b1c742b846918e161c3c5a9468d87660f540b245d98dae176410981468d1703740994681878e3daa32ac3d50e3a496c7db85b30c8d18fe1c5821100f241ec122463d8b024b947cf82110611155602c85550dba0652314c68f0d624772311cc15184230d499d8bde8c17161477d41e18d72439431f902f0caa0782234c46919210f7e500847113d50bce5ef8c2108e230d214ec3df053a0bca1ffc68b21550f9e14d83ff07cd180e74385fc888b1c7464685b3088914c638a85308be318a43ab85f08bff1a6c30545f196a61c2c59d8195166115c683982a88a8b067c50044fd89fa1a3227dc5f10aae13ea29cc75717b114c6770927689fb155c2a589d089f7153c52c44e389c62d1c3888b5c89c71c4c38a8c16802f17fc00b44d7954a022c5e9449da33e2fea244cc1918621514601446988d2155c2a589a688d326a42a78aa288cb30442a78a06847f2ff42098bdc823f08fc69b811e8493092461a44478e8a1b5a004c80b001111163e386a488472a845e8808b14ad04468d686c102211066302905d0bba30da205c26504be1a021ffc6f307950eee8eb87690146029413f80bf003609921cacbff0aa630aa1c4ce3b1daa1d3a1c3c4db1aa50d462348014866f16e43a6411d8b06108a01fc6b3007e1d32057c6690da500462d584d7023a00440574333a42218ca18bc1791ce90c465e78b9708e22eea125c41320a205120acc1e302b22552124cb8305162aca11fd2272292102a102c1a70b0e13fc244857c830b1774311880d0c050276601809d16ed01ce32b839480970814039804b070e0eec107823e80e706141dd83870096092403941a38b8217f2039c38700e60eec38d804b0622068a039c3870776012c039824986a208fe31e818d8cd21702039c3bb070e01cc025831107d212742fe8669214617ca039c073062e08fc124824b00961c1c199802b0a6213f48bb818d1d190cce0258027088a13ea18bc18f00950c4603b849d0c790c3e38e86c91b15068e334840e831f19a47aa4185809601e41c38669031d045e231827708c903ae5068c010aa630ba039c38700960eec3838ced066e33ac37b86fb061e01cc27181a30cd209f412f86b9088d01ce1c3804b0cd20a0a025c04b070e0e14039404b80e60e1c02583bb07e2084c29d404b840a0eec1c383f10096045c1c48185203a03ac0f6c0e1095d0616183804a822f012c1c380730776478c0d1811706661bf437b831124d210640c241178d3244e408b4185822e14e41994117830a1502025c3bb070e0fc4025820d01d714ec03940bd8eae2cc2025c20507760e1c1f880730e3a15c405e804b01d607b419940eb8e3a3844278811701d60ffc18b40bd80e60eec1c383e907e2)) (q (ReplayFast.packedGroup 6 0x1a7c3818e6286b71664639434582f2321219cd37901910a0e3b491d70505028e05189aa848b0a1c12240a393d604b421b80a30a662682122c345067209142028bbc86731d5c19c43539df24d5a19cc339068b0dcc13d4339917a09142028bc88227044c2f68524808b01148d2430d880a2c2a089c41b0226156a184c70d0e16303a17ece9103850b8e537810918050ace600810914d90a5e34785890bb10a5600084db0566358213dc3d906523d020a7cd630ada0b8a02fc05f1d1a053a091c5910246168499b4277a082047213ac0770be5065611a819484b311ec166424586e64d5c2fd844d1df108ee024824e83970a2c0799362834b0dbc064410f803206940878dec83771a4c2c983b92392072a097c04b012103f607e849c81231b24048812f06e61ee4019412f812206ec3ab812e8377368c019412fa46206ea048c033025e1c140488593077e3bea113c5cf24a104be0198091025e081c34c8638825f00cc0488da30d3200cc048812f012e18e2097c593077e45a499280ed025e12da10ccfc704ea05220e5c48524b107161059033016a4b9483884e0836310341bf40b383621ac2048c033043202442c886370cd2170405985fd06a601dc8d686b90e961d1c2f9900709e23e4c29e40b38b821c141df8591203e0fb4210928109e60ed40e2851b0a19024604884c30c6d0246019821907f217ec31b86690b8202cc2fe820700ee46b49b380e50e8e02442369319086902ce39383f91b460efc76283e908020a8405c81511c4217c470a8db9068a37ec0e5826704da383c6fc80b3197508666fb803284230dcc9ae42018d26051c23f41f58d46346a0eec2191fcd061679b8297076105ce6868ada806700cc2fd8d0d002901ce350858b1cc61bc4376807281bb0c3c1d140698ede01a205ec3b30b163d6c37586f107aa171442a923325ce3efa009c4850026109c37c829480e70a6c7f7852b208e15fa019c5fb009600ca02dc30d1cce122c02cc027035900ce02c803300b6192c01e80730a71016e02c818500660024118805b06020ddc0fa853900e61d5c8678bda80b7016401980bc80b300cc02d864b007a01cc02c405b830a00cc004823101ba016c0b986e506ee4d3432c8a2d166a29f458a81958b3e42aa0b9c05b01ba06140198009046205cc18090cf0d7246b45ca4173801208c459a90cf060619ec58a405b81ba061401980090462016c372837704b219645168b33166a29f458a859f206d016e004823100b60c040fa90cf17c1016e0048231145a2ccc81b81f510de0c0c3f48b15065a03fc02d81030d86270206ec073030a00cc004823102e61b941bb865916662c5438585dd206e0a4c43280ff01ba016a0b9c185006600241188173060207d402c417396661c2c81b81f510d60c0c4548b151eaa05cc39786590cd210b20c2c033030a1d5c57241858066077456940338d9200cc0c2819503fa1d5c91841f1889a05220c2c18503e207f686186c7002907c63ab81bba4e62afa0c2c3730c661722019c033001206140ca82310eae06ec0f88301219e430c00a818f185907c68618b5283771d5c0fa903706022c5c43783b307aa1fa45a0832d0206271a0cac1dd002906160198009030a1d5c0ca81bb160a01cc32b8ec5269a0d041ea8e7723ae29cc2ba8aca83771d5c55f870f0462184c81b886b11521cbc00a86690d8e3d54928834106b62bec8d684710d460b020cacabf0e1e1c9c57681950aaa33c42a88197a1861b1a0c2c1850012065c00a8589039e08c42619217031e46b481c824f09b20d0435182130052088406483ff03fa1af411d419780120054261866923ae36940dd827308d9061638580090462065c00a86e10cd246b4139846b0d4610e40c241978e160024118903710d622a43978613032e1b1c334835f0611065e306907b067100ce3648197006607c41bb837b132a40ec33f41f1832e00cc004823103e219fc1808201219e1d5c5334201801208c40cb803303e219fc18081f50eae01cc53241f1801208c40f8820106021c3c8f790cf0fd222b4258872f20761b12100c009046207c418083250012162411887e510d6181c206902b0a2a13dc0248129071608420f8c231096228c4386801f146a42ac437886b0fd222a41968f130e5e03fc514854f0d862652019c009046200cc1bb837b145e19fc4ca841320f6181c518822710d900ce004823103e20804019867e84030c048f790cf0fca2954435845083e3002411881f1001208c433f870f060207d43ab8a4f14ca1a3c0ca845923d107c6019830103ea47bc3f2886b0c0e104c31b862914a500ce51784130402181c514886d1dc6210c0198a30832f1b2450b81f106f2264c13d903b032d084683d8211048a09dc7aa427b801208c450d875708262884303907b10da2874113c843006507c650b870f001208c400f8341215621ac3ab88a914421cbc0f884b1143a153c4c9863f002907c650d863d0cc2287c3188a1c832f1d5c51041738d6622e208ec4130a1103760c084e5190902be576902115f5016e5168109165d01663478b930d6602ba004d0c300b6016438f838326ba0f5c1ec86cf080a0024025819b07de0e240ea87571556065c29b8de480b30024367840501ba089c20286cf0012016206ec72700b2130434183230d9219a42e083bb1eaa0d6c247875714c6) (ReplayFast.packedGroup 6 0x4822075c705092500461dc8b5d156a03ac53680f302a62f8c34c9219170a0c140258b0f002230cc0a58c23033e007c61b85df032a473c845401180220214079815317c61a642c78429096d00460258b0f01e6054c5f180eb14da004461783b916ba06d450681bd1866197c08941bd80962c3c079815317c648645c28ab501d629b41dc8b5d0296308c0cf81bd003e30da0dec28b074e256c8c8414b8b1e07740a5415383c6054c10d41b58206116c0f982fc82a72ad40758a6d011600446178153179a06d43f287e70f9a1eac8e385cd037e007c0ce8c3706ce0a2c5c24153863e494c55a80eb14da022c0a9840d179a06d43f287cd1056471c24f846f050a03cc7c28c3708e2408461141b581d629b41dc8b5d08b608a20a9cab501d629b404584a321ae20a432488691eaa1062079c1e3043603ac15983b916ba0c0418f9253048e0cac5f187e510d603cc0a5c43f186d03ce20b90aa802303ac1dc8b5d00962c3c18084051866494c0088c01048e2f8c2c581bd141a4ac47cf8c168023004461b804b080a30cc55a83b916ba2c3c180858901e606d460b814b184607740a98b84836b42c4129844a82971c5427584171b6903ce2028c33002230dc2ef804b24a60ee45ae8b0f06022ad40758a6d17c6022c0a58c2308e2476c20680f3182e138c1bf84eb01fe4ae20a5c0eb0022054c0994011809610146199253156a0ee45ae8b0f060203ac12f801117c6091c0a58c230b4e305c1108a0d0dbe0cca0a5c0eb156a29b40258b0f07722d7418084051866494c0088be3048e1624045825f170a067c7498a0d21060b6c60b859709d63aa41e3814a8023097c5c2804b080a30cc92983b916ba2c3c18080eb14da00441318c23033e06d453681030455098e008804b161e03ac55a83b916ba3ec481d8c17044228320dac32b0fce03763d581b48023012c2028c3324a60ee45ae8b0f060203ac60082b306561f9c421801101ba308c75981bd079d097e075825f017a2f8a12fc04b080a30cc92983b916ba2c3c18080eb14da091c12f81032076283212fc0eb156a29b40258b0f07722d7418084051866494c04583b306561f943f387cd0f5646440e08285033a0f541d64247892a30041599189065646cc3f386051086198a115c1bd14190886536845b0fce210c8648c0109e600447418be3033a487a075cdf701d503ce206844b231103ae075822b186503ae1dc8b5d0442300455a801f186e04345c2828b00962c3c18080eb17c60efc929918901e625ac73c8f6b20fa4d92115c3b916ba08846008c2f00962c3c1df87030d2e44ac6119257179a08a63638a0c84430efc3828591203e2ad40758be300962c3c2c88c37021a2e1411083c707722d746178301119a10846198fb70bbe077460b92b3184508861dc8b5d06020a2c1c980f3119a30ca075c01f0b260efc55a8c37021a2e1414582211df61bac1c48da301d631ba110c593077e1c1477d41dd956a0a2c587830109e6177c929920d0ffa21fc0ee83a68437101461941ff87c20b4c15483890442465c23d83b083c7012c58741d19e4a3f3a0e3c3bf0c4d06964ce812f086d05de51b81091679059e11881ef0f5a1fa4196832b048a0c04123845082bf00442d586a10b161bbc39d86eb0af207fc3a882f1034a026469782cc82b309144c340b589d60d6a001c383000604bc202815e80070e0c405838d0716099c137804b02ee086c53c8f3302b2000c0f1815126da02fc1144003809609bc136838b071a0e0c0bb821b1e6603840ac8ac7137a202c1b9822915f2000c8d2801b04ca0bbc36c400381c22c3c3898251016a071c0e88b0912ba15345688305069a1fc442692771602174c3a9874f0b2e1bd4294857d0872000c2338ae282b3012c137826704da0e2c1c6838302ee086c7998a79158e26f4405813502762be40b3815901c208a67c68229042905660ac8295070d059e02589bd026a29e44058ec902cd08a610382a084370e0c40582671e6d05de1c6804b0706202c13381771e6e29e20bbc2ab0706097c1158229078e0e340258ac71016099c137825106e605dc1a387ed10fa098c0af8ae3235a3d5435183410a324b0c94c41778706097c11582671a52012c1c6838b137a0e0c563813b15f2097c1158229078e2c3c389825106e6057c2ee817715c60d243f6889509ca4d9c8bb417780960244563830507aa2b420afc38d00962c2c137826d02ee0e0c097880b071a0e2c13383730096057c10d83e511ce04bc00480b50ac105de13786be82bf202c128804b09321adc20289b715823cdc53a843102be05dc39788a10fd60bfa24cc98116150bfe1a6834705fe0c141e385171599086e64e8ddb1bc2086c6ef448b877e33e223fc2450c5e0914596837513d111ae75a8f1a88ab1f8441e845488bf040c0f98ebe88b318dc5d5865f0c6e26045d54455864e1b9c9014451946e2a048fd8b3683d71acc8e8415b893210cc0ad81ea889b043415241918322109a216c68f0da9109e110804b049d106e1de8373001d05162ef847502890ffe11a83fe880f08d418185df033a429c9b1920d0ff90ffe0258ac6847b26ac14589d682e3101c11e415d996a11540b8815d1925064e00c819287770e0c1a943b9880a1a4213dc38304f50e8e9ba89aa86df009400c824e86d329ac5c18c2105e609240cf8dc886bf)))) (q (q (q (ReplayFast.packedGroup 6 0x2c14047840d082610840048231058211c4057408f8bba0fec89a886510e2066c7d983410d4619cc1428a23045607fc1458a7281130f7418992351f72470a043c471033e3afc7e28f1b03be1f943ef87e710f63a843fc87ab1c62158c4c681c10dc613b4277828d051e02240438671099a1e0201bc2350bbe0c0c1458f131ce639e43f287df006e1f3443d87f923220ad433986771ed603440dc849b05ca131c0f2808e81530fdc163873d01524d22117ce37267508b68548dab25ad06861de83d08327009c88e81a10966163c0c9422b845a10141158b7c845b09ec5b4422b9d5604bc5c0422989e6160c2be84a50a35088626b8a5c843726ac53c8107154105ae122816a841f29e4552820f1501011e0238a80841f0c041ba813b064e1f7c3f387eb0ed63ac4682817e83d749fc93b41e3811606d205ac9eb0cda280403584eb016a38943518853253e3ecc4e641bd865a0cac12283011399068e122812e82fb014429a41678a3e11cc34e848b0852182428a90f301e1058620289b701d23aac4de4127833604ba08cc58b05f103a609780d78bf61a42049c461025d01ae1ef8a0e80cb1a5c0f5405793d64c7c4d04051880a004e34c80130b0a439c3788518808f0ffc5ad402f8e761bc41d74013805e121424080470026030c86680510e760e7432b80570dfe41cc2fc4057805e121434c84470185014601784850b0a1a6402380c30e861bc489c83aa808f15cc06140138d32004c01784850a5a08bc11680c3219a1a64369874b0e8a0eac39d86fe805f1a6401785850e860e7c7eb84f30dea0e7477c8669008d00be34c91610dde496438287071fae06a409880130ed20e942c286990ab2125425f84ad017e032c07080930dae1b6c03581190cda0a7c01583f3005e035c02b805100ca315c62d8c5918ba0b5c04184bb03be1e2a02bcc43187630f46208c3f010612ec02b80e881af1dbc3bb880f0fb611dc63888e318e900be6288c3918ce31a401780d707c611da08cc705054600a468a40138d320edc0098119059e0b2404c86410dad046608c86990b0a0edc3a18013024e0af48b041278de20edc34c82cd0a5e026422986d68233004c1db86990b0a15cc23e81190e860edc3789117075e120c04c81608233004c240847d0ae616141db8699004a006418d83c1075e120c04c82cf023200642c290bf1a1a049a009c0130b0a0edc34c91c90aed004e00980c282c30edc34c82cd059e046414c863a82b717dc1d740df82b619a406f415f82b619a4025815501bd056e12283732146103c02080e302b31b6c0d1832880c3091420d403b801e00348ec803b06ea0de40258b08807709145049231009626d2007c00d048a003c01d806123b22d5a030c24506f6012c55f403ba14609148ec804b1302045c1b9814902d64d7458d8f5516be0a2c563800f081e11fc68685c100ee018401d853b0bfa2d1c1f4854d077e06f420e821a822f0914097898680c3091455d837b166d003e1228373001e09140068757138d003e39a89cc801b018400681e306e6003c39a89a0801f0dcc39a800e81ef0ef4350858b1b764d74168815f13ae06bc21b812d1402067c627400f80c2003400788e713d5003e0a48061001a0dcc00787351355003e24a8061001a078c1b9808b00960a0c8ec80710dc227a2006c00d05ea003438c804b001e018406fc47f15c501c621b861080c3012c0f18245006610140ac400f8096078c122800f0066468c0ac400f801a16bc0f1804b001a1c641229217025a10dc1b980f706ea0184038820f043617442c58ae9013e00040458a791f8e003c06f84830892118c2a08f471eb903de0068719009609141b9806101ee078c10d8ac70206083c1f8827d05ce2b1c06384490b5a0ce408b92170a8216042c5840d167a3d745a78f4721be059c42240f786e6083c12283f107d20bb406484490b5a150407b936c80c3083c9b580c907d20bb4140400d801a0dcc198873f214100360258061048a00341bd81e300662604560400da3b2004412284e30096018456381e30436040c0be84dd025a2d1c59e84e7219220ec42388450f5a088400682451b0e185430e86190ece357c6c4832105de45cc6ae400d809609145638103168e138c1b98527026a05840e180851afe4c34006845d02b612bc59b4221848a2cb20bed1d9048a01841108b2c80c34764122837906ea078c10d837300962be409d822915e610dc09690c90a9223c442285970f36103c025837906ea086c122837300c205f40f7913302d61da4000808b05962ba2114c04b06f20dd48ec8ae304430dcc370421b84360dd41bc804b144d086e1228a3706f6012c50b41e386e61ee2056c4e901590626014801d049d03de0c48f5102a203dc82f4127824e480207ec0fd09110246755809103c62ff2048c09108c22dd2048c091153e0e3c0ffc69b077a0f64169871f07c2066c8cb81ff04b10246048819b0d663aac8908bfd025e2fda048ceab17fa02445ba846103c704bc0f1409180962bb41818bfb007a02440f1c40517ed00162c3800483bb162c2c680088047008c794412989b20322078c12d025203c428641bd9c763ea20ddc9f71e25054e181823521560a2c867886506e61fe49aa83e88123024411a8245219d00160d38004829706ec0864011802205243348bcc822719740a440f38d46) (ReplayFast.packedGroup 6 0xd3c35185971306159c2f08de90cf1018e11a838300820f5c03388be80b700bc4858377009623e2019c033005e0fec122800703360d3c29080390bde159a019c02f025e1014017875701a625ca003c8a3080a016c02587fb00fa1c140bd8583000e04c403190e6800f1fec017812f000e0a1c019407d8ff61e9403e8093005e04bc3fd887d1fd6066c07d4093812600ba03ec07f010601f404088f90262253c0288ff511a6161c0d3806321ce31241b281a30de2319463184d1040a0df4053857f057a0fda02dc8a310a200bc03f80830096049c0908461025e016c4b2412791461fec428887d009600bc09381a9032e04ba0d4c07f0102259409889832432250471886e32135065e43e87fb1fd6118407d41279146012c09382310fc2066c017812f1216475447c412790fa21443fd802f032e04c47f5812701f504c647488f8824321443fd807f010604840d48fa1026106a642887fb122e3e840904197805e024c1d9802f00fe020c4b28fe1129e017410f8008828346fc0be41319fc22462090c07f010623cc7f088f481f70d047d0891e800f17ec122802f00fe01f4040809311b63e8446c8141070233b400384271a1243d46e240d783ba3e7a055d0ab20323faa039c43f07cd016e7f0894e805f3aac0178405131100be0f0802f1322035c7f5888300b623ac1de81e701d6255a02dc1bf032d00be0cb812111ae00bc475807f00fa020418f806300b60ecc4908fa10ffe20043e6882b0f5646447fa898912ae073c34480aa80b700bc475805b0242235c06b807f010601f43a184790b1225b4427895680b701f404087070e6e1c1439d87031206255c4c481e70f9e4642017c12111ae035c03e8081077a152c34a895703ce200407d892100e60a6c02d84790e0e00bc6258903035204c40848c5480b7251c46b807f010601f44b68fe110b21eb47fa890300b6254c2ed85e90462262420991da81f70ef403f80811f420e5c1cc8903078e0c1407d890e83cf048446b80d700fe020c03e87ab10ae3fd47f0890312da1c1c23c41bf80fa02044a141219bee035e03f808300fa035c755896d0446233c09089571fc221643d681bf1242012c1ea89031fea179c46b41bf810601fc06b8eab12da04844ab8fe110b2200c7d081978096240a090c0d71d56088c467896d00fe020c03e81211206018c19d88d7032e06fc0f387a309d63a843fc895f0ac63e8438e8597246624820cbc19701ae3aac4b68223119e0484031833b0e0a01fc041808103de08942b28e250ac613944af85970b7e1c740c6925b0ea206bc9918dca844b3aac11188cf0242240c42c88031f420fac490422381ae065c755896d0096240c112822312ad0896083855312a1088e025815f032e035c755896d00c6240c03e87050676063446b81b508be243c0278920843f018c19d41e18096018a0d1c1a70b0e01fc041808121ce318c63283430dad035e03f807d0096065c7558903034624847d087ff10021f3441587ab01ae235c7fa81c100c6255c07f85d5039e1c142c18e6311d5073e206808300fa02048c88989239a10a44a340d78096240c0d189211f421ffc43d80d713123fac00f899081af0efc025870301ad068e02583b307aa0d54353895f0346235c21d8ff70e9e077c89641a3920601fc03e80632682255c08491931fe9065e755897e81af018c89540338eae012c01980af034608d40978fb307b20fec12a88a301ae066c1a7803908c20e0c115804106a63d2418181970cd2433c83a9008832f10844cd40d787f6091439785eb0dba42ea019c1b301ae00ca006ceab017209e4334800c82b3295c2218af28083010403dc669083d0106851804106a6103a020c04100ee0562020c15500f61a1c020407b82aa01ec13e415f832e0de445e815e83331a6c31c419786e61ccc0aa800f02be197c08b40598c2e01641d6418d89860c2a011c30f0e3a189401186cb0c6903be09784c080f709c477c826d07d20f6413890a3032e096c00d80ef04da0fc4071807b031a03220cbc0ef04da0982077c2711df103b67dc83612062143a074c4e5027900e60748405002a065c01c40e980ce00e60768039080a0c8a01cc0ed01de03a42c487051fc61014074803903320024074820b2071066602585890e0a073c1278223043e08940f082750ba646b2076c0ed03321192076c0e901da0d6407681990e4e068c01e810d08d213f4025822681db0664393812f01da00f427d804b0e3e49441318469032a13f41ee92c084c7012c92892470346098c27e8303219e08c4132cd0d0011098e38f83b707ba40f48d083fd0e9d066609780e90b121c7c1f08f9905bd03a620280e9052103b613187270332408421280ed01a60c8a076d021202a099428d80ed081a03fc137803d212e068c43787e901a6012c1ae9251034e3c6c27e426f81a61192132c72704c6408c0ccc0d30331098e39380d3017103be2028456804b009408a80ef062d07ae42581eb0aba14c2026c04d0b79056e0d3815a84bf0c0445b4259a156012c11a816084a710144ea8eab01d2275a099c4f31d8604ca123c68d021905f60be855e83cb191c0d741e18e3607820efc20b0be906e61e285fe82e7355c1ca40d1821213a40cf82c30a863f12057c08f1d562c22047c405160604bc393817315ca2c241fd819b06820f647d9834f0d46)) (q (ReplayFast.packedGroup 6 0x20fc0de8145206a08c44f589ff0762026429d4029822627a200ec017011a005c15d801713ea282c1de869b059a007c507804b02c20f5c9a689cd00220c0438980e706e644cc23a80e11dfa14ec27389fe802f00344fa8a09003e283c02581611356005c042801d047a0ac4086843700ae06f43f38843206a27fc29d83a100a21a64686840506ce064c0d6401d809600dc0258161003e283c01482530606007401d80298052007c507804b02c200340868437025a35640de87e510f63f9c0a08a0a8053007c507804b02c200341188029021a10dc0de87e510f63f9c022c405141500a611880290077012c0b082530606007c50786510022178433b887f110a1f8c40181bd064a3dac21b8373078e3d2446640298096058412983030462007c507801d94163f9c43f88850fc6200c0de83251ed610dc1b983c7265d005e4d5801f141e012c0b08017046200a411e84c5003a282a014c01f009600340868071008a44b200ec01f141e0adc3e588710cee17843288010802f012c0b089ab001a007c5078017021a08f400e84c50916282a00ec01f141e005c4fa804b13d600a401d801d0922161c4668a0b074646ba00ec01f141e003408689eb04a60efc4d5804b02c2007485680a10182123c2c38ded033a072c4668a0a8077007c006803b141e043411e804b006e33f201dc10d089a0a9c0638c968053007c507800d002e043411e804b005233fc68783a31aa20a9a014c01f141e003400b810d047a00a46f3804b006f10141d14029821a113415380bf2479005e4d5801f141e012c21b812d00e2005c11e802901460294060801d091a35641568d6c8053012c0968437005212ac254803722760e8a01bcc5321cd005e0258071086e26ac0b080170052129c01b8f59037900de0258503074500a6025812d086e00346ac83a303ee358c6c14017809604b421b801f0146029405f80c100360074151848d1ac9003600f804b009200346fb80d300d6005c4d58057005210dc09680a300e202fc06080a5091e006c6b68d5905460ab46b24029880a012c00f800d1bee034c2c48029002e015c03589eb0092283c50583a30bbe476c67f93510361005e3298016805312440148027003a13d42434017800e034c500800d13d637dc4d0801f141e012c0b088cb13ea10dc01b8a0b00c2021c129807d0fc6005a01bc0d3140227d42748df7009610dc00689eb134216ec00f8a0f02c2177c209811d049600dc422864904a61fa401d8017834236dc4e6400d800e01242dd801f141e012c0b088cb001a0efc2e189ab00fe282c00b8209010101fe0e3800c802f012c0b0801f009200342e18a0f074608240de8253047a1f7c18187f903f20e4a006c58b009216ec00f8a0f009605844d08017001a094c1d98627141601fc15586a105f218b4096917103420b2462b8085139a0a141808083064e0dcc07b40838fca1f9c43d87ab253207040e182d903b6036203fc01f141e003412983b30c4e282c00b804b02c226ac1d181bd0fca21ac20b8258801b034c025858b002e01fc4d5800d02c2268400f8a0f1402067c9b180dd100100364d0801f141e012c0b089f501a628040cf93630ffa1f8c41f8f1b1d663e7c006407f802e162c02586a10c5604b4069838f134228040cf8e63035e313a01bc4e924f601fc0eb4017934216ec00f8a0f0096058446580ff086e005c505808304a600dc31589aa8107012c90c84368093020c04980ff0092029c04d924c814f012c04183bd00921a8404982d1086d01260498083080a08c400f804b02c20124432886f0ff21fa405382531e260dcc7e387b9078e268421b8f19023e1512053c04910de1fa404980830462012c0b080a7086e03ac15f8a23139a08448f740a78092219475089eb012603fc041801f141e1634105924d027e44bc162819d14023e9c21789f4812708c402581610126012443787e90379024e049825301060ef431689f50b1610145058231003e283c02888e71a36280432486a309d20b0493d846f081a3c12049c083003e283c2028a0b0bbe08c4025816108ea0a4a024c4051416007c507823120ba1034041804b13d646344fa8589036201240e280f08107007c50784051416177c118804b02c226ac0418253047a0c0c04981bd12d60a4c3f286490f9a21ec47391911fce126c4f540938106094c4d58405141616ec00f8a0f009605844658df7006e2682041c04b080a007c5078a0b0bbe08c404180ff1bee10dc90c89eb00ae06c48ed901500d5020e0258161080a11844e683010312007c0be83b31356282c1188a0f037a25ac3f2840d10d60fd44f5918d13ea27a490b85d7235900de0038037032902061298153006f00dc03fc649007501f61de87030d3e11e45008853003e189c075806b13ea13a4250405b935608f494b918c80672ba4513808b14f100be08a84b90b4600aa003c02f00fe020400384050066007c01e808300fa242c02d870f0e5e1d5c01c804b12e623e47718e731239020e017801f007a00cc03f8081025e02ac122804b1f6643741a08e73123e1d5c1d985d712f500ce00f8405005e00cc097890b0e1e016c1188007007a1cbc3ab803901ae25ca031c18f002900ce118803300fe020c0408ced00fa018c47a8fb321ba066c3518597068237a494c407d880a00cc03f8083010225947d990dd0336) (ReplayFast.packedGroup 6 0x3ecc097821701b60282014c0d30126023c2d98013080a012c0148fb3025e1d5c0578b51045602445318c0d06ee10f2014c0a70e76023c34c8093080a004c21f809b0b66100c24a80d30e8a174c3a586b91c76032c7c88053071600a2029c04b007204b4043805f1ad2350c6b98d8500a635fc16e81e9097a1d5c02d40a7811e024c21f804b0b6600e4069860b1a36174c3a583ed041a04b40438c5e81371a641de8d1b0ba61b0404cd0471dd24e32049c08f0b6a026410385fd080a10840494099880a023c005874b012746b400a408f803e43740978013080a034c025803d011e1d5c0578b5102f643941bb80910126298c35480150d8e1302049c69b077a161c7448751067e0f6c0cc834b0371023e86e80130132026c0ce803d025e1014069804b0eae023c5a88aab185208ac87283770e1e4d8c04987fd0d46229479480390e5d026e2c385790c0215ec37a84ff09a61d44301848c81334374009804b025e101401e80d301320024118818906de06ac04d873d235241e410b80a3807202863ab806f811e2d44037822a8133161404d81f50131026e02590dd025e101401e80d3118e40a401c8757011e298c5a8809106ee1aa204cd0e521ba004c097840501a6012c0ce87570127309c5558c29045615a42044013880a034c1d983d5013202840868093232a1d4c1758fed00260022049c09901420d9c069810d0d4e00e404d8405076606dc0978217009615ac04681170e5e228c3f080ed012502861ea83b301a6059204dc3d50766034c04d409987aa0ecc06980990137059401e409987aa3c3c1d981b70d4e1014069804b02f6045c0978323042e1cbc45187e101271d5c0578a0301224a8c5a8408d87164d72007c15f001d021e3ab808f1bae0242041c5210889020671c86c680ff0244894822a807704ac01d407d8e220d8a037c3770a3901ae06383db0d824a02026c7051caa013411d8510802f1c741d9836707aa1a9c086836d035a47e400b4007800e02ea030c0070ebd016e00384de80b3001c3ad4055809602bc6098091046e29a2024c01f080a00543348049080a005436d866b0d361a640258b01184a3084554823500aa16dc02c9039242e16c436c86b90ba6038c19e405997aa2fd447291f704ee29840838c7f001901560258b010d362aa411a869917aa309439f873d183e01645fa8413231a47dc02a91b314c2302c07f81070a76043410381d3001a3b44920405980962c0434d8aa9046a309439e8059200e3e7407f840d12d647b41808245169d01662e085b90db2439413a85d280ab410410e404980aa13248d18055002a09ec097804880ab101400a811104ca16dc02a827b025d01561188055080a012c5bd8afd14be301c181805717e6151c11b4057a0720cbc8d64055880a012c77186c908c204bc5a58afd14be301c1bb91d50fce1fa442188ad05aa03d45f98297007101263ab8c1a808b041c22a403b995232dc3108cbc801f003c00683770096058201bcc2514de2e1c97e8c1880631a2c194863880530fbc1068638803b034c6154017835e06b400c8058801b10145058017003e283c0258161031a0e8c0069015204203fc20692ad0379003600f8a0f080a282c2ef800d14120074025816100d602d44ff818d0a7600a44d584051416007c507801d002e00340258161010a015c26a8591040e094c20393248053012c202801f002e06341d189ab09e2283c50585df003a27ac0b084c523b60a1411e840d07660d9c1ea9195201a01bc286401d802e163c3828dbb1356007c507804b02c2017434c9219077e094c4d0801d14160e8c2cf90ab0c924284355830a803b163c0b340178096058400e84370062005c42287e9006e06f200bc00d141200a4025801d025a10dc00b846f13ea40d44ff853b0c86280486f8eb3081a172c2e381ed1a9d00c60068a090096007421b89f502c200c411881bd0fce210c81a89ff00521a8400b846f0a7602648b084af1402103486f40318052012c00e843713ea003450481611e6e0ec419a818501320dcc129853b0c3e27fa014c03b00621cf401489ab077a012c00e812d086e003400f83b1030a3f0c20280550cd2053a01dc0310e7200a44d5801f141e27ac00b806b0096058400e89a1086e00344fa8a09046247dc0de8a0b0fce093412088430a0240d44ff82bb0d4e1a92018c02913560ef400f8a0f13d6012c0b0801d134227d4018823123ee02dc5054031805226ac01883bd003e283c0a49209217e3cdc32486a31d3e282a018c029135627ac4fa841306be282a014c9eb0096007409684371342005c00f82ab0116028c03880bf21a2475c052801b054634ec24b8d5b1ade0ab46b3401d802e27d4006801f141e012c0b083bf003a26ac0868253060600844f5806b0b0e233450583a30826072c02d896b033a42ca010cd0d0615007600b801f003a3804307806a803b282c1df801708de00344fa8a09003e012c0b0869b003a21b443788430fd200a414290d3028627ac0358231043a44ac0ad825304d200847894029941600744328871003e283c0799298803b005c23789f5003e283c0a289eb0b26026c2e180310969005e00689f5003e283c00b801d050a00ec01483f914160ba47f389eb10fe21a40a2403b809610dc022800d14120074142801713ea007c507804b02c23f9c43f87e310d2))) (q (q (ReplayFast.packedGroup 6 0xefc4668fe302a22ddc601809d001a2ffc55081cb027608d40ce8d9f0322364a01dc169001a1b1c5d24027801e00cc180871b00261c7c3798027237a1a5c32f8d29081a08c477b8e7b108a1fa41928373081d00b627380330602004c38490c4804f1c5c00780332562009a007c0330e2e004c38e86f317de00ec38b871b0e3e1c74025830108b219a4363800d001e4a2200cc0330e2e1c6c00880130e3e1c7438486f311ca00b400c8bef168e0c0401d90c50bba178460a8065183100ee5e9840d082646f460a4019805a1c5c38e88e500261c7c3798019167a2d5c5a78b370b322cb401d850510763a84356818f16bd00ee2068413237a2d6a00cc0490e2e1c6c00880190bba17ec01e803306021c744728531004f0054006871f004d006638b8019080a2ffa00cc717003210146104019807a00cc180802d0e2e1c74472871b0022004c38f87090de6166474c800d0032261402a80570bca178c35983cb0d1e1a14405846f261a3a8c00a810b020201e4334805900d200ea02bc5991d32003418090c50d8e15b202ac2f300c63e6a00cc717006600f42cc8e99001a0c04016871d11ca1c6c008870900ca006402a85e1179d01562cc83111f3500f6019802d0e2e1c74472871b0022004c38486f301222f7401e85dd0bc230ac0328c30807b0c04862840d082646f4615402d8e2e1c7447280330e360044009871f087e1014031807100b602445ab8c2b183e015c01e830110762ac45e188fd0a0e08d400680ff00aa01e4016407191ca2fbc5a391f308b220ec9018507001a03fc0848079005a297202dc7170e36004421f840500c6016c38f8d0d1659018e2ee85e11869016e01987170e3a239495b884d060210140098709009216642988523001a10e42d2801480af304c5ab8c1f189a30c201ecb57253e4adc42988430a0e02b49be40398de61bd40b187451ff100ce38b804b061a012c38b803d0e3a1c6c009871f0e1200cc01c868d15a100e602587090e2e1c7438d871f002600f401980110bba2bcc57c84e7158e02bc1828881218a214c01c88c0806700442ee8af315f2139c5638ae300662b4418290c51a1a2302019cae3021a343457184cf00661b1c038403d8e2e012c34d8f4115c500e634c871d0e2e012c57c86f30d66058c342856f160100a621f8b5e804f1c6c36340198e361c7434b865d24de1bcc8078f6723fd004e38b871f0e361c7469686c7017100261ea800907662d02004c3d507660024069820b0426004c919874f06da04a2009c00904163aac00380d3003e11847718213001a0ecc02586f50dee17140bc81ad0032009c04f8491002610dc038802918ee10d42198ae9166e2f4c9588bd08053001c0258423006608842a492b1041e2cdc0458a368027034c1a24009803e004c011802900120f5491981df0e9d00a600f821507aa3b14011840504ea0052011c18d002d004e755800707aa007c0258013002e0f0c1fc812d086e16541af84c3029d004e1dc8eab07f20544003800d018a0f541c7804b161a08540968437019605746a18d7103d20b5c1e688091e99002621d8674800f101402b802900120efc009804b00b6008c08680071e1a04bc0778757015e306c5a8822b01220dc450140078096016c0318023002600a40978057001204341b5803d0e0a164419d811b022e00e40378757000e05449698f5f072214ea003cc1b16a225bc6148bd71556280c23885371b3a382c6ff81390da238340038e0480df012c18e84908073008c01e8057005204bc009804b0e121c7438d80390eae1cbc0578c1b16a230a46068c27189a2282031c01300120efc02b805b004604342c9805f0ba626b477d405f877e081c743809721da45a2011c00900c6164c1df8f5b0dd61a4c71f80570026017c1ea800b040e008a02fc00900c6164c1df8f5b0dd61a4c71f80570026008c103809700bd008e011814704020cda031c05b00c6012c02b8029025e00240098757015e306c5a882470d6646b46d1803f04564564501870506e20242031c057005204bc00483bf00961bac38e8063022e1d5c0578a03181a091c80f859100fd018e6d1800880b70024031805b0016002202dc00900b6018e103819880b7155c02d405f877e0764992405b80120efc00985fd07e2025407282730151015e6fb8008805316a4004c063002a09ec02580870026002402f803d00b60054024812f024a01bc0f88265009608c402b871d005101be09781170e4e03bc0d2872f11461f8441e8b1900dd021e00a827b03f9015e01e80a28013017c01e8013002a012402585b700721a4409781251a1a002411880570d8e04bc3938117034a1cbc45187e1107a0cb4037ceb315dd017e00a86b9269d016e0f8804b0026016c1b38015035a0dbc132405ba6ba1a340f883d50766004c02580bd00120dbc133829d035a19142d8923e80a707ec96f83d50b3500a6278804c8027012c202808f012600a438280130d661d143a586b90ba6014c80a851306b9014e1c5868a8027023c2d98013003e00e2009c08f00a616cc2028fb3025e085c049801301a6012c3ab806f0462346c00440538c9210b401e4029812600a400482310d92034c04785b30026101402580530d661d2c35c80390eae02bc11583090a3a174c1b9868b022d014e20280930052002402582310d92034c04785b30026) (ReplayFast.packedGroup 6 0x1c0058c31008a006402583410cde2e1c181800d213247840248083183100a66d1800700960d0455b8405000208d4014866f170e006478987e510d600ac762874f08321bd409e402b800e19bc5c3801900960d0455b8405000208d478987df0fd60114014800d00563ecc5af8591078e1d2417d8c19070a46b40c3402b800e3ecc5af80190cde2e1c79487530d6a3062014c0070cde2e1c00c804b06823c4c3f2886b0fbe101400084210d720f64008841916be03a49c44019800e00e4014400b880a001c3378b8700960d0400581c5156e000411a8f130fca1f3406985bb077e018405983d301960214445919105721f6498a400b863e31fc01d400580260342000c01f000200141df800b0b260202000d0c314d630d40008c150022178400c80411416019c00ec6c7061500660258b0b07160e0c0068b5b02d2116c00e87df188a012200bc009225900161de8071000a0f5401983f9225a0e6c0048c350b0a486400080130a7d001600f81ff16b6012c5858071186a00041858c150cb600145ff92b10d8e282a002cc150b0616240248c2b0b320012000c66d074214ec05f800100322e0c00b805f0016005477481b880333b8c011401794d619b40008049033e005c2cb85af0009005e0258b0b06061c743a690e50d4600442f0908b031a2aca000c3a10e3a012c00084f90b661a9c29090e500ca41e4048906c800b30ac2ac804b161600141ea807f00de3b1400b846105e6004460a8b5b00c61aea002c04b161615640358c3517060c0c0028699008a29ac0cf83070022018c00c8c150a76346c351908b15660ef404c401989d600647474005800a430c008400580962c2c5c183030ab2018c0028c150c4613ac00cc7111d390016031855905e6012c5858b83060601ac61a871d0742123c00c86a31f662d6c3898f9b09ca01a40c68005035e0da200ccbdf1ca6067c535818d0061000600c8045000100662dd801c800301641df858700622e0c0d3810d040a00640008203021e010c0154001877e30ac2c3800d000213cc01a8b830296069c08681231bda08140174035808a00c61c783bf0016016c2c88587002600fa005c0050b1a082c8968b830016420460a400b877e001403e80d305e6082c2dd8c35156606cc1c7828b016602fc06082a507e2123c1b98ddd001600d43ac87b4800b012c5858c2b000a2e0c12483030062305402380871b46282c01d800b040e174c7d98b5b02a204ec045871b0022018c0f58049202a40847d6822881170e243a783e51b35002e39e804b16160efc005819d03a6055c07f8401078e11aa005c04b16160c0c4c687fd0fde16a45ad83570015021e61583bf00023c34505404797be012c5858c350676021c009804905e61664711822f10b21a8c40186810e9d00c6002824918560efc38e8389008e0cec043800105e6282c12e82030062381c2e58ddc808f00141248b831856012c585873d070a14ec1b98401078e11ac07f8da31416401c000cbff011629ac08281f3000216ec0b98155009601bc585803b170644a4227804705ee3052045c001008b164c1df8080800316ec0b9815517fe012c585803b020e00040028b83088244a40248c1502de1acc04140018b7605cc5ff8155009600ec5858ab3008a1e5c0838bdf14d604b404581f303c600040bf8b5b0ed2075409a838302d90016002810c80ff0f5410c818480670f541db803300120fb2037c3b300a2486403080130d1a005c5aa4059877a1a6c03f4005800a2acc15582470d1e0162018c03100dd0246018831c811300c4044408f806205c2043c0310d5d02060188efa807f00c401f407f806244aa03ec03124a901e601882ae809f00c4027407380620792038c0311fc501a601887b680cb00c40ba40618062053202dc031203d01660188dfc80af00c4760405580621bfa023c049000e012c0af815908821e9c513403d8e2a09aa01dc11701bd00e6025815e80670464018d367061500b606a81d10c9d009e31b802700960d04003802d14de0b8c01980071862012c1a0838b26ba2e1c1818039048a00c407e8c19046e08c43744031800e0e2c9ae8b871862012c1a08081184a067c0e68f19078e00c201cc00700260e2c9ae8b8700960d04068861f0092306429080808067012c1a08007005a0b8c5378c31004e00340af8e3d008a07cc3cb817f030600cc11a823304722adc1eb8b5f060206d409b864d019a104403040338392104c6868be4805b004c3324027800e3aac60140198632168a002c00500e5005634d83c51e6a18e2009c30b001e46b43a282e0801f001c0078717002634345d240138032003c00980390e2e1c6c00886eb00c6197c77c860a8027009c007803300261c7438486f30602343422c9285081a46f400a40299b460032013c019001e00cc38b871b00221c7c38e8709167a2d5c5a3802909ce17840288b1b030220ec88f9035001a368c0bb400f80661c5c38f800f167a2d5c38b871f166e009c2028b5a804f1c7438b871f168e1c6c00885fb0bba104c10e8841107621ac03e8605163608c40c28046801f1c5c38e800f1826024438d80110de6009c61591bd00ca103461885e10059009e38b800f0e3a304c048803306021c6c00880130bba08fc943400f8e2e00cc00c802717a2003c009871f0e361c74375803b14ae161c21d801f1b46)) (q (ReplayFast.packedGroup 5 0xed200ec04b0cd2101438e853b09e201dc026827e8003430c00e8405000208d4002866d0096430c00886cf001a00ec94983251cf21f943ef830b0f9a21ec3f58d0d003e0a2c015867d2152464438e849b0c36016401e8060804319b402590c300221b3c0098023004e003401c8405000200ac010801e805708d478987e50fbe21ec3fc802a803f08ac018801f006900ae181822c8047063402590c3006610140008023003a00ea011c03f00560c0c367804b004e008a015c4130616343402f4023807e01a44d29094800b0c0c1808030800701ec8618011080a00042ee804b0db61a3c34d80050046011c0278067060a000c1e3818b0d4601ba001d0c300060ca2011c6db00561a6434784050096430c00886cf005a00d41158031004e007e3898301000208d400285dd001a00ec0f192131cf2008c209801f005d00b62028001046a1a3c00290c31016012c181828b06161b1c006803b008206ec73c832504da099c3f28c9f10f600b4854402b8d361cfc39e804b218600cc015801d00c900ae861801100521c4c181804b080a094403c83c707da2d04006802b003200f403a87ec80571b3c01b804b078614ec02482070056014a03ac303000217743f088951e36139407f807480f3430c00880290e26101400085dd0096094412f834901fe1fb444a84e506161b1c03ac50f00d101ce3a687510d46090a038c0730e9d01be8d6830a803f1f943ef886b0ece03a43024007803e0012000c00700010036003800c80d7001c1074069800e086a008c0070021019e00392c280cb001c0b54063800e2be2030c007166d017e0038a9c80b7001c5744059800e2f4a029c0071429013e0038ad0808f001c5634043800e2bca01fc007154100de0038ab0806b001c5b94033800e2a1a018c007163500be0038b768053001c5404023800e28ea00cc007154900560038a788017001c5134005880a001c02583410002001411a818d156d001601480070032034c024800b14de00545c3819f00960d041438b5f06020004006803b0206116c74980051e0e39cc75f87df019e12c41e48ea10fd6306401b803d09d616749c48074802b001c1438b5f01a60124000800b14de012c1a083b307aa3b8c60c84eb082a003422d87df2712005200cc00700960d040058a6f1862063400c8b870046013c60c8b5f02d202340064019800e002c618804b068229bc00c8049005200ae003800d0076117a014c067004f430c00e4019800e002c0008027071e04cc18540158022014c03c4005800e034c024804b0682002c53780051805002e00c800b0cde1a6c02c806b0c72005477483f68033001c0148c031b46) (ReplayFast.packedGroup 4 0x180050d9e063412385a90001000e1dc8003002e1b3c1dc80030d1a06341b383d50766014402e801300e248ca002c0050776000a002c1490db60014367800f0dea1cf428786d90e7e1b3c002800f0dee3d5408687450e8e142c1d580250359001636d800706321a5c861800b0dfa001436c85d3001a430c025827f0312365c1a8846d2219001e7aa80090162002c861840b12e21b3c08684050db61cf439f8e750752001c19f80c90db21d2c061857708561404047806d062a0d42004c01b0d9e3d5408686db0db21a6405285d3001201dc185400980120392006c0e32259002e3678f55021a1c7c1ee91a122163be40444007835a38ac07c8e8d00a900063338000800b015c20540039d560006003804b21860044367866d0bc2063400080af008e013c00a80670e260c140018013008601cc2cb8005009216cc03184e704ae21241858e850d8e0032002d0c300221c4c2f0804b09d20a2487484710016011402d4003831a000c002801d06150016185804b0002018c0c6804f008e0c1433680670d9e02bc86180110bc21b1c00681eb009204cc8d686a304861082000c18d218600442f0800300961b3c0108005000200dc014830b0d8e003400e801908d207ac0b4804900a613cc1df806b01fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30392 : (runProg 6 (evenMask 217) (s30392,get4 s30392 0) p30392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h36 h64 h69 h79 h84 h96 h104 h108 h120 h127
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30392 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,Z4881,Z795,Z795⟩,⟨(R u65 Z1695 65),Z5781,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7639 u88 88) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5220,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1902,(R Z6720 u88 88),Z1902,Z1902⟩,Z2761⟩,⟨⟨Z450,Z4306,Z450,Z450⟩,⟨(R u57 Z1239 57),Z5395,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z6955 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z571,Z4675,Z571,Z571⟩,⟨(R u96 Z1421 96),Z5570,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2377 126),(R Z7158 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4945,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z5826,Z1750,Z1750⟩,⟨Z2632,(R Z7792 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R Z296 u69 69),Z3858,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1070 u69 69),Z5275,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6795 u88 88),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z2818 126)⟩,⟨⟨Z482,Z4415,Z482,Z482⟩,⟨Z1290,(R Z5445 u36 36),Z1290,Z1290⟩,⟨Z2207,Z6993,Z2207,Z2207⟩,(R u121 Z3058 121)⟩,⟨⟨Z625,Z4749,Z625,Z625⟩,⟨Z1484,(R Z5667 u36 36),Z1484,Z1484⟩,⟨(R Z2425 u63 63),(R (R Z7244 u88 88) u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R Z4993 u36 36),Z897,Z897⟩,⟨(R Z1790 u36 36),Z6006,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2662⟩,⟨⟨(R u71 Z322 71),Z3990,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,Z5321,Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z6885,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨Z515,Z4531,Z515,Z515⟩,⟨Z1349,Z5474,Z1349,Z1349⟩,⟨(R Z2240 u108 108),Z7046,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4802,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5689 u36 36),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u64 Z2462 64),Z7326,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨(R u84 Z952 84),Z5034,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1860,(R Z6218 u108 108),Z1860,Z1860⟩,(R u84 Z2707 84)⟩,⟨⟨(R u71 Z362 71),Z4211,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5359 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6903,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u57 Z2941 57)⟩,⟨⟨Z552,Z4622,Z552,Z552⟩,⟨Z1381,(R Z5521 u36 36),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7107 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3322⟩,⟨⟨(R u7 Z714 7),(R Z4842 u36 36),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1597 127),Z5743,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2518 57),(R Z7442 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z4887,Z799,Z799⟩,⟨(R u65 Z1703 65),Z5791,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z7675,Z2590,Z2590⟩⟩,⟨⟨Z265,Z3821,Z265,Z265⟩,⟨Z1030,(R Z5247 u36 36),Z1030,Z1030⟩,⟨Z1914,Z6738,Z1914,Z1914⟩,(R Z2769 u125 125)⟩,⟨⟨Z459,Z4342,Z459,Z459⟩,⟨(R u57 Z1251 57),Z5401,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6972,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3018⟩,⟨⟨Z577,Z4687,Z577,Z577⟩,⟨(R u96 Z1432 96),(R Z5653 u36 36),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u126 Z2386 126),(R Z7169 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4952,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,Z5839,Z1755,Z1755⟩,Z2645⟩,⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u69 69),Z5290,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1959,Z6816,Z1959,Z1959⟩,(R Z2848 u56 56)⟩,⟨⟨Z487,(R Z4474 u36 36),Z487,Z487⟩,⟨(R Z1312 u58 58),(R Z5449 u36 36),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2214,Z7010,Z2214,Z2214⟩,(R u64 Z3088 64)⟩,⟨⟨Z644,Z4777,Z644,Z644⟩,⟨(R Z1495 u125 125),(R Z5673 u36 36),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2429,Z7266,Z2429,Z2429⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),(R Z4997 u36 36),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1796,Z6038,Z1796,Z1796⟩,Z2666⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4023,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R Z1124 u88 88),(R Z5328 u36 36),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u7 Z1995 7),Z6889,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z2865 127)⟩,⟨⟨Z529,Z4554,Z529,Z529⟩,⟨Z1363,Z5481,Z1363,Z1363⟩,⟨Z2246,Z7069,Z2246,Z2246⟩,(R u127 Z3256 127)⟩,⟨⟨Z682,Z4807,Z682,Z682⟩,⟨Z1565,(R Z5696 u36 36),Z1565,Z1565⟩,⟨Z2472,Z7337,Z2472,Z2472⟩,Z3522⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3778,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z999 84),Z5040,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1868 u108 108),(R Z6330 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u120 (R u84 Z2711 84) 120)⟩,⟨⟨(R u1 Z398 1),Z4239,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5371,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6911,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z556,Z4635,Z556,Z556⟩,⟨Z1388,(R Z5525 u36 36),Z1388,Z1388⟩,⟨Z2323,(R Z7114 u108 108),Z2323,Z2323⟩,Z3328⟩,⟨⟨(R u7 Z722 7),(R Z4847 u36 36),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5755,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u121 Z2538 121),(R Z7507 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z803 96),(R Z4925 u36 36),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1720,Z5798,Z1720,Z1720⟩,⟨Z2612,(R (R Z7708 u88 88) u108 108),Z2612,Z2612⟩⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,⟨Z1044,(R Z5251 u36 36),Z1044,Z1044⟩,⟨(R Z1922 u69 69),Z6754,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 Z2803 126)⟩,⟨⟨Z469,(R Z4373 u36 36),Z469,Z469⟩,⟨(R u121 Z1271 121),Z5413,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u108 108),(R Z6977 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u57 Z3032 57)⟩,⟨⟨Z589,Z4715,Z589,Z589⟩,⟨Z1461,(R Z5657 u36 36),Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R Z7204 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z4957,Z864,Z864⟩,⟨Z1761,Z5848,Z1761,Z1761⟩,Z2652⟩,⟨⟨(R u7 Z309 7),Z3868,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨(R Z1973 u104 104),Z6827,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u120 Z2852 120)⟩,⟨⟨Z491,(R Z4490 u36 36),Z491,Z491⟩,⟨Z1336,Z5457,Z1336,Z1336⟩,⟨Z2232,Z7025,Z2232,Z2232⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4789,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1499 u125 125),(R Z5678 u36 36),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2435 127),(R Z7278 u104 104),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z5015,Z917,Z917⟩,⟨Z1813,Z6110,Z1813,Z1813⟩,(R u120 Z2693 120)⟩,⟨⟨(R u7 Z337 7),(R Z4074 u36 36),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5338,Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z6893,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 Z2905 120)⟩,⟨⟨(R Z544 u79 79),Z4571,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1369,Z5488,Z1369,Z1369⟩,⟨Z2254,(R Z7078 u108 108),Z2254,Z2254⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z693,Z4817,Z693,Z693⟩,⟨(R u96 Z1580 96),Z5715,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z7377,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3534⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3784,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1006 84),(R Z5196 u36 36),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1879,(R Z6510 u88 88),Z1879,Z1879⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u65 Z422 65),Z4271,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z5378,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z6920,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2953 121)⟩,⟨⟨Z561,Z4650,Z561,Z561⟩,⟨Z1393,(R Z5530 u36 36),Z1393,Z1393⟩,⟨Z2334,(R (R Z7124 u88 88) u108 108),Z2334,Z2334⟩,Z3352⟩,⟨⟨Z769,Z4862,Z769,Z769⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5761,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u121 Z2547 121),(R (R Z7518 u88 88) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4940 u36 36),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,Z5812,Z1740,Z1740⟩,⟨Z2619,(R Z7743 u104 104),Z2619,Z2619⟩⟩,⟨⟨Z289,Z3839,Z289,Z289⟩,⟨Z1054,(R Z5256 u36 36),Z1054,Z1054⟩,⟨Z1928,Z6783,Z1928,Z1928⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨Z478,Z4391,Z478,Z478⟩,⟨(R u121 Z1279 121),Z5425,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z6981,Z2191,Z2191⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z597 u108 108),Z4742,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5663 u36 36),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,(R Z7227 u88 88),Z2402,Z2402⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,(R Z4967 u36 36),Z884,Z884⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,Z2658⟩,⟨⟨(R u7 Z316 7),Z3892,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5315 u36 36),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,Z6868,Z1977,Z1977⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z499,(R Z4498 u36 36),Z499,Z499⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z7040,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u126 Z3205 126)⟩,⟨⟨Z657,Z4794,Z657,Z657⟩,⟨(R u126 Z1536 126),(R Z5683 u36 36),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u79 79),(R Z7288 u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z5022,Z943,Z943⟩,⟨Z1817,Z6134,Z1817,Z1817⟩,(R u84 Z2701 84)⟩,⟨⟨(R u7 Z342 7),Z4191,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5355 u36 36),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z6897 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u120 (R (R Z2929 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z548,Z4594,Z548,Z548⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨Z2295,Z7089,Z2295,Z2295⟩,(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64)⟩,⟨⟨Z704,(R Z4838 u36 36),Z704,Z704⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5733,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7405,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3548⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3800,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1016 84),Z5206,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1897,(R Z6698 u108 108),Z1897,Z1897⟩,(R Z2745 u61 61)⟩,⟨⟨(R u65 Z430 65),Z4291,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5388,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2121 121),Z6934,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z565,Z4658,Z565,Z565⟩,⟨Z1404,Z5552,Z1404,Z1404⟩,⟨(R Z2344 u125 125),(R Z7147 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3359⟩,⟨⟨(R Z781 u32 32),Z4870,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u1 Z1672 1),Z5769,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z7562 u108 108),Z2556,Z2556⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z796 96),Z4883,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1698 65),Z5784,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7641 u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3808,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z5223 u36 36),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1903,Z6725,Z1903,Z1903⟩,Z2764⟩,⟨⟨Z452,Z4307,Z452,Z452⟩,⟨(R u57 Z1242 57),Z5397,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z6957,Z2131,Z2131⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z572,Z4679,Z572,Z572⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5575,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 Z2380 126),(R Z7159 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4946,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,Z5830,Z1751,Z1751⟩,Z2634⟩,⟨⟨(R Z297 u69 69),Z3859,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1072 u69 69),Z5278,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6800,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2825⟩,⟨⟨Z484,(R Z4469 u36 36),Z484,Z484⟩,⟨Z1302,(R Z5446 u36 36),Z1302,Z1302⟩,⟨Z2210,Z6995,Z2210,Z2210⟩,(R u121 Z3059 121)⟩,⟨⟨Z631,(R Z4772 u36 36),Z631,Z631⟩,⟨Z1485,(R Z5668 u36 36),Z1485,Z1485⟩,⟨(R Z2426 u63 63),Z7250,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),(R Z4994 u36 36),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,(R Z6010 u104 104),Z1791,Z1791⟩,Z2663⟩,⟨⟨(R u71 Z328 71),(R Z4002 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,Z5322,Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6886,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z2862 127)⟩,⟨⟨Z517,Z4539,Z517,Z517⟩,⟨Z1352,Z5475,Z1352,Z1352⟩,⟨Z2241,(R Z7049 u108 108),Z2241,Z2241⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4803,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z5691 u36 36),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2463,(R Z7332 u88 88),Z2463,Z2463⟩,Z3506⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z961,Z5036,Z961,Z961⟩,⟨(R (R Z1865 u104 104) u108 108),Z6246,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u84 Z2708 84)⟩,⟨⟨(R u71 Z365 71),Z4215,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5361 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6905,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u57 Z2945 57)⟩,⟨⟨Z553,Z4623,Z553,Z553⟩,⟨Z1384,(R Z5522 u36 36),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z7110,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3323⟩,⟨⟨(R u7 Z716 7),(R Z4843 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1633 96),Z5745,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 Z2521 57),(R (R Z7479 u104 104) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z800 96),Z4892,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u65 Z1704 65),Z5794,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2607,Z7676,Z2607,Z2607⟩⟩,⟨⟨Z267,Z3823,Z267,Z267⟩,⟨Z1032,(R Z5248 u36 36),Z1032,Z1032⟩,⟨(R Z1919 u69 69),Z6739,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2770 u125 125)⟩,⟨⟨Z460,Z4347,Z460,Z460⟩,⟨(R u121 Z1265 121),Z5406,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6974,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨Z578,Z4695,Z578,Z578⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5654 u36 36),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u126 Z2388 126),Z7192,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3417⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3675,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z853 65),(R Z4954 u36 36),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5841,Z1758,Z1758⟩,Z2647⟩,⟨⟨(R u7 Z305 7),Z3863,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z5292,Z1076,Z1076⟩,⟨Z1960,Z6817,Z1960,Z1960⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨Z488,(R Z4475 u36 36),Z488,Z488⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5450 u36 36),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2226,(R Z7012 u108 108),Z2226,Z2226⟩,(R u64 Z3089 64)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4782,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1496 u125 125),(R Z5674 u36 36),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2430 127),(R Z7267 u104 104),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),(R Z4998 u36 36),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1797,Z6054,Z1797,Z1797⟩,Z2668⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,⟨(R Z1125 u88 88),Z5333,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1996 7),(R Z6890 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z2866 127)⟩,⟨⟨Z535,Z4562,Z535,Z535⟩,⟨Z1364,Z5482,Z1364,Z1364⟩,⟨Z2248,Z7072,Z2248,Z2248⟩,(R u127 Z3257 127)⟩,⟨⟨Z683,Z4808,Z683,Z683⟩,⟨(R Z1574 u32 32),(R Z5698 u36 36),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u64 Z2473 64),(R Z7339 u108 108),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3527⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3780,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1000 84),Z5045,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6386 u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u84 Z2712 84)⟩,⟨⟨(R u65 Z415 65),Z4247,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5373,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z6912 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2949 121)⟩,⟨⟨Z557,Z4642,Z557,Z557⟩,⟨Z1389,(R Z5526 u36 36),Z1389,Z1389⟩,⟨Z2325,(R Z7120 u88 88),Z2325,Z2325⟩,Z3337⟩,⟨⟨(R u7 Z723 7),Z4857,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5756,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 Z2541 121),(R Z7508 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z804 96),Z4930,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1729,Z5800,Z1729,Z1729⟩,⟨Z2613,(R Z7720 u88 88),Z2613,Z2613⟩⟩,⟨⟨Z286,Z3833,Z286,Z286⟩,⟨Z1046,(R Z5252 u36 36),Z1046,Z1046⟩,⟨(R Z1923 u69 69),Z6755,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 Z2806 126)⟩,⟨⟨Z470,(R Z4374 u36 36),Z470,Z470⟩,⟨(R u121 Z1274 121),(R Z5419 u36 36),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,(R Z6978 u108 108),Z2187,Z2187⟩,(R u57 Z3033 57)⟩,⟨⟨Z593,Z4735,Z593,Z593⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5658 u36 36),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R Z7211 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z4959,Z873,Z873⟩,⟨Z1762,Z5855,Z1762,Z1762⟩,Z2655⟩,⟨⟨(R u7 Z310 7),Z3875,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R Z1974 u104 104),(R Z6837 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨Z492,(R Z4491 u36 36),Z492,Z492⟩,⟨Z1337,Z5459,Z1337,Z1337⟩,⟨Z2233,Z7026,Z2233,Z2233⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨Z652,Z4790,Z652,Z652⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5680 u36 36),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u127 Z2439 127),(R Z7279 u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z5016,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1814,Z6114,Z1814,Z1814⟩,(R u84 Z2696 84)⟩,⟨⟨(R u7 Z339 7),Z4099,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5352 u36 36),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z6894,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u120 (R Z2925 u104 104) 120) u128 128)⟩,⟨⟨(R Z545 u79 79),Z4575,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1370,Z5489,Z1370,Z1370⟩,⟨Z2255,Z7083,Z2255,Z2255⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z701,Z4819,Z701,Z701⟩,⟨(R u96 Z1581 96),Z5723,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7386,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3545⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3787,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1010 84),Z5201,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,(R (R Z6518 u88 88) u108 108),Z1893,Z1893⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u65 Z424 65),Z4275,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1177 u88 88),Z5380,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2115 121),Z6925,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z562,Z4651,Z562,Z562⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨Z2336,(R Z7141 u108 108),Z2336,Z2336⟩,Z3353⟩,⟨⟨Z771,Z4863,Z771,Z771⟩,⟨Z1659,Z5762,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z7520 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4942,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5817,Z1744,Z1744⟩,⟨Z2620,Z7746,Z2620,Z2620⟩⟩,⟨⟨Z293,Z3840,Z293,Z293⟩,⟨Z1058,Z5261,Z1058,Z1058⟩,⟨Z1931,(R Z6789 u108 108),Z1931,Z1931⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨Z479,Z4394,Z479,Z479⟩,⟨(R u121 Z1280 121),Z5429,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R Z6986 u88 88),Z2194,Z2194⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z598 u108 108),Z4744,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1475,(R Z5664 u36 36),Z1475,Z1475⟩,⟨Z2405,Z7228,Z2405,Z2405⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),Z4977,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1782,(R Z5986 u88 88),Z1782,Z1782⟩,Z2659⟩,⟨⟨(R u7 Z317 7),(R Z3927 u36 36),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1107,Z5316,Z1107,Z1107⟩,⟨(R u7 Z1981 7),(R Z6879 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2857 120)⟩,⟨⟨Z503,(R Z4505 u36 36),Z503,Z503⟩,⟨Z1343,Z5466,Z1343,Z1343⟩,⟨(R Z2237 u108 108),Z7043,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u126 Z3206 126)⟩,⟨⟨Z663,Z4795,Z663,Z663⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5685 u36 36),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2454,Z7300,Z2454,Z2454⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),Z5025,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1847,Z6146,Z1847,Z1847⟩,(R u84 Z2702 84)⟩,⟨⟨(R u7 Z343 7),Z4199,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R Z5356 u36 36),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u36 36),Z6898,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z549,Z4603,Z549,Z549⟩,⟨Z1376,Z5497,Z1376,Z1376⟩,⟨Z2310,(R Z7090 u104 104),Z2310,Z2310⟩,Z3317⟩,⟨⟨(R u7 Z707 7),(R Z4839 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5734,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2507,Z7409,Z2507,Z2507⟩,Z3550⟩⟩,⟨⟨⟨Z189,Z3801,Z189,Z189⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5210 u36 36),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1898,Z6713,Z1898,Z1898⟩,Z2748⟩,⟨⟨(R u65 Z431 65),Z4298,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5390,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2123 121),Z6939,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z566,Z4659,Z566,Z566⟩,⟨Z1410,Z5560,Z1410,Z1410⟩,⟨(R Z2345 u125 125),(R Z7148 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3372⟩,⟨⟨(R Z782 u32 32),Z4871,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1689 65),Z5770,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7628 u108 108),Z2560,Z2560⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3606,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z797,Z4884,Z797,Z797⟩,⟨(R u65 Z1700 65),Z5789,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7673 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3809,Z247,Z247⟩,⟨Z1023,Z5228,Z1023,Z1023⟩,⟨Z1905,Z6731,Z1905,Z1905⟩,(R Z2766 u125 125)⟩,⟨⟨Z453,(R Z4322 u36 36),Z453,Z453⟩,⟨(R u57 Z1248 57),Z5398,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6959,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z573,Z4685,Z573,Z573⟩,⟨(R u96 Z1426 96),Z5579,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u126 Z2382 126),(R (R Z7163 u104 104) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4948,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z5833,Z1752,Z1752⟩,Z2635⟩,⟨⟨(R Z298 u69 69),Z3860,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1073 u69 69),Z5283,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1956,Z6804,Z1956,Z1956⟩,Z2837⟩,⟨⟨Z485,(R Z4470 u36 36),Z485,Z485⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5447 u36 36),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2212,(R Z6996 u104 104),Z2212,Z2212⟩,(R u121 Z3060 121)⟩,⟨⟨Z632,Z4774,Z632,Z632⟩,⟨Z1487,(R Z5670 u36 36),Z1487,Z1487⟩,⟨(R Z2427 u63 63),(R Z7253 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R Z4995 u36 36),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1793,(R Z6014 u108 108),Z1793,Z1793⟩,Z2664⟩,⟨⟨(R u71 Z329 71),Z4021,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,Z5323,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6887,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2863⟩,⟨⟨Z518,Z4546,Z518,Z518⟩,⟨Z1358,Z5476,Z1358,Z1358⟩,⟨Z2243,Z7055,Z2243,Z2243⟩,(R u127 Z3254 127)⟩,⟨⟨Z679,Z4804,Z679,Z679⟩,⟨(R u126 Z1546 126),(R Z5693 u36 36),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 Z2464 64),Z7333,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3517⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3775,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z969,Z5037,Z969,Z969⟩,⟨(R (R Z1866 u104 104) u108 108),Z6270,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u120 Z2709 120)⟩,⟨⟨(R (R Z386 u88 88) u104 104),Z4226,(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R u7 Z1149 7),Z5366,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z6906 u88 88),Z2083,Z2083⟩,(R u57 Z2946 57)⟩,⟨⟨Z554,Z4627,Z554,Z554⟩,⟨Z1385,(R Z5523 u36 36),Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),Z7112,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3326⟩,⟨⟨(R u7 Z719 7),(R Z4844 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1638 96),Z5748,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2522 57),Z7502,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z801 96),Z4896,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1712,Z5796,Z1712,Z1712⟩,⟨Z2608,Z7677,Z2608,Z2608⟩⟩,⟨⟨Z268,Z3824,Z268,Z268⟩,⟨Z1038,(R Z5249 u36 36),Z1038,Z1038⟩,⟨(R Z1920 u69 69),(R Z6744 u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2771 u125 125)⟩,⟨⟨Z461,Z4362,Z461,Z461⟩,⟨(R u121 Z1268 121),Z5408,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2183 u108 108),Z6975,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u57 Z3021 57)⟩,⟨⟨Z580,Z4703,Z580,Z580⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5655 u36 36),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u126 Z2390 126),(R Z7198 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3422⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨(R u65 Z854 65),Z4955,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,Z5843,Z1759,Z1759⟩,Z2649⟩,⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z5293,Z1077,Z1077⟩,⟨(R Z1971 u104 104),(R Z6818 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨Z489,(R Z4478 u36 36),Z489,Z489⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5452 u36 36),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2228,Z7016,Z2228,Z2228⟩,Z3091⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4784,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1497 u125 125),(R Z5675 u36 36),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2432,(R Z7268 u108 108),Z2432,Z2432⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,(R Z5000 u36 36),Z909,Z909⟩,⟨Z1799,(R Z6086 u108 108),Z1799,Z1799⟩,(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨⟨(R u7 Z335 7),Z4042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u88 88),Z5334,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1997 7),Z6891,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z540 u79 79),Z4563,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1365,Z5483,Z1365,Z1365⟩,⟨Z2249,Z7075,Z2249,Z2249⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z685,Z4811,Z685,Z685⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5700 u36 36),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u64 Z2474 64),(R Z7347 u88 88),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3782,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),Z5049,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6434 u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2719⟩,⟨⟨(R u65 Z418 65),Z4254,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5375,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),(R Z6913 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2951 121)⟩,⟨⟨Z558,Z4643,Z558,Z558⟩,⟨Z1390,(R Z5527 u36 36),Z1390,Z1390⟩,⟨Z2330,(R Z7122 u88 88),Z2330,Z2330⟩,Z3341⟩,⟨⟨(R u7 Z725 7),Z4859,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5757,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R u121 Z2542 121),Z7509,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u79 79),Z4935,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1731,Z5805,Z1731,Z1731⟩,⟨Z2616,(R (R Z7728 u88 88) u108 108),Z2616,Z2616⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1049,(R Z5253 u36 36),Z1049,Z1049⟩,⟨Z1924,(R Z6760 u108 108),Z1924,Z1924⟩,(R u126 Z2807 126)⟩,⟨⟨Z473,(R Z4375 u36 36),Z473,Z473⟩,⟨(R u121 Z1276 121),Z5420,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u108 108),Z6979,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z594 u108 108),Z4736,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5659 u36 36),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2396,Z7217,Z2396,Z2396⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,Z4962,Z882,Z882⟩,⟨Z1763,Z5858,Z1763,Z1763⟩,Z2656⟩,⟨⟨(R u7 Z314 7),Z3881,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5305,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1975,(R Z6852 u108 108),Z1975,Z1975⟩,(R u120 Z2854 120)⟩,⟨⟨Z493,(R Z4494 u36 36),Z493,Z493⟩,⟨Z1339,Z5460,Z1339,Z1339⟩,⟨Z2234,(R Z7032 u108 108),Z2234,Z2234⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z653,Z4792,Z653,Z653⟩,⟨(R u126 Z1533 126),(R Z5681 u36 36),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 Z2441 127),(R (R Z7283 u104 104) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z5017,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1815,Z6122,Z1815,Z1815⟩,(R u120 Z2698 120)⟩,⟨⟨(R u7 Z340 7),Z4114,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5353 u36 36),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z6895,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩,⟨⟨Z546,Z4582,Z546,Z546⟩,⟨Z1372,Z5490,Z1372,Z1372⟩,⟨Z2258,(R Z7084 u88 88),Z2258,Z2258⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z702,Z4820,Z702,Z702⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5730,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7387,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3546⟩⟩,⟨⟨⟨Z185,Z3793,Z185,Z185⟩,⟨(R u84 Z1011 84),Z5202,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1895,Z6578,Z1895,Z1895⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u65 Z427 65),Z4283,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5383,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2117 121),Z6926,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z563,Z4654,Z563,Z563⟩,⟨Z1397,Z5544,Z1397,Z1397⟩,⟨Z2339,Z7145,Z2339,Z2339⟩,Z3355⟩,⟨⟨(R Z779 u32 32),Z4866,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1663 1),Z5766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z7533,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4943,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5818,Z1746,Z1746⟩,⟨Z2623,(R Z7754 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R Z294 u69 69),Z3841,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1064,Z5266,Z1064,Z1064⟩,⟨Z1937,Z6791,Z1937,Z1937⟩,(R u126 Z2815 126)⟩,⟨⟨Z480,Z4399,Z480,Z480⟩,⟨Z1282,(R Z5443 u36 36),Z1282,Z1282⟩,⟨Z2196,(R (R Z6988 u88 88) u108 108),Z2196,Z2196⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z599,Z4745,Z599,Z599⟩,⟨Z1478,(R Z5665 u36 36),Z1478,Z1478⟩,⟨Z2412,Z7232,Z2412,Z2412⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R Z4991 u36 36),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1787 u36 36),Z5994,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2660⟩,⟨⟨(R u71 Z319 71),Z3947,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z5317,Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z6883,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2858 120)⟩,⟨⟨Z509,(R Z4506 u36 36),Z509,Z509⟩,⟨Z1346,Z5471,Z1346,Z1346⟩,⟨(R Z2238 u108 108),Z7044,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4797,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5687 u36 36),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2459,Z7308,Z2459,Z2459⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z5027,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,(R Z6150 u104 104),Z1848,Z1848⟩,(R u120 Z2704 120)⟩,⟨⟨(R u7 Z344 7),(R Z4206 u36 36),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5357 u36 36),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6899,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u57 Z2939 57)⟩,⟨⟨Z550,Z4607,Z550,Z550⟩,⟨Z1377,Z5501,Z1377,Z1377⟩,⟨Z2313,(R Z7091 u108 108),Z2313,Z2313⟩,Z3318⟩,⟨⟨(R u7 Z710 7),(R Z4840 u36 36),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1592 127),Z5736,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2509 57),Z7428,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5211,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1899,Z6717,Z1899,Z1899⟩,Z2757⟩,⟨⟨Z436,Z4299,Z436,Z436⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5391,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2125 121),Z6947,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z568,Z4666,Z568,Z568⟩,⟨(R (R Z1415 u20 20) u32 32),Z5566,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R Z2346 u125 125),Z7149,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3373⟩,⟨⟨(R Z783 u32 32),Z4872,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2563,(R Z7633 u88 88),Z2563,Z2563⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z798 96),Z4885,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1701 65),Z5790,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7674 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z262,Z3818,Z262,Z262⟩,⟨Z1027,Z5233,Z1027,Z1027⟩,⟨Z1908,Z6733,Z1908,Z1908⟩,(R Z2767 u125 125)⟩,⟨⟨Z456,Z4330,Z456,Z456⟩,⟨(R u57 Z1250 57),Z5399,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6965,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z575,Z4686,Z575,Z575⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5582,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2384 126),(R Z7168 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4950,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,Z5838,Z1753,Z1753⟩,Z2642⟩,⟨⟨(R u7 Z302 7),Z3861,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1074 u69 69),Z5285,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1957,Z6811,Z1957,Z1957⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨Z486,(R Z4473 u36 36),Z486,Z486⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5448 u36 36),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2213,Z6999,Z2213,Z2213⟩,Z3071⟩,⟨⟨Z635,Z4775,Z635,Z635⟩,⟨Z1490,(R Z5672 u36 36),Z1490,Z1490⟩,⟨Z2428,(R Z7261 u108 108),Z2428,Z2428⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),(R Z4996 u36 36),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1794,Z6030,Z1794,Z1794⟩,Z2665⟩,⟨⟨(R u71 Z332 71),Z4022,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u88 88),Z5325,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1993 7),Z6888,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2864⟩,⟨⟨Z519,Z4547,Z519,Z519⟩,⟨Z1362,Z5479,Z1362,Z1362⟩,⟨Z2245,Z7061,Z2245,Z2245⟩,(R u127 Z3255 127)⟩,⟨⟨Z680,Z4806,Z680,Z680⟩,⟨Z1553,(R Z5694 u36 36),Z1553,Z1553⟩,⟨(R u64 Z2471 64),Z7335,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3776,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z998 84),Z5038,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1867 u104 104),Z6326,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u120 (R u84 Z2710 84) 120)⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨(R u71 Z1167 71),Z5369,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6909,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z555,Z4631,Z555,Z555⟩,⟨Z1387,(R Z5524 u36 36),Z1387,Z1387⟩,⟨(R Z2321 u61 61),(R Z7113 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3327⟩,⟨⟨(R u7 Z720 7),(R Z4845 u36 36),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1644 96),Z5754,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2535 121),Z7506,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,Z4899,Z802,Z802⟩,⟨Z1718,Z5797,Z1718,Z1718⟩,⟨Z2611,(R Z7683 u108 108),Z2611,Z2611⟩⟩,⟨⟨Z269,Z3825,Z269,Z269⟩,⟨Z1041,(R Z5250 u36 36),Z1041,Z1041⟩,⟨(R Z1921 u69 69),Z6749,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨Z467,Z4363,Z467,Z467⟩,⟨(R u121 Z1270 121),Z5410,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u108 108),Z6976,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u57 Z3022 57)⟩,⟨⟨Z583,Z4714,Z583,Z583⟩,⟨Z1447,(R Z5656 u36 36),Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z7203,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4956,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z5845,Z1760,Z1760⟩,Z2651⟩,⟨⟨(R u7 Z308 7),Z3866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5294,Z1079,Z1079⟩,⟨(R Z1972 u104 104),Z6823,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2851 u63 63)⟩,⟨⟨Z490,(R Z4486 u36 36),Z490,Z490⟩,⟨Z1322,Z5454,Z1322,Z1322⟩,⟨Z2230,(R Z7022 u104 104),Z2230,Z2230⟩,(R Z3095 u58 58)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4787 u36 36),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1498 u125 125),(R Z5676 u36 36),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2433 127),(R Z7274 u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3469⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z915,Z5014,Z915,Z915⟩,⟨Z1808,Z6106,Z1808,Z1808⟩,(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,⟨⟨(R u7 Z336 7),Z4043,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u88 88),Z5335,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2016 71),Z6892,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z2869 127)⟩,⟨⟨(R Z541 u79 79),Z4567,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1366,Z5486,Z1366,Z1366⟩,⟨Z2252,(R Z7077 u104 104),Z2252,Z2252⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z689,(R Z4814 u36 36),Z689,Z689⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5703 u36 36),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2484,Z7356,Z2484,Z2484⟩,Z3533⟩⟩,⟨⟨⟨Z182,Z3783,Z182,Z182⟩,⟨(R u84 Z1005 84),Z5052,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1871,(R Z6478 u108 108),Z1871,Z1871⟩,Z2735⟩,⟨⟨(R u65 Z421 65),(R Z4266 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5376,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),Z6919,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2952 121)⟩,⟨⟨Z560,Z4649,Z560,Z560⟩,⟨Z1392,(R Z5528 u36 36),Z1392,Z1392⟩,⟨Z2332,(R (R Z7123 u88 88) u104 104),Z2332,Z2332⟩,Z3351⟩,⟨⟨Z758,Z4861,Z758,Z758⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5759,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R u121 Z2544 121),Z7510,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4937,Z811,Z811⟩,⟨Z1732,Z5809,Z1732,Z1732⟩,⟨Z2618,Z7742,Z2618,Z2618⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨Z1051,(R Z5254 u36 36),Z1051,Z1051⟩,⟨Z1925,Z6767,Z1925,Z1925⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨Z476,Z4383,Z476,Z476⟩,⟨(R u121 Z1277 121),Z5424,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6980,Z2189,Z2189⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z596 u108 108),(R Z4739 u36 36),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5661 u36 36),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,(R Z7223 u108 108),Z2401,Z2401⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z4964,Z883,Z883⟩,⟨Z1764,Z5864,Z1764,Z1764⟩,Z2657⟩,⟨⟨(R u7 Z315 7),Z3890,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5308,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),Z6867,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u120 Z2855 120)⟩,⟨⟨Z496,(R Z4495 u36 36),Z496,Z496⟩,⟨Z1340,Z5462,Z1340,Z1340⟩,⟨Z2235,Z7038,Z2235,Z2235⟩,(R u126 Z3204 126)⟩,⟨⟨Z654,Z4793,Z654,Z654⟩,⟨(R u126 Z1535 126),(R Z5682 u36 36),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2444 127),(R Z7287 u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),Z5019,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1816,(R Z6126 u88 88),Z1816,Z1816⟩,(R u120 (R u84 Z2699 84) 120)⟩,⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5354 u36 36),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z6896 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128)⟩,⟨⟨Z547,Z4583,Z547,Z547⟩,⟨Z1373,Z5492,Z1373,Z1373⟩,⟨Z2261,Z7087,Z2261,Z2261⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z703,Z4824,Z703,Z703⟩,⟨(R u96 Z1584 96),Z5732,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z7399,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3547⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3795,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1012 84),Z5203,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1896,(R (R Z6674 u104 104) u108 108),Z1896,Z1896⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u65 Z428 65),Z4286,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5386,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),Z6931,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z564,Z4655,Z564,Z564⟩,⟨Z1398,Z5549,Z1398,Z1398⟩,⟨(R Z2342 u125 125),Z7146,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3357⟩,⟨⟨Z780,Z4869,Z780,Z780⟩,⟨(R u1 Z1666 1),Z5768,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R Z7542 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4944,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,Z5821,Z1749,Z1749⟩,⟨Z2629,(R Z7761 u104 104),Z2629,Z2629⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1067,Z5270,Z1067,Z1067⟩,⟨(R (R Z1948 u46 46) u54 54),Z6794,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z2816 126)⟩,⟨⟨Z481,Z4407,Z481,Z481⟩,⟨Z1288,(R Z5444 u36 36),Z1288,Z1288⟩,⟨Z2198,(R Z6990 u88 88),Z2198,Z2198⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z609,Z4747,Z609,Z609⟩,⟨Z1481,(R Z5666 u36 36),Z1481,Z1481⟩,⟨Z2423,(R Z7234 u108 108),Z2423,Z2423⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R Z4992 u36 36),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1788 u36 36),Z6002,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2661⟩,⟨⟨(R u71 Z321 71),Z3983,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1109,Z5320,Z1109,Z1109⟩,⟨(R u7 Z1986 7),Z6884,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨Z514,(R Z4507 u36 36),Z514,Z514⟩,⟨Z1347,Z5473,Z1347,Z1347⟩,⟨(R Z2239 u108 108),Z7045,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4801 u36 36),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5688 u36 36),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2461,Z7314,Z2461,Z2461⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),Z5030,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1854,(R Z6154 u108 108),Z1854,Z1854⟩,(R u120 (R u84 Z2705 84) 120)⟩,⟨⟨(R u71 Z361 71),(R Z4207 u36 36),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5358 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),Z6900,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z2940 57)⟩,⟨⟨Z551,Z4615,Z551,Z551⟩,⟨Z1378,Z5504,Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7103 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R u7 Z713 7),(R Z4841 u36 36),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1594 127),Z5741,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2512 57),Z7432,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5215,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1900,Z6719,Z1900,Z1900⟩,Z2758⟩,⟨⟨Z440,Z4305,Z440,Z440⟩,⟨Z1235,Z5393,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6953,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z569,Z4667,Z569,Z569⟩,⟨(R (R Z1419 u20 20) u32 32),Z5567,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R Z2347 u125 125),(R Z7154 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3382⟩,⟨⟨(R Z784 u32 32),Z4874,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1694 65),Z5777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z7637 u88 88),Z2576,Z2576⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30392 ok30392)
