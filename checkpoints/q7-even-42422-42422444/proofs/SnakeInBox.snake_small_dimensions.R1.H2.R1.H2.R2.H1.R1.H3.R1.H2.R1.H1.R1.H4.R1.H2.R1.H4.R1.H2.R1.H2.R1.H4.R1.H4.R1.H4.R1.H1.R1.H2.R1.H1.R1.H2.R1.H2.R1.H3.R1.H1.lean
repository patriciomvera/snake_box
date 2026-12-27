import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s43090 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1720444884026638398) (lf 8191327228716233981974) (lf 90117)) (node (lf 1017911383730471075) (lf 1144013270459334708) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 125907840311491) (lf 8855211866882985787432) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 8486511192379956658252) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1138699) (lf 3391789) (lf 8781587024572645507120) (lf 1138699)) (node (lf 102816082665643) (lf 11543314476) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509461699) (lf 1008900880974020652) (lf 129206509461699) (lf 129206509461699)) (node (lf 127008828350631) (lf 9150621013826612281444) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456909) (lf 3375461) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607919) (lf 139651667968076) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353681) (lf 9150593965840568942644) (lf 132506252353681) (lf 132506252353681)) (node (lf 129207851638955) (lf 8781397851398063046664) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 18143888236557) (lf 1105992) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 7527109337371195686940) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769431) (lf 8486466149786613104704) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192074449) (lf 7969786150348663422988) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1138823) (lf 3482023) (lf 8781695102167609573408) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1008918473160097799) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687883331) (lf 918826688061177896) (lf 56630687883331) (lf 56630687883331)) (node (lf 6778806339) (lf 9150548947436481200212) (lf 6778806339) (lf 6778806339))) (node (node (lf 112710479126669) (lf 3277113) (lf 8781695123058330501190) (lf 112710479126669)) (node (lf 1351106279510458380) (lf 117659824472116) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323589) (lf 9150593961442522431532) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642343) (lf 1103509461987557396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 3539307) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827363070096) (lf 125359358771296) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1728707) (lf 954865381221662778) (lf 1728707) (lf 1728707)) (node (lf 8855504637150434525356) (lf 8191291192222633558024) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 4228128799) (lf 15704612970) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 1026906483658915868) (lf 106115691405471) (lf 106115691405471)) (node (lf 136354476007638) (lf 1053954470104891464) (lf 136354476007638) (lf 136354476007638)) (node (lf 1666396739890462770) (lf 6125012668180596998164) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 909823886718533668) (lf 1409392645)) (node (lf 3288670247) (lf 98966515908636) (lf 3288670247) (lf 3288670247)) (node (lf 48933166964805) (lf 8855392010868080934952) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603336999258325028) (lf 9150639019429028773972) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385055) (lf 3227973) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 131953878499386) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 8633941016587685855284) (lf 6375989319) (lf 6375989319)) (node (lf 108807456308923179341512744) (lf 6272559592575707807752) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566751380) (lf 136355146301546) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106488855) (lf 8412724206189379584058) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192090831) (lf 7305577262904345001996) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14966579351) (lf 1026906486007955484) (lf 14966579351) (lf 14966579351)) (node (lf 4362592289) (lf 8412670146501176623132) (lf 4362592289) (lf 4362592289)) (node (lf 630813) (lf 1117010363385823304) (lf 630813) (lf 630813)) (node (lf 2023543) (lf 882786895388770324) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1237127) (lf 3293473) (lf 8560081975002093977638) (lf 1237127)) (node (lf 97318121824393) (lf 102265856147496) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933703852041) (lf 9150666016837537234984) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 9372026971011221946454) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (node (lf 62125695688749) (lf 14362001480) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 8855355988668131672116) (lf 62127843434569) (lf 62127843434569)) (node (lf 1117020816129425576) (lf 6125039683181291503624) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1269787) (lf 10470121500) (lf 1269787) (lf 1269787)) (node (lf 8120606761) (lf 7822194192156302082076) (lf 8120606761) (lf 8120606761)) (node (lf 122609976631447) (lf 7896125303430559924288) (lf 122609976631447) (lf 122609976631447)) (node (lf 8855513644349823500462) (lf 7969687071156861091852) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 123708011454609) (lf 1035920282600914984) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 8486529180390187106332) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862871) (lf 1117021358502264904) (lf 140202833862871) (lf 140202833862871)) (node (lf 2023639) (lf 8560181044298291658772) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 155659) (lf 140204310257855) (lf 7231844337501482516506) (lf 155659)) (node (lf 29140078370853) (lf 963875882433953856) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 7822230227550390878248) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025179345) (lf 9371954907919625748556) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 614411) (lf 3211569) (lf 8560181070686570725444) (lf 614411)) (node (lf 129205167022243) (lf 123156845821996) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 135805189808295) (lf 9150666049822886068324) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940553) (lf 3506533) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 126458065109076) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670224) (lf 9150611980239078457396) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1062978719843958954) (lf 7305703361494888349704) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 88521223397525) (lf 14228217940) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 7527136358968959959068) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 8412724209487914467392) (lf 66526426865737) (lf 66526426865737)) (node (lf 132507057856689) (lf 8781587004781436207116) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1204363) (lf 3260681) (lf 936839987327189028) (lf 1204363)) (node (lf 11342766243) (lf 1008922874092453972) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821732469624815622) (lf 1035920280117641256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369789635) (lf 8855446078252865290324) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 3473723) (lf 8781650092559614853200) (lf 112711552835717)) (node (lf 130304007577741) (lf 128654940913716) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 837768491569725492) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66527500754985) (lf 1103509465208782916) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161207443) (lf 3309935) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 136354475212896) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 1053944574500208698) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 62129856929871) (lf 8560262102494514708488) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6375596059) (lf 16644137080) (lf 6375596059) (lf 6375596059)) (node (lf 17114341567) (lf 1116978477548503068) (lf 17114341567) (lf 17114341567)) (node (lf 14966939803) (lf 963886874261880904) (lf 14966939803) (lf 14966939803)) (node (lf 2007219) (lf 7674539170375017906196) (lf 2007219) (lf 2007219)))) (node (node (node (lf 9463472261) (lf 3277079) (lf 1044931877552914468) (lf 9463472261)) (node (lf 7046766631) (lf 112160655638556) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874311) (lf 8412724196293774934056) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307497681093) (lf 9372062998708729348180) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1187979) (lf 3260743) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 112163071557696) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 918833285130944564) (lf 14027448519) (lf 14027448519)) (node (lf 136904835916005) (lf 7453151213295266594824) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 954862087049461892) (lf 3449251) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819161239) (lf 139654620758136) (lf 12819161239) (lf 12819161239)) (node (lf 65427317907479) (lf 9371972912422530613306) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507192058031) (lf 8191020978444014092300) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 53330676293661) (lf 1144000076588236828) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 9150539909450900865052) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690001951) (lf 1080987063388209224) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523800679) (lf 7969741118750436147220) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 9740061023700435124228) (lf 3162407) (lf 8191246172719034187814) (lf 9740061023700435124228)) (node (lf 96768366002312) (lf 116559507521576) (lf 96768366002312) (lf 96768366002312)) (node (lf 99135754527523827993837576) (lf 8264952087519248678956) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108203214755541699262988326) (lf 9371972933313251541088) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1140957193) (lf 3391829) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446953) (lf 15704342600) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192781) (lf 8265096207105371308084) (lf 62128917192781) (lf 62128917192781)) (node (lf 61030076604459) (lf 882780298319003656) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10404098780955983101962) (lf 11543085063) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1531963) (lf 9150359765465805717532) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 8855355995265201438784) (lf 135804653068439) (lf 135804653068439)) (node (lf 1974385) (lf 7231844329804901122060) (lf 1974385) (lf 1974385))) (node (node (lf 8265006124671624773776) (lf 1080956278874701864) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 9150620974244193681436) (lf 15235342531) (lf 15235342531)) (node (lf 17114587351) (lf 1144050653250650184) (lf 17114587351) (lf 17114587351)) (node (lf 1121531563521933528) (lf 8560226080294565445652) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 548883) (lf 140204243140798) (lf 747685501624156192) (lf 548883)) (node (lf 55528894341157) (lf 112159514787912) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 9150395800859894513704) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709958062288) (lf 9150621000632472748108) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1663115) (lf 3326257) (lf 7969930297422576746566) (lf 1663115)) (node (lf 8633913990596238000266) (lf 131952938975276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 9150503889449974857772) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 9150666050922397696102) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7674638256168252833928) (lf 3424615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607913) (lf 139652204838996) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839151123) (lf 9150639001836842729524) (lf 5839151123) (lf 5839151123)) (node (lf 15906726093) (lf 8560172030501967134728) (lf 15906726093) (lf 15906726093))) (node (node (lf 720662262378037388) (lf 15033491552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705583) (lf 8486367050803601473564) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622509781) (lf 8634103152771341254720) (lf 123709622509781) (lf 123709622509781)) (node (lf 1085498367919587504) (lf 675621310382129172) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1597587) (lf 3244301) (lf 891806189405683748) (lf 1597587)) (node (lf 15503515811) (lf 1144030862645379156) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 7822338313941447966760) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007331) (lf 8855464092651374805076) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 3309887) (lf 8781695136252470034526) (lf 7527046280383705464964)) (node (lf 129753983303820) (lf 105565599039546) (lf 129753983303820) (lf 129753983303820)) (node (lf 1695823) (lf 8855274923874838855732) (lf 1695823) (lf 1695823)) (node (lf 66527500738633) (lf 5903588682303826657288) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109380) (lf 8265060181606887161914) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 61030076833871) (lf 5682263784414951669772) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805829787) (lf 85771235688476) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 8265060165114212745244) (lf 12819325087) (lf 12819325087)) (node (lf 14899822746) (lf 1053958868151468104) (lf 14899822746) (lf 14899822746)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13221601413) (lf 3195163) (lf 1044942872669356068) (lf 13221601413)) (node (lf 57727649128485) (lf 125354795368476) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 9150593959243499175976) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099005867797004484) (lf 9371954913417183887446) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1695889) (lf 3457353) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1080962874132201524) (lf 14966972619) (lf 14966972619)) (node (lf 136904835915945) (lf 5682272789415183171592) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10256777031044682629126) (lf 3219847) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465551376534) (lf 7822176177757792567324) (lf 104465551376534) (lf 104465551376534)) (node (lf 119311441748167) (lf 918839882200711232) (lf 119311441748167) (lf 119311441748167)) (node (lf 131407411994831) (lf 6124994649384040972300) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10625756967207516225552) (lf 864783491727163403) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115624206496) (lf 9150548916650155622428) (lf 106115624206496) (lf 106115624206496)) (node (lf 12913288357932668928030) (lf 1080989262411497544) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 16712130791) (lf 7305703368091958116372) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9740205152083120300038) (lf 3309863) (lf 7969786166841337839658) (lf 9740205152083120300038)) (node (lf 127555161366664) (lf 126455112319016) (lf 127555161366664) (lf 127555161366664)) (node (lf 12175328513094859710474) (lf 837764093523214380) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 128108608643239) (lf 9371981940512506298464) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 2214731785) (lf 3490135) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 116561923440716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 9150539922645040398388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1630361895557480490) (lf 1044909887320260616) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 102814874558611) (lf 12080701492) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 7896017197248293535772) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076770979996205891734) (lf 8265096213702441074752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129454063665) (lf 891789696731217932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2617548835) (lf 864790093830291508) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9372026939125384740892) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 8634031101774372962380) (lf 140202699579599) (lf 140202699579599)) (node (lf 136905574121688) (lf 8781695095570539806740) (lf 136905574121688) (lf 136905574121688))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 7674737335355692335136) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 126452897726536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 864783492264230952) (lf 1630279) (lf 1630279)) (node (lf 123709555343520) (lf 9372062994310682837068) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81000833945388945089052676) (lf 3473717) (lf 8191327255104513048646) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 105565196386356) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 9371900847131911159852) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243941) (lf 9372063014101892137072) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 128657222615126) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916691) (lf 7822284280641524072506) (lf 14295916691) (lf 14295916691)) (node (lf 16175177901) (lf 8191246156226359771144) (lf 16175177901) (lf 16175177901))) (node (node (lf 87971467526284) (lf 15301959780) (lf 87971467526284) (lf 87971467526284)) (node (lf 11732696719620923834398) (lf 918820090991411228) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1117015867454570708) (lf 963882476215304264) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947)))) (node (node (node (lf 872488965) (lf 3260687) (lf 1044928579017981988) (lf 872488965)) (node (lf 26940786663461) (lf 1144031961552699403) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 8633995053186144632872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 8855473099850629562452) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 3522881) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 7822284277342989189172) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642281) (lf 5534689829625983565832) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187605) (lf 131956831289446) (lf 3557187605) (lf 3557187605)) (node (lf 1098997070629994644) (lf 9150503897146556252218) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 110621361578709332299202606) (lf 6272559594774731063308) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671579287) (lf 954848891969896476) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 8855355975473992138780) (lf 17114325151) (lf 17114325151)) (node (lf 794701) (lf 1008923970718318664) (lf 794701) (lf 794701)) (node (lf 2040053) (lf 7969714097152671875092) (lf 2040053) (lf 2040053)))) (node (node (node (lf 188423) (lf 3178785) (lf 1071971067906097188) (lf 188423)) (node (lf 3288670217) (lf 136349911810076) (lf 3288670217) (lf 3288670217)) (node (lf 57730333745221) (lf 8855464068462118993960) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616135) (lf 8634112172065223917654) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302663) (lf 3244363) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 136352327729216) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 7896125296833490157620) (lf 16040845519) (lf 16040845519)) (node (lf 136905372803241) (lf 7674521149379438624776) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 135252682260630) (lf 6641602571436743295004) (lf 135252682260630) (lf 135252682260630)) (node (lf 135804250415303) (lf 1026926274868215872) (lf 135804250415303) (lf 135804250415303)) (node (lf 140203773452495) (lf 6125012663782550487052) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 123708011454623) (lf 92368305455144) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 8634085118581622439964) (lf 5033730115) (lf 5033730115)) (node (lf 15101321423) (lf 1080990361923141704) (lf 15101321423) (lf 15101321423)) (node (lf 17114783959) (lf 7674728321559367811092) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 756683911430455428) (lf 3244331) (lf 8560262121186212380714) (lf 756683911430455428)) (node (lf 58827831877675) (lf 139649252048936) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980291) (lf 8486367059599694495788) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288199) (lf 9150666047623862812768) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436088337) (lf 3318163) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 126457528238156) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353743) (lf 8855401024664405458996) (lf 132506252353743) (lf 132506252353743)) (node (lf 130307900137643) (lf 7305658325498614562824) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12550627475) (lf 12885426183) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 8633886960198017777692) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348821) (lf 8855392024062220468288) (lf 53332287348821) (lf 53332287348821)) (node (lf 1657386792259289136) (lf 1044912086343516172) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12013854883) (lf 1008905281637974068) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 7527046293573482151976) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 8265105227498765598796) (lf 6510338129) (lf 6510338129)) (node (lf 69826438225983) (lf 882787994900398102) (lf 69826438225983) (lf 69826438225983)))))) (node (node (node (node (node (lf 155653) (lf 14093884494345342271550) (lf 720660605190799386) (lf 155653)) (node (lf 29140078338083) (lf 102263910105146) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182403) (lf 9371720700947792756776) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510223393) (lf 8634085144969901506636) (lf 6510223393) (lf 6510223393))) (node (node (lf 106507) (lf 3440941) (lf 8781695110963702595632) (lf 106507)) (node (lf 129204361732267) (lf 112161729380396) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772278987) (lf 1026915279751938092) (lf 15772278987) (lf 15772278987)) (node (lf 135805726941383) (lf 9371981942711529554020) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940557) (lf 3391845) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766697) (lf 117661971955796) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670284) (lf 9371954894725486215220) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1071986469458690250) (lf 6494019600652427411464) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 15944730714125) (lf 1138760) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 8264979100320919928860) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882121) (lf 8634040102376557953088) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507192074417) (lf 8560081960708442816524) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1204359) (lf 3178761) (lf 792724797103849508) (lf 1204359)) (node (lf 10847144904496058220550) (lf 1008918473160097803) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 954855485617012776) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181492323) (lf 8412724220483030745172) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 3309881) (lf 7969930299621600002122) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 123157382692916) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 9150611975841031946284) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454243913) (lf 134704670638116) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161191059) (lf 3162479) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1008908577555415098) (lf 1728659) (lf 1728659)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999))) (node (node (lf 6375612447) (lf 16107233392) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117051) (lf 1035913683047874588) (lf 140200686117051) (lf 140200686117051)) (node (lf 136354476007636) (lf 1080976068271767624) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023669) (lf 6272586620770541846548) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483134469) (lf 3162391) (lf 936845484885409828) (lf 2483134469)) (node (lf 26940786663433) (lf 102265050841116) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 9150539916047970631720) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603338648727093284) (lf 9371999948313946046548) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647199) (lf 3162439) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 8855301945472603127860) (lf 7449731143) (lf 7449731143)) (node (lf 108807751456828358694338600) (lf 6493920521460625080328) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 810733704834072708) (lf 3375481) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819259559) (lf 139653681234026) (lf 12819259559) (lf 12819259559)) (node (lf 52232641470535) (lf 8486511182484352008250) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192090799) (lf 7453151215494289850380) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14966841503) (lf 1053928083772227612) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 8486457122796149047324) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 1026943867054456904) (lf 1826911) (lf 1826911)) (node (lf 8523817079) (lf 891794094777729044) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1368199) (lf 3326241) (lf 7305793449980110340134) (lf 1368199)) (node (lf 128104984289447) (lf 105564391079976) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 9372026945722454507560) (lf 57729796874249) (lf 57729796874249)) (node (lf 65427854647335) (lf 9372062999808240975958) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695919) (lf 3244369) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 15033172040) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192783) (lf 9150503893848021368884) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621465768) (lf 747672307484622856) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 32437673631771) (lf 11275395112) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705065) (lf 8264916049926136627228) (lf 8120705065) (lf 8120705065)) (node (lf 118211661586583) (lf 8265060184905422045248) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372026984762365821102) (lf 720652908609404940) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 864779649745649808) (lf 1053934681110429736) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235326147) (lf 8855464061865049227292) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862863) (lf 1144042956669141064) (lf 140202833862863) (lf 140202833862863)) (node (lf 2039929) (lf 8781541973183208931348) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 286731) (lf 140203773386943) (lf 7305631313796454940698) (lf 286731)) (node (lf 55528357437477) (lf 1035933476472012864) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 8264952085320225423400) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179297) (lf 8855464088253328293964) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155211) (lf 3244337) (lf 7969930296323065118788) (lf 1155211)) (node (lf 6862972516324592599178) (lf 125355869110316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 8265060173910305767468) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394310) (lf 9372026978707803340900) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879587985) (lf 3539301) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 128657088397396) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653840) (lf 8855473082258443518004) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1071985919098699946) (lf 7305793433487435923464) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 88521223397517) (lf 14362402902) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244511) (lf 7822284264148849655836) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769417) (lf 8855446067257749012544) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507057660081) (lf 8191327223218675843084) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1335435) (lf 3293449) (lf 999890383049900068) (lf 1335435)) (node (lf 11745435815) (lf 1026937272333533268) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848774) (lf 1053934678895558696) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789603) (lf 9150593983432754987092) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 3162431) (lf 8781695128555888640080) (lf 112711552966797)) (node (lf 96768634470540) (lf 131953475846196) (lf 96768634470540) (lf 96768634470540)) (node (lf 1062963875027697804) (lf 7527109350565335220276) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528037642341) (lf 1103509466550960216) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013756563) (lf 3342703) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 139653010145376) (lf 1532083) (lf 1532083)) (node (lf 119311307530437) (lf 1080966172667084858) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826572574823) (lf 8560289124092278980616) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 4228112407) (lf 17046757502) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117039) (lf 1144000075715379228) (lf 140200686117039) (lf 140200686117039)) (node (lf 14161633435) (lf 1008922871206674504) (lf 14161633435) (lf 14161633435)) (node (lf 2023651) (lf 7969687075554907602964) (lf 2023651) (lf 2023651)))) (node (node (node (lf 10000343173) (lf 3293463) (lf 891820483057057828) (lf 10000343173)) (node (lf 57727112241161) (lf 116558702215196) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 8486511172588747358248) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132933) (lf 8412724221582542372950) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1187975) (lf 3293511) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 116561118134336) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 954862082686779444) (lf 14966989007) (lf 14966989007)) (node (lf 128108608659625) (lf 7674512142180183867400) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 954862087519248516) (lf 3473785) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16577454247) (lf 6346436651858344083484) (lf 16577454247) (lf 16577454247)) (node (lf 103367511432038939215151174) (lf 9150666026733141884986) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203907735759) (lf 8559955859918876213260) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10625612834976808796176) (lf 774711504212951080) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115624206496) (lf 9371900838335818137628) (lf 106115624206496) (lf 106115624206496)) (node (lf 69825498701855) (lf 1117015860944044104) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523800663) (lf 6494019607249497178132) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 9740205138888510980100) (lf 3211559) (lf 8191291208715307974694) (lf 9740205138888510980100)) (node (lf 127555161366694) (lf 117659019165736) (lf 127555161366694) (lf 127555161366694)) (node (lf 1663051) (lf 8412526040109193527340) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 8634112177562782056544) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 2214731789) (lf 3473749) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 16107044936) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192777) (lf 8412670159695316156468) (lf 62128917192777) (lf 62128917192777)) (node (lf 58830516477995) (lf 891787497707962376) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10404224882845061103626) (lf 11543830572) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576115755) (lf 810733699665920028) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002144061571270) (lf 9150503900445091135552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856913489) (lf 7305631306099873546252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1008911880453079184) (lf 1144006673658003496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 9371981903129110954012) (lf 14161633475) (lf 14161633475)) (node (lf 14967038111) (lf 8265096220299510841420) (lf 14967038111) (lf 14967038111)) (node (lf 136905708437736) (lf 8191327227616722354196) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 548899) (lf 140203706269886) (lf 882793492458536992) (lf 548899)) (node (lf 55528357404677) (lf 116557561364552) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026937276495052932) (lf 9371756729744811786280) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709958062240) (lf 9150639015030982262860) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1155085) (lf 3375413) (lf 8191291226307494019142) (lf 1155085)) (node (lf 8633913991695749628042) (lf 136350985551916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5167996941) (lf 8265096202707324796972) (lf 5167996941) (lf 5167996941)) (node (lf 9076870068535266164902) (lf 9372063008604333998182) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 123159664394326) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 9150666023434607001652) (lf 14430150867) (lf 14430150867)) (node (lf 15906726061) (lf 8781532959386884407304) (lf 15906726061) (lf 15906726061))) (node (node (lf 87971467575444) (lf 15033171979) (lf 87971467575444) (lf 87971467575444)) (node (lf 11732417495893935505438) (lf 8633941003393546321948) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136903762043093) (lf 8855473088855513284672) (lf 136903762043093) (lf 136903762043093)) (node (lf 1085498367919390896) (lf 6272568606372032331796) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1597603) (lf 3162383) (lf 909820588183601188) (lf 1597603)) (node (lf 15503581351) (lf 1008923970718318599) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 7896125290236420390952) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772442819) (lf 9150611997831264501844) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046286980976582794) (lf 3350935) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129754184654988) (lf 12482838586) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465227) (lf 9150422829054728552500) (lf 5436465227) (lf 5436465227)) (node (lf 66527500738601) (lf 630578717038575624) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109332) (lf 8412634134196832010298) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69826438324303) (lf 5903624713299868942348) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805829783) (lf 918820090991050759) (lf 10805829783) (lf 10805829783)) (node (lf 17114325179) (lf 8412634117704157593628) (lf 17114325179) (lf 17114325179)) (node (lf 14094516378) (lf 1080980466318344264) (lf 14094516378) (lf 14094516378)) (node (lf 1859763) (lf 6272613642368306118676) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13221666949) (lf 3244315) (lf 936857579513495588) (lf 13221666949)) (node (lf 2751766537) (lf 126454307012636) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852101) (lf 9371954888128416448552) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099008066820260036) (lf 8486529212276024311894) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1302667) (lf 3490121) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1116991671688036404) (lf 16040714443) (lf 16040714443)) (node (lf 136905372803301) (lf 6272568599774962565128) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1252047976952643590) (lf 3416479) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 135252682358950) (lf 8264898035527627112476) (lf 135252682358950) (lf 135252682358950)) (node (lf 119311441748119) (lf 954868679756546112) (lf 119311441748119) (lf 119311441748119)) (node (lf 131407411994799) (lf 6272568601973985820684) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10625756967207516209168) (lf 864783496760524840) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953452704) (lf 9371909845535072895004) (lf 12953452704) (lf 12953452704)) (node (lf 105785658228184424395685918) (lf 1117018059967332424) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16712130775) (lf 7969786154746709934100) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 92918464454789) (lf 3326247) (lf 8560081977201117233194) (lf 92918464454789)) (node (lf 1400875) (lf 128654135607336) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 9371783753541599313964) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805726957799) (lf 8855491120846208843872) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 3288473609) (lf 3342681) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 117661435084876) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 101553901350691461298454544) (lf 9371900851529957670964) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131407546245347) (lf 1071931485487136776) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10537361555) (lf 12080734260) (lf 10537361555) (lf 10537361555)) (node (lf 1414164371814563866) (lf 8264952078723155656732) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076798002144061472918) (lf 8412670166292385923136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1657386792662138960) (lf 909804095509135372) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2885984291) (lf 98965106786356) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 9372062967922403770396) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202699579551) (lf 8855392030659290234956) (lf 140202699579551) (lf 140202699579551)) (node (lf 2007277) (lf 747680004066017302) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8781587015776552484896) (lf 1204357)) (node (lf 1368103) (lf 128652189450312) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 8412580081105698816040) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859683) (lf 8265105231896812109908) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3522869) (lf 8560262136579375169606) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 12080185396) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 8265105209906579554348) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500755045) (lf 1103509461182251016) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3422740499) (lf 3391851) (lf 3422740499) (lf 3422740499)) (node (lf 8855234388183685070992) (lf 131955757547606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761491) (lf 8412580091001303466042) (lf 1761491) (lf 1761491)) (node (lf 15906676941) (lf 8560181037701221892104) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (node (lf 11732696719070832476190) (lf 954848888547246108) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123159866687700) (lf 1008918473160097864) (lf 123159866687700) (lf 123159866687700)) (node (lf 974899) (lf 8191029990041315360788) (lf 974899) (lf 974899)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 1071950177184858148) (lf 1409359877)) (node (lf 2751782949) (lf 1144050653854679160) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575865442438) (lf 9150503887250951602216) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731139018789) (lf 9150621005030519259220) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 7896071253637961613364) (lf 5302214727) (lf 5302214727)) (node (lf 62129453998121) (lf 5682263782215928414216) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525670547) (lf 3473779) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557072917) (lf 136354877866086) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 9371864826031473524794) (lf 1761367) (lf 1761367)) (node (lf 110621361574202983892762670) (lf 6493920523659648335884) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12819095707) (lf 954848892238331932) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 9150503880653881835548) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 794653) (lf 1026938369496236104) (lf 794653) (lf 794653)) (node (lf 2007269) (lf 747678904554389524) (lf 2007269) (lf 2007269)))) (node (node (node (lf 319495) (lf 3211553) (lf 1044953867785797668) (lf 319495)) (node (lf 7046832169) (lf 139648446742556) (lf 7046832169) (lf 7046832169)) (node (lf 48933166948361) (lf 9150611973642008690728) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616103) (lf 9150621006130030886998) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433735) (lf 3260747) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 139650862661696) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 8265060178308352278580) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621465828) (lf 8191029983444245594120) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 1107989973884518550) (lf 7084324429206577840156) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441649815) (lf 1035933474257174592) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203773452463) (lf 6272586616372495335436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106113677893777) (lf 963862688294420520) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 8855446047466539712540) (lf 5033746499) (lf 5033746499)) (node (lf 17114603743) (lf 1117019159478976584) (lf 17114603743) (lf 17114603743)) (node (lf 2089207) (lf 7969876226739257507860) (lf 2089207) (lf 2089207)))) (node (node (node (lf 92368171745412) (lf 3309867) (lf 8781695107665167712298) (lf 92368171745412)) (node (lf 90067113590792198824411146) (lf 98967589650476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 9371810775139363586092) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608413863) (lf 9372026976508780085344) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3342687) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 128656551526476) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 9371909858729212428340) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411962059) (lf 7674593206973476683784) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6862900449933387776138) (lf 12886007872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 9150395794262824747036) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106603593) (lf 9150539929242110165056) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507192107241) (lf 7969759128750899150860) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15235080355) (lf 1026919680415924276) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 7822194198753371848744) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 8486466156383682871372) (lf 6510338081) (lf 6510338081)) (node (lf 1720444884563640414) (lf 6272640665065582018582) (lf 1720444884563640414) (lf 1720444884563640414)))))) (node (node (node (node (node (lf 286725) (lf 140204310388959) (lf 6125039693076896153626) (lf 286725)) (node (lf 55528357404707) (lf 105562176553024) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377247941) (lf 7084360464600666636328) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332287299617) (lf 8855446073854818779212) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 221195) (lf 3522861) (lf 8781695118660283990078) (lf 221195)) (node (lf 129204227498147) (lf 116559775957036) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772246211) (lf 1035922479140896812) (lf 15772246211) (lf 15772246211)) (node (lf 135805726941351) (lf 8855491123045232099428) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715081) (lf 3424613) (lf 10805715081) (lf 10805715081)) (node (lf 97318390276241) (lf 123159530176596) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229322190992) (lf 8486529193584326639668) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1071986469458690218) (lf 7674611221371986198536) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 18143888187405) (lf 13691314252) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 9150422815860589019164) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287332425) (lf 8855401031261475225664) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507191877809) (lf 7969876222341210996748) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335431) (lf 3211529) (lf 882796790993436708) (lf 1335431)) (node (lf 10847144907794660253702) (lf 1080976068271767559) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98530627489893313900199942) (lf 1008898681950765096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 8486511196778003169364) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293049477) (lf 3359035) (lf 8560262142076933308496) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 125356405981236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 9150666019036560490540) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454243881) (lf 134705744511012) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403111059) (lf 3260783) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 128657893703776) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1026922976333332538) (lf 1744981) (lf 1744981)) (node (lf 62129856929895) (lf 8781587002582412951560) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2080595991) (lf 16107266160) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 1053928081825792028) (lf 12953575599) (lf 12953575599)) (node (lf 14967005387) (lf 1117004865827602504) (lf 14967005387) (lf 14967005387)) (node (lf 2007267) (lf 7231817312605183361044) (lf 2007267) (lf 2007267)))) (node (node (node (lf 4630618117) (lf 3211543) (lf 972874282441244708) (lf 4630618117)) (node (lf 57727649128487) (lf 105563585773596) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 8412679160297501147176) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132963) (lf 9150666041026793046100) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 647215) (lf 3211591) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 9150449850652492824628) (lf 7449862223) (lf 7449862223)) (node (lf 108807751488355205487591464) (lf 7231790284410349322248) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 954848892909928580) (lf 3408249) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259543) (lf 136355548954736) (lf 12819259543) (lf 12819259543)) (node (lf 65427317907527) (lf 9150593969139103825978) (lf 65427317907527) (lf 65427317907527)) (node (lf 140203907735783) (lf 7674512144379207122956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1318945) (lf 1053928084040663068) (lf 1318945) (lf 1318945)) (node (lf 4362477601) (lf 8634031075386093895708) (lf 4362477601) (lf 4362477601)) (node (lf 53332690001999) (lf 1035951066443415624) (lf 53332690001999) (lf 53332690001999)) (node (lf 8121147495) (lf 936830091722522644) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1630343) (lf 3195173) (lf 7674728331454972461094) (lf 1630343)) (node (lf 128104447402121) (lf 11274879016) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745161) (lf 810742495758942252) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214782563847118798918) (lf 8855464099248444571744) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842271574581133446) (lf 3293521) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 15301640264) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 9371864822732938641460) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117024664621449384) (lf 765686706262540296) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 32437539397651) (lf 11274616843) (lf 32437539397651) (lf 32437539397651)) (node (lf 171528109326376) (lf 8412490002516081475612) (lf 171528109326376) (lf 171528109326376)) (node (lf 135804653068487) (lf 8412634137495366893632) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372026984762097385646) (lf 6125039685380314759180) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1008894837821505680) (lf 1080956277062172679) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624729795) (lf 9150611967044938924060) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862815) (lf 1117024657037197384) (lf 140202833862815) (lf 140202833862815)) (node (lf 8121032793) (lf 7674755343157132083220) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 548875) (lf 140204243271902) (lf 7969714100451206758426) (lf 548875)) (node (lf 55528894308389) (lf 1080969471201902599) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276964839618) (lf 8412526037910170271784) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123710025113761) (lf 9150611993433217990732) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1269899) (lf 3260721) (lf 8560226106682844512324) (lf 1269899)) (node (lf 8633859947400709554314) (lf 126455380754476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 8486421102795223040044) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 9372063007504822370404) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027071633) (lf 3359079) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 131955623329876) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 9150620987438333214772) (lf 1728595) (lf 1728595)) (node (lf 16175177963) (lf 7453367386077380771848) (lf 16175177963) (lf 16175177963))) (node (node (lf 86322065875085) (lf 14362435670) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956091) (lf 8265006121918684200988) (lf 69823350956091) (lf 69823350956091)) (node (lf 12691792317210438565960) (lf 9371954901322555981888) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 132506789224625) (lf 8560262104693537964044) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597579) (lf 3326217) (lf 1044926379994693668) (lf 1597579)) (node (lf 127005338443943) (lf 1053958870097805396) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768159698950) (lf 1080956277062434856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 9371954912317672259668) (lf 15772475619) (lf 15772475619))) (node (node (lf 6346382602072256233604) (lf 3244351) (lf 8560289168072744091736) (lf 6346382602072256233604)) (node (lf 129754184655018) (lf 136351522422836) (lf 129754184655018) (lf 129754184655018)) (node (lf 1062962225558880396) (lf 8264979113515059462196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454227529) (lf 5460866824533992112136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161240211) (lf 3375473) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 126459138850916) (lf 1466531) (lf 1466531)) (node (lf 119311307530389) (lf 1116994970222919738) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826572574799) (lf 8781695088973470040072) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6375596055) (lf 17046790270) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117023) (lf 7822338307344378200092) (lf 140200686117023) (lf 140200686117023)) (node (lf 14899888330) (lf 1026937269984591944) (lf 14899888330) (lf 14899888330)) (node (lf 2023635) (lf 8781343814799604269076) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 936856480001851428) (lf 13221568645)) (node (lf 3288670245) (lf 117658213859356) (lf 3288670245) (lf 3288670245)) (node (lf 57730333745223) (lf 8634085125178692206632) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041039229124) (lf 8486511197877514797142) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 117660629778496) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 1008905279020531764) (lf 16040730831) (lf 16040730831)) (node (lf 136905372803303) (lf 8191020976244990836744) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 16577454231) (lf 6641584557038233780252) (lf 16577454231) (lf 16577454231)) (node (lf 103367511405016791359471638) (lf 9372026955618059157562) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140203907735727) (lf 8781316788803793485836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10625756950164884652048) (lf 810740301231980584) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953567408) (lf 8265105201110486532124) (lf 12953567408) (lf 12953567408)) (node (lf 69825364418591) (lf 1144037459110920264) (lf 69825364418591) (lf 69825364418591)) (node (lf 7986798679) (lf 7674611227969055965204) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 8781587019075087368230) (lf 79791760605864921497911300)) (node (lf 1044931881915957384) (lf 123156577386536) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12175202411205714526218) (lf 9150395803058917769260) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777123) (lf 8855473106447699329120) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288473613) (lf 3490133) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191848) (lf 16643981384) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843385361) (lf 8486457135990288580660) (lf 62127843385361) (lf 62127843385361)) (node (lf 1630363545429098570) (lf 936823494652755976) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 102815008792731) (lf 11543085067) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 7527082315773431414812) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 9371864829330008408128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129856913457) (lf 7969714092754625363980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1008911880453062800) (lf 864785690750451719) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 9150638988642703196188) (lf 15235375299) (lf 15235375299)) (node (lf 17114587343) (lf 8412670172889455689804) (lf 17114587343) (lf 17114587343)) (node (lf 136905708437720) (lf 8560262109091584475156) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 1044923081459793952) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 123154631229512) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 8633913988392851816488) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709957996704) (lf 9150666036628746534988) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 42334217805837) (lf 3391797) (lf 8560226107782356140102) (lf 42334217805837)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8634031084182186917932) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 9150666053121420951658) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 125358687682646) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745107) (lf 9372062981116543303732) (lf 1745107) (lf 1745107)) (node (lf 16175177957) (lf 7674737322161552801800) (lf 16175177957) (lf 16175177957))) (node (node (lf 87971467575436) (lf 15033524320) (lf 87971467575436) (lf 87971467575436)) (node (lf 11732696719620923932702) (lf 9150449837458353291292) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 136904298930391) (lf 9150639008433912496192) (lf 136904298930391) (lf 136904298930391)) (node (lf 1085498367650955440) (lf 6493929535256949604372) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 936842186350477348) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1008923970718318603) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963883583311200390) (lf 8265060171711282511912) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772442787) (lf 9371972926716181774420) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980775231620) (lf 3408193) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 112162668904506) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 864790089333997620) (lf 5436465223) (lf 5436465223)) (node (lf 57731139051561) (lf 6272523563778688778248) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10182981046450943836164) (lf 3482023) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482805) (lf 139653278580836) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 8486421110491804434490) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 110620845065368920025317422) (lf 666609713080860684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12819112095) (lf 918820090991050763) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 8486421093999130017820) (lf 140200551866527) (lf 140200551866527)) (node (lf 122059885199514) (lf 1117009263874179144) (lf 122059885199514) (lf 122059885199514)) (node (lf 1728691) (lf 7231844334202947633172) (lf 1728691) (lf 1728691)))) (node (node (node (lf 882786900221427845) (lf 3277083) (lf 1071965570347876388) (lf 882786900221427845)) (node (lf 7046766629) (lf 128653330300956) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 8486529186987256873000) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099008067021611204) (lf 8855464093750886432854) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 1433739) (lf 3162443) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 128655746220096) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1144013269854912564) (lf 14966972615) (lf 14966972615)) (node (lf 132506789388457) (lf 6493929528659879837704) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1252047977422446598) (lf 3359103) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 135252682358934) (lf 8412471988117571960860) (lf 135252682358934) (lf 135252682358934)) (node (lf 122610110881991) (lf 963875879145504832) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203773485263) (lf 6493929530858903093260) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 106113677910173) (lf 92368037019688) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 8412724189696705167388) (lf 1597507) (lf 1597507)) (node (lf 12913288357382309134366) (lf 1144039658134208584) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 2040055) (lf 8191147083631627206676) (lf 2040055) (lf 2040055)))) (node (node (node (lf 756683911430455428) (lf 3162411) (lf 8781541985277836836906) (lf 756683911430455428)) (node (lf 32438747504683) (lf 131952670539816) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893214411) (lf 864785691287486508) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777095) (lf 9150639026026098540640) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957257) (lf 3162463) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645356941328) (lf 123158993305676) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 123709085573325) (lf 8265105214304626065460) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407546245291) (lf 6494001586253917896712) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12550643867) (lf 12483354682) (lf 12550643867) (lf 12550643867)) (node (lf 1414162721943142426) (lf 8412526031313100505116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798001593970114710) (lf 8486457142587358347328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1657386792662138928) (lf 936825693676011532) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2886000675) (lf 954862086109429812) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 7084324435803647606824) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371954918370892693662) (lf 9150539935839179931724) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1999084) (lf 765694402843934742) (lf 1999084) (lf 1999084))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8191327234213792120864) (lf 1335429)) (node (lf 56628003282983) (lf 136348770959432) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630151028807) (lf 8486367057400671240232) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913040483) (lf 8412679184486756958292) (lf 6913040483) (lf 6913040483))) (node (node (lf 112709673787525) (lf 3178809) (lf 8781623065464292442182) (lf 112709673787525)) (node (lf 26941055082509) (lf 112162266251316) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8412724198492798189612) (lf 114912724082829) (lf 114912724082829)) (node (lf 57731273498697) (lf 1103463281961631756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10134659219) (lf 3441003) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 136353804124246) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134467) (lf 9150449853951027707962) (lf 14430134467) (lf 14430134467)) (node (lf 15906676909) (lf 7674755336560062316552) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214846491) (lf 15435874315) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 963856087936204828) (lf 12953575611) (lf 12953575611)) (node (lf 1117015867454570708) (lf 1026932871938015304) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 811091) (lf 8781325800401094754324) (lf 811091) (lf 811091)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 882802288551657508) (lf 2483101701)) (node (lf 22542605918217) (lf 92369446043676) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 8265096200508301541416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727339076) (lf 9371981933915436531796) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 385035) (lf 3178821) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 8412580087702768582708) (lf 6375989323) (lf 6375989323)) (node (lf 66527500509225) (lf 5903624711100845686792) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 139653412798566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 9150539925943575281722) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192090855) (lf 7010429357724455305228) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14966579355) (lf 1008892087498440732) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 9371864809538799108124) (lf 1581121) (lf 1581121)) (node (lf 696397) (lf 1035945568885194824) (lf 696397) (lf 696397)) (node (lf 2007253) (lf 765693303332306964) (lf 2007253) (lf 2007253)))) (node (node (node (lf 581639) (lf 3244321) (lf 1071984262045827108) (lf 581639)) (node (lf 57727649128457) (lf 94569274638376) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 9371972902526925963304) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273252903) (lf 9371981935014948159574) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 3342667) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 13690830920) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8412634130898297126964) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063144) (lf 5903651732698609958920) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429708439) (lf 3473791) (lf 14429708439) (lf 14429708439)) (node (lf 4362510377) (lf 774704902646890524) (lf 4362510377) (lf 4362510377)) (node (lf 135804250415255) (lf 1080969471201968192) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372026984762366017742) (lf 7231817308207136849932) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 123705863938193) (lf 1008898684836642856) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 9150593952646429409308) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 1144040757645852744) (lf 15101321375) (lf 15101321375)) (node (lf 16577781975) (lf 7674737328758622568468) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 92368641532038) (lf 3326251) (lf 7969876242132420296752) (lf 92368641532038)) (node (lf 90068884478223274941366282) (lf 102266124582956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 918828887084433452) (lf 15772262603) (lf 15772262603)) (node (lf 131407143526599) (lf 9372063005305799114848) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940489) (lf 3490145) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783081) (lf 131955086458956) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709085556881) (lf 8412724202890844700724) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411962027) (lf 8191102041038283653128) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1286173) (lf 12885426187) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 9371756723147742019612) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882133) (lf 9371900858127027437632) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192107217) (lf 8560054939110678544396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013887651) (lf 1035926879402246196) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 8264916056523206393896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 9150548943038434689100) (lf 53332690018385) (lf 53332690018385)) (node (lf 1720444884563640382) (lf 6494019608349008805910) (lf 1720444884563640382) (lf 1720444884563640382)))))) (node (node (node (node (node (lf 548869) (lf 140204310388927) (lf 6272613645666841002010) (lf 548869)) (node (lf 55528894275619) (lf 105557948629003) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 810740296735686696) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738332016672) (lf 9150593979034708475980) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 352267) (lf 3178801) (lf 7674737355146901635140) (lf 352267)) (node (lf 129205167038635) (lf 117659287601196) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 1116987273641525292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407143297191) (lf 9150639028225121796196) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456905) (lf 3457381) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833321) (lf 125358553464916) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118928) (lf 8855464075059188760628) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1071986469458493610) (lf 7231916385199915925512) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214830093) (lf 14228185172) (lf 2214830093) (lf 2214830093)) (node (lf 855786745484361882) (lf 864776895194464284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 9371909865326282195008) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507057856721) (lf 7969930265536739541004) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597575) (lf 3227913) (lf 891803990382395428) (lf 1597575)) (node (lf 10847144907794593103878) (lf 1008922873824018516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 1026913080728682536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 8634085149367948017748) (lf 15772459235) (lf 15772459235))) (node (node (lf 112710479093893) (lf 3391803) (lf 8781623070961850581072) (lf 112710479093893)) (node (lf 130304007577771) (lf 126455917625396) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697860) (lf 7084387492795500675124) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66527500755017) (lf 1103500669115629636) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 1482931) (lf 131956428636256) (lf 1482931) (lf 1482931)) (node (lf 5704818709) (lf 1035930175722291258) (lf 5704818709) (lf 5704818709)) (node (lf 69826572574827) (lf 8191327221019652587528) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 4228112411) (lf 16644104312) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 1080949679992668188) (lf 12953575583) (lf 12953575583)) (node (lf 14967005339) (lf 1144026463994478664) (lf 14967005339) (lf 14967005339)) (node (lf 2007251) (lf 7305604288900155785236) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4630814725) (lf 3227927) (lf 999895880608120868) (lf 4630814725)) (node (lf 2751782921) (lf 10469572636) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852103) (lf 8855401018067335692328) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474425541) (lf 9372026969911710318676) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 81605370723245044590002182) (lf 3227975) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 12885491776) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 9371810779537410097204) (lf 14027448523) (lf 14027448523)) (node (lf 132506789404901) (lf 7305577260705321746440) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 954862087519248530) (lf 3424633) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12013854871) (lf 139654083887216) (lf 12013854871) (lf 12013854871)) (node (lf 52232641372183) (lf 9150611983537613340730) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192058063) (lf 7969660049559096819724) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 53328528777233) (lf 1080949681804935196) (lf 53328528777233) (lf 53328528777233)) (node (lf 1441187619047604256) (lf 8855392004271011168284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701911) (lf 1053965465221333064) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121147479) (lf 999880487445233684) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1122313) (lf 3309861) (lf 7674737338654227218470) (lf 1122313)) (node (lf 128104984289417) (lf 112161460944936) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 7822230229749414133804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214782563847118798886) (lf 9150612004428334268512) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 15435874376) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 7896161325630509187124) (lf 62127843418185) (lf 62127843418185)) (node (lf 1925227) (lf 792708304429416456) (lf 1925227) (lf 1925227))) (node (node (lf 85231410240267290920763402) (lf 11275427880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 171531867521064) (lf 8486276978811053899804) (lf 171531867521064) (lf 171531867521064)) (node (lf 122609976533143) (lf 8486421113790339317824) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372022478413690945710) (lf 6272613637970259607564) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1008911880453079196) (lf 1080956277062172683) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161600707) (lf 9371972895929856196636) (lf 14161600707) (lf 14161600707)) (node (lf 14967038159) (lf 1144046255204073544) (lf 14967038159) (lf 14967038159)) (node (lf 1693419988264484952) (lf 7969930269934786052116) (lf 1693419988264484952) (lf 1693419988264484952))))) (node (node (node (node (lf 286739) (lf 140204243271870) (lf 8781587012478017601562) (lf 286739)) (node (lf 29140078338053) (lf 1144019867529101376) (lf 29140078338053) (lf 29140078338053)) (node (lf 954875284410613892) (lf 8855247895680004816936) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709622460577) (lf 8855473095452583051340) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1400971) (lf 3309873) (lf 8560262135479863541828) (lf 1400971)) (node (lf 8633913991695816810634) (lf 128654404042796) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5167996997) (lf 8855355984270085161004) (lf 5167996997) (lf 5167996997)) (node (lf 8781695141208057757862) (lf 9150639029324633423974) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027202705) (lf 3408231) (lf 14027202705) (lf 14027202705)) (node (lf 106114751733905) (lf 136353669906516) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 9371981916323250487348) (lf 5839167571) (lf 5839167571)) (node (lf 15906726117) (lf 7674728314962298044424) (lf 15906726117) (lf 15906726117))) (node (node (lf 88521223348365) (lf 15033171975) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956063) (lf 8412580074508629049372) (lf 69823350956063) (lf 69823350956063)) (node (lf 12691900407449987498056) (lf 8486529200181396406336) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1085498367919587536) (lf 8781695091172493295628) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1335443) (lf 3195149) (lf 882798990016725028) (lf 1335443)) (node (lf 15503532199) (lf 1117009264881107028) (lf 15503532199) (lf 15503532199)) (node (lf 127007486173379) (lf 1116985074618269736) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504007363) (lf 8486529211176512684116) (lf 15504007363) (lf 15504007363))) (node (node (lf 7526974222789667537028) (lf 3277119) (lf 8781695132953935151192) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 139650057355316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062963875027648652) (lf 8412553066105004310580) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129454227497) (lf 5682227753418909384712) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 128658162139236) (lf 1466515) (lf 1466515)) (node (lf 119311307415701) (lf 1144016568389795898) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438324327) (lf 5534689831825006821388) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6375858207) (lf 810733703893778460) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 7896125283639350624284) (lf 12819325103) (lf 12819325103)) (node (lf 14899888282) (lf 1035944469373550664) (lf 14899888282) (lf 14899888282)) (node (lf 2023603) (lf 720657306655916052) (lf 2023603) (lf 2023603)))) (node (node (node (lf 10000375941) (lf 3162395) (lf 972885277557686308) (lf 10000375941)) (node (lf 26940786647049) (lf 123155772080156) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964745) (lf 8855446054063609479208) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008067021611234) (lf 9150593984532266614870) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1433745) (lf 3424585) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 123158187999296) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1035926877187407924) (lf 13893198023) (lf 13893198023)) (node (lf 132506789404841) (lf 8781316786604770230280) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1252017190627065862) (lf 3187075) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16577257623) (lf 7527028272577902870556) (lf 16577257623) (lf 16577257623)) (node (lf 103367511432038939215052822) (lf 9372062984415078187066) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203773485287) (lf 675616912335618060) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 87046201075363972919820304) (lf 837761898996252712) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953567392) (lf 8412679153700431380508) (lf 12953567392) (lf 12953567392)) (node (lf 12913153249393488019486) (lf 1035953265466703944) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 17114800375) (lf 7969759133148945661972) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 9740205152082650513412) (lf 3260711) (lf 8191327237512327004198) (lf 9740205152082650513412)) (node (lf 127554691580040) (lf 125355600674856) (lf 127554691580040) (lf 127554691580040)) (node (lf 99740291179273090748661770) (lf 9371756731943835041836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643271) (lf 9150621011627589025888) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5435957261) (lf 3359063) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 17046683720) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553310987325458780586000) (lf 8634031088580233429044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1630363545429098538) (lf 999873890375467016) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10671595675) (lf 11543863340) (lf 10671595675) (lf 10671595675)) (node (lf 1414164371814629418) (lf 7822230220953321111580) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061571222) (lf 7896161332227578953792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856716849) (lf 882782497342259212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1335331) (lf 954857688062918700) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 9150666010240467468316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587295) (lf 8486457149184428113996) (lf 17114587295) (lf 17114587295)) (node (lf 1121531563521933528) (lf 8781623037976501747732) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 7969786161343779700768) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 125353654517832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276964839556) (lf 9371783751342576058408) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1013431976446263456) (lf 9372026965513663807564) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 80999653353768227677749252) (lf 3424565) (lf 8781587036667273412678) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 102266661453876) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167947789) (lf 9150539918246993887276) (lf 5167947789) (lf 5167947789)) (node (lf 1908841) (lf 9372063010803357253738) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3342697) (lf 1812111379) (lf 1812111379)) (node (lf 7084346957107568115856) (lf 126458199326806) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916739) (lf 864793387868880954) (lf 14295916739) (lf 14295916739)) (node (lf 16175177933) (lf 7969885227341442498568) (lf 16175177933) (lf 16175177933))) (node (node (lf 86321998758028) (lf 15301927012) (lf 86321998758028) (lf 86321998758028)) (node (lf 96114251527134608856825886) (lf 9371810766343270563868) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 136904298930389) (lf 954875276826345544) (lf 136904298930389) (lf 136904298930389)) (node (lf 1085497268139327664) (lf 7305586274501646270484) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1089541) (lf 3244303) (lf 972870983906312228) (lf 1089541)) (node (lf 1384489) (lf 1117010364392734806) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 8412634124301227360296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8634112179769926238370) (lf 8634112170965712289876) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253969) (lf 3473729) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 116560715481146) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 7527136372163099492404) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642313) (lf 6493884492663606050824) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981059645553156100) (lf 3359091) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3557187621) (lf 128658296356966) (lf 3557187621) (lf 3557187621)) (node (lf 1098995421161226388) (lf 8633995063081749282874) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 110621361578709332567638062) (lf 6124985642184786214924) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14966595743) (lf 918820095219302428) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 8633995046589074866204) (lf 17114325167) (lf 17114325167)) (node (lf 794709) (lf 1144030862041055304) (lf 794709) (lf 794709)) (node (lf 1108019663920054450) (lf 7305631310497920057364) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 73735) (lf 3326235) (lf 1044949469739221028) (lf 73735)) (node (lf 57727112224777) (lf 131951865233436) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 8634103139577201721384) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 9150611998930776129622) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 3195211) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 7822338320538517733428) (lf 16040714439) (lf 16040714439)) (node (lf 136904835899561) (lf 7453160220494521352200) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10256777031044682629126) (lf 3383707) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135251876954262) (lf 9150341751067296202780) (lf 135251876954262) (lf 135251876954262)) (node (lf 122610110881943) (lf 1008911876090298432) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203773485231) (lf 693631310845132812) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 123705863954589) (lf 92363808899083) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294659) (lf 8486511165991677591580) (lf 4765294659) (lf 4765294659)) (node (lf 15101321431) (lf 1053968763756265544) (lf 15101321431) (lf 15101321431)) (node (lf 17114783975) (lf 7305793440084505690132) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 79174032212100) (lf 3195179) (lf 8781587021274110623786) (lf 79174032212100)) (node (lf 58827026571307) (lf 136350717116456) (lf 58827026571307) (lf 58827026571307)) (node (lf 129206509478091) (lf 7822284272944942678060) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407277777063) (lf 9371999954911015813216) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 3277151) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526761) (lf 125358016593996) (lf 97318524526761) (lf 97318524526761)) (node (lf 132505178595533) (lf 8486466143189543338036) (lf 132505178595533) (lf 132505178595533)) (node (lf 130307900334283) (lf 7231871349203642138632) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 12550660251) (lf 12483387450) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 8486313007608072929308) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 8634031095177303195712) (lf 1777753) (lf 1777753)) (node (lf 1657386792661942320) (lf 972854491231846412) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11476983971) (lf 963869285364187188) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 774711499716657192) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 9371900864724097204300) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 792716001010810902) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 8560262115688654241824) (lf 1597573)) (node (lf 10846892702916925472774) (lf 954875280517398604) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687899719) (lf 8855301938875533361192) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181475939) (lf 8634040113371674230868) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293082253) (lf 3227961) (lf 8560289158177139441734) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 116560312827956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871749) (lf 8855446056262632734764) (lf 130305886871749) (lf 130305886871749)) (node (lf 57731273498665) (lf 1103500665894404116) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497287824) (lf 139652339056726) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430134419) (lf 918836583665827898) (lf 14430134419) (lf 14430134419)) (node (lf 15906480301) (lf 7969930263337716285448) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214846487) (lf 15436177510) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 1008892084880998428) (lf 106115691405487) (lf 106115691405487)) (node (lf 136354006221012) (lf 1035940071326974024) (lf 136354006221012) (lf 136354006221012)) (node (lf 811059) (lf 693635708891643924) (lf 811059) (lf 811059)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 891809487940616228) (lf 4630585349)) (node (lf 57727112241189) (lf 94568469331996) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 8412670153098246389800) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603338648727339044) (lf 8855491114249139077204) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 385031) (lf 3195205) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 128655343566906) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 8486367063997741006900) (lf 7449731147) (lf 7449731147)) (node (lf 108807751488355205487820840) (lf 666607514057605128) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 117108525670533) (lf 3539315) (lf 117108525670533) (lf 117108525670533)) (node (lf 16376045746) (lf 131957099724906) (lf 16376045746) (lf 16376045746)) (node (lf 52232775720983) (lf 8855401027962940342330) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203907735787) (lf 7231790286609372577804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12819095703) (lf 1008892087766876188) (lf 12819095703) (lf 12819095703)) (node (lf 4362592305) (lf 8265096193911231774748) (lf 4362592305) (lf 4362592305)) (node (lf 696349) (lf 1053959967663112264) (lf 696349) (lf 696349)) (node (lf 2007221) (lf 792714901499183124) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1122439) (lf 3277089) (lf 8191147093527231856678) (lf 1122439)) (node (lf 7046766601) (lf 98967321215016) (lf 7046766601) (lf 7046766601)) (node (lf 57730333810761) (lf 8855473075661373751336) (lf 57730333810761) (lf 57730333810761)) (node (lf 56631493189671) (lf 9150666042126304673878) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 14227767368) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 8486421107193269551156) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080992019110461608) (lf 720650709586149384) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 963857191810515078) (lf 10470088732) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120705077) (lf 7527046286976412385308) (lf 8120705077) (lf 8120705077)) (node (lf 122609976631495) (lf 7822338327135587500096) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762366017710) (lf 7305604284502109274124) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 123708011454621) (lf 1026913083346157608) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 9371954881531346681884) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 1080992560946430024) (lf 123710025162959) (lf 123710025162959)) (node (lf 2023655) (lf 8191246162823429537812) (lf 2023655) (lf 2023655)))) (node (node (node (lf 92368641532036) (lf 3375405) (lf 7969885249331675054128) (lf 92368641532036)) (node (lf 90068884532267569981440010) (lf 105564659515436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198019) (lf 954857684640268332) (lf 13893198019) (lf 13893198019)) (node (lf 131407143526567) (lf 8855473108646722584676) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 136353133035596) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579089) (lf 8486511179185817124916) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407411765419) (lf 8560036922513145774088) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 18143888236565) (lf 12886040640) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 837755297430192156) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287348809) (lf 8265105220901695832128) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192107185) (lf 7674638245168773726220) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15235113123) (lf 1080962874132037639) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 8412490009113151242280) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 8412724216084984234060) (lf 53332690018337) (lf 53332690018337)) (node (lf 1720444884563509310) (lf 7674737329858134196246) (lf 1720444884563509310) (lf 1720444884563509310)))))))
set_option maxRecDepth 524288 in
private def p43090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99c03c407f809a099c03f407781ca006403b518380ae031c02b9182a4531dbc27852279186208a8e2c0632389489633292239272243a910c4f30b7213c28e3d1c703a147e61ed91f8a3034604063521f857e455290ec10f2431486e46288d792a2235a90cc08f0596039290bc247242b015c0638833129e208c036800523d1484e18680e4a423042c0f245d58ff21752508c463142134de080920e9a6b34dc69d872f1a69483e03182cd01c94836038918703a1482e0d38085240d48262fb84f2a40f04640ab52058e4a378a901c5f70ba547fe259805707b647fa900c05723ff112c2134837906e031a8fec8df09e145868b080c6906f20dc413806c907b20f406351fb80ae05428fcc6e908e547de30090e0a3eb209c471481b80ae206a8f9c5bb0ba147c641980c6a3df031c419894f23db221c1e282f2a3d70c441e851e9a2b2088249cc95312721e828f3c78d063d479602b823d007a01a28f1c36d07254786413888aa29f453c03851df81e2090c15c8870a3bb0f0c17951db87820e628ecc60109e545a60cd80cd01be1fe439c83990ed20ef418f487180ae465c47c8871043e003c0029168a32f015c415884b232d46068c08224a2eb1fe41cc48af924e22ba8b5c0c722d6074240bc015018e45d440b487b91f221ea8ebc55b0d29475603081c10aae057a460c9411181233645988cc906b20d406350e1818e13cc8708832a3a70b443c751d1a30e072a418c8271061473e08c814ea39b0b3c1dd427b810e09ea8e5c959114f254c45351c980ae03c40cf81cb029e471e8c5885ca38b19ec21d51c3961604cc52a49479292251a41dc83b018d47064a98325114e0dc2474c95311d1441e192837090eb21d488382eaa37f08ac1a951bd83be0f428ddc7cb0b8e1ffa8dcc04901fa23d28a6c0ff229925564ab895522752fee5fd85bf169546de26680e4a36b012c03d51b3818e45d443b51b1929e21d28d7c1f50cc2089a8d6c94110d9461e42e88279282209a0abc059018e461c0ab51ab910e0bca8d4c0fb018d22964ab88a4a34f043430781eaa34b21dc8c982ee905f254441751a3a2a20bba8ced0c11201458e3d09163120146164a88876a30346144364b6783be0f4a434c05b233920765b38b7704222f8240ac86910e2205440e882311964602463c837018d206e0638833106e205440d8823118e46068c0806ca3432504463519f90e223e4465519d83ea08828cdc3db0a8e10b28ccc05901e60964423c0c7106620dc40a881b1046211c8cbc0690006053a8cac09705d620bc8c9c9511111464604884c701c9463e8c380c6a31b460c063518b9282211a8c4c0f7078a454a8c3c847230b250441b5183907243f40a7488f903a223a8c0c007084d4536045818f2299210e4a78842a2ff016401e80f122fb01a48a7c0c7229e208a42ac92710a945968b28868a2f706940a75179878a0baa8bbc94f10d101d602f807490a3254442848c3929e230a8bac951106945ce1e483baa2e3205442c81cca2c3458441d516f839645b6063916ba29e2162424c849124e21ba8b4c14f00d2459e4219165929e208a41fc85b12a220fa8b1c957126d455e0479156a2c3087c8afc81d10e145760ef8614a2b7256448dc9531235456643880c7103a20ea8abc2d5051d45560fa821ea2a70bac8a8c0c7110e453e4a78832a29b013c056510da21a1ff203dc05f00f524ce4ae877510432084499514b8f861ff4861d0c30fcd435e02690d6a2931374253514787ba437421b84d50c2145163a2880e8fdb1ef42c987eca28707e40fd87b6a2831ef43fa513f814212ba89ec7c50d4e1f9a89dc7c30ffd22564a98894a2731efc89c454b8f9a107c2a55139864e0d0289bc1c30776038c2fa50a78e4e429a89ac7d522651fa63dc87e8a2671ee43f6513189fe1e4a897c7cf101d44b63dc86cd0fa21faa3f4c6cd0fd144ae0858316a253077c30c48ef92ae23ba893c38107060cc41465125a23e1eda44bc949112d448e18a830101c944863bd87f4a23f00bc0188636a23b02840ee8194a23707fc16b828ca233076c0508194a22f1e943fa511585aa0a2a889c2d305194446388847d094d443e3fd910d8ee6142e4aa89571259140e28180d10a1541f600d8031081d3e167c2829d20f93c7e2b3855f025d0cfe3df833e9e2f443478f84491e2d44368818f23089a3c52885c2ef221321a4883c94f110d22ae4a788aaa20b034407081e4a207117c2238f1aa203019421b87dd086943fe46490fd924e212287dc065099e19e621b866f8cde19e43db50f986520cfa87bc0d701ba00d22b6c7dd0ada01942678436a1eb01942678434a1e7017c0868076a1e304140d981e2a1df13640724feb9fd63e6c2a08fdea1db1f443f750eb820a23d602f807683db253c47a41e783da03340f347f18f721fc2874c7b90f9e1fb2873c60d21cb132c28450e3918643864a788dea1bf0b443b245738ae61eb42b650dd8992436e03283dd086d43662648508a1af017c0848078a1ab017c2648436a1a7017c0848076a1a3132421a50cf8f4e1fd2866c2d7051d432e0fb828aa1932514481c9531205431e3d390c58e3e1fd2861c9432183255c4aa50bf8a2e146401a50bd85ce1de285dc57f09ca42ca85cd0b90b02160c6ab50b99aaa162c6bf50b785ce0a7a85ac4e709d6381a859c41f08cd) (q (ReplayFast.packedGroup 6 0xc6c0718506a2c3021402d82c5034e4582970c7a30fe94b7e29d85d2a4a718d492946838cfa1a0c3db52dd818e23dc2e752db8ace057a13fc2bf04fd4b663ed880ca5af0fa41f387b6a5ab233421251b3810e0b041b691b2a5a7473c424821ea5a3132421b524d8a2614c213fc1f506da493413f52cf8e962032966c3c123a14b2e0f8925f23c94b2626b8436a50b4a1411152c7864e0cfa8f3c10f23cd4b163c487f4a58701840df80e4a58318340f552bf8fb2178440848318072115c24a806b1062026295ec82d11ce13ca95dc7110e114ae619d8a5ea56f006403a52b58c4e1932959c73f0e0d4ac6168878306354abe11b8074a477018491d52ad8f161fd2955c3bb06560e12954c71905610e861d080e4a54f0b3c0e1922ca54b4a5c05850ef838643ba090c1450296048419f52a38eca1d8c950c62d0e114a7e08388f4a53b0f5c212529b8e82039294cc53b02bd4a5e38b87f4a52b1c4c1585257837e018492b52938cae10da948c15f006210d20e6c1cd013220bc42d528f87c6104a946c2210026109a93cc4d924f14a2e1ee8434a5130d341a287b6a50f0ae432d876d0e6943be16e90eea50b467c21552838c5a1a42940c849044949fe3868708a3eb47d4277527da30e073293dc4d5086949e64059262a4ef0c941b752758ed21b7a939c4130e3612aa938c567086949be1ee8555086949b60198410a4d323fc41e8823119a49a2935c46100e149a603680070849499e3dc87f4a2170ae432d876d22160882932c54702a147f647f91fca4c70b743b25261904e01b292fc82322ee087a926d1e910f148c61eb8426a45f1f64406520d85ba482e26b80e4a34b0adc8d2827c9277487c424917a91e323c449d5201908645ea8fdc3dd082121d6043829703e621d28fcd16700d10f8e1f183e10f6d47c6034916722f546563ec85e1101903b60768043053a46528f4d1ad243d477e027924c86b3057c3f0835286a30d443d78358a3bb08948ecd19f084d46be3f28366a2d313148b4519b80ae483243ac2b710e946560419194a303020c918517f80b647a28b8c05b230119e60328678a28f012c47a481580ba2052881c19f22fd15b62b6856ea1f70f9487d4f1780b645c24abc4b723b1254e15d91dc92a302248fc45d5898a17524a7c2c52415252602e91ae928312f48cd493f80ca451a49ec6971e2d01e60328078926b0194917492b833e47ea494c19f23bd249e25a920092471184881406d80ae01b2034c05700d101be02b806e80d7015c035407180ae01c20b3c08502cd087e02d821e8137020c04d427d810e09f20b4c08502d105ae042816a88530174214442780ba109a04bc083012d11be044846e884b0174212442d80ba10b2215c05d0855088e02d82228443016c110422580b608920a8c05902a1054e02c815282ab01640aa414f80b2053a236c08908d911c604484708133020c04c427f810e09fa239c08908e524464a48910919f2524467490592922412440c953110120664a08818913f250444f48419282210247fc94f23e123564a789229177253c46a48b9917622e244dc8bb1135221645d888491fb23fc47e48f191fe23c2476c8ff11d9234e47f88d2923f24d448f4913926a244a468c93511a1241e49a8906903f255c40f491992ae2462486c957121922ce459892a922f22cc48b48fb916623ea479c8b311e5239e45988e691f323e4494491591f22452451c8f91145219e47c886691ef249c47b48a1924e228242fc92710bd22fe4a888be90cb254443247a1927e1e8249dc93d0f4124de49d87a0903f24dc3d04015903e005240cc81900294746078805723a149761b681a705820e4a90fc05b243d45ee08c805922f5496e07e804900e9471626491c48fdb1f4c3f6511b811e446a889c08f222544560479114a1db1ee487650d180ca434286cc10921b1439e08690e6816b022c05a40b1811602c2327c7bb0c9d121e0488486846b018c11a4293811e0a4a145c08f05150a36047828c851f023c14750cb811e432a148c08f052114ce3de8532886f019421b407d80be01f2057c08b015d02b604580ac8167022c059415f80c2057a326c7bb0c9919563dd86548ca31eec32846538f76194a29cc7bd0a7114d63de85348a631ef429845378f7a14da1a0c7bf06811fae3dc87ea8fdf1ee43f7417b811a05ea21cc065087110ee032843a886b019421a47e98fa21fa287cc7bf21f143d61f290f4a4b30134875524d831e493292bc2dd236d21d643a827ca4ab1c6c3fa51d1a3a201a2906c60508c24832929c6330069494638887f4a49f189c384524d81fe022c05790c50159464e15d80f707860baa43bd19310ed473e0d3805b239d492e0118031086d49260db860b03c910f6032843ca353090c8d45247a31622b2922c5f523c7146c2d948b191f222c28d4c0f310e14556162805b034e478c4369154a2e30b140d3836d22aa0e6c436c86d128222b246ec8b311b9213e4a7884e906703dc04491a90c0a45c44195243811a06f49165241820e01d291fc11f006948f6130810b00c601f291dc1b301c948e626c920ea46f1e340838261059a0f3c18f51b3a36609fa866c08f219948d602690d2a4670b5c3b35231853a03b48a9422780b6089a41cc6a3221d031e41c80c6a35312cc8d4522f821e1324072522d821e48ae26580e480f3) (ReplayFast.packedGroup 6 0xa9c889870d0635523606880cf10161d9a8b7c1a1078245baa45c7db101d52261df825b05e5521e0d2811902a1521602c81ad1075520e15f8226a903014c208547f83560542a3ec47525f951ee2058652a8f31efc862547383c251caa12c4d30df60fb4243467d8bc2465495f8591284a18441a285130f7a15ac29890dd0cfa1edaa3bd3450c2a13f4072479b8a361e663cd87990b5e16b40b0846b06e222a43764cf986be33e2a3ac5db28b551ce27e8614a8e32a945288133160d51be4af8987026625c2a36c06102be00a4072546b80c608d401580e4a8d31d14a33c7d7101951963e287e6a8c7144ca30c7e10f6d517e1fc945d8c3e18f2a2dc7db07522042a2cc51b0b5a4e3c2ba545787ee1ac431e5455836a4efaa29c6ed22b61feaa28c7c30fcd513e0ca8193009e02c2a26c47d0959512e3f0856aa8931c9ca23c61f27134e2437654458c3e510e48089190dd9510639286230dd90abe38f80ab055d50fe10582e3054950f602880b4a543024404792a0a87718e436f5439879a50de16f8774a86b241449852738122022c016801924e612a2a19c211053d45163eb9144a863082c321542f89ce1dcaa16c091011a16c2a15c7d10fd550a618d83d2a84f166c89953838b2a4e0aa12c5130bc21f642b75423a1821ff2a0fc091011e493c045802d00321c44a0f52b38e1a4acaa10c7090e161c343b254198e2e5062a0fc413095922664838898a00f022c047830b200d5056045808d282950762c8936aa8373ebc0c08f3493f727ec104821113bd27ee4e6820b13f55066048808b09f612aaa0bc61f0c7d3ece13c8f5a9ecf024404685db0b613d6e0478f5b1ece06040c18fb29ecf3d6c045808f1e7205fc7b3541583be0652a09c6af0c7d5046048808d2819503e4b0897302662622a06c5150b65502e33687b6a00f1c641574fa384f20dd437788a9923e22a27adc08b011e02347ad9007030a3e8a989c4bb26255026048808d0a3617a42da52b38122023c9595407812202348f154058116500e04681949edb060c7b6540185a607dc11a53ffa2ce053a9fec7150fe94fee61f8c3107ee308a9fcc1fd03fe1eda9fbc7b703fe0e129fac087056e20ea9f9c4bb07b610b490d8472a7e3182c2fa53ef897e0f6c330842ca7db022425e88fea7d70b140d788c6842f08f40f88216a7d306ec1bd817aa7cf1f243fe53e582164f8e0da80e4893f127c3fa53e182164f7e0db80e4a7bb135c21d53db8f1a132428353d98d621aac6ec53d78d421a9c34d8dd092ab25544a153d58a3a15941f487b6a79301849e453d38a364d6a9e8c61f0c814f3e246848b1e7d4f363ba93cb9042252a980d3010849005646e8014a79301942b953c789ae20329e2c10d01fe3d129e1c6e923494f063748736a77f023c16a80e4a77b045408c8f30a77718bc3ef87b6a7730344067880b0ec54ede184871f276b028c1574877856e0bac43b827aa7670adc0f9829704f94ec62618659084d4ebe07180d1275b08d49d5c01d00e94ea63b782f2a74f15549d2c4d508754e3e267938ea31f067c8c78154a7470dec88a43218552040405843198642033c18c53a1873a0cac1bf4d1381560662606cd13181a30443578d08981b1ae43558c0c9a27344c60786b31a0d4e7e1e992a70c314e7630e863ea737199c9ccc90d12014cf63ea933ca72f146c2d7414b823e05ea0a3c14b0036051a9cac7270ff94e4e2ec8486a7231c343fa538f87ca10da9c6c71d0fe94e2e28a8530a71318f49c3c9051239105e38a8796881b103400f8416a70b0fe431e53838fa644ca9c0c5150a654dfe23e92eaa6fb145429b537b871a0dca194c32906814dc63e1862708fa16b49b88702a6f3101429b537784d6189c16d8766a6eb1f842ba53738fc20d5229ac5130a694dc639185c30ff54dbe38a9338a6db1ec4327536b8a2614ca43fc91910fd4da60ba936788fa16ca9b2c4050ca54d8e3df87f4a6c3189c381535f83be0f3a9aec47d0b594d6e0ba85aea6b318ac01a535786220f4a9aac2d507754d4e45f88e0a6a31eec92a534f827e14da9a6c62b0c5200d2909c5150b590bee17d9212a5c34b84406534ba68a18529a4c74d0e9603949a285010c294d1e3a680e4a68b07740eb80e4a6870b743b053418fb6204299fc30b07a54cf636987eaa6770a1c38253398f761fd299bc28706fd4cd61858792a6670c941ba53318112021c992532f828244e2996c94712394cae18183cca65307141e853278996140407253258c3e1bc2991c7130fe94c862698760a63f016c46591a122be231c0058220a63b022425f88fea637022c07f80e4a6334464072808b0329488e9118666a62f01440575315905e23127bfc0f501d203cc7bf531387b61144988c427244e01b2987c1b7021a48aa986c0590a8e250487f8150a6170aec1e18392a61300fc079825d08ba01b2983c62d0e054c1615d83c3107622c41c95303807e11142139301a44e01aa024c049015d1e16168878525ff13343b052fd8bce4bee28d85aca5f306e4092817aa5ef1c7c25652f581a2033c931862d0ec54bce3b586590e694bc63ec880ea5df0c5c18e878304dd01fe083807ea5db06ac0a752eb8a36175c2d652e9823e06c40c4817a813703bc022849501354b9e22f87e50d89493e387924ea5cb05ec09685aca34b0a5c0f991a4a5c7))) (q (ReplayFast.packedGroup 6 0xd4aa09c20d282555ae3e387e6aad31b44a1555678d2e1faaab2c3a929151a7e34f820b2739558e47f800d084955867838222aabf1ecc348555d8c4e1c3c327555b81e652baaacc3d7007e091c0378823118645dc21380c5044900ee1238115007655640a780c1016e08948b28068aab300ec123884b21fa457c4148225017201a2aabd16700d555563da8356aaa70f5c2145551820602caaa7c2972325553626982d70dfe1d82a57cf07295d552e0f8823b043d520e0fa9482aa931f6428d85e90ad5551e2f49396a01b0d7c54b4f6d87f64f427b0cf611eda40324c6c9a9131215f44c655458f9a1f1c3e58e92aa731ab4a9c55438d5a1a8c35b8e80a40b112c8434dddaa8248146ee55418e561c9c6eb46a58d4a1a8435c8c288d4b30bc3528ddaa1231a84573493da12224f2a9fcac706be2a6aa72d0911e46248c7945091a9ca4242a9ec7e10ace0d5aa9dd5391ba61ae461355398d761adc62d553787f60fe461053d78d321ab43558dda9b9f374c9eb8dceaa6b190ca1a8774aa6726ac8a589a6aa630314061821f2a5f21240aa40fd83e20b1410f404981fa0122a96c5150b5d54ae0de814aaa531edc1f195278c6200d2861c7c321861feaa92c3dd21a1548e1ec848b08d9548633a92c8a22707dc889551f858a45c2a8ec10500f9546e0788068aa33011c22a863b07f94b6696c83ba96cb1c44319847b0e052d565aa951916b208345b255198412082c5ba4b5596962d541088b4caa2f0c5c38c831eaa2b042c966c31729be0c7a3afc1a125991d763ae80e30ebd544e14382aca73718749ce872b273554463d587a50f62098c8a182cd0469438615d80fb0ee24382a87c86510d5543602880acaa17013447a5509820e52daa83c07d00f60344a82c01f0869528e33094a2aa07037406d877b0ec5073602081cca9bb07c4a6e550182fa4fa2a7fc19f01ee055a9fac27b10f64fd2a7ed0ff08593d860c2817f1ec153ee0d69264a11312649c0840ea10f421c22b845d2129421e8438463211123c628788f0a9f301040c18134839b06140e654f78c9a53d63d88536a9e7168c2d094f18a2614daa6ac44929a953be9e58772a9db1c6c36d527da4fa01a2a75c85903da173aa74c1f1043d539e3958664a99f533c23354e5889e112c22890a4a9c707d48bf4869857e21a2965c23d25955386008842ca9bf1c643fa54dd847252c2a6dc7cf0fdd536601180170f7e1ef40a454ab82ea52aa3c3c0dd01961e1c24d8506a123424423084632135424684884652129535e46491a121fa231c0048150a9ab110c78754d38c4a193aa68c7b10f5615c2a67c8d31299533637286e30c4a194aa64c0db01961e24372871d0635531646b886aa017187431e4693858a21c2347c6930f561a3a7b5c19f1e5d3d7e7af900b03063daa7afc18502fe3d7aa60c843029d4de62899378a6231f0c3fd530388fa1c0a903c71f015612ba854c0dd004e3c6276ec3db08d93af633087389d6306949034eaf9d5e3af475681811d753abe7578eb103063b72757c18502fe3aba813c2110c853c6638b870d090d3c1e0098005262127563e787ea930b44d44ea806500c6017c78385931302424c4c28f1921521b3436989632996265c9b18971041a409c790c2471dd53c664ea87eb1e423c62783cf0720313c4e287854a9e0f3c1c4ea90a912c6091c78950a98db2424c4c04f1393aa01940318027002e260422584572126418c36984129e0f26044ea806500c6017c0138017130e424c36c86cd0da6258c4cd8413132e0fe47858ef70482198478387831e2526164c8909309ca1c5c4c2509f80ca427c7ebc44b08ae3f5a84fc06500be3cae763843f1d893c66032805f1e56427c2318f189e57112c2248f2aa127264427589a2a0d71f54a63506987ae4c0a82fc0dd01b201940308fff0be93c8606e80d90fa63c82793c1e51f713b6e032806100be3c9c76d85411e3127564ea91349fff146c2b84f218f9e17d2784c227109205424eac9d50b2653024ead4c520323ffc06e80d900ca018c02f85f521521b64784906b1dfa41a43c6905f04b22752784d0191ffe531406c80dd0bea42a436c8f210f1a532478489629e43019402f8f212126091c4ea50a98cae037406d80cb00ca018c284876520d6424c33090a8a98b40647ff80dd01b2032c031805f13361b4436689630a1253043f685f51e42091c83550198faa1faa7ffd4c1298a1fb43e787eb01ba0364065806500c6018402f82370da21b6428494cb2126419c7ff8f1506a20ea440581eb212e4064163819f01e221c2a65c99b2993260420f898aa98752f4a6154c780c601841938356a98b1f3c031806106a20ea41ab8327298725c44b1835d12f553064c885b7130d276e312869093ab276c20f89d4a97f018ca5f825904a6408aa5fc06300be3bd41268ee29e13019402f8241048e3c22478c7cd11e2152aa5ec06300c20ea41a854bb83e252e6465915f044552de133807ca96b20a4464844b084a001c035530b83424c2aa59c3bf04820bcaa58c2b922fd52be40a8220a95b0a4ca55c32b070152a62ad815ea94f0f5c2208424a94b07c4a51c2c7044152862988148a93f13bc930d26111c55276026807aa937230446c5499a1ee10daa4bc62d0e15525652c8a4506be2902a49c0e101a207aaa48c7510c5a1a2aa47c2d303ee) (q (ReplayFast.packedGroup 6 0x16fc2de958724ce2eeaac3d3a12b3d559e48295670c7d560e1af8d5eaaf72ef424b8bb4a8670d7c5c746d38da61e3a4dcc6d90fd5125e311872f0dd90df6140846b04e626e41be92672866560cabd8a27092e2f12513c9b92b0a563c513449796c22eb45e08211264a24744908905110a4f4424b82a2ab0705f42e096571912335c6f68df50c3e4c94108891d120a18fc3588d96a867499c2de85bf2b0650ccae38bb6ab07571c5dd543388d609cc140958f2b0a26e41be85bd0b7e56749928921110a560cac395c72c862d7c16f9432ab0f563cac289b90b7a16fcac191132b3e561c0ba93d3032a11fc87b85af03fa1eb4ac98356ab3f16fc2de9648ab3b289c5d95583944e2db2abdc28113720df4139846b19ae33bc675861f264a499c48e8cf1120a59026f5c32b073a0e025dfc7df2ad9289e0ba8149032d26f63d685ae937300bc018958286fb56141be83ed07be194a1bec48721ee07fc186c40f0ca50a06b25847524ce0244140957b02ee05d4b199631061a0df42dd959c86fb56d4674430d8b6e16fc93380912c6256dc5b94281ac9611d404882812b9e0c344de837d0b7626e45df437d937a592c1868a27218e0df42d74a27850211d40488a27177f0394acf83b12c6d26f6b258091061a11d4ae792670b6e16fc3fa87a70f4616bcacf806100ca26f42ba95bc97632ec46f58bad0b722efa6f5c5bb0b8237aa5d8c5bd0b6e16fc5d8564bab8e499cb2a96332c955956ae380912caa0c2c3fa95d90f4e121c2d7802706f6567c1e880ff05655956933964bac965964b2a965b979217046fa56599abe17045c556579be217045e25655acaa0d7c5b756558b820d7c66b564ba4ce16f42df964b16d95676ace8b6eaca70c1c15656518e5e32fab27c63d219251426c3c7c71b0d59362d1944aac972e241af8bbaac930d7c5c44d6786be359ab23c6250d8e193aaecc4c72bb1591629181790b5d590e1ce83ccac83515c665563f898e121a9a0c3b3268158f61af8d649b7f15f42c48dbeac770cac9dd563987ca133c24356378b5e1ed41c055c782ea571aabad575102158d61ae8b56ac6313ec3fa87a90f460dfcb18806100c60d5ab18c2fb2c620b743c9563386160ab2b18c2fb276a0392b17c499271558b626385088fa31f4434a562b8fba1a52b14c793060e1b82b13c4c70c21589604890bf0a6214cc1ef813b0069588ea20932d2c015626048803502865622b10c58b15c948fe04885310a660f7c91f561d803e0f7cb0e534f880e4d3ab0fc91d120a5172b0ec537023e050ab0dd2e90c25586605184aeac2f06ec1dd56158062007c0a4561386be2b2ab08c35f15ad583e28e8034ac1b0bec3c9560b89ba1dca2b5c7d30ad5582611d8666ac0f1f5c34a560583fe193a6e6c5870b123732b01c5870b12371ab00c6a128c9364e1af8d92abff1adc3f355fd8d2e5142afdc72b0d42452aafcc35f1ae957de0868508abeb1aac3ba55f38dae1952af8c92f0ee557be18182b2a8571b24a1554138f921cac3fd4e3f8c3e504a71bce371c7d57b6087831e9c6f1cac71b55eb8e4e1cbc6ec55e9858a5652736c7270e5e39b2af3c7270e5e38e2af2c13314b5578e28f87b6aba31f3c96754e58c3e5744a2f493d927a5392af0c35f1c55577e28f815b26e9577607d91fc9d4f0fe475355db89ee57662698792abaf0d8453955d58a12481aae9c309056557469c386f0ab9f05d486385ae9c7b1c9471e55cd883e1992aa0d4510fce1f1c67d4ddfaa82377aae5c72b1fc7107c7f155c9886a1a52ae3d0cf0b5d5716393914a9b070d7c6c155c392ba46eaae0c91f12ba1ff2adfc4090ca50c36051830cab7b13ec2cf8610ab771cac9f355b9836203921bec47501220df41bd87f52b72567c27e80a30c2a042c15955b98f460184031835aab6f2f741af8b8cab6b38ac1af8d70ab670b7c15955b1881212ba186c30d056536261af8d88a31f01648c755af8cba430aad6c35f1c8156ae9969464ab531ab4a2f55a786160f32ad2c1f705a60a4aad1c13303923ee2ad0c0cf019a0a4c017817a9b831f3c40845798b0a161c2bc8dc083d306c40f4559f850205dc072559d9792566e1af8b8aa397472c3fe559987120f42acbc2d70ec549f6078927ca93f03d4a4f53718e224dc28d9c1a72365466e07a919aaab31114aac539b8d324e6a0e6c0eb0399539e3e494e6a96b03d4a5a54b3857652caacac24710e1522615d9488a75303ec9d453eb80b64faa8bcc0f722f14c360d6930ca5e7130c97952d3858a4b4a885c245221546a615c91a8aa2704248a3520589ba4812a7cc7132a25045e08b94f8a9ab1144a6a5463835205aa9f8c7bd28c5085e01e8216a7b31a6c9ec53db821e4f6a9f2c2cf27c920c60db93f081df03bc418495781f2255a4a9c0f712a5254625d89508bab06bc2ea4949858625224a0c05d1281548e2599522ab2706cc0af467d8fb219f2ac8c699273901e60838078a6c31c3c9b055118ce2544288dc6fd2235432e16990caab1f55e4ac280b0ab1b1b3c21b558b890e1454ac4c3df0a6d561e243803307d64d6c1485585803a007cac1c28d01c6121aac0c661295d55fe0ba85b0aafb05d4abdc5af0f6a0e12abcc0cf01a20a340198486aaef136416b80e4a4df135493755758f5e0dfaab9c211054555c60ba952caadf1b243f5556d8656) (ReplayFast.packedGroup 6 0x34042dd8b7aacab1c648a0828097bb59245dd85b917b959262e085bb1c0d2eceb2485b90b762eca5c4c5b90b762e22b24cdff0b822f52b18c7df2a5157f6afe8e090b822f7aafec5b90b762ef2af0c91d1222199a5b9d5e119b617045b955e18b7216ec5b655d199ba17045ba55c3862209aa8adc72f092e456c9f346d38e2a1b4aad6c7b906561f543db53358e324cd2acdc4970d3656aaac1c3f72c9d55d624b915b1461357e38b9266977f1a5c4ea4bad842208345fa4a318e5e1f243fd4a2f86be358a513c39d138708bc5df492181fe02b2140d34114620a0438b8719144e595caba82810e321c5c5138a311abe2f2c5178bc908d61c545e0871916c208444e1861f0e2e2eb45cd83f70c82240448c84970dda2f0c3918920945f1f8cacd83bd145d55ee2a38f489abf55ecaba82811462170438b87191bea560c6778d5eab071c5c1ae89b9186155eeaba8a3105021c5c38a90a90e321fccabd85c12c8a5674108958308d64e8451682731bde4c9434d9585923a24149ce557b8e321c5cabcc5c1191155d614087190e2e289c5188cd70b822dba518d3411461510e2de8bba90271c5c85487190122204caba84d30e9a55e407243eb8f9e3704ae8880d090e50941f585af06f21eda518c2810e2e1c645138a310b7e4d662de8bb6946316f45184ce7922a232a5a7d4dd1e6d28c66738a3105021c6438b8a270b7e1c5cb22846b169e4d648968bbaa6b311ac3f9871921521c5c9ac8b4f8e2a1c5c5d982110c3e2ed4abd891d120a1a7c31f8b4f0d3626e45dd5359945a5922673c2810e321c5c51385bd19cd33be19593a1073a1f54889835299cf1c5c38c8c998b7e2d7a518c2810e321c5c51385bd0e2e16fc5b64a2d8fbe02446f593a10b5656149fc963b006928ae2e387fa944f289cabe49c18faa0d4a490c7172c721c64347892122264e82490c7df0e2e58e438c868b0d1e0fb4119822f090e034426383170f2921fe3d6881086fb252c489866485034d0499c892113820df4140846b145613ec30895c70aee2f2c5b08bc516de2f04108861f10fe240448389191296125c3768bc30e461e3c34b86cd28a22f22515d2671455270e30f86970d9a18fc4e18bc2945711ac4e08921145a28acae38a2f97922e2c1b0966116a128ae23589c1124228b4ad6846b13822484516835f179239247198e2b02ea4f4cabe861f065638841398a2b0de128b66778b6f19e633ac674817527a655f42d78ce704e61ed49928a2b8702247c1c495c293eb188c39795cc93df1954327840926b1248699c89c106fa11d414095e124ce13ec30885770c2a02442358921146227d44f78a2b042228bc51696551aed28be27d809108d6187c43f8901120e24644a586ed0e461e3c3c9869728a228bcb358d7a945713ec30a8a2b2caa35ca4f7c4fb0c2a27bcb2a8c7693eb13ec30a89f52caa32e2518c4fb012211ac6798e431462326471a8d7d2cd63026108861f0f26510c43f4921ac622484ad695fd06be38cc108861f10fe240448c84970dda38ec391878f0d9e0d746214921ac62319c6778ceb19e2187c490869728a22514481891b10fe125c1058ced0d9e3022b18ccf306be3922af0d26705022704af085bb2c6235c2b30c39d2c6b0c441e655e1a3a616ecaf055fd86be325a8e9c5bb19d12e5e2dd8e2c972b474c3cb4b918daa1e5a5c7c32b16f31f7c1ab49c1a67227025adc51b289527062df837d08ea11e414089c12bfa13ec30a95c72c6a2d6c5bc8b8f0422598427d809108d6187c43f89011216246444286ed0e461e3c3c982df054a024c2578413002e59ac5ca8b970d9a125c5c8563588d6294452a83bd09f6185430f8b792c6a28fc108887f1202246437687230f1e1e4c36c810b062e037c0f156358c3e2da45f9821110fe24044908919092e2fa43679634abfb27042df95fcacc3499c5f655fdab8e499c5c9c5b717b92e3e9338b6896f3499c5bd4b5bab8e499c5f249c39202246424b49c18b7e0df423a809116f227045ad84fb0c2a571c4e1835f2caa2e4a5add5c70b6e2f624e0cb790b7e0df423a828101225984b3284fb0c22571c2bb89c109f611ac30f8b5b042221fc48089071232252c99286ed04e61c8c9d0878f2bfa2e5a5add63116b5270627d8615171e2704b2a5665acc216fc14095c70b6e58c45c6566186be2de62df96612b8e2de2b30c5bf06fa59a427d86110aee571cb32846b2cc159ae0ec9122acd3571cb33c5b716e55986b30963316d55996ae38b74acc74e841ce9636924307141de878f0f2e1c8c168876705be042c37687df062e248411788b9078e0e24ab6487f8c3e4f4431f83f10d2e12bc3c7879701261c8c16f86ed10fe0a92b30c61f1202241c48c894b264a1bb413987232afa1e3cafe8b7cacab1fd4a3987a92ca9597e1888792acab076489180e50f260e7cb2a565d89f61852b2cd12307a526e63ea89b8acab0b5c1bf565189f61842b25c4fb0f1d590618982ff01c9331eb288cc6ac6f444cab656338d62517ab18d3a1073a1fd488987a32ad9573e0e48aa2ab6f340c3978cfeab6b1f3c406559f8db22752acec5c11bd9563e2e08cd6a8871c8ca2155878b7a2eca1bec37d27420df4abe95872b1e2dbc5c5835f24ce2f22ac7c37d2b0e170466b957d2b1e499c6fa558f86be4e84b2c5587aafa16f42df8b6d2afa)))) (q (q (ReplayFast.packedGroup 6 0x84434e939ca81b05d4a0656c1a5ae10f2b58c01d005e5ac2b5fc0d10be922de41088b6a88311aca2056bd81c214128a4c46b22915aee28e87b6ad7311ac1f884a6ad6f171ca0941938326065e0288196ad6b170c2ba56b3881e1942b58c14903255abe1738774acab007401796549c5b24344964e099c5a16f47044e718b7a3812703c7251ce1335e2db85b919ad33a667485bd19b537d66fa8e06ad5b05d46f54df58b6e16e46fa4e079c5616f470356ab89a2121a9e5d38927965802b54c94b1226199ab53c6250ca1591e38a9646ad4b1c5432a41938326065c07f80b0ad470074019840ead430134136569f9b2e16e46d5569d8bd24f4ab4dc5870b122b8ab4cc62b0ca556c638d80a72b615a5e716858b1b6d5a56172829eacab0524b2a5693aa7e2bb2b48c35f06c2298ab47cb2915da1614587568d86ba29da5ecc0d317b15a1626885f48707023401083829c371adc53a45799c3615e4b378b0e9c37386cb4696849c37386c71585831b555a362be85891b715a2e27f84aaad13023401590a8ad0f043489f56859b9615ec727568382be0d42b40c58b153559fe27484eb199159f609d8536acf7134426995b4acf3188c39286eeacef139ca775675954616045505655acaa0e040da8192980f59d435b86b9180d59d660786bd19a1333e35b8cceace71684298438387020e0c0478330ace302340478382acdf16042c58ae086672b8c2c18b1286630cc41998034acdb02340458196acd718ac1004baf82ea2ebab34c4eb217959560c9819701fe07aab24c4ad02061422b22c2cb051958de1f78034ac5f0e8c408561d8b72384aae8c3df090d4c46393931087a3076c1e855b78fbe08bc31286cb0d1956261ce956cab0b144c2c98530a7131cac3508772a24f1a4434690ed89ae10d25ecc0df0386449a5e6c32b27112ede36890ec975f0cac1d9838096fb2df42db85bb17892df671385bf17b1225e20f94e68da7204c36943eb873a0f3a140c2812ae20fac52a881d0b822bea409c5bb0b722eda369ce030b822f622b5c2ff04d10fae140881307d6165c30884c72c5e121c28a83df0a610fae40982810f7a15ac94b83ea8ad7204c89682810a2a16bc40988972c7215acab8961d090e131c26986d308d655c45d995712bfa2f342dc85bb17322ebc5be8bb4979b56142e08bcd17ae2df45cf55859bf238045be8d9aab0708441068bfc8ad7164c2b555298f3e0cf2a40c2110c814e26b1b837ea70f1f7c31887b6935f1ec43d689aea5c3063429b50a9870a0e0416a828c96c743243f34a2d86564fc24d7c2310d29225e140881d8f7a4a5a409c81d050226bc3de87f50e2e55c444b8bdd0f7a1fd438a957117ca1c6428a85af02ee204c5f98717215259142358ba9247e16445e88b7d145a2fa244bc81d050214542d78177135e1ef43fa88130e2e4b845b14641912e241419e96650c814b863de87f50e2e1c5485487192c8a55c42358bdd0b8238346d2923f0b2237f45be8a2d1c212df63e5861f0e5e125c20f869d123a24443324b638b82386240ec9af050214542d781770f7a1fd440987170e2a55c440e95d10c3e48fc2bb8b630b822dac5be86b12b052d8e14085150b5e05dcb2295710f7a1fd438b881d16e61c5440990a90e3233949c48a2d19bd207614085150b5e05dc3de87f510261c5c38a90a90e3259149708b63145a207291fc51529012076b1c95710a2a11aca948a5b2b0a187c91f8211103a2d7424b938728ad48fe235923f14a556165d08be1092e24744a3913d0aee160ca258bce96c74b8414085150b5e05dc3de87f510261c5c38a90a90e325914ab8846b176657f451695890b722d8cac28bd6ab132ed45af9585842248fa970c2810a2a16bc0bb87bd0fea204c38b871521521c64b2295710b824b8451695298a2a2c0457c938988d6125c48e89472a520f7c24384c727121842a94c531271315dcacd913d1b394b862dd85c125c23822409c3a310254b865d985bb0b82322c10887bd08d648fc5168e00a47f1a6cac2849699eb1b5432a4b898c56193a4d7c281135e27e638a9140935f0a044d79571292926be14089af0a2a55c4b2285af02ee2ccc23589f9171230262dd8b2897131c5c30f938893f35624b2449af850255c44d78b89148926be14085152ae216bcb2281772caa26bc4fc871708d62e245688cf509f618540f18a7f0216302267ac5bb159e2e26b2a835f135d28be3ee87b693f31454ac489f906be2e245c649f98b8216ec51749af850214542d781772c8a55c4b34847919ea2dd45b586b126822df491f89f90b1626ba91fd5710a2a16bc5b58b7526822df4358847902ee59142bb89af96ea187c4d787170f7a024423594512b3625145bb890312360cac3ef863f0c7a1bb43db8b5507e21c8c31886cf045e14dc01a868f0096013c13684af05fe24d267ac2810a2a55c42d7964502ee59a42dd966b154927e614085150e2e58bc29884070c22145429883f10c3e16bcb2287bd012211ac4fc8ccd247e1ac4198945d1202241c48c894b0dda1c8c9708d032b6e5144a9485830fba33d2b35c61f0a2a55c42d7871702ee11ac551938989f618540f1810b01fe1e4c3cb84af0e461a5c1f89388acd356245b954818a624e041ef9480ab1359a42438033004e007cac4566981a2131c0f18614accb0fc40988536acaf) (q (ReplayFast.packedGroup 6 0x1648c6530583424c12977c2d125dd535e02c94d6a9130aec41d888f29115f3e8cf8224a3b319848ec94a2af9b115c01f806aa96b21bc4148069000a0882980d4b5089643f4495801100064c02be5c0851d615f2627d873d090d5f1e18482f901c95f163e7880d05ba3702be1c5db10215f062ed95b4af7f1f5c3ad880eaf7b043c1e95145a8d21d148a286c7254e1e42b6ed6dd22895eee3918772af7304348db534785ce0f1a3a5c74b268d5ede97285b0af6b5ec44078811079e0f34bd9c2d127c15ec61d683ab01c9580e2ed86149b7f36fc2eb96031b62162c713495592aa5142bd7c2b305620be414957ad953e0d8453455d3813e574abd5c0cf01a21d8abd4c0df01c21d8abb6d76d06355e9e045809109595e9604680910b655e8e9c792d1094d53460ad94d0af43056c2b8974b0add5e7e3ef822f02b60d5abced72d2e694aae046809101a64914a1644098e2a102467a4383811a023c06980d525560e0abcdc6252f2d5e661af8972af2f1f7c1179126af2b18a4201864caf2743ac0cc579183be4d5abc7cf810b655e3632a864f0c52103a4cac9950b16260abc5c64f2f131ecc3d58354af0f08a41004e5b8f86396abc2c6850f6d5e0e0ef8198af03070c1dd577f8b5a16cc97e81bd01c95df6b4f85b70b7a366abbdc7df0d215de60ed83d2ac0b5814149576580a60522ba8d4072e7e00d2186c62b06195c5e28e83eead771f84b5d4d7daa8a35f2b46d68d2d235d44b489716a06f16dc53441398332065409c9036a6f709e49bd57258e861c1214fc279053d5be62eb9396907f20fc09a55e3883e398a838c4030a2e14da822c73d0e0941063ee95e2a06f023401a5033a1965be21c2c08d011e0e127b9cf7320820a64819430d8e2a0c32704d7251c113e0604897649ef7070c1c04f779eee41c47c0829b20893dde7bb8297053a3dea7bbcf77053240dabbbd72d28c15dd68f185b12ee7132c2fa57718b864e5ab7cc68f2df243d272ec1731cb95dbe165828ea8c3146ca30576781c65d9abb6c2cb05a21c12bb5c2cb05155af606696bcaed306e40af576781a20c5abb2c3df00695d8ebae8aae861b0074019830caec3054400488feaebf0c2c159575d86c229e2badc2d505255d66374827caeaf0d5c1a981bf02bd5d5614b8c749cb7551472d575385b208d2ba8d69115315d3eb4285b2ae9b0b743b3574b89aa10daba4c479094d5d1e1939460ae8b0db4530435986b20d42ba1d2d125921e52b9fc52302e65cfcba0d6ab0b655cfe2d685af090e05cc87b573d82de16bab37c7df2e5a1eda199d66f06655cee1ab973982521edab9bc0cf019a0eea688ccb304f23442b9ac7e12bc55cb6196972cae0f018c06d9706ae671574b98c5530f6d5cbe06780d10ecd5cb61978034ae57132c282572985b608d2b93cadf0b0e2b8a663c5150b6606349c04cc1998e3302b92c5b70b7237dab8dcd6f15b15c563f0851f065e1edab4bd0bf006a04ec2994dcdae363734b4b4d7bae2a35eab91c0ab09555c86a2587e12e3f1ed41a9571d95b62d241af8aaea3970e348e58372ae3737a472485851cf95c6627390b2ad1b2ab4b468ad8ae2f0d8c52f571598860d74678571382de16cab88c15d26e95c3e3ea970d865e0d4ab85c35d15b537663528c2d1bb21aa46f25709871a56eab83c06101b20eec1a84e5d8a4616ba6bec7c51cb933ce6798d7cae0b1eec99143a18a1212ba1cfc39f074135be6b7857d15995c0e9ad957f2e03148424356ff8e4e443a632c35f18c9447688e8b0eadfb2564481945cadf716245814e1f950e160c5404dbf9b7e36c42c18e1e9adf354c2c18d6eadf31f74346511d95da15ec58e416d865605b2730d4510fce0d7c6c3433f8f861f1c730416d867e05b488e557182ea16ca9c9c721228144769fb851502ea4e4a0b6d3f702ea55c41c090a9070a44740b685d9004a4efa72dc7c91cb54e4e85480332ae24e4c2d956f788d61bc2b7ac6110c32178c9a256d587ba10e2b58c61f0dd95a2634e8e90abe31ac435986ab18594f3639393cd28a10cfe195833e9cf7084473d55cd8e4a57329e9c5d727a5413e48195f09f0b0fe4b6a4bd99f0a413a19fd68902ea42a419f96b082db05b45ec56f38b3e184ab78c5c322b95a260ba8381075e0ec4b4493f702ea42a488e802501ca11d42ec957eaddf458cac843b5876a05b41c05349a6922032b76c1c50c2913f627e84f501c94fde19593f6add71dc48d156e98f62145c89356e78fba1edca93c62f2a4d5b961c4817507015b8e1ff853690c7239c43156db84165b6ab70c14d06a15b3e15d80fb22a559562db8c66a7ef59543de96cf0a261f840ba93f6ad9f59540ba83810f7a1454ab896cf10124fda679c35f19e55b7e2198694ad9b1c5c2575655ad5a43e40ba832b2ca936266c48cfc99d70d7c67550b7ad9a42dab6ec74528d21e44953878eac3f587cb6953f5856e4fd2b6dc6b328471f9c8649416a7a3508c4964e7b8c3e143c40f890111264f44293833c9cdb029c0cc4e079cda381c73d4e358b6e38d2b6cc5b71c855b5e4698908adab1ab4a9a55c1ab825b4e30f86eeada3084415196cdad9a505a9fbd3f721515b3e0ba935b0b662f64b4256cd910a242ab65c20b14bd5b26a1a8778ad8f04140cc54278f9e509ab62c5ed08ea16c2b2ad6552151482e032920aad87) (ReplayFast.packedGroup 6 0x49bc0499783007209d407583bd0bee073c42d882f02ce025a13ac19d033e3aecbb4983d1f31059e0e286150c3249bc2bb83f10bee49f45268a590d7a1f1c0b38945120650c452882750c963fa42258fe084eb4d8c1b08a4082cf1af4a2895ff2eb9020ec188187283a071420d86191d9a18542fb808312be3ae2041cecb24de3b1c25a805d01d6020c1de976923aa3aec6f5802f022606740e7885b10b2214441788ff02ce09d47c8809684eb0ad414a82753071257e0759831030e071420d8ecd077a17dc0cf81cf10b620bc4af80991f23010c75f495f81265e0c4b0895f1d96185424684e71d92295c26885dd2cb13b360499783148d106e0c380932f06106c5234549833e461a20dc1c53062024cbc1941d030e17dc3de8fd12ed2612c2bb85970a5618242a48f9308363ae476685471499106e2a48a4d08363e422a4d7692a4a13741f88ec71f2e3f7c01c819f24fa293452c86bd0a924dda7e8d52d0c124e027e3c44f08a23fb27cdd41d0c120704299851902bd3e5633b82349f27068c0cf8f9a9f235da401c952501d60ef4c298f9103a2217441380690b5a131cc238f930a8e3f441278fc29f273f541278fc69f23015c1de85ad0932131cae898471f2a3e44127918122a63e4ac29d76900ae03ac04183bd30a63e6c2d685cf0932131cae888f7308e031c7ca82b71f270af47c986ff1f39614e07581d110ba462c0aa5851911e0baac27d3f9222947868f082eab09b611c1e9584b8c26169c2995849849e01a2c23c7f50942610ac22c85f03a1610e956810f0a0d4ca61c49328b08303340708506aba3131cae8583f88d616b2c1ec44b1f2d60ee0bd9833803660ca7d4c03100361c4438784109d773e9c7d4844b1d755d761e9983b2eba44e4557583b87520f3abaed75d06222d1ac1cc28b1d8160de0de817ab06b0d241e55151857a45449d4487783e60a5c43b48759e763cd443a8f38907f1c5c38893b8822b045441f58338062104213fcf3d1e623cdc13f8f38b0630714a85810707a520fe0cf8185008220fc0e851c7833e471c0a75153810e0adc14b9152b05f0adc179582d821201f2c15c71324cd60a65518aa10b8e2abac13c107059a0c7abb4c1252ed160960258148b047133c1f2843cb043196ca528873122e1b02a5dc65d2976109ac0fd31f084e6076006801322fd606e56681c914996066c0585b30b5e1944c0bc3df2d5548ae38a922aa4531894914473b898a1ceac0ac7732a465ac2c09d1b904d1604638c82acac4f176c2d74c7d8bb2589c2d64bf998fa2fe4648580f896613c2646c22d01c931f634b901897f32fe43548c8d0fbe2fe434b87eb19221af463e580d8c5e10c4348580b8f6216bc2d983ed2d5560260a09380b00f1c4493358058e4e413ca0b54398e564e748378903071224bca1c580389ce0fdca1ac773286a18f2c00c10503c95ffe18886cf2ffb08bc13554cfa99e4e52bfdc3a507995fde1178350afe718b434657efa17e14c2bf0d5d90e821c0ab67c4b7035e5b3abedc3a7079556be1c4821b06a5565e489895caab74f34a67c3892fb5532e2739388a6ef533c3f3522b86221b543c852298d96193a8cec4850b5945ce3919334a1330c44b2386d50f2e1e4432784cd26ed41beadd919d2b21407636b9018a003247cbf04feb8bd24bea7c5c2b92ab53b6e0d8817a947703ec9144a37836a45ca41bc057106d272e047808b0556272a507c67b21b5282e245951894131304a534a05896a1504a534a018212017c0e1922a93fb023c16980e493ef12ec1ed842483ff0a3c14581ff0e0526f608486092e5525d637f9596807700ec4ba94c3131625c4a5e897b06be269c4c289d513721b4436b85c30d2e268ca65899b132e260440687cd0c3a424c39187731c5a199206cc0f300d900ee06c803b0fc6168206cc9f7132100ee06e80d90bea26444de803b13ef269cbf789848077262c030806500c616044d597ef1db6426483790011fd656bc01d49bd8046005c4de814893e70b141c949bd81ba03642fa97f7131625c44c28991134e3b6c2c085bb0a2a16bc03090010046005c0a18189031a40747c5819f00720d7c1b091d092eb26444ba89850f9e1f4cbf7497592ea269c3f089bd132125d64ba89f3130a269a4f9c97513e61f543f08a3693e725d44c8853b0faa1f6c51d497592ea27dc4f989910fc228242e387db141d27de1af89f313221f843ed97f313ed27ce4ba806300c228141af87df0fb60d444fe8a010712255435389f2940b018c03087df0fb60d445058a0f071225543538a04aff3130c0f891d8937b16044c549758fb626ac4de81612ff225c43e0806300c20d441c4839d0ffe25648e08974937b03743f080d90fb617d44de57f98fb61f84bfbd7ef13215fd63738760ab5f1984ad757f38b8e28028c3c0f10396461c03557f1888a4232bf7c9ab0b8e262a51dca3b0b8e28dabf6c8a706dd5fae2e18954afd3018c03097e78f661eac1ab57e5864a207abf1c54726015f86b69827305595f7e38c830b0f215f7605782b2afb70b7c1e654f58e3a53d4329533b8e264ceaa56c2d727f252b2becc6872e514e6e3e4939aa7530af49d450458e1a4112bebc0ab25ed5f5638a8cf4ab7f1c7cadf55f38e3a57ca9b2c71b26c95136388944cafa71c745c457d1823a564a8b4c2c922d152ee12a94baa31b))) (q (ReplayFast.packedGroup 6 0x25da20ac69702723b144d286b70d421054045808d032a0cd400c8029028626c4c43808d1eb60e0c6f589a1133e25dc31282792d9225ba4bfc4052f4d10564d28ec50d5626621c2c71d2bdd0e0e1af897e8683022c04792a8828b5e644bf4139812200a400c808d282204e40a285b30f6a0d0406980c90272078c046809103ca16cc01496f902be0e0cc4987b50f5a2fe21c1d4110272503c06980c903c6023404881e50b661ed41c287ad0f4e16c4306924900525be40af8f670032051401687f5070650643868715082a28445fcc3c906a9284676287e301ae035406480910116006404786970f2a1d9cbfe80751f9e2fe44e58a1104ae3dcc4b74fcf811e26347e74383819204e406981e5011a02442d880292df2057c2d987a70f5a1ed43fa94110f6218349248f6706ae49cc76280c90122006404786970706621ca10870b045e1a1c03a900287071c8401680192d6504e606a80d30272077c01680191ece0e0c1dd808d012216cc3da87ad0052501c0af8354a00724f4af88a168273023404885b30f6a1eb40698029280e057c06481eb1db20ea41aa4021a8220084045802d005200640158145027205227d7c0d7005a10d276cc0d725552846064801900ea024404584a931223b645088bf89f3f0a6c14c8fbe9ecb024404794969ec708bc1364f5f8d2e11448434817a8363e7a0b2cf632006060c7d7416382c6059440b4ec987520f32762c697203226a2760c1831ec93ade3da97a490833d7c4204eb59d6a3b0475982971d6d3b0614c829b1dcd2fe6048808b011e3b047648ec31d5a2fe476258938116023c155555f8f5e557ac48c08b279e3b627e6cf350c763cfa76cc091011612a40478fc51f9a3d1476c8fd8a56f032495b542181ae0354048808f28413c0e29784129dcb468421349cf845e1a443d983529397278c4e58279139d3ad675a8ee5053a3c0a4f7c71b13dd193638d864cb11f1c64933583780621484830c5b31ae360dc2d64b8b9ae216ec5c54b6396c651725e4c6b120c12e4e5c98bc8b11b16ec2db8bc0b11711d42ec85acb1131c7c17c97c709fa11d42554b838b7217045c15887811e024492758858f764e32c01c6ad300548be2f4922eb1071a5487a8702b103176430a4b6d96da16f45b7587f8b6e2a8ac3ec60103460742c3dc5b7165138ae2dd8e2ab0f3086c13458778b864d72c3ac5bf148161ce11786da9d4b135c91d4e9b9d4a4ae403e8e9ab0e3014425552b984a64ae2ac1c1f1047a088a64ecc0b19fa082c6344c49ab0632741048c48b0df0d84532586d86c229b2c35c36114dd61a62c48a9ab0cf077c3095865850e4e828b1d1630c79618eac492f8b0c3208c034585fa44e01ba45ec8c31179128e2519316ae4b1e943f99724b0bb1d2c8ca585b8be24b3a8a8c0fb22a10d6e3ef835ab0b30c9413c8374a3b31c3439f878f23b21e42c2bc3050565615604f82b2b0a70b7c800584d8d2a0d0c3db50b784f242dac25c20b282d61262aa90f4b0870ee40af583d8f7a0d4c1ab81bf2e764fc40af583987524caac18c3b313855ece28a85332a5716cca9585aca4db0074936579d809e02d2baec74f2ac95c7e1af8acead931c743275633880a14c28a2d79d00691b1e3a286c70e2a45143c755cd8752516cab283cf079a560626c97b2a9375b24321528388fa55fa82cc7d90be620427bdc1bd1ef5415635195cca0a7416482a84b920a5416625a84c320b147ae079825d0ee260ba0e7c601039d478609b824f23c147761fb9430a3b356d4953912ea30f0f64237949b07f946061538318a0c358cc2c48b62a08b50742c8900980a614c27f8c4d902293fa618982351fc318b48224fdf8f0655327eac71b0ca93f4608f81230b5d3ec634c872b0f92443a7d5c4fb094d3e9e39e93069f43023c16b97b89eb306140bf8f589f370b141124f9988f20fba7cbc7ad2e3d3e4e32e981e9f230a541b4828a9ed3197416291dc9ebb130cac04bf989220a645fc4ed9853612445414ed78eba1d8426c88109dab0b5c1494ed3899210ea768ced104b6095412490229da33b4411d824d20c13b46824824120593b36bd888109d8f0fdc31e4ebb8c2204343094eb98cba19847f84c5f98be060c0bf8f6898bf3d740c29008908321047a0482f905e3cda62ac76325061d9250dc2613069257e7a38fab03023ee242dcfa503023ed2420cfb703023e9a417cfa103023ec220dcf3f1e6e3d0426181f107ae11048ec41d38836074a352c2090416342220dc41b0d4a31643508c548d4b1a6c3558c5e88371aa435986b91cfd074e0e98c2f18b61ab463041d383a6379413ac6b51d11074e35d86a4830f1ba450d4137807a612209ac25d00e1045e01e806a822b0b743b14099848652d2020c1c5008214bc30c861309961ef4c264097a7f20a2a041c1bb06f64b92020c0eb3062061c04997830106010429285f7077a045413a8167038a50743de81d314b2217442d8841105e04d408b81370132025c0898489083614ac1b08a3d12be185475c815f037e47acc204eb98b5a574426387f530861be476a82991da5257e30491d51db23b4424685a91dad106e30c861330963e6c76842758a4a17dc1de80eb010601040499783030e074c42e8827108201a409b836114b2059e2cb913481070714c18941d030e106c30c85971d9a020c0e286150c32) (q (ReplayFast.packedGroup 6 0x3cfc1eb8f4d0ed636ec79a4573820a017c2c78f3f07ae281479d8f350ae63d343b58dbb84aa631a2b9cfcd1e6a3cfc1eb84190aee1a5c0109891096a0b44ac08f490a7a109446288bf141654647a1848909a6509491d86510ae636ea2c7c021020a624402f84b500ba0134973800d00260f6c7a19899250a134cc67865d08423cdc16d80e5033606dc0da8f491e7a17f48708f3b319621343f288f30b1d633e082989100be12d4215853b0a8214f47978f49036601ecbb4946d2b0243bc11b8f3105b63cec79e81a71e6e03eca585899809a15dc34b84191e9a603c32c8f3b0fca01ec3f882610d1e2cea973d89131323d3432c93b10ed6232c48a92e7319b095479a5899820a624425a9285084e109432e853b0a8214f479b8f2f1e920b6c0d984d928d94a1601081053122017c25a88c91196468487e915f11c64a14c658f3b31326322c65c10500be0b44ac080e524763d240d88f2f277a53ea942d1a111c60414c4884b509b23d2429e85fd31923cec03a8f35046e098479b865d03e24a12c64c0fb0ee213ca502d80f1e9a1dc4c4880fb140a13642698f491e8614f47ad90e313ed2816c078f4d0ee20084082989100be03ec25a8a05119646848af88e309e662662fe8f49036e039415a82d705b63ce479b81f50cba09141104a0587ae0414c4884b5140a529c2138f2f0a7619740d9946d05b63cdac48c44b087e3ab4bd3d2591e7d2226bd398911d5921f632b80891e86021c79c8e9d301e19747a68f370b931bfcaa694df22250e3e22584c3124e47fc21591fd1e861724c4c8f4885e31ba415b808727660a5c43e91851166222441a8bad071e0bc2c63c6591e7e3f3422193b119cf339c36058c584be01bac61c3c91e6616ac0cf93bd029d62fec308ead077a0f1479d98bf1e6263060429170b17f041c16794e31e72017c10d808d037603941bd96170fb645c4044899d1e861d6426784d10d1e4b3c133831ea9c7021ca7158bd810e022479c8f43098e4efac30c22522e245dc0009860b17708e479a58b981f60b1c12198b788963d72ae8c4992ba162b607b81a3315962d60e184cb00be04249df82dd101643bc04880211e961e0495185070e221d8ac59c4bb096a3d0c7a28091140162c624c8f3eb15f16a47a158ad8eda196c12282b922fe021c042800b1e723cc4885822106f60b5414a8873051e22cc3738734a2ff0ae402d917f1076468c0f781f511f20a5479c8735274644543738377215162ae2678065277e3ce40fa910b31530a5c79a58a78e6a12243738486b14b06bc0d3989d1e91628e04484b3242946a68d48f2eb14321c4797589f833a62762d48f30b1373a743fa58998b523cc40d381a5312f3cf4bf9c3491e5d47f600682bd0ede03ec25a805d107a47f447397f2b01f096c32c84490ede03ec25a9897084e4684c0758978ede03ec22484b5312e603e471980eb12f004c3b782bd01f6625c17782950cb2112425a91ad04423cdc79a82971e72444c37392f311aa237cc0758978cb2112415e876f01f612d444588871122468446a88e7276210ac9798739147613cc1ea83db0b8e1b9c2448f432d563d22c4acf3b312303ec11b844b0ede12d479a803d00da20b4473980f94765fce2dc84f2af4f0af43b7823701f6099479b8f350cc25fe4a52843f235a3cfc44592592f330bcc1e28f32ae4f434c75656b384763cd2b4dcf350472487aac6cf351f9a1164c104535820a01f447a8019003e06cc2ad8f470a6a159c7a485630a76019474e91392d665c9c0728437176e3fdc2fb91952b1a1fe479e83452d355c9e79f8433099212a42458f4508a6367ab4dc0652d355ace0d9855b1e8e159c7a485630a76019474e84cf271e03945db8ff70bee4654ac687f91e7a0d14b4dd3e50cf209aaac6c5d32e3a06bc1d28f3ca81719841eb84c30859480e29d85672b1a3d2428484c50ff206bc90146738ce6502a04fc09f03315a3e18987972bcb04241384ff7ad1e1566b93969b0b162c122a8c5590aa21eda2b2c55f0aca450a7aac0f103953d3e7a7829b052e3d527a7cf4f05323fda517ca2f1621536eb969372a92f2a1451f813314f53f9634393dc89232bfc54e835f1591122e2458fe509223d12245c49509163d0aa0dc2bb106d498607a92611eb54f06370878ea5570f0460e52a989ae5f643438033087949ce0cf91d98a820552843c4b50c0a111c279502d803e10da801c5e3259d3f3e26288fe9f6706c40db85ae9ee7122c7ad86e911c2235c2374f61848e01c27adc48b301d3c463d187a906ad3bfe02680749d8b50041584bf9860e0c2c3dc87bf2d192eb616193c096bb1cf4bf94b5196a240b412f8ee296a3094c12a8efe945f57945574a298b6e16ec5a841c994da298c0e48a3c943f04ac0bd4a11980a2eb460d49e398fe16fc5ae49df889610fc78849cd8c9e10324dfc70d24cd26ee38694db25661cfc8ec95b50f1e170c3048984936f16fc2e08dee87070d7c4e641398a2628ba010c1390706008489c4383870625ca4bfc71b12fd257e7b0895e92ef25dc2df85c10b76287ca0c8a2892ef26ec2de85b7136e50644df4383a8220e0a20ac9e3310e277a1c1c335005200640a48977082a04e4762808f070626647f0869b133d25de19a8139003200a40a484151d8a621c1c1c08b011a06441c1933f1bd625844d0896f1f66) (ReplayFast.packedGroup 6 0xdec047883302fa4fa4ad0801b006218b4b37590580b24e3cba593a71e8600c47a393e902fa20cac81c53b058e54bc8b059018022004c0a88849044163fe46488cb21fa457c0a8800f04415d8647188df23165d82c7ec67b275e10daab0c44b2ac263ee32b865d0eca1e0c7a558f980be041c07258f7869245ec79743958fee0da41d98f3d07820e52c7ac44b089e3d143048f46b1e70da4c78c17d02f563be2fd81d0a44f114412f8427244e01c2c76c3c10342021c16080c722de22bc0be925d07263cc41b4817ab1d7021c16088c6b1d31b9c43a521d85720afc79d921d1e71639e266880b0c1217d2c72c3e521a1638e12c825f1e7654447a55507826e3cd29d5c3c5305d2d3e21393b10cae19747a68f3704c24eacb944889a4b23cfc30588891e8204145a78f4500be43ac03e8019003608dc79a91d510fa3d2c97382651e9a43bc1a84b4f937a43946af94f291134e9c2aa95072ad2168241ac05d0966022407c8889087e111cc6a8f3f1e8e3d2403f8f3b1f2a638446388ff106a46848d688d7169d63860cd819f033a3cbc7988557024a057a444c0f907b60174259808900be542479d8f951112236447188c70342068c0cf819d1e7a3d247978f31024a638484391d51e8d638604684b30ed21dbc7a690ef27721b9c23958df86923cdac6bc1c102bd222625983db2342109c32b80f900ba02247ca88891e92068c30088ff018e237c47b895731ae1da43b780cf01a23d34c6ec7650fee1742444cf95235a22240d0819f1e7a3cbc1a498db9e6e4586aa58f3491133cd47ca805d011212cc07c88ff110e0b7c1ed91a1084e195c8d681c511120f14126915118320bcc7a698db07952d3e2598089110e3cd45a78f4107b645847998889293a548c79f5161b12245825a7d3a70cae19ec5a748899f2a08dc13288891e6e3d341e280fd29ba0bcc79e865731b71da493c58d5811211247a5843f1e7e01fc79d8f9531223ccc07c84b500ba068c41d88ff22be6354068950a9f2b0ad415b82b9057a3ce479b8f4d03ee09947ca58d5b1223ccc30081a307b6022421f8f3f08923d2c03f8f3b009a03e425a805d110e01ec11b826511123cd479b8f4d03e20f1407e82b929620bcc79e80c70cae107c3b4926311ee1fdc2e94239847207c415c84b500ba03ec06884d909a63d247a1808931aa3ccc0d1860111fe237cc6b843f2a163cfac6cc3c503a1635e25a84ef2a164f3ac6ac4b531226354465915f043d63561ed9161319f109c32e8f4aa837624479d80fb049e00f4036882322ee506c79b94e9857253a2a0dd8911e7603ec127803d00da20b4473882b111e208c46184b1319e195cc698f4d09b2134c7a48f43011227dc29d85471e5e5da41a48f311e7a069ca0d58d39e76093c07d82bd312a1dbca0082ef31a30a5c79c58cf896203ec8ff8f4309a63d343b7838f871e13cac65c105278a3ab4c48824f007a4382c59cf352af64eaa5ffcf391e6a3cec155829717fd55ee74e801d006607ec0fc957b03ee03440828109020e3cec15598b297ff09445ff58b383ee3ce414b8f471e8a3ccc30280331d3a10d421b85650cf6185c7a5825117f955ee2a8843501a201d2a98d0ef2af542261269088a9c31304c598f48a113538479b98cb2a6202e406080c5056e0aec15e81551e723cf47a690fd105204dc75690891e8a111c4fb842b1e86195c37f84d32e9a0eccad258cb80c6232446690fd105a521c939815302aa3cc47998003016e06ac0d6808d00d23cf47a48ead05b204149d68a0121de3d2c2c78f44aa63538479b95311d5a03cc22781371046210c0a981550022030c2125531aa6212d422380fb084a00348c78f33275a15cc7a5553180c63d1484480c3098612ec26081551e9a3d0c7a4884b05b60244c5988b1111e228c9878f3d1e660efc1cc895306ce46bc3e1910ea11315dca538f3f009a435c1328f4b089a27dc2128f4307aa4222a70c2b929c207c4aa58f4d2a6221bc439917721fa2334411948724e6054c0aa8f311e66004400180b7035606b4046842500d23cf47a498911d5a0b745008f44a75b4b9c7a6810505b619dc13293aca5cf62649738f3aa9c30af426198bb0cc20894437887321fa2334a708152b133099ca8e52e7820a542c79f92e71e6a52ec79b826500f9546637393b31e7152ee11c940b0cc2232c8af94a4a6a7542479d52e7820a14ec9738f2f26a6542c1eb8f3ea6a704140d9815f0036434c03a8f451112099c79d516187b612ec4fb842719ce3d343308f3704ca5472673c53b19ce4b9c79781b322c14b9e29d85410a8e3d1c7a492590c164df42cd5161820a057cbb4946d00363cc416882dd05ae0b6c86980751e763cf479c8f371e8a08dc07d81f522c1339e29d80e109b23d242a38f2f02be006c875487d87ae624425a80210b1e281431d8f3b01f61dc4673865d1e6e0b6c43e8425250a134c7a18f5b26a6282a942c10500be48ec0728f2f036e55ea43ec63b008e0f5c46288bf14163d0c466882d11962454c4890e11d5a163c50284d31e761dc443e86c0a1c303d4036487d8cb23d3432e8f3705b6018c466882d2342008425a805d01f64c2443e8ead020a03940cd81b5118e36ee15d8f3c99cf339c2134a058b1e496479f83d70d2e0414c4884b51e6a3f3412a94bb1e6e098403a801d2e525a9c537458fa4b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc7a58f370cb6547411b81050ed21dac3b68f451e763cd47e694a510e6233448b86c31e8e22243078f4921b213147a0844307ae2d3a361c4590fca1b0a176cf351f9a608203bd0f31e8201dc1768f3ca1e704148798f3704ca63f4942c01f00e943ce08290f31e9a5484901c01f11e943ce942821b21e65b8479750f3820a3cd4a8e8237250a3cf407e91ad1116099c79d83bf27523d14264886f11ee06cc94888f5003e480a176d3ad1e6e0bb4a8e4077a5ce3d342c78f372a3a099c79a8f3b00ee133411c8f448b1f0414a78807529e20b640da810500be08dc1328f351e96008496c80e51e82163c2668f4510fb21f4bd3458f8b1e43cc7a254f185b206d402f8019009a3cd479f94f1046e09841328f3b1e964b647a083d710fa3d14c4cd7b91e9a1db4c6354f1803a0b6411a94f11e9619ec33b8f4125ce3d32a78c2d9003a08d40268f3f1e6a1a5c96c8fcd04aa5a9c7a08443184d4b6602f8105036a008416c80e509923d1426b8f4d0ed6133c7a1869725b21e5492c8f3f09524f3c22a8da2a5b3017c08281b500420b6407284d709921a5c1e482612a2e1e3cc135281a5020552942d89900ed469e02f85c3029a3a74a848f4b00424a1479e81b5059e4f941e491a72a2a3d141308a051e82135c5c792d8a50b041c0a68389250a01f28b0d38f1e85282e22e88c1886e0f7479f472d83560aec1df88c11d5a03ccaca82591e6e465c458888f07320e4c17582f30fee0da414a876921963ce4043919909621cb47a682db0d0e1d92460c3bf05760b7c0d581051112496447a807d1e923cfc79a8019003e23044569161073203843fc84371e9a19d4343826a918308dc8c591ad118253c407e853b1e6e43d486882651e863d147a583d9141553c60d58154a50b09841a8516180ca0b7c15d83bf07321fe47a684d7259254840728fa1845a09aa673c4d7020a017c047945505ae3cf4072923b058a06c47978f310a6a212c2e7d15f22c114d6a43853b21d6007c87642ed9e6a08dc07e91ad111621bc47b90fd04ce3cec1df82c525ce3d341768f39011e0b5c29a80e1036206cc942990d1e6114d616b808f020a017c7d08f4504720392176d2e71e9a041479a829705da0bac3b480b7017603ec6738f45099a142487385f70b9e3d2203bc10500be06d429a8f4125ce3d3416e80768a6b017c08294551e723cd4a8e82671e760afc0f88237036a087c4359185276621bc47b991d1e9a1ba47a18091271e43d407286d10b0a496487a851b0a764e3c32b83e51e9a086c29a94f11e5e1fa479885a91e9215b40d685a30bee173ac4cd8991e6e099433d93aeb133133c264805f020a06d4c8e8f4d3242626479d5921858e3cd40f88f431e8a090492c8f3f043e21acc8fc8d72a45647616e952109ae00b4072520d8042197432d8f41241a3d32c58d8b10a0d646e1b6816aabbb06ac02c8f09118e055c8d6800f044d3c26004800b1e1137360438dbfa9ba3cd23f4c2271092521a399c76f2bb916167a680e3019e12e426184c51e8a3d047a485551e8e16147f085d70a1116162aa936b0bae17a487287e91b9a1ccc6df8de11cea1614720591991ea3ab2c8bc7690ede14247a25915833e6452360c0870d0e3d0402e86771e96039c06880cd019e03243608ead02120414c7c8f451e663cec25a8771056e0a5c12891a305de068c4488f4911ce63848438f468d8307cc3438f410cee3d2c32b80e701a200f4228825700da4c4c411882510563d0c8d886c110ca223c79d82b7052e4ecc10c82ef0dce3f343b883df1e8a126424346c1821e3d1436084b509723d043438f4c8d83042c799810f1e8a039c42188c30cae021c3608f41124e004488180c105823cf41a4814f1e5d5ce60939738a207015c88188ff322b3cbc0d0990b86923cf2360c10b1e66043c7a280e701a200f402b80870d0e19ec7a68f4b0586118c88188ff21c23cbc0d1990b0cae208c4159177122a644c79b86870cf63d347a5825708c61dac360928b1f99644e0f982bf047a08829d5c10f1e8a12cc25a84b709723d0c7a08f491e9a0f942b390eca2cb45940365209820e3ab401e810b1e66043c7a280e7019e067c9d58f37241212cc25a948d1e863d0411a9823046e14ec034916702a9482607381071d5a042c79993ab1e6e067c01e808701a2033c74e92091e82644c11a823700d2440c41182c110863cf40aa8343069614ecb60520982163ccc0838ead033e021c02b810f1e8a039c06880cd08964c042a381170a763d24411882d104e23fc47398eb05863cf47a6927910161da490485f4b22700cc0688436a91b3a7425984b5096e3d0c7a08f490aca608a9d5c19f057e56527f4ce9d02565cd40898031005e023429d82d900c63a7433f8235046e644c79c81531096213444788cd25923d04aef90ef24f2523407387691fd21bec79d8f43275627dc79998912789644e1a182d903ee0dec14986fd28c164464218349321f0554797590da90e3cbac85c5671e9147de25b91f6b2131bfc2d9590586f63a74ad29323219520ce1bd85a700ca070c26a93bf01ce3a744198f3b020e3ab4c829907ab2a3cdac82d0cb060a50043ef83430d021eda419d8af320a0dec2d384d503864efc07382d500b23a7404484b3107a23744198f4724de155479f93cf086a0f6423780332b431b9c149483380b2) (q (ReplayFast.packedGroup 6 0x68c1e2860103a1180e79d82db0ec21b9c9d98f392a9a3d0c1ed84728b1f00f433b84dd09ae436c2c78f3f0dce115c8708823236222ec9d98f392a9a3d0c24584b307b211ba2c7c2db09ae1d822b9cf3f07ae631a29ec26104ca3cecc078f4a8a6b007411a45058892632222cc0471e6603e402f85050cae198432e8f4d1e9620d47a18535020e3cec15c83c52a961164437453589a6024416e90ef01ca3d240dd85471e62021449d8eb11e720ae47ef8f3a8a0b07c40238f3301f2067c02f822310de43f422c8155029e62fc1e28547277a0b1c79d8f49011a3d3408390ee862f0c5c07d8f3d008e3ccc0cf805f0212141479b853510de21cc87e88b302aa053c29d8547277a3d240de98b50c12132c87285f51e9a48743b487f71d7914d60f8810900be528caa5921f04463d3415a82b91e7219742668f3b1e964efcc7d8267075a479a282c0471e66067c16c850504c2099479d8f4b01ee0f140108a011e92151c0aa918b10ba63ba282c2d90212011c799819f256e435c03a8a011e7e00747a483d7046a151c32b8504862f03ec79e80471e66067c11b82550476093495b8f4b1e6e3cec03f82d9020e01d479f94e1003a0f5c11a8657062e3d145008f490a8e1416a7e8154862f54441a58e9d06861edc03f8f3f07ae0b64a708107008e3ccc95b819f00be20d421f8f43084e232487e8155029e630c2a393bd304e0c5c7a481bd09a20bea07dc0fb1e8a09fe02e80471e66067c25a80f9020a3cdc1e084590a0a462c42e827e8a0b011c799819f00ba05540a7854700124ef47a480c7011a06f415d82c91e763d34083923888b3011c79980f9033e217c13fc60303a104160f8823b058a087c43791ad21fa231c004814e81f7011c79983c1033e03ec79b81f104760b1410f92d310de3cc487e88af02aa0e6429d85470fee3d240de86092ee503ee08480471e660e240a680fb1e7e435c11b826104ca3cec1e5827f2f12041213fc0f70782067c14a9193111a217c0e885bb0395041607b8f4b046e0f040cf805d020a03dc11b83c10712067c0a6822f04fe3ce4865836906564c2c1aa88ad115e1f5444f888d06ce254c35095431ab509fe02e829722a631d420e8c78820b557432791130e2a128479c85070962454a07dc0471e660f041c4819f029a0fc489c978901f6099491b8f3b07960aec12681050ca61c743878bf522266342082cf3b049a30144e8805d1422306c10882ab2312500426186771e9903ee1f880471e660f041c48f4b0ca20954221863b184e356413083ca80ef15048444047a4b2003ca8e822b01f63d0413f80771e963cd443e8f4504c23cec010805f1e7e0f5c0238f2f03666262023c00f2a3a3cd479f804701f63d041eb80771e96110c7e6805f04fe21f47a2802104564c3c7a484c10b1e3cf40d782611e760efc15d810508b2151c7a384250c1e231446488bf115e0ff41cc84890ff214142668f4c88b306ac2a091d92112213479d88cd059a28249878f4881f703ec13fc077319a3d2a07dc00f01f648f479d40fb820a01dc7a58021001e03ec13f92590b1e3cf429a84592a3914d67a58f4d0eda0aec16f8f3f0962135426484cf1e923d143ca8f430952122c0d78455011228943994459801e06cc03b8f4b0042041402f822b01c909fe16d8ea481f7003c2c78f3d00ee3d2c01081051e5e03ec7a481b7111213547a3920f1e7609fc1df91ae84ff003c02f8105036e01dc7a5802101ca0b6c7a6920f1e760ad42c78f3d113e222c44e8843115606dc0d583bf07324ea40aa87f71e8a14ec30685f481f7003c2c78f3d1e5e06ac07d8f4d05921fe4a8e826104fe3cec44e83bf11560e62176d28521a903ee00780fb1096228c13f98b32fb109fe007858f1e7a01dc7a582611e760efc39691af1e8d03ee00780771e960084082805f05b6135c07281b10a6a3cc2007c0771e963cdca8e823705da09fc7a3925911123d240078f4119ce43ac79c801f006e3cd47e681f5259243b432b855b10d23cbc435886504320a5c8d38f3a801f09fc7a388891e92496479f82ed2a3a08dc79b80771e960084082805f0cba110c1eb84c1084e232c8d0915f11c621a479c82d7001e3cbc0d9923b2f72134c7a28f43140a3cec07d87711eb5003e79b951d046e01dc7a5865d04fe3d1c92c8f3f08860f5c4448f490982109c465915f119243f4111800f29f509fe176951d046e3cdc03b8f4b0042041402f92591e7e11642b98f45099a1afc7a083d704fe3ce4a2a82d71e7a4c3c7a484c11ed109fe79b80771e961afc7a0865d05da15cc7a292591e7e1164a8e82370042041402f827f01be0b7479e87e910d23cbc43988cd2aa614ec29e97691e923cc496083bd22a91fa690f8873119a1504aa9427f9e6e07d415f8273099a5ee4987923b04fd15ce176951d046e3cdc03b8f4b0042041402f85731e82135c6738f39057e07d448b80e5247606dc13fc1b503623cbc7a48f3d1e6209fc29f87e91e2e1b9c32b87f70ecd245e176951d046e3cdc03b8f4b05ba0b4479e8f3b01f61dc4a5986c3a212487a35fc2ed00ee3d2c92c8f3f08b2041447a8fcd003e4b24b538ae485db496403b8f4b1e6e3d34a8e82371e7e1b0c176958d1e8d0bb67a686c31e7e01dc7a58f370cb6547411b8f351f9a0bb4a52845510e63d1448b860f0d7e1f8ca7946c39e7e) (ReplayFast.packedGroup 6 0x16c0cd87690f02254c7a68fcf110d1a4e1c38f2f03663ccc07881b91e6202140e08f4902323cdc162805b0336216442f88ff296a130432b8a051e810e1e08c8f37058a066c34983871e6603c4aca469382323cdc425915f048e046479b80fd1e690d9608c8f3704960d940788f33036606c40da8f2f1e623cf41c392d3109643f4002915f1052228c32b8f9a86cb282408c8f370496066c3498f410cba1144c0f82c51e7a0d944e6d16700e11a4e4e68f4302323cdc12586931e9228245fa8f17a3ca3cd25fac08902323cdc411882710864fac2108f3c939b0f9408c8f3704961a4c34b80e101be3a749c790f52202195c4e68f3f007e1174036882322ee21a479c8bf5272e146c0bb8ea5a7f20a4a5fac62d0dfe1a324e6d0f5271e0f9407080cd09325af42839639283a3c6431689cc9413046479b824b01c2033405d8bf51e9a1a4c7a484c1097a3d047a183e5141211749c78f3f09325af4be48506941302ec3498f4909823d04504882300e11a4e08c8f37033607040e18f2f0d263cf25fac0bb018a046479b819b098a3d240e098a0941345dc06281191e6e282432b822494230a4c1b4816a9413210c05d81191e6e066c5048f3d140a3d240e086931e5d28260da81bf0376070c7998f2f277a3d2449584bd0a76608c7a14a05897a45824bec0e1019a1422079c0f701e625e679980471d591b063b4850886cb066c0df81bb03863cbc9de92651e91083e15b829722f1046608c8ead06ca08bc8448f35007a1b0479d82631e96228c41188430842083a451c06900de03d422e84511e8a0d9e79f90dd1e81083e79e811906ca3cd43608f3b04c63d2c756803d2112066c42183871e6603c41e08a052a363cbc414815d10be22840e891af06ce17dc1074387836606c41c346c182323ab401e9089033603cc03488231156210c21081631e7910860df81bb070f2824797416381e60efc15d91e107260a5414b838682330d941179089008e099413081631e5e5f6c08c43879e720da48654119808e3ccc79d83c51e96066c08c853b02aa212c451836715a61a9c5634119808e3ccc79d83c501c2046479881bb037a0f2c7a48acd0a8e10ec7a04119808e3ccc1e280f7023245ec8e3884b0bee228c1b391af041f1f8c101c5a11e8d058e1b29139045e011c79982611e760f1407b8f352112066c0708e9d037e06e4c1a8347069e057479e8f31032225e454c8acd148a5b044be8ad305763d04211842123124c14101820f02c50d961b28f7f1d590d96879838703663ccc078908900d220a442f88a1070e06cc79981c11e9206fc79e90890336057453583c106ce0d940e88a63066a171ca2d9762870f3dfc1c3453f8cf608d21c3cf2f2112066c756838701e21b0429f815521fa20a48798068870f3ccc0da8f3d036e3d240d88f312112037c1c382351e2e195c7a6917b098a0b244258a11116223e40798ea4870f3ccc0da8f3d03623cc484481f903ee0e1c79c46c19d5a422407891a71e9a3c5c0fb8f351e7200f403488231056210c44786c11e7a2814aa78bf48d83066c0dd86c1277a05428d3cead1d7a43cc84480f10336469c034800927fd469e02b9089033603c48f8917d1e620b240dd8f3c8a7f3ab48448f470a7e3d240de81b71e623ccc0789169a3e243ce01e8f34a1db0384066950500e943669a98f4aa113301411b8f7f819a01f27b4c25b1e753c5e06f82350cee3d2cbec8f411e2e3ab42288a649e2f3d2ca4e96a71f9a29ba1c3c3872e892fd67a58bf51e753af626184c5097e3d04758cf4930923d0a752d1691e75339e2a3842a9837131413282611e963cec15e876d01ee0f14a42888f05e530163f48eac97eb038406680df0f0619dc958876128024a525a7d4d7231e021c0068f39085a195ca004a059d5a097c5028f4d1d5a03c40cd8f35007a47c40348f31104606f44218f4902aa14ec2a38fe51e8128268bd8f30940b3ab40788a051e6206f4504825f1e7a3d243fc80f10336465c45891da940b28147564a25ae6a10d2508c119010a066c8c64a099d5a02e41648f3d037e06ec7978f31140b3cd401e825723e12746032802101ca4efc15a82d9059e3ce479b8f3b03ea483411080f310e622cc94386e931563d0a2e5c2c7049612c426a84c9099e1ce47a48f451e86118c07a98a30b9613ca48bc65908a2617c21548c580ea3ab2360c1f71e723cd40158025118a1a1c36095311e8123160fb8f391e6a14ec019802b004a227c7a085470a823d247a384d921de202c0e192091062639c08848bf83ee3ce479a853b006600ac01282c31e9a22748778f490a8e3d04343889f89ae10f244ec2c31e9a0adc79d86c124112226010887d1e72031405c82b50d2e043c9078935099a131c7a08f4d1e8619641ed8889244e3ab2444c1f7109d21f615b82c31e763d3408784cd241d213e0838261059a08d403a8f4b009a5a9c0268fcd1e6a098412a8a6e8fd3094c79a472d821648ea35fc4b5007a118c870882d11ce03d435f8f4d0ed6488235fc4b5007a118c87088231186134c26c8f431e920f6c4fb85470a763cbc070803d08c6438441188bb109e057cbb4811306923cc479e81a70c7705a42e0846c8c0703d4c3e458f846e137413282630cee3ab479d8f7f1e6a00f42c78f41089612d48708823105246c445d885f0c06506c26c8f331e92))) (q (ReplayFast.packedGroup 6 0x11047ca80471e6603dc16f8f350212132c02f800f049a0d944fe82651e720aac14b8bf686cb3d0425d808900ba011c7998f3708363d34c5a8f3d0342456407e41198232007c1b28f4b21a6007c03c8f3b008e3ccc07b83e51e8602241ee8f3f1e8a122c25983871e8e181422984ef323e23821c3cf95008e3ccc07b93a731c219d433d8f4d1e6e1dbc02d88ff078a09048d5436582320f941ee8f3f06ca3d14254848b08aa2b721b2c1190212480a08cc4d5008e3ccc02f800f2e9610d429d85550ace3d1c79781191e6e1a1c33d8f4d1e96008426f83651e8a0424646838686cb12e41b244df801e0ad415e84de870f3d2c010805f001e042486b89fd241e5a9c7e68bfe86cb067c02c858d0c0a1dac22f976109e50466ba580471e6604647a2836510663d2c33a8f4d058e5acc1c3483386ca04647a284d5008e3ccc0078021043a0e1c15a82b909bf63e479d4387ae96195c26a84350a76159c797819f047e3cf42c694e32f963ce44198f3086cb04647a280471e66135421a85671e5e067c29d974b0cae031425c8f4d2a423d2c10e9280847f54bc7cd421d847e3cd208cc0471e66135421a85671e5e067c29d974b0cae017c007810901f63d34a908f4b004203940aa82d710963ce48af948281f7011c7998f2f033e640a007c19b02323cdc1b28f450b1a003c1c38ead008e3ccc07d8f490382070c0de8f2f1e7a3cc49de82c5010a463426f821c81f70e1c756800f06ca3d142c680fb1e82046479b819b01c2033425b88f51e6a007c02684371e7e195c22a88f329ba43621c3c00f06ca3d142c680fb1e82046479b80e108c2115c2318f471e7e3d2c86d928b24de195c33a853b0ab63d247a68f2f097a0b1caee97cb1e7a06ec7984223aa423d2a007c3651e8a003c2598f43096e3d2407d8f41044661247a3422386ca3d1400784b71e92070c79e81c11e5e06dc79981bd277a1634302821d8782471a007c3651e8a163410e800f1e7a06fc79781bb1e62046479b917b1096457c79a81f10476088a007c3651e8a163410e83871d5a23cc0078f3302323cdc02d819b058a031c42f894f1e5e07047a4860112f30f040e8494f82323cdc1b28f450b1a23cc0cd82c501f63d04aee91710a7608dc87648f386ca3d142c680fb1e82046479b80e10112021405e8f431e620f940dc81bb1e5e3cf4aee853b08690e1e1b28f450b1a0e1c042800100123cc40dc81bb1e5e3cf4aab92ec870f0d947a2858d043a046479b819b11e63d2c1259215058a0e1a479c00f1e660d947a2858d01f63d0408c8f3701c223cc7a6867521b63cfc4a782c5057e0ae479e8f391e76070c7ef8f492f9a122c30091f4929f0d947a2858d043a046479b819b242d23ce1b28f450b1a087408c8f3703360b1c90a823d1e69228e2ad8f2e801f0d947a2858d02323cdc0cd800f036606d47568f2f2bd23cf22c6c0f501f225e2210c0471e65087632b821d1d5a03ec7a080e1019a480c21b421d8cae03ec7a081191e6e066c070821d086e4e3c1ee8f431e7e022401f8247106d087608c8f37058a08741c3cf3d139a108207dc1191e6e03ec79781bf1e7a0b141b28f4503663ccc07c83871d5a112c25a884d0cc216347a6484d848e52ba2c6c3651e8a03ec79781b31e6603e425a81b91e6202140cd81191e6e016c0df8f3d058a07047a48601070e3ab422591f70ed2031c47b80e101be195cc6e438782323cdc02d83651e8a03ec79781b31e6603e425a81b91e6202140cd81bf1e7a0b1446391ad070d116621f929c81f70d947a284b502323cdc0cd858d1e6603e407d85471e92070c0de8f3d1e624ef4162808523190e1e08c8f37019a01f479a823701f903ee07d8f3d06ca3d142c68f33096a03e49808ead02323cdc79a823b08b103ee1b28f450b1a3ccc25a80f926023ab41c38f4701f63cd22c6c3651e8a12d408c8f37001e06c40db81b51d5a3cc47a48f3d01ea151c4a7438786ca3d1425a81191e6e15041c38f33001e06c40da8ead1e623cf407a894e870f15041b28f45088e12d407c860524e6213447388f309de16f42c6436582323cdc1c38f4b049228141c38f4b06ca3ab408c8f37019a3cd40f888a30445281608c886f21fa2814797917b1e6206ec1a848a3a406228a502c1191e6e06fc79e82c503723cc41b28ead1e6a07c443788af10d621941c38f4b008e3ccc0cd80cd01be48d447a83c122aa3f3400e803707263ce47c882189147195c32e90d51e810e1e1b28ead008e3ccc08c8f371d3a228c79d82b901ee0e1a451c0cd01be099c3c6831b218a61021c3ca091e9212f4451808500123cc40dc8f2f140a0e1a504ca0903823cba504c1bd1e62070c79e81191e6e473c502c849140912f626084bd1e81281608c98da91473cd408c8f3700b6066c41d915f0232552c79b43878336053a1b2c3651e7a06fc0dd8f2f1e620e1c87e917a870f0d9479e81b51e6603c408c83871e6d12f626284bd0d273d344518f42870f20a478b436586ca3d2c08c8f370336038406682c5070e3cbc0dc81c103663cc47a48f33010a03c43498f3b0f1a0f04502885903a217dc2844a0582323cdc02d819b27da23fc7a184c509823d347a088a387ca5482349c3871e5e06cc79980f103723cc404281c11e920d947a581191e6e066c07080cd04860f0c34981d10bee142408c8f37058a) (q (ReplayFast.packedGroup 6 0xb1415c82bf1e9a3cf479d8f391f9e3d1405e93e501ca63e47998ead017e0cc4210828d05f63cd49dc87630ec200f411e8f49100e18042918657018a02e474e87b70d0619cc7a08f4b08964c4ca4f8f4309125092210cf37057e3ce41628f3d017e0dec1638f4d0a46642205fcf3705723cec0078029056a02f4c7c8ead058a3cf401193e51e6603947e78f45057e3ce41638f4d018a02e4018802f1d3a0a4c88a86fd06124d541979735101615443a78f490252227c79797e31e8102f60118f371f9e3d1415f8f3905723cec1628f3d058e3d3405c82b5022600bc0078e9d09b23d2421080bd146e0eec149832f1e660ef437e86012e760d348e38f2e817b0b1c7a684d31e86135c7a083db09b23d240118fcf1e8a0afc79c82b91e760b1479e80c5017e02f4089836906f63cc4a31885310ae468446e95231e7e3cd40f88819007a3ab403f98d5319d10861638f4d09a63d0c26b8f4107b613647a480231f9e3d1415f8f39058a3cf406280c1017e02f415a8113005e1fdc3aa829306d20dec79a8f3103e2518c4298857103223ec01e85d11d5a18042104fcf858e3d3400784cd243921f643e82bf1e6d154640386fd0f6d07e67e78e9d0aca3d240fc81fb0aa23d1c0fb8033003a10dc7a68f3901a2133c7a1870b0dd2421c756826500e9421e2fe846125d6371a7e7c0330871172e32d82c70496088443988e71166172a4d7c32d135e4e1a7c8c05900b6637c7974f7f8972130c25f8f451e823d0c04889349e2f0b443a580e5063e1364a2d43959e66039c79d819f001e09641e2919711620e54642814f191b43f44149506990b067c0898003277a63c48e84bff85b600f411b858d001e098c7a5802108c63214036920f104620a40858313060a22ac461884310be3ccc78b8f2f033e32340088bff24121d9479c839521953c5e799858d001e0d2479e81a10782180c8cd81d11e923d1c2fb85570bea1fdc1ca839921963ae61608f38991b3ccc0cf814e97ef06ac41380590b1a63ac79c808f1046230c00780090022000c47f82c505763cdc79d8bf71d5a2ffca00823704c63cd47a58c85241e1d7c0858f32990b135c35f8f408ebf20a442f81ab07821d7c2dd81d097ff195c34389271e812fde0fb8261280219dc4274bf5835601642c690f307c6208c41388c3108605540a7853b001200445048f4d25523d0425a892731d6195ca008f3887c7163474e97cd1e7e0f8c035844b08c611847a08f4b1e8e544433d85510871282625c82c9118d036612180d8940b195c3308f3704c6500203cc4d7001e0b44c7c8019004201e47a549cd80423d2a20dc58d1e6e3d040f894a310e6239c0238f330836421c3b7876b1e7601fc7a549bd821e52da4a7c2d1236d23ce078806a90f321cc8bb88cd1046109c003806e822f112c2c684c300ba0b0c0438117035e06b40d481a31e7a3cbc7988f33059e20cc046872d10f208dc7ae8f3704c623867a586bf1e6921e674e9514822f112c2c684c300ba0b0c04388ff1046045a419c3bd0b1a0f2479981a322da180a2d2c27d0b491b064a88f388b4b13447a191ff119a20b422584538b1a045e08b8f3486cb0b0cbac427d8b1a003c32b83651d5a112c2298f37059a098ca00946b046a0c6c79a8f3909b213440f78295007a3d347a182c30dd209f443c882704a601b2229c3651d5a195c25a858d00ba003c3308f4d09b20b443b092790dce3cf4220921901ca3ce404681f523663cc2220c2c500c23cbc0d5959486cb003c02382671e664adc41a8f4309a2483cc7c8f3705a219847a642ff819e1dec37f972f0b4a20149fc82b3051903de08c8f41008e3ccc265810906ca3d1cc7086090a120bfc3c68f351e7609340238f330f1a3cec07b87811e9a0af42618f350ed2042402e805f001e110479b89fd1e7211360438297234511063c68f3b0f023d3415e8f350212114a17fc4cb02120d947a386090a1204647a080471e66017c0078f4b004203942208f4d0cb2113479d920f254e0c0417f8f370d1e3cf412492aa889b3d2c22084cb02120d947a386090a1226f438b82df0f21110602f84cb0212003c01080e506ca3d1c3048509008e3cccc7081191e820b6c16b874b1e6e3ce42fa821d0cba21a429d85572a5e3cba1b2c109099604647a080471e66017c00783651e96008422680e508823cec07b8833316a0b6c16b8f3d1e6e3ce40d083c3043a1974434886f235a217c44581d1305e17dc36048339e763d2c7a08f4d0eda20cc86b8f3504a215ca419cf4b1e823d3432c8f3b00be0424007802101ca09ac4fe822d1e720aac79a82971909110602f84cb0212003c7a5802101ca3d040238f33241e4a9c1688f371e7a3ae4347821d18520bf41e08d5a86cb042426581191e82017c0078f3506ca3cec133807f256e3cfc072920f07ae11041688f371e9a5accbfc43659e6a042426581191e82011c79980f71f2a0d9486b823704ca3cdc1e284531e9a62d43c08f3d0a12068407e85f7308a21ba229c0471e660f140f880f700be003ca51886f235a217c445820f05e63ce4c8b93bf0bee3cf40d081d086cb0b7c79a8109099604647a080471e66017c0078f3f08820d947a1809101ca0f1412684531e9a106c13282d907963062229c0471e660f1416f8f35316a0b5c1e58f3905565d521c3d4d708490d9608c8f411e7e) (ReplayFast.packedGroup 6 0x21403b801b018e20ec463883d10aa457c47c91a111ba0a347a6834f099e13442638f411e923d14330847100260f5ca518f3f046e62ec79d85cf0dce4bcc39a8f4b0ed201fc18f88331d59173e089802f142111c6068892732310d3e0928f31010a01dc25883171e6e016c0638855107a23741468f4d118e46840688113003600bc7a1834f05260da4a318f4909aa132c7a08f450cc247fcc8c434f9e8612c4042807700b620f446e86e726c212c4018801b08e611c41ec848908223cfa146c4b1022600bc26b84d909a63d047a48f4328c60f6c14641698b9e21540b481251e620e240948127005e1a041a78f388d03069c089991a8ba3003c122824b1e7663e4756434fb2120d3a2b4c5691e9213047a09397113d15a60078e9d0ba23d0425a8f450ad212ec7a145698d0213fc28096ab284a1cfc3db85690be917462b3889e8b9f05a40e381251e62069c18b8f3700b60214094812700ee00c474e80c70ba23d242e784b509663d047a185670d06608a2e7c031024e04a40b481251e62069c0428077062e3cdc02d81c7018e00a4011800f096203942e88f49111a21bc1c4802f1d3a3d149e2922d02123ccc79d8ead0786090c17987690b9e3d0425d8f430d02195c4348f390dfe0d3a340c7610eca1bec40287b68b9f3a742e745d19d3a13047a085cf8d064b220e3c0230052003c073858d01ca13347a24169824a3cc40d38389062e3cdc09380770226008c014802f001e3d342e780e70b1a03947a284c90996131c7a08f491e8619843fc8169124a236c39d89510dce0d3c79c41698b1a3d142658f490176215447b81690ba205f42fb81c7220a3cca2e7cf4d0d020c5c79b805b024a3cc40428077034e1a242e7883a8d13049c09284c5098612fc7a48f411e863c7cc1146818fbe3d340928f31034e0e2418b8f3700b60214094812700ee044c0178e9d0f6e18b41a78f3906da10841f1c3e3018d108609381250062131425c84c31e923d147a08f1f21a10f8e42a816a869f0e041494317824a3cc40428129024e01dc74e834f06921edc79e81a7062e3d0402e83e3045e02fc3168f4d084256942618f3906da1a0441d88b124ba0ef41df83c11e7654547994681ab4a3ce400d80230052003c073858d01ca01d47a284c71d5a3d0cc7186e918290f8e0928129004600a400783e301ce163407284239e8a131c26585b487c700bc11a8237062e3d0402e81251e620d2479e81a7024e04a474e834f0f6e021403b83e31e9a108c7a284b5107622c434083bf07823cec799826131223cd4756803d106d1a060d38077005e49741c98f3906d21bf476a4423824a3cc41a48f3d062e3d04017823507c63d3411b805d034e056c0428077004600a400797b9099a3ccc07283c1021e0424c1a8ead15a62b34211841f229d0f8e11b805d034e021403b8023005200bc00784c31076031c458888f10aa23dc1f18f450d0203949e2810f1e663cec8bc83c126160a5492e836905163ce2340cf450986069c08984cb1e921fe48f9816887c7130c11b853d1d5a62542258263103619647a54317824a049c0948e9d069e1edc0ad80310d02608c21e84d50b690b0e34086890f6d0a3623983692b4102f613081091e763d143b8844915d501de1618f4d017a3a7419780770a4602fa03bc32f05863d341f18f41051a1b9c05e80c501720ad4018801b004600a40178e9d046a08dc43e8f3b056e0aec79c8f3d0dfa1bfc1a4834b0f6e3d0c79790bf025a0f6c79891691d5a099479a955d31ee01dc4228f4711ae0c5c209846f279e3d1243ec00f04c2098c79a8ead1e962ffc4448f4485870f8c7a0828d017a031405c82b5005e1c8c16482c3057a3cf479c8f3b10fa3d0c1ed88fb046a09841318ead1e96196491348fba60e08bc386871323020e74145487d851a0b0c79c870105923cf405e8e9d065e0d2c29187b687c70a3405e8e9d07c63d0c429887d1e99214e01886870df60cbc429487d87c63d0c267828d05863ce438080311d3a0cbc51243e3851a02f406080b9056a044c017846b065e21f479e834907c63cbc47d8f4d05860af479c8f3b222a1c4c79a8703260e544411a884f046e3ab401e91f9029d23ee79780310d0e227c28f8fe9025d21f6197828d017a00c474e82c905823d3479c86870dfa214eb9a889e87c70da405e80c102260d2479783e31d5a053c422885110a6135c26a8f4d1e920b0ca318f3910af0dec7984853817a00c401484df1e9a1a1c21b43e3817a0d2419780310052003c1f18f4510fa132479c837b025e147c21a43e3818202f41a48f2f0226053c87e882906960cbc01883e31e9a1a1c96443e3817a0af479d90f307c50a3605e828d1e9a0b0c79c82bd1e76444c153989a900f214c0a8428d82260a3426684d709b2134c7a28f411e923d0c2a888071e5e151ca7d8853a1fe27da403c0bd1d3a0494094834f06923cf4a568eb88aa3112cc6a8eac88430cbc092834907010a3605e80c501720ad4018801b004600a4017800f1d3a039414682931e720adc1608f3b1e7a63e475683310cae19dc33f86871e963d04b378349244e097c0968f2f000e47c479843318ec20c4c11a428d80520ad4011800f01ca02f4018801b005e3a741988523017e1d8411a876706260ecc6dd8f3a817f19fcbc240bd856a00c400d8023005200bc0078f37058e)))) (q (q (ReplayFast.packedGroup 6 0x3cf40028f41022601fc79794fb23160cc479b81ad0a8e04bc798812b00b201dc0ab98eb1e720b4c2b48f4d06aa4dcc3ed87f914710cc62388f3b000a3d042c28f4d0cc20cc403f8f2f035a151c03b8113069a3c240ab4331800a3d0403f8f2f02260b2c79c833129f516162388f3b00fe3cbc0d680051e82151c03b811305a2071c0ab8569825e3cc4017808701123ce42b48f4288e301fc79781ad000a3d042a38077022603cc2388ead008e3ccc2da8f4d02ae00bc04380891e723d0c2c286ff1da916d6079807f1e5e06b40028f410a8e01dc33098bb084516160978f31000a3d0403f8f2f02260da41bd8f3d29f6491c985447181e611c22b4c6ff02f20a4a238c07f1e5e01dc0d6959488474c7cc0e842c825f058403f832f0a4604ba1a6c0051e8201fc7978113004600a400780e70b1a03947a284cb098e3d249868f42834f13247a241698ed21dbc93c8f4c813300fc93098ae800b001426a8f4900fe3cbc25881ad09923d142c6811300ee133c7a180892319001600d80051e8a5c9c0b48f3b006210d428f853b086e01fc7978113034e15547a481ad02a243f4079865700fe3cbc03b8e9d01323cdc161868702563d3479884c52f95069e0b48f3b01e600c421b8657086a01dc7a3834d21fa20a404c8f370cf63d2c232813482d300147a28031086e10d40118029001e069c0878935129e48642c24005806210dc32b843500ee16342118f490aaa3d1c08c8ead08e20d342308f3b109643f40b4915f10523cdc0358005044d11c6018843508463d242aa8f4700ee0d3442590fd22be1184414842101b23cda211c58d006210dc32b84350a3e14ec03f8f2f00ee044c74e81ad096e055c0428f091e623cdc09582c2884303ccbe681351e7e0f8e5078f4a82d300a4017800f1d3a069c166920f126a3dfc0b48f4481b3090c06c8005043d0d3603f8f2f022614ec0a941a780fe3cbc0898031034e0b3416782cb1e6e3cf479c8435086e14ec32b947f06632124a4141a780fe3cbc03b81130062008c014800f1d3a039449a98f901ce042c7a28ead1e66067c0a7918d21fa021400088291e6201ac095812d08c619e47a5416989663d347a1868710a60cc2094c2c3086d049e21e853b290d01fe03f81271e9a0b4479d82db1e6e090416b8f39243e01fc0938f4d024a3cc416e8f3d05ae3ce41b68169022604a4435412780fe049c79d82cb059a3ce479b81a710d60d3432b9482869b069c435807f024e3cec1668f3705963ce41a689491e810d3603f80e32495069e0928f3100fe049c79d82cf1e7a0b2c79c836d02d2044c094c85102d5049e03f80e30252049c0188e9d034e3cdc1a68f410586056c21e434d82260494798807f034e3cdc16c8f3d05a63ce41b6816901e6021403b834d1d5a015c26183e2869b0494798807f034e3cdc16c8f3d05a63ce41b680cf00364abc79e80471e660f0c07988771e69069e03f80cf0036069c18bc237048623120d3c16900fe038c0928f31010a01dc01881a71e92131418b8f41252603cca718f3905aa547c79e431781e619846df41a9807e23020d3c031034e12e42618f450b9e3d020d3c05b01e605a403f81251e62021403b883b22be069c79e8169024a3cc4042807f01c600c49388f410cc2547a0d3c2d52d363ce20b4c07f01c6033c0928f310252049c03b8031004600a405b80c3035206740d38f491e663cf4877804727ca0b647a68ead1e763cdc12181691e823d74c5c844531ea3d1479f972b093216ca0b4c00f1d3a27442b38f4b0cde10f203fc1251e6200c403f84711e8205a40d492711e9105a60148023001e01fc07284211e664f141a68f4d0e5a3cec3b784b90846039c0b48f3d062e3cdc0928f31010a16d48bf4421869a3d3421085688b9f159c86845b588e23d0403f8031252515a60928f31033a01fc2388f4100624a4c18b8f37024a3cc404280770052008c007807f01ca039c211917088e30d347a684230052008c007807f01ca039c18b8f37024a3cc403b8661098611c4799819d318111c60738047278a0d3ec488f5d1d590d3621180290046003c03f80e502d23cf418b8f37024a04a409380311d3a0d3c2e78f430b6a0d342b487b70dfa3ce40ad921f10d6235c238434d82d20d3479e45b59d3a049c09481691e7a0d3c2e78f430cae1a0c2da8f408b9f1bec1a687b6869f0d3c03f81691e7a04a409380311d3a5d343b186570d063d042da8f431e321fd22dac4230052008c007807f01ca039c18b8f37024a3cc403b84bb318206747998047278a6244a578eac869f05a479e812502520d3a238c6e70c5a11cc44f83db1e81108e014800f00fe0c5c79b98bb1e7663e4146434f901616ba03fc3171e6e5acc03f428d848e3ab203fc125025201fc7a084d5099e16d203fc34f1e8a0c5c79b828d00fe3ce4258805b024a3cc404280770226108c7a684d909a63d247a181a907b6031c41e885511ba18ea211c1f50962049479880770036528c330887329c623340d484711e920f6c2688f42869f0a3403f8f39096203440b48f3d062e3cdc0928f3100ee00a4264925709963d047a68f490cc206a4a71428d824a04a42c6842280ff12c418b8f37024a3cc403b807f035206747a48f3309b2135426580471e9a3d047a28ead0cc26244426407f896203440b48f3d062e3cdc02d81251e62) (q (ReplayFast.packedGroup 6 0x3c033816b126a3d0422880bb038e054c67380630cba3cda0e3c4511192233487e882d29f6000cc62416b9d5a03cc79d80bb05a20b341658f4d1e6e3ce432d824b10d205ac7a0845110f105ae75680f31e760b3479b824b05a23d3432d82cb1e7221a443788f7059e3cf40b58005001e057c29d85670baa3d220b5cf2f01e63cec1668f3704960b447a6865b05963ce44349177104621bc87e82cf1e7a16347a280b7047e4bb429d800300de1174a928f3e82a7003c073858d1e8a00840798f3b129e3d3449a80e51e82131c09683db1e85054616783c92255053638982b2825722ec09586c0825f057c797412b87b612fc46184270cc23cdc32b805d01122814a008f3b312a08dc79a80f31e8a23fc881812b1e6504b622893b0825713749e288bb00c6003c0d78f49099627f4360407f821e253a03bcead0176030c062807f0226003c03b82d12459044e002802b003200b404880211e863d2c25d8f410cea526203fc063320d01de7998ead1e7601dc05d80c30962003c072807f1e6e044c79e83c3072a04ac2fb8609264e471c0e88765000621743438677104e3d047e388f282573ccc1e18ead00ee030c258800f1d3a17d4095853b0fc2146c9de8f3102aa211442588511162223c0b5925d06d23ce404b829504b2464a095c4b1001e3a742fa85a91e8612ec7a086870aaa159411a812d0ec9044e7998ead00fe3cdc258800f00ee3a7440581130bea04ac2d48f4309763d0434385550aca08d4931812d9e8e4e044dc8ff68257003c258880b0bea14ec05d93bd191a24aa089cead029a003c30493271e8e49e434386850cee3d047e385411ffe2b8203fc0bb01860314aca407785b624a479b4005800a3d040978f3100ee130425d98af1e9101de0978f3100fe3cbc03b8113004600a400781c71e9207a409681511e9a15a426c80e502563d149e292431e6653fc79d412b825a071c7a481511e9a15a419881e900fe3cbc03b811302563ccc0cf8156825700147a0812b1e6e6244014802302a23d340e38f492b023cec0a980471d5a3e2c32e8f4b0cae01fc797807700b207a409683310ad249a40d58f3d24f21decc4d415382a23d340958f37038e3d240118029046e054c79980472b023ab41218f3a82a704b40e38f49066207a40028f4100fe3cbc00d930102a505460e38f49025a0cc40f4812f1e6200147a0807f1e5e006c01181511e76490c7a28227046e0a34799930124823ab2146c22702563cdc023828c844f04b40e38f49004604bc79881511e76490c7a280051e8204ac79b8661066207a403f8f2f00ee108c0cf8f33008e0d3a0a8c0051e8204ac79b8661038e3d24096833103d201fc7978077004600a4c5d8423033e3ccc023930f1d5a62e47a2412d83d2071c7a4812f1e6201fc7978077022616a47a18089025a05447a682dd1e7a06ac0ab4151825a04bc79881c71e9216a47a181e902563cdc0028f4100fe3cbc03b86612bba4fcc79e86e905aa3ce2096c1e9038e3d2403f8f2f022602dc0798f3b05a20b2c0a88f4d1e72211446b812c83d304ac79b81c71e9200147a081e901e60cc479d82d105963d3479c86612906531409641e9800a3d0403f8f2f0a823d1c29d812b1e6e071c7a4812f1e6201dc0118029044e067c0d58f331e7a011c2da8ead1e9a07a49878f453122091c7ae41e98c16033c0718831075605cc0f4422780fe3cbc03b8113062e173c0958f37000a3d0403f8f2f00b201dc3308585118e46b4113834d83e23cd218bc1c71e9204bc798834d08e23cec067812b1e6e01fc797805900ee006c46391ad0c763d3416b8f39062e487a31dc0051e8201dc33098bb044911c60958f37000a3d0403f8f2f00b201dc16882cb1e9a3ce4330808722b2520a095c1c71e9201fc797805900ee04ac16982d9059a0b6c79c8f3d1e763d3404381ab01e620f446e812c82a701ec756412d825e3cc40028f410b5225447a1412b838e3d240978f3100fe3cbc03b8113004600a40078331025604b47a6856909b203940ab819f03563ccc79e880b1fd217d40bc81e1077504b60958471038e3d2419880051e8201fc7978113025a3ab4980844b1e6618ec32b842b119243f40a9463b825a3ab40028f41004600a40178235046e625413188e127c104ae23881c71e920cc403f8f2f00ee044c0958ead008e3ccc0cf812d0b9f3d342b4918c825b04bc798812d000a3d04018801b004600a40178e9d0a7a08d4b3786711e96213cc078f3a825700147a0807f1e5e15047a38471038e3d24198812f1e6201dc0898585231a067c0d58f331e7a04ac0688173249104ae29d80051e8201fc79785411e8e16d47a6812f1e6204b40958023005200bc74e93e110623cecc4a8809301e08d43db86711e9516d626c880b106116160e38f49025e0d347984471838e3d24198812f1e6201fc79780770226008c014800f1e8a4c3c2658f3301ca067c0848ead0b523d0c0449182869b0224c574331804600a400780e70b1a03942658f44838f0cc479b847105b201fc79781ad000a3d042a3812f1e6204b4095807702263a740e38157010e022479c8f4306f65694380834b0f6d071e0028f41005e03cc0e3834d1e7616147a6447186623cdc0028f41004600a4017800f08e2039c2c680f31e8a3cec4a782cd1e9a0d342c2c6590cae3d2c131823488e3) (ReplayFast.packedGroup 6 0xdae7a080471e660e5479b86611e6a52948d6888b06d50e5629e839511164684226c4b500fa527403d80cf1e7e007421f83d7046a195c2134395808e0e52210c0471e6612d426984d91e863d2441a98d50c0263247a542399e823cdc79a81f104723d34c5c94a31d5a46b4023888b072b3ccc1b5c3c5275108e615c82df09a63d0c26c8f490aa202242c684b104723ab401e941b106e0a360d18f3284af3d342698f4309b23d242a883db011207bc02e858d0962086c0fb8f351e720adc14b81f9089a20ec46393f50ee221ec8d093b3084a109c37585450a86151c9118f2f06d6642a0b4cf3b0ee2137434b80f309ae133c7a687951e8605a40fb8f351e7209449e14169899e3d0c04484d51e92135c7a68771096203cc0028235046e07e40b48ead008e3ccc60d83c51e5e454450d8a0c82d3118c0b441f9835a06bcc4b416980ae022415e84b10e6620dc9e7803707ba43da093c0991e9212dc2c68f35007a049c26b84cf1e9a3d0c0b48f4b08c6095c3b5806d24c2208c4168f3f1086239c1ee84f30bfa3d1c21c853b0ab63cbc0d6815482d3098c0fc853e824f12f400781268133003c26a8099059a12f4093c541051a273204cd3a71e8e118426a806300ae003c74e8f3b072a10f429d85670aca3cbc2108823104e210c2b482370b8a049c7988155011a06ac0728f3d093205a47a58099141e3cfa2e2c58d05b20b4c16d8f3d1e723d340d58087141115a611a82d902aa06ac79e4395a74e3d1c230858d00660f541ee83e51e7e3d0c2598395046e5004b948f391e9a1dbc7b9439587ba3cfc01f83e51e864e9c7a3846109aa163403692610ede3d3416d83948a83003c25e920e822764540788057000a003c2a08f3b059a0f04c768f7f02263d347a287e9233612d425984b71e8e3d047a18f490d0e1554c114113821e0b3400784b11efe483c0898f4c8a8309cc16f81cb046e15021b6c3692615072e79c8f3b0b8a3cf42e78f3b0b8a3cf41e19915038a03cc002800f07962ac41b68f3102f605f40e58861111e15a22e2c2b7010e645407983491e5e46641e295070962003c41188291086217c0a7815503a2321429d85f70b8a0ecc2fa8f488b0b3cec114822b078a03cc2c28f3d0576173c145829523c23cd22e7c0f306d24c2c45688272a0d16161e28259322a03cc00283491e5e465c44785691e72541c41188291086217c8bd8f552a023cc22b4c20f1e69150679d83c504b207141c483cb14c512f679a803d02163ccc0878f4500ae039c0679915097a094c7a5806904c6209c11a9401291a3ce4c759209312d12f60878f4502163ccc79a80e7000a095c23180711052217c45084bd1e5e0d2479e83c1235e180c278cf4723aa3d2225ec0e7021e3d142318f3504ae01c4411884302163ccc01e920922f63ce4798875f280207dc79e83052745126679d825d05fe20a445086970aee1f948d783bf1e7a0d2c3f78aec85ff12f479a4011889e3cd425e8823118612642278f4b1e6a12f441688e71046210c8d8882700de3d1425a805d01ce27dc2128f4307aa004417f810b1fbe3ccc79c892b322a63acc4b42ff9e6a03440678f3b05fe1d84aa6951885ff3cec79a80e701a23a743b484f309e217f42448f49090e0bfca8c44bd807a039c479806d1e66093c0858f3a89330014007853b0a8204ba238c5412fe5116e15c8827235a03621d5c3dd01e663242798f4b0ede54847a64395905a239c41188bb0966436c79f93cf007e49841ec8a3b08de1da4bfa8f4c86cf113c22d836681f703ec79b434f8c4e194a18bc03d057a03cc7ae806d1e6e208c03191b1001e0af49d98f5d1e7227f479b424b85b619dca35406f80de3cec7a58781099a137412593c502123ab418b8f3706630ae407992cb1e690c5e79d8f33019e03cc33b87651e6a04dc41188ab322a0e540b1989684973cec3c084cd001e0c5c1d5834f01ca023c79c83311e6e19dc3b2876121d2092a1a7cf4700be01947568f41089e2602198c2411e8e03cc90f9177069e208c1e28f33008e0cc21a7c241057203cc1a743ab81e60ad416e82d705b63cf479c8f37077e090490f834fa35a222cc5482ea86633ab4038845b089e3cfc7a083dd2a410c5e3c084cd0a12141c79d80f3001e18243078f491e6612f40d183c5069e3cdc02d82410662195c1d5831705ba0b5c79e8f3923d263aa18bc761062e03921d5c05f00c246a4756434f9e7603cc007806305b619dca3589fd0ec208dcc74433181e6003c15c82411b9a618479c8ead011e0b5c02f80e480df3d2c3c084cd1d3a043c1988657137a19dc33a8ead1e6e3d04283850900de3d1c304860f1e923ccc25e80f120d2611c79f406f848e113caac8f3f09323d0c25d83db084e233441690f300dd0cc67a584cd021e1e143c08e9d24a2141a18bd887283e165c36d428d84c651aa125d8870db508fe3c68263069257b4113cf3d077a45d205dc06100ce03cc79d858d1e8a02ec073800f004205ac4a789351e9a3d040f4825f21e6245a0f4c005001e4a620e3c02101e63cec2c68f45001e019c0b589351e82114405d80b91e5e071c2a38f49245a018c12f8f370cba21e411241c79e5e00840798f3b0b1a3d14007806702d624d47a08451017602dc05c81c71e9248b426580631e6e174432e990131fe109a0e3cf2f004203cc79d858d1e8a))) (q (ReplayFast.packedGroup 6 0x3dc49a82cf1e7a0f041cc87f90ac903de11b80bd1e763cd41308f37001e01647a5802100be016c2c68f4500fe3d3432d94a510de22bc05b80b9020e011c799800501ee4864c7c8f39059e3cf41e0915507263cc41b4819902f503de7a08237017a3cec79a82611e6e003c02c8f4b0042017c02d858d1e8a01fc7a6865b294a21cc4668005098e132c7a18f4927de250429d812e80b702f479d8f3504c23cdc0f88107046e01647a5802100be003c07b98f90962016c7e782c7058a3d147a68f3d00f215749068f411e8611241ed94b9084d016e02c8f4b0042003c05e8f3b01ee63e425882611e6e08dc0238f3300be016c7a6807f00f213647a28f411e92112432e81a3303d016e02c8f4b0042003c05e8f3b01ee63e425882611e6e016c79a8237008e3ccc32d94a5235a074446381a31e92132cc7084d51e8a106c7a341d19e963cdc32d8723011226747a184cf0d1d03de05e8f3b04c23cdc11b80591e96011c79982b505a20b3c1658f4d1e7a3ce432d81a129c612e426285651e8902f602c8f4b03a23d343b6802100be02f47a28109001e03dc26480e5056a03cc16f8237008e3ccc79a827f1e6e27f416c822d07963ce415583c50ad2021c14b91a513da468c3988c7884ff01647a5876d056a03cc0238f330cb607c4110910b235a0a5c4458f3912a60b5479e41d180b23d2c010805f017a3d14084800f01ee132407282df05b609aa082c36d02f503de05e8f45021203cc11b80591e9600840238f3300be003c7a080f7020a3d3426680e505b60b5c16e8f371e723cf404381f507860684a5884bb09823d0c7a485a922aa3cc2082cf41017a3d1411b80591e961db491a857281ef042402c8f4b0042017c007865d0cb23cdc7a682db236d02f611b80471e6603dc79b83c505e63cbc0cf8105017a3d02082c0591e961dc407980471e6604140e8885d10c2462c447982f12a60bd479c8f3d052a07dc9d198f71e6104160238f330c02041205ec0f71e6e011c79982f31e5e067c1e28f3501e601647a5802100be1124c07827f1e9a3cf41b586011e9243bc05e9357158d0dae22484b503a2218cc6442f3808e3ccc07b8f37078a01647a58771046e13c4c8a83491e7a0aec4a9854511223d0447384b50a0903de02c8f4b0ee208dc0238f33000a003c15c80f71e5e13c41078f4104ce224447394a91e8e117c4ab92db1e91099e07980472f31083e15c84b508921974c6488e3234246b494640f7857203cc11b80591e96011c799819f01ee3d0425a84491f2503de0238f33033e0ae402d80591e961dc4079823701ee083c7a391ef096612dc758420f81ee011c799819f0572016c02c8f4b0ee203cc22f91f7020b04647a440f781123d0c0238f33033e0ae487a938f0a76195c7844059808e3ccc1078f2f00b2067c07b8f450b1a041411b826704ca3cec79b8f351f2a0f14aa5886f235a457c87e885f1116053c2e282f30012138c41d4105820a3d341b58f412a42007c03d436b81ee3d140238f33106a3d0c1078f2f070e151c7a4836b010a62721b5c0471e66083c79780f71e8a163407d8f3b1f2a12d40cf8059118e46841b58a65089a62ec79b436b81ee0dac7a24387808e3ccc1078f2f01ee3d142c680fb1e763e5425a918f01f63cec7ca820f1e5e03dc7a284b5008e3ccc0cf858d001a0e1c1b5c43f293a3cfa082c0fb1e7604147a080f71e8a0e5479b98bb06d5041607b8f45097203ec79d8f950b1a011c799820f1e5e067c02c83c502323d2430085c510b223fc00491c681f7041c03e40f7a6a61a5c0378f4d041e3cbc0238f33021203dc7a484c51e6a067c02c805f001e03cc7ca853f01f6099479b954b020a46b479e98bd118d03ee34b806f1e9a083c0848075003e4344c7e80fa8a7f3e54079869700de3d341078f2f008e3ccc07b8f49098a067c7a090d30a8e0134a6b8f3f28163cdc1328b4e841f1a5c2a8853b0a7e3d140378f351e9a083c7a3855b2a1260b491a8f411e76099479f94bb1e6d083e34b853f1e8a01bc7a68551021203dc7a484c50ad23cd429d80471e66017c00785ff0b9e13244de8f3b049a17144308859111e07b410785d31e721fe49df8f3c8b9f011c79985510a7e3d1407b8f490bfe1a5c0378f4d098a15a429d8f4121a6013479f94a71192217c2e289bd1e75171607998d88ad3011c79981a30acb03dc7a4453f8aa2011c799853f03463d242b38f41106a627c7a1453f8a7e4d4a2aec4d305a263e22a8c005001e057a29fc4f11f2a011c799853f1e820f142a2cf330b1a1374002800f02be156c2b38f490c2e12dc4c9898f22d514fe0238f33106a3d0c002853f1e7e017c0268f81096a01742c6800f1d3a0f142a284471e8e52740af8f35046e15742a9915327f23ce22a2c0471e6620d47a1853f1e7e0f7c0268091096a01742788f9500be1634002800f1d3a151400691fd11fe3d3446f84ef0912057ca12977689e3011c79980050c0218142784545808e3ccc1e28005096a003c2a291a1253210922a2c58d10ba074229fc4b500ba3e540238f330b1a0014007843f07ae057c79a853b084a232c8d0915f118e0f14126954b140e275c50d8f368a7b12d421f9230872b14f40238f33106a3d0c25a950900fa527403d844d1e76033c0688f3f003a007c46591a1057a1dbc21f823511f2238c51d8657314d) (q (ReplayFast.packedGroup 6 0xb3c04388691e7a46b48bb882300e2011c756845d08ca3cfc7a3926f1d7a4fac7a440bb816e016c7a68021001e483c25880bb1e8202f47a284c7099622247a18f49008e3ab41ed812d119222bc0448451059a3a7411781f9103603c40e38f330692089ca8a40bd8b1a02f479a40bb8962001426a842f08663d2405d8037046243da05dc0471d5a0b34010800f126a3d14231876b0b1a4384415882d122a239c36284f30fc617dc2fe8202816f00840238ead001e02dc79b8541059a3cd405d80bd1e8224d40938f448177011c75680bb038d03de8a18234817b011c756803d26263d0c26380b98d7e3d1205bc05b1e9a00840238ead001e0b1c03c921901ca3ce40b5886922ee208c05c8f41098602da05cc0471d5a282c0238ead035201b203cc2c70042011c756800f01c612c403c80b71e8224d47a2876b069a172a05bc451295d01e60238ead2f9e054a02dc021008e3ab4007807f05a23d1407284d31e86135c7a091ff119a20b4231845280b30f247994047817a195c023805901723cea02cc0bd0cae01e47a0805b00b23d2c05b80f71e8902de02380bd0cae01e47a080b71e9a01647a5802100be003c25a84490ee2074416d80e509a610847a188e307b63b92023c0591e96041c79d825b02323cdc02c8f4b020e3cec0848f450ee201e47a08449096a011c799820f1e5e13c4c6488e5111e254cc85420f82323cdc02c8f4b020e3cec0848f450ee201e47a08449096a039c05e865700ba011c799805f000a067c10798c911c6239446f91a1111e109c29e842b12a600341ed8f3f1e7a23fc7a1804d117e3e02107c0bd016e3d3408c8f370cfe04247a281071e76039c068865700f23d0402c8f4b008e3ccc0078e9d0bee18047a4820f05763cf4405834328c217d2107c19f089212d402e820f118623fc0068426841f1dc48f6411980f23d0402c8f4b02123d1422484b5020e3cec07380d1019e02f432b8021008e3ccc2e882b9043a083a05ec0791e8201647a58021008e3ccc05e8f370cba046406780d101ce041c08485d11e763d1410782b9096a112410ec4f11ed6607a08cc0791e8201647a580bd1e6e197405b8f4d0042011c799805f001e04640e88f3b00fe0b442ae8f4501ca3d0c25a844909b20f6c7a4842721c6255a0e8cf3700f202dc7a680591e96008402f800f048a074407284cd04723d120e8c0591e96091403c8f410cba02dc7a680471e660b5c16e8f391e7a21a48848952823301e47a080591e9602f479b865d016e3d3402d8021008e3ccc02f800f01723cec3b882451e8a133407282dd1e7a0f0c1e58c1c817301e47a080b71e9a016c02c8f4b0042011c799805f001e01fc168855d1e8a03947a1858d096a112426c83db1e92109c30091a111c602e427740bd816e3d3402d80471e665004b9499151e72007479a8075010e01e47a0805d00b23d2c073810702123cec7a282b7052e094425a96ea80f302dc7a6805b017a046479a80791e6e55ecb94407980b23d2c05b8f4d00f23cec79a825103a2238c8d694e883a3046402c8f4b016e3d3403c8f3b017a04247a2877101e6135c0e88436823301647a580b71e9a01e479d86570d0e3cdc15c82450232222c8d6834d044107461ee83e51e7e3d0c22a8f5a823302dc7a680791e7601647a586871e6e091415c80bd02123d143b88266817b02dc7a680791e76135c02c8f4b0042011c799805f001e039415a82db05ae0b7479b8f391e7a09140fa80bd0cae08848d6888b2a9e3cd205ec0471e6602dc7a682dd1e7a0b5c79c80791e7601647a582db1e6e091402d80bd1e8a1dc43618952816f3cd402c8f4b016e19647a0865b1e6e195c02d8119019e55ec11a411980b23d2c02d80b70cae19647a0865b02323cda097c29705dd046603a93af205902f608482ec816f02f47a280591e9602dc7a0805b01ef435c79f844300b6435c02c8f4b1e6a3f3412a8c272d4e30a205ec0b71e8201647a5980f1e76041c3b5805b1dfe3cd412a8572816f016c02c8f4b016e034426484cf1e8a3d0c05e8eff1e7e12a49e796a71f9a11546ce40bd816e01647a580bd00b608749d78f36817b011c79984d51e9213247a2860100b602f430a8c4a817b133c7a184c91e8a034402d80591e963bfc7e684a9279e5a9c61b40b99dfe4f3a05bc0591e9602dc7b480b700b23d2c010800f020e483c10e8f36816f01647a58021001e02dc79b80b91e76041c90740b9816e3cdc0238f3301723d2405e8f3d03420f0c08c8f45097203da08cc05b305903de02c8f4b0eda0b7c391805b1e8a1e544f389e522a102f602c8f4b0eda0b7c391805b0042011c79982d914023d143ca99151f2212e405e40b980b23d2c3b682df0042137c391805b008e3ccc02f800f098a068c05c8f3d05b203940848f911e8a1e5405ec9e7078a454205cc4c50ff2254c39c88d5110d02de02c8f4b008e3ccc08c8f4901723cf405e8f3b0eda02dc4a940bd82323d2405c8f3d0ff2011c79981a3098a01647a5802109be017c007810724323ce443494e310de21cc2c688f711663d1439c873b0ed21ba42848f430bee4b7cc7240b9898a01647a58021008e3ccc00798ad1e760b3cc7c40b7911646b4a528f3480b701647a58021008e3ccc02f800f046e02f479d82611e6a3cdc02d80b9016e16347a2807f1e9a196ca52886f115e) (ReplayFast.packedGroup 6 0x3cd47a4803d049e12dc02c8f4d057a1dbc0a981f91e8e4e3c7a180892332031a02cc67b001e135c05b4025808e3ab479d805b1e96009403f8f4500b23cdc166867b024d01660238ead048e3cd403f8f451e7600940328059008e3ab40078117104645dcc8994a51e723d3426b9218822f011c756858d23c901fe79d800f00b63d2c01284c9022e01fc79b411784c60b3433d946a80ff016c7a58025099201bc7a6800f00ca486479c93db09120164c4d849b09423d0c79f84bf0dd20f6423788d9235a520a012c05900b63d2c0238ead1d3a3d0403f802500de1e347a681191e6e0b1c283816b030e069c18d8f35046e00f40f88117044201e48bb8f331046546a0d3c4890986011c75682cb1e72626c24d84a11e863cfc374844508de486c213418787b60f5cc588f4282d74314283411980b600940378f4d00fe3d2c007806304c60b34a35920f24323d940488f391e861ba44d04117aff23cd203cc0471d5a113c284860f1e8d009603f8f4100b2003c7a280251e8601e479c808f241e3cdc0238ead23fe2334416844b0b1a3d8203cc273004a3d0c7a080471d5a3d14225807f00b63d2c00780791e6e098ca88824b241e1c2c0c38f4c80f301640238ead23fe232c8af824710d100967a08f45096a011c756844b0b1a01fc02c800f0122483c79b8117004a01e40b58f3880f301640238ead05960c7c11b80791e69009603f800f0122483c79b8f410b1a01640238ead02323d3416880e5004a069c79c86ff12ea0a4c1d184411e79069e25a80471d5a112c2c6816b857e213208bc07f001e02449078f371e8a3d0402d8f4b008e3ab43c181171e9904660238ead022f0b1c12380471d5a1634c5b407f808e3ab43f4807e8177011c602407f80b23d040238ead01763d1403f84d31e8647fc466882d017b43cc05c407f89623d040238ead00b202ec7a2858d08962054783805b00fe3a747a694a31e6e02f47a184d11e92045c79c948f0fe902f67a080471d5a02ec7a2805b1e963a7423584db258a169205dc05b00b201fc25880e301ba035c7a580471d5a003c037878d245a131c7a6831b1e923d0c879878d01763cdc79a94a52a1e02f205dc3db017610b446490fd115e07e4c8781f9047e0d241648f3c8177151c05d40bd852a52940f8886b0432461431c86e506ca499c1538f3880ff038c06e80d71e96011c756800f046e098c79a8f37007a01fc7a694a510e645dc466882301723d1491684c71e923d0c4a093ef017707a479740b98896438203fc0471d5a01bc7a2858d089601e202cc05b1e96011c756807f1e6e02ec11b8f35007a02e47a086610cc6197c02c8f4d00de1e0c9778f45052a112c25a827d017a43847a48823104a230c8bb88bb10ca085c19b816b09a63d0c1ed89f70a8624dc48f921f023105ae3308f4d05a2195c74e93230ec102e602d8f4b0cae02e47a2878d09924f6c86e8ed30a124e3c256938329d902e60238ead01763cd401e82370cae02e425884cf09ae3d0c7a6816b1e7e0f7497e843882d7137422b848b24c20f648708725104622ec23740b9808e3ab405d8f35007a01fc79b82370cae003c86d8f3f08ae4384411917701fa3cf416780b680b3016c03f8f3701760bf405c8f4506220ef40238ead1e963cd401e8237089609f48708f49104620a48bb885f01fa180c02c8f3c82335b4c23940c7a9523cba05dc07f1e6e195c02d8f4b0176031c7a686611e824e3c08c8f450f1a4f6c86e92f70631046605d8e9d02320b2c966415388c217f495e90e08233163402d8f4b0176031c7a6807f1e6e19847a08657271e3d0c25f8089058e011c7568f3903ea1ba40788f3f07ba436c21c974b01c65d9c7a49517052a1c1c1b2908710f63d1ca4288a281e31ba426e84bf007e115c24583d9230e3dcc31c9274818f1e0c168831e817701fc79b865700b63d2c05d87690f061e34180830b1e9a3d1416386611e8216340078f7f077a011c7568057016e4e3c26a8f431e9202244198f3d0ff206bc063883d115e22cc1cb8737175a0da4373976f1e7102ee03f8f370cae016c7a580bb25620c6c7a680e3059e0b2c3308f391e82436c79f86e30dbe10dc9c7912f249e0f547a180f11e8a4f6c38d84ac81e312fc0238ead0b1a115c6ee8f728177016c03f8f3705f202e47a282950cae3d2c0238ead0dbe18e405d8f4108963cd405ec23d03e200f4870821910ce20aa05dc05b0cae01fc79b80b91e8a003c9c780b709aa02ec26b8f4c81773d247a184b3011216341de80471d5a015c16388331e7a1fe40d7883b11620e6205bc065016e039205cc657001e01bc7a686611e82132449a80b7805a10da03fc65700b63d2c13182cd280201fc7a2878d06360ac438e86de80ff195c02d8f4b04c6500479c800f00fe3d34166946b01763d040238ead2a22112c08b8f4904fa134493f8f430dd2011c7568f3504c6094c615407f84c60b34a3580d700c61e0c9588f171d8a1c4c3ae405b808e3ab4007802100b6195cc6680b71e6e018c2a08f3501763d0432c8f4d00fe02e205dc2cd008e3ab409381a6816f016c010800f0cb619747a68f4105a2482a02dc05b008e3ab40328f4108a2286402d806500c6018434b955f16f101e6ac1803d22c9016e0238ead04be016c7a680210d2e011c756800f016e02ec79b868f00f248640728f3902d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ab479a92cb01fa4eac06082c71e7a3d34b9b880b0fee3d2430085d280b7004c79b801122ee487c79c85510fc20094003810b1e66043c7a280cf008e3ab474e8a630612016cbb5809703de154c10f8f470182466a02dc0131e6e00444558025000e042c7998369073a3cf40d089f28027154400888ab004a001c0858f33008e3ab474e84bd06920d1cc8a822f1e7a0f04009836907260b247a68687017e19dc3f48f410aa63f1c5324013808e3ab4012800702163ccc1a48f3d02263ce41e084bd045e08c4bb583091e6a094c5314011804a001c0878f4502163ccc2a880131e8e155c7a4860100223cdc42c80e7069264544bc8f3c802700940238ead000e208c0878f4508c20bfa008c823008e3ab4123800d804a001c0878f450aa2039c0238ead24d63d1c2ad8f41089601c2003c551000e3d042ad8f471e76004479b82b9008e3ab4121802501ce004c2308f45001a0d9c42f86572969004e2a880071e82159c7a4855b1e8e011c7568f3b00223cdc01280e708b62174471800d1e8a12dc2fe84ef09e60eacc6493cf0ede1a4c7a5400d8aa2001c7a085671e92156c7a38f3b004a043479981a30bfe1712003cf3b00223cdc15c80471d5a090c2a8853b000e208c4619177001a02dc02d8221002610a205bc5510a76001c41188c3001a3cec0088f370572011c756824322ee3d1425a84250026087a006c00710463cec0088f370572154429d80471d5a112c2278f451e8e016c2ab800d1e91001e0238ead1e76004479b82430aa214ec01280e7000e3d242ab8f47089e01c2003c2b9008e3ab41218025098202dc0d18f33278a624405c80d9000e4b5443940b7804a039c0238ead00ae108c02d8f45089602f2008cf3b004a039c0238ead002202da05ed269000202e2008c0c71e82011c7568f3b000a0d2479e82bb0aa214ec01280e700ae230c0088f4b08a212647a391d51e9213040fc956280230d2479e82bb068e15443f0853b1d3a004432b8671001a1edc2b08f4880231a5c45580471d5a001412c83491e7a0efc15d802501ce015c74e8f3500223d1c8ea8f49098207e48a993ed07323ce47a187f90b923d32008c0471d5a00f412c80250022058c7a69915017a4f1479940c7868e15443f0802501a23a742b192d70251003626088c3004a039c0238ead00ae10ac216844b001a4f1414688fe80f300fc22b90e080b3067c799402580b23cdc0238ead0662009202dc6610cba01bc7a64059808e3ab401280f300b20ad416d8f4d05a63ce416c8f3d00b63d140638f41089601e205ec047017a3ab2063c05b1e8a016416c8f3d05a63ce416d8f4d056a038c01280f3008e3ab408b8a0f0cf63cfc9c7803f08ae3d0c06380f0822f016416d8f4d004a016c7a282d91e7a0b4c79c82b501e6011c7568f4b08c601e603c8f34817b02e441583bf111e4ea203cc08700ae00f4127829703e601b4411882b2362223c9d9827b00fe0bac1c5872911fd016e02c82d31e720b6c7a6802501e6011c756805b1e9609743b68f35234a01fc37386e911163d0c41395d126123cfa02dc05905a63ce404382d91e7a0b6c7a682b5004a011c7568e9d00b63d0433d91c525a24e3c1f48f43097e5aec1a38f2f0356466202dc05905a63ce404382d91e7a0b6c7a682b5004a03cc0238ead00ae130c05e805b1e86574437398a510763cd443d93b280b701641698f3905b63d3437484c305b23cf4071802501e60b7c0238ead00ae016c79a887505e20c5c1e1876900f23cca05ec05905b63d3416c8f3d056a009407980471d5a3cfc01f8445017a3d0c095882304b201b2063c0f3008e3ab411b806d1e6a20ac1df829730a102f60238ead1e7e111401f805905b63d3426182d31e72021c16c8f3d056a009412c80f3008e3ab4c52883680b7011c12c8eac80b3018c01280471d5a003c02c8f4523223d0c05e8f4104b2016a05ec0591e8a018c00784c901ca00b40108f4b0cf64b4202dc0591e8a018c012800f00b63d2426589fd01ca3ce4010806f1e9a1ba405e802100de3d342658025008e3ab428498f5062e3cd205ecf3901e61da48d28f3480b701647a28025008e3ab402d845100de3d340fc82bd01e6011c7568057263a02de411950680b712ec04480591e8a018c01280f3008e3ab402d806f1e9a0af40fc90f3106d016e1ed802501e6011c756800f004203942668f4d025a2334416813480b3018c01280f305be011c7568057001e01647a5802104ba1dc423180e50962016c0b48f41301e3d3426c84d31e923d0c0fc8089016e3cbc1a494891e7902de2a3880713ee000c466882d0171016e0238ead1e96118c012877104ba137416f805b1e821a1c3ca822f1859016e32b84b1008e3ab423180250ee20974079800f301e3d3426c84d30ea23d247a191ff1196468444788e33192255c2fb8f3303d60ef48f582f51e720a548894059804a011c75680591e82016c32b86771e9a02dc12c8047017a3ab205bc76f096a011c756844b01e6208c41688c311ce0e3a02dc0591e82009416f80471d5a003c79a803d049e02e4415888f31a6016c11a825728d5016e02c8f41004a0b7c79a80471d5a093c01e80b91056223cc698f4d01e6163c3b4807f00b63ce203fc2b7025d016e031802505be011c756800f13fa1614a0d8f3280b3009407980471d5a0014007867b0132) (q (ReplayFast.packedGroup 6 0x60e14e8299205d05aea9b93fa82d3294c5848133154d058e07f80b282af1c9cb69415584f259e20a9cf8d214a423c0778f288247048cb07414f8b06107c1be913c829b1bbc454836e826f1c648a0404f81fe013c057412b84922d42003c0072a8604ac35886a71cfd04aeaa1812b1d1104d65a8824704763bc2097c5dd2e7904b63889302825718e4aa19688825300cc145829105ae2d92093c6cd2db904669a68650822f0e746f5812506a9044e28985172f2d041638c830b0f2d03ce3a1929a81e3101c29b40d98c5e10c434540c78e3e0aca062c3a9257d030e1739347116e1dd2060c031003e050a05fc09109a24f7a004c0091f063de414b8f7c817b0d8455540bba20a17d205cc7ad0f6a0d5205bc4e7279502b620f866a813f125c31195e081331ee43ea9019226a27041aa83cd2a225cc4bb4408984c60f32042c6990c3a50d203fc55509aa016a03cc5150f864e0429b857707e22d8a03bc3250422616413c957303060cf2038c5132c6501be39286a30ee501a6195806880db1c74329406baaba6062034d35b2ae23decb42405b838617d202cc713050e1c2202bc0350c6a0a24023c47d257500fe5c985bf1c5500f6388871f27ed009608180ac80271c7cb9140118f661eac1a9400f8e3a48a2006c2dd27c50026004907305364122004c29d053240e2003cdcf27b24f5c6f240058eba1d94269870880071c449834001801a3cdc0038f2f008e3ab40048001004a039c00280111e76044415e82b70576000c7a68f391e7a3d0403781f708a204d4007882324023cc2008c00d1e6e00040038f2f004a004479c889d1e6900460088f3d001a3cdc05d80071e5e011c7568009004a039c00281f7001e45a47984011804a043c7a280bb000e3cbc0238ead0002031406080e7059243cc7a6806910462fdca60400fa7d2027c9d1400d8012000400282c5057e3cf479c800d1e6206649f4400d800e3cbc01280bb008e3ab40739168801300940238ead02163cec004824f1e690026000802502163cec15d8f3d057a3d3415c8f370182001c79780031e82002441199110a7611c42a38f470b6a3d22004c025278a011c756810b1e76000c7a0844b01ce01c2001c00105763cf415e8f4d05723cdc060802501ce03440238ead1d3a1a1c1a1834b2d8214eca8399111045000600080031e82030c0038f2f004a039c06880cf0192011c75680091e6e003425c84b31e9a3d0c1f288710ba2088a006c0071e5e00940238ead1e8a4f140878f3312523cea004c0031e82030c0038f2f004a039c0238ead1e6a00247a293c5021e3ccc79d824f026e01ac8cb81cb10464ef4447884302aa14ec8e28f4b001a3f947a6400d804a00247a2810f1e764f14799876d12a6641479e400980063d040238ead096e12e47a48f4d0d0e0262001c0071e5e009402384b5098613047a293c51e9a01dc7a44001808e3ab43f480071e5e004402c8011001220ac44788232362001c79781ad1e9206947988001001a3cdc00780031e7600949e28f3500263ce40fb837b27460534ad24013804a039c9d9807f0dce1da43b793b91e990046000800d1e6e003c0038f2f004a039c0238ead00ae211a007ce9d010e021479c8f3103ee0dec9d193232b490036b598f3503e2497c79a80471d5a00f4b59802501ce01a2004c025000e3cbc0cf8f33278a06b47a480e7008e3ab4be680711e7e62442308f4124de3d1a001c0071e5e00940858f33033e043c7a280e701a2011c756805711fe45f44118003007e01c40ab8f3f089614ec9458f408003001c7978f3d0356009407380471d5a003479b80110012003c79f8f3500023d14087806b1e7500060448f43004a3cd40428f31001200040038f2f01a2011c26e805b1e7604440098823108651fc29d928b1e8253ec2d48f488027011c756824f004a039c068806d3196004a035c14f22ce04da02dc025008e3ab425e822f04a62592007c011001200040038f2f0356009407380471d5a003c79d810f1e8a115c9ff806a801f00440428f310012001c79781ab004a011c7568005001e016c9e28f330786053c8e4884b02fa22c4082405b800e3cbca6080471d5a208c12c80788023001c79781ab004a039c0238ead00ae23fc4638859231600440038f2f0356009407380471d5a015c002800f1e8a4f140878f331e7645ec1e193051e6263cc7aa4011800e3cbc0d580471d5a00448cc8f3a80273d0423183e28023009407380471d5a015c0038f2f0356231c8c58005001e042c25e8f330fbe08bc8bd8bf51e620cacc78916e801b001c005c21b06a1001e02d801122ee0094003810f1e8a154407380d1019e011c7568e9d0fc2004c79b800d046e0c3c182921f016e3ce4195800b058e0b147a68f3d22360ecc3db95610ac63d02005c0131e6e00448bb800d046e487c79c8025000e0c3c05b85510fc2016c0858f3301ce011c7568057043e002c47f956d033a215a006c0131e6e011c75682470019016e01293ab000d00360098f37002245dc4558025000e042c799810f1e8a039c0238ead00ae00344b2921f104e3ce402d83bd016e0da405c8f3d03423e6c1628a090736195c47f8f4d0fee5cbc25986ff1e8502e62a88025000e042c799837b06520644b469383039102de0098f37002245dc0f68025000e042c799810f1e8a154429d80e7008e) (ReplayFast.packedGroup 6 0x136e393820e89932e2c2df85b717191316b1e8cdc891b123456844c395ae29d41ae8aaa897b2b241ae8a9c897713ec3cb44b98a3617a4aa387d9096b4be42b742c385860d5a259c67106ad12c613195a50555128ec199060894350942d6449b8916516224cd6f90bae3b6c30a448d94de0d74552448b8aae4be49cb4473966611be2378aa488e30e34883446f86be2b42233c7af0f521ed475244658be24f1a231d6d708cd118635b937685930434164425d8f9209721b5d25106d5091634c8244822f0cbc08b445f8e2a2e4222ec7cb1455112622489de82731ef409c445b88f260da22cc7152131114e38697e087b700bc1ed445189763b72227c4b508b103663ee80d8889b202c7f84443811634da220c7171f5510b6185981088570b3c51b44298fba603207ec23b01f9109e3fb8e5a87ab1f8c1ea44258e325d7a027c18f009d108e38792b488431f64c2d441b8e1a3e9a20cc51320890fa608184a287cb146cbbf43e3865e5cea1edc01b2e7d0f663df9746828b05144d443d58f8635f21e2c22d22390f0e196938687571c5caed439b87ba0f9c29b439981fe4c5a166c2cd27c10e5e0a1814700a64e2a1cac7ad2aa90e3e09f813b2a4d0e2e39195b6870f58e4909437d89ba1de21b7d6d721750db620c821b2e410dae86293f686d30c3cbbc43678bd2516a1b2c5ed259d0d36395910c817706dc05d43478aae0d4219ec23104010cc69cf935e865308ac1178760862f13643b142ff8c4a4d9217ac71f22810bce21f829685e31ff4285877685df1c7c93342ed81821042162c2c527150b661dc84fc85a753bcaff42c9899a0032162d5d124250af60d8952c8577145c06096e2856b1f7c4e742a78c3a4e1214bc61d0d3a1992146c71d06060ab2144c7b506560cb40bd978e84ff1034c38841284fb08449ce427b8c7e226410e426784ce3a443978e9484cf1c9c3958e8e84c33a4c74c87251d2d097e38d8479080212b212ec6230e5e199a12dc60d202d095ebbf848301ca09562f5973c84a31f6c1a9984306ad093e3dc87d30a361eda125c7192c8e5574919965284931b54b6442458c3a504cacb94e684871c9c827945c847f1c2438182d70ec908e63958084845b08b42c196fa845b2b7c2be8ae0844f14bc0d4422380a63c0a021c0431e9e3d4a110c51528221ef4a0e85910bae5be49759045023e4f241ef856d25f2512c1959631271d087e1448200843b0c9419e409986560e7404c8dea843305d48544217a1d247546e0420386aa0d5c16c80f683f31c5432741f7af8a4c820fac4d10e0507ce395820e8357516c1d481aa83e306ac40841ef874606acb1741c38e1e0d3a0d2c5e90a364d720d0c21112062254a94863e82a70e348dd4135a4a649fa095c12b0269016e26c81c3032a02340fa81f72cb2016c3f981f703de06540fa81530b525ef42554153a4f2016c3dd87a50f461ea43dc87bd0fe607dc0f781f505ba202c0ca808d09b210340a985a9254605d41e981c3061e5f1ca6690cb2a7a5dea0a9d279011a202c0e182dd09b216a40ba92a307a60c3cbe394cd21964e8c019912680b707dc0f781c3101606540fa8199023e0584046838909b21c8c2e1817d073a169c2d4815300b607cc3fa87df107e07c43db8323068a0d0c19683272cb20f4c7f882df061e041c08797c70e1e1864101867503f2085c2fb81310352052401b8b470342303c6008c5902d606920d0ca91043233446708d0707ee082c0d08f6e8433082419e88932182229440183710f9634fa10bc69705be17dc1ce8389041e06a40a48037042e05ac6018c1318ba069610881a4842f0e2410b892f286d085e48188a706e234ec6a48c7323ba34ba107c9331001080e2bb90190406083c0958c612be23162107c13518c2430c6314203840604d43ba892f125a229c860880106e2305a101c12b2a7254ecaf88c2e82a7070c405819503ea06642d381f703de023426c872302fa175c3f082032032596493c8ff125ea5184ba383432abe603403f977700a6012c09f944d2aba09bc7fb850302a604440958c0d05be5f1c5348a7514de297453282111f09080e89087e10386202c0ca81f50332047c2eb85a90b4e07dc0f7808d09b21c8c2e192791fe24bd433a86732e8e0c8c1a2832d0ae207e434b8131304a5d94a26850302220c3cbe387f50712080c5a3870f100225644818895041e16e46708c8f1c16084419e420f9b9238146278e6523ba327a101c3891c122004285943683f304fc297963683ef070c40581f503320e2426c872303ee1a5c0fc820f0bea1f84101905e841f0664a6c81f5101606640fb81f90d2e032c1c484d90e461fd489095030e22141c30c82038aee54ca0fcc0cb10161ee493381f32a0655a438992b107a507de032806310160b7426c94d903e60f4c0f687df18a907d616e81c3101606540ba83ba83e7202c26c927927225d320f8d52725ea012c3be877f022107bea0190ee833f067c8e841ed8efe1fd20f4c61d0f9a1e820e8c51508fa54ac29b41cb8e360d3a0e4d7b120b21d2a0e3c7d70bc61d6440641ab879e0f34ac0880e83430684787848d1e1906861298247204905ae0b581a1186d06a602996150825010e0498f4f1fea0a747fe40398072010c0228ee8834f4b5c21a41a59dd2404c7fc819f24f906869fd816b07ea309a0c3c053251d))) (q (ReplayFast.packedGroup 6 0x15b48ae92e48b97349469584f51a421e843e980171a2e1ee450185db2f825f146e08723071216fc5bf90c518e20ee427e9603269607140e380c30d32349a27acd2509ea34b469087311a3e1f4c00b87db06ca1c5c2ed84fb0b961c24b2e881107e21d341dc931b095d172e2ed870901b651a439f85771a4e172c69444f58ede1e8469087d31406176c27a85bf16fd13d600b947322ba4d7c27a97b08edf34b468b877d1a2e34ac696876f1a421e843e887d38b6e348a3e8c0170fb6280c2ed8709102251e439182dd07120ee463880c309fa0714b0147a19a4216f468f478d8e2e4d8c66589b906ba308a3c3cccd06ba30923c0c35d14c91dfe8628bf9018d0b561498ed505aa203a3bec35f19511dee61195691b5d1dde14f94168ee3005c0d5476f9a4a1aac695476d86be332a3b5c71f01560ac23afc82130a61dd239dc69f04160b8c14fc29f12151ce600b9003264e583239bc35f19911cd600b95cc8e67005c3eb9467038e204439182dd2c164d2a398c5bd1a411ca6316874f0e15015e1ff840700ad0dee3de9390826b005c9b3817926ba11f4386837b026a1c1c87784ff013a12aa380c27f22211bfe37c837b26cd1bee26c92448df31c4423e80470e0e18b493c46eba6ba4a0c3d8808388fa011c04185b08dcf005c308919d00691b162ed87b10f5616b437d87088d2755fcae386f92af91a263e785150f7a56d46e0952d24261bec1bc87b680af005c208936702f2015a343c35f1999183e3e7859701b507a600b925281b7005c2ed8f670c9e1c22065c74f28cd02c657185db15dd01961ff853080c70f24a8a4061abfe1adcb3b405f821e483a01dc11d02bd009eb9c815e804718b4389870b21961f4200bc05f20d600ec02f938300761a1c02f87b901b6032c011801700c201942cb898100c618240a487eb12e2262c01389870dd6143ca37833b0672499c5b386e72f060b7c04982a901620c6c4b5871b2ad20a944cb899b110a07a2030c05f0faa0182031c7d500bd018602f87eb22662604307803b00be1ee40318061072a16b43448614804f017c01380170826192c933460f802e00ec02f80230b2e05243dc8687004e077c307946f0dd6104c32587f48077017c83589850d2600ea342c699287115c6222906481bb188c82a4065a26a017e02f85710d0d017e34380650d0a077c36287bd134e017c06e85770e024934c2386188d0b26444d3805f0d0e1a1418882df1346260484986b70b161de4498894728a252f44d546c5934e1a1c4c089870b1215c6a5e97e90dfd0196362868700ca018c03094bd072a5fa43f086ff0aee15c2362c9a7002e008c96381430d0e018c03094bd072a5fa437f85770a661b1237fc68700c6018434283510712017c18880650dfe1f7c34a977b0e461a5ca9947098bb62032342c68512c51c064c0858313151a4e2e1869280bf1a14031805f04d2258a375c06500be427c7ee8fd9088a3b2a342c685046e018c02f812b29921baa37fc9a7134626acafd899a8def094c123902a8dd71fd403180611e211a163428247297d1b9e34380cb002e5e0ca6f92a48d8b262c2be89868d87432480546c18e3a450235fc5d728b1031e05580c68d2701940318061072a4dd2343c687298e1f6c87c97068d0f25c44bd868706be269a344c7870fe91a1e83587d500c2018c1ca90192fd256b4b8383570646260487486970d0e4e0c2cb94c30dae1b444cd89971316261c28787cd0c3a0fe48b1468780ca018401d96b513091a1602f94bf04761a0e1208ee68d031c649b1467f8e4a1dca33cc62d0e9e581a339c12d0f624d72337c61d0d3218f20cbc053032d01de480890b114a221444d807683df0e8cb3881ee8893112479197f12129025e381870905ae025a233c2d508cd112690284491e3519ae38d840529ed198e20f90a08a7b4a249ba4495877241620e4c1c92f624bc20c2cc49193905960b2881682ff0234adc416582ca06140bf8f5687fb1ef42bc8eaa853f221414f427584ea57c4a9d8dd10d7a316213ac3fd1bca09d463043fdaa7254ec3578c2e87af104c207871b29a5011624a8045087e0f5c29e88bd07f9197e4e289c70e4e272232ed0bf0a6d196eb5d91448cb31edc308c5230a4200d20dbc619036e1842327c8110c260b24308405980b2134c99d434f8e260d3a31dc5b90c1b170452745fd8bfa3572302cad70c070d7c55545ff8a021e4a2fecde506be33422f6c5a1247d17567038e728ba7432c8ab835289df13bc5dc85bb1c09026e227931501351746047957686f306ec1bc8a1e8b9f40d47ba82992085172e34d87c516c51726b00932d2cf10a0614092128b8b17042de8b9a8b6b146c2b745a58b822bc22c7d65b0b7e510a2c6c633090a1c2a2c2c7b10dee16ca2b9cf9f000115b62ec85b08ad3043c284426786662bb2130c26704c11146228921b13ed159627d8797095604042b0c4ab2a1a129a2aec69d0c3a3b1a2a8c2850c6a5e1a2a3c7db2f85000e23e80028a8b0edcbdf41a7834e1a522a1d6330f624d92100c635040111963ec83dd08ca10da2a0c74f260d14feb9680350c6a4fc2285c3072d4a117c1f482b28a0b403456144f38ea64c1a099cb0f14b204cc55644f19a6216ec5c043a18152101c1d044ef8b7217045ed44e3972e2f2a25ac7d30a365be42eb85950969137e50f912502f5) (q (ReplayFast.packedGroup 6 0x5c32e45d1802e17420bfc01702fd1fa600b97b48cb3005c32c4611802e18420f7c01703dd193e00b864e8cb7005c32d453f802e14fa166c01705990e3e00b838e8513005c1444257802e095a164c01705910cc600b833083e3005c0f847e5802e590208cc017023102fe00b80be8247005c09147d7802e4d2a3e9c0172a4d1f4600b96e681e7005c0794799802e4642006c01700191e3600b94da8f17005cc444787802e59ba3bfc01726991b1e00b86c68ef7005cbf7476f802e61723a5c0172f8d1cee00b874a8e6f005cba843e5802e0f92399c0171f011b6600b9776873f005c1cf4693802e5a5a343c017269113f600b84fc8cdb005cb9645cb802e27ba2ccc0172c4914d600b945485f7005c17d4527802e4c6a291c017268913d600b93188973005c89140e5802e039201ac01700690b6600b90be832f16fc058819705b2291c3dc84b5a9be4e440b642d9ad26065c05887bf252e1f043df94df0e6205b20cbcadf05b2065c05885270f72049c25c42d9896a14f425a85cb032e12d43dc84f5218a2efc16c44f58f8212d60cb87b9016212d41b5977c896b065c05884b50bb61a4a25ac7b9024e12d21fdc3fb15b912d62ed957f2cf65c0a0d5d76906a9065e0d5853d0162065c2f093408357065cb4e80b0832f0d9429e83650cda0d94bbe876f0af202c401e85b71b9637240ba87c70d565b140cb816d1b8e02ac5b1819507e25a1caea419783564d9c0cb852108250d96058829f8bb64d02111c5db26b9072600b96f4824f4314928816c8163049c0e4829f173602c425a822281630a7c0938b9b039202c427a8365044513d65cd83d904450a7e09380b10f32049c05881c9053e14f41b2c0170f9e0d943dc85db10225f14a3484f52c4e126c29085230e2e13ecb2e9593036a26e498d84af072a14d420944f5837605ec29184de8937176cb1397010b610a7e09380b107b214f2093c0b10392049c14f8d5309361e34bbe412781620724093829f8f160d9ca13412789ea02c40e4849b0ede16dcc478d57190216646e381272b3e3092093c017142a1cec14f8dc51b361c5c093429f84160b8c14f8f6c8b3326ec39886d90f0d126e2ed8f670f4107260e48ade844716ec6d541c9893651d429e8017093602c439b8717219e1fd4bd287a306ca16642f48feb039251a423c938f09fe076c050913f2a92088c0cc45998e6e02c424d87170fea1dfc9b194750af216643b785b7190233341088ea2893702c439b86870a7a176ca3496510936167a343c73701621c5c9b1877b0e6616dc3438d568ef7176c3bd95bc8e6f1cdc56f47998bd251a424d47378f8202c439b977d0f17005c2ed8f6722ba1e643fa878b0a0213e4bd891bc897316f46a8449b8fb2126c25c47c18b7e16f45cc47a1802e1f6c40883b926911dee00b8f670bb6146c3ec877a8f33005c7b385db0f4e1e8c3bdc12f26911cc63df939087b31cfc0c3c7db0e1102c627a80b107b2061c6d682ef18fe36cc3e798071b62187c13c92c719960844ab38883123a5a54b3c877a875b16ec5cd41ab8e2211f4b249110830f005c1ec80b1030e0eb43e785b7142a06aa1d6cf67075914f62df85b7173d061e05883d9030e1cc44ea853d0cdb16dc6dc453d8f72146c2f481a528fa48bcbe28dc10ec219d4336853c8e6302c40c3853b284d165630e87cd2ddd061e57581870b7e291a293c5bf170d0b6600b87cf0bb620441c497c10e465f147b382d913c5061e05883d90e62275434b87cf0bb6036c2ca97c12f8a1ee40c387b92f821c8c8628527158d1db6108827a8a4f2a6c540821105ce5abca9a892f04a3149c0d041878bb6397400b85db10223d9c1dc9139064e13f40c382512c0619dc3d04731802e1f3c2ed881107125f0439197c51ece1ee46e88d59218a320c4ea869705b3030c0e282d92c050f6656f85bd15b902c61ec80b11b6a1cc4399c5b71b951cc66da87310b7e2ea2398c0170bb6287439840b181622baa2e5c5bf174d02c639980b10b96284c39a45cb8b6e032e50a87348163032c56f85b70fee02c2065c73307b213d42e58ff715be1db43e087c50f8e20344088723071216dc6e28db90196146c3cc8dc68edb1aac3f385b70b7e252c6ab8b9f10421f6c40687232bea5abc16f80c719011ccea3a85cb0d560f6427a87331aa61f4c3e8876c8fa7176c3e087c50f8e1c244088daf1b521c8c1c4874f0a361e646d8476d8fce252c41087db0e121c8cb578c7f28f21db2399c7330fa315dc3cdc7db01b51cce27a83d90b9616fc39980171ece176c3e087c50f8e1c24408872307120b741dc84fd0fa2071c3a7934b174a1e6c5ce47d1802e2e8c6de947d26951cce2df86ab0fce252c4108f670bb61f443998a468fa3005c7b387db0e12176c40882dd077213f4b0186ab0fce251448187a107e22d8c8058ba31bae1d549a547a1a2221d8423a96c50952062c97243d9aefa51d439b8d532efa36d41ec876c8e6f1cdcbbe477d8b7a368a39bc77d07b216f439b8d508efb16f46d243d98fb61c2406d859f0a364baca1283d88b9736b42e5876f8b6e370a2e5c0170b9636b450b85db0b7e2e84398c7db0e12036c408859f05ba0ee4a3e94768b9736b42de8d9c89eb172c27a87311abe347a2e5c4f51a42280c2e585bd1a3e1f4c1d6c0170f9e176cbe28dc128e60eb476684fd2cf6) (ReplayFast.packedGroup 6 0x843ef8625045e56dc089979713b65eacbd483c3003e10bc072801705a222ea458c87b116221ec193869711660084211877d0e1e5e545c4889d167118ae3dd94610c561cda459c8c110f622ca45dd1471ec51df63be889f064d1df63be88c111751df63be86a710f62baa3bec77d118a21ec59c48c5864e1a5c21186b90c4e09b43ef822f13b60f74bcb477d90f6230446288c90d4e21ec463877c919321ec46385bd1c1d231e9a88326918b38e43538db2918718442d648c184da1ae443d83270f761a5c3ef8625045e56dc4ed97a909ae045440148bf87124d7a45ecd0b0d4e334245bc30316cd09b6193887b0d7209b445b88bb8d6e424245bc6b9064e21ec13688b3967222c63538aea915f4bacb1c883e915b2c9c455c5b7161921de43b8e010b7a3892450c8a11c5216e46f948a18b6e39c244fc6972ab917f63f185fd0d4e2282136c7e10d2e08bcadb89db086648a4387876305a25a9cb50826c8d7b170cc1f46b9a58e227c35e86b910f633441b0889e91530e941a8489f90f6386c532466b913e1adc60f41bf8c9a06fc335488d81be033418d41bf8f561ecc3d887bb040604740af80df037e2232451c0cf262d22866c98d0a8cb7100432d487d8c4a1f7c01086972d4e102c201887c913f306435c8d5c913b189420588549133584c54f489583b2177430a489384560392448c4d325d5223e3dd86272e2922363158235002121961d3886491131f84bd04887aa7e1a9c441caa706be2b4a354c8830d521af4573488394ca1a9c53842c998ca31d2082d7df020a0b24ad344f789fe13dc072487da24e08c442a487ba6de0c9a2cac66d10b10ee63ed83b90b2921e62de8bb490ef16dc2dc8dee90eb447cb8a487386be33da34dd76906a10c9e193869b165a1a9c572486f817203da34dc69b0d622b9a268d52d09a21aca435c5bd1c4521a60af80b882df07540b7944e84ab146c12a41ff83fe1c1a433d37d307654b2432c1d5079d1ace28a952a864f0c9c96386b28bd7146c2f5971090c716dc2de8c3490c30334b5f485f80a206623c7c70d0e7a1e3a359c85d0d621acc532485db0d62a9242cc7bd0a2a1eda42bc04b0a6d21563de82d90f0d214e1db80e4875f0ebc1d880e490a31fcc3cb45658e2e1592427c7b1071e14ca426c4ab0b5a027430841ab865606ac1c0455f8f62157c34548498e2e592a423c419109d1aae8048532864f1aac34b822f2b861aac4268849045e1a5c19388470e8a51a4a9e868e909f1044926484d8d5621344278849108f08bc3ef8697108d15f654f857d1541213e34b83112ff9213611787df0d2e1d14a34884b8d1a1a3c317927a90931f8cb4986b108dd211e19390f906a60d5c0df91cd04d520ee2df96668d5720ec35586b115d52116a2d84d92ac9210e67c8d848c9f1784327483f8bae2d6a41dc83b166120f618783ca90771adc57248378bb216b4c45915d08fe120cb1f48358eb61d6407248338b6e30fa418c5b90b6e37b2416d43316e920ae010873490530f8cbab465b8cda196a40dc66d0f6d1f46c4685bf17a9147628e87d08f83078418783d28b8b1f042e2480b9b8e16e46d04809999a16ec5b544bb8e2e12ea3e7c591249916d62eb85b48f472b8c3afc5b715bd1d4e13c81568e9b0c0cc0995ee86631c9c3af41bb83be5054198986682831d443a980e481971d44a4884cf260d02c60588197019504f69fc8290819702c406581410f9e1d3428a81bb0bde1ef489a83272032164c89c86cd027a057c10145ef8bde2b1a3c0c35d15351d36065959f028117be3c08a9a837717bc6e081bb2a5907b618a9130828305040659565075202c43de81ed07990f662dd8ba882832bb4405969302820f6440446818b424e020a0c3d9019602c40a08a4687b3032c34080b10cfa032c5728ab315c22a043e387db07b22ba413c87090e461d14b698ae7123a1a6c4a387e70aee206a1b9c38906e51cc63a6948a82831ef439887f50e2e05020cbd4110e69032e3d181970195209e18782fd01c9032e41394750b76032a413c9b10e69209676b880e9047240448c96d28f471e8c874880b01621e8c0cb8a4710362022327c64f1019206e28a93812c4e176cb0d48179fa20e5a40ac7b53079202e87c96928f4702c43d18597032e291c404c5bb15c5200e0138350860b0c142e085bb1b350c165cf85b917310b6e17b830501c909b606782db11ea09b23d1d2c72d2517c62f880e48bcb07a438545958bca20420cbc7db016250443b8819682830504c0485a11fd648bc269958a832f2ebc0cb453d863e0aaa0e4c4fd03910dfe23e940c832f2b1c57580b106fe2b9429e8ab3032e0c943d187cf0f7a0d744ea87ed14ca2b8c570898315021a5cab485b905ce08443bb8ae715ba1654574850d269e200a403c2111501065e0cb8a9a90074d9c23e871102e607a404b47a38a7a02c43de90c50cbb2b8c2dc8adc8a7b0dfc30780b087a348fc90943b5999a16e466443ad84de4a7c13543a384de09ac026929e86ff065cb4941138f62044a0d3c7b10f6a069a1b2d87304e1065e99780b18746065c05883651b565a7c1bf83ac87470d9405881970cba14f41bfc3a306d600f43df87a90f460dfc1da962f101e17440ed83d1021e028489f81a9033107be3ed81ee832f065c56f4801820202ca32ec3652ef917162e28d96802f)))) (q (q (ReplayFast.packedGroup 6 0xaaa3d0ca090795115622a87a089cb13942758afc8aff0ccc2bf4a138e2657ba508cff31ff60a6c7a847998a0e22522f2c507099a1e6406b85e4941f12141f7470584763bf2002c0050e092836085976c85af0b5c1454a0b8e0a1c1c04881e880a7014c2094105a00e04124e6cb4b0b762ff2075c0eb22d515c62b889cc9413033c06f81e4940f1fd427e8720940b27445874a03b0f62c3a330c25904a6091c81140459dd63bcc7598ee31dda3ba4330804494033bac776843f1dd127364e68efa93fb12a45d849f7a88a505a4e6cef7087e3be22b8c57108ae112c83145718ae2419a22acddd1399112622a844893e7166c89a46e99e4a3c743748f0493df043c97149ed889642aa4f3c727221915fe594857f1639279638d914093c7038c06891052851277e2758df893af4e949ee95b493a316fc52c49cf8d462cb24e6d5eb1bcd272613c8c96938f16fc5f249c589ca38524e0c44d30991e866ef8de28bc317843d049bd8efe19b49f8497f881604fc9be486b92fe101443549bb89f6580a46ad57916c10886a0e87cf25d65be42eb82212ba2235224dc3b90fb60a7c2ed87092f6e134c243849b006205ea4dbc90312365174b5c96b0936338742df8bce935714544ab83df0b65269e195845b0cd9268e9dd87d30f0d0b2e063876b05963a924cec7c50f8e360235ec4970d7a28c24cdcfeb2a8e11e44cbc173006926460588cd493171f6c11794690e8a1b3c4254987877e1dd2499c9330b7a16dc7014971826225c24c2c4eb1296208433f4981811e022c15842fb86820becc2a80e492f716f470b49798b7a322a4bacc670b6e31a24b8c3f126f925ae3b887b692cb187c8b149638e3653347ea49578a2a5d04a9649538b7616fc582495195e6160c56e494f949a160c5234949953e161c5514655a99a19524a0c07d237246d4b634937827e04ec3bf49358e4e4f34ae293112d9e1dca499cdf10b72389a496cc771af235d40aa8d18925713ac33f45f389d637fa2f8c5f30be1232e2df88ca8fb3573c52047af8e4a50ba0d8c1b10fc9019e033987885e71c94179806e8eb73d9c3ad450b8daa142a327c7172d1507b638b81ec8abf1f742af41cf8fb2193a07cc0f9039d172e19385ca8ee31ebc3b8492989f65b32353c71d19e90f6e01883da88cf02c46ea43278c520c9a1bbc37708cd188628b96e285130cbc144409f8e5e027a0a7c6a7029d095e28d8256839f068c0e740dd8f9a03721f9c3f30c4218f2493c4e72179249636596a6922f1eb40d349158e3e028cc2b48ff95f6170452a44d18d66121c070814b09a123ee17b826a8ee31ed43b8962691f30fe41fb8af091ef46e415947e981c2219a3acc7590fd123ce2c18acc91cf167c30c48e5aab65712471d6d91ced23861c695c491bf1c9c4978959299e1dd246ecb110b7e296a0c7c18f0555236e72585bb179d235e59085bb14a123560c48616919b2c1c2df8a5082df03340b7486390c630f42dc8c308eb7176c0e394670eb61f5a465c5bd149122ce45985b70b7e2f5a459ce250b762f0a43cc8b3136e21e2464cb6d0b7e563a35cc6b926b22f1235cc5bf0b8237c2354c6a90d71231e95f93432329231652885c115ed05de0bb88c10b621ed47bd48c182ee16ca45ec01d2fb922ee3118fa2905f20bc7ac8ec1200921ee43d88ba90d71ec4b3e877e906320c44358dfe917756745e048b3936e2f0a458ccd719d1067e8098ee9033e3fe244fcacf0b6e2b2a443c887179616f45de48878b7e17046fb487b8b7e561a3e8d88d0fa2388a350c6a1145230f2423cdc50b72367a41dc5c115f1142e38c850a809b1eac026482ba83a0304423477d87465a9a3b8c5db06f2204222acf5f29aa3c2c22a8f148edf5fb44ac46c79a8216e469946b99be617045e346a98b7e16f45dc46a18b7e16dc5a9468f8b7e16dc5ef45fd856646e413844a18fa61a32232c74708661a3a210c4030d25007e963801e8803176c3848611264216b2026c7b10bb61284384401f803e01344158886864f1004326404d803e1ae419386970fb608bc026826d2d4d105e05184aa84db18944ed83dd224d013620b8327009a17f41364417864e119400f80210d2e125421087310fca0394af284168bfb144c3dd80210d2e1df219ac83b23a62dba026c5fd009a09b619a92c704d917f6026832708ca007c3f186970e2a12543b797d526da1a82026c32708ca1a5c02644658d520cd400f832700421b1c9638c0687af1ecc101433587ae0c9c43d889f0d2e007c2fe84650ee20cd2232c465064e17f42058021003e100c33693f10c921a5c43d889d892a1084398968f01c9046609d813f023122467f59425245d1196193887b113e0f5c00f8465257e46541dc83b70ede22443b0476f80421a5c210876f0fca140420b44658bfa0f5c3f185a3003e1194aa44771908a0ea497883290745147e28f88888d4311942f4964c8bfb0c9c43d801f0fb600843b883d72faa0cd619a835f0bfa1a8435b8d5a90f70f5c3544731876e1cc21ebc3270f76008434b83d70a261df61e196a70cd7100c44e43d7864e1a5c335804d845e10a4b5383d7009a09ba335c3270042007c363835f06c21cd4335426d917a1a84667401f84da22c435b86a10efa1ae41938697003e100cbcd8ae6803f0c9c43d86b90efa22c435086b704da2b9c34b84230f76) (q (ReplayFast.packedGroup 6 0x46632987b1023214da004cc430fc6002438e82b300920ab4b2195a504d21afc38e82ad2b4e0e6450e975a80133b240044c7f865a08d2004cc43003e002463f8bf11296208427786d32bfa1c9c50d877299031704580400982c600249638c4318ea228c628937d08161eec3e087f5016723d43258270801331fc0b187e32c861b8c62192c7003e1eec62894110a2a01ac838937d25f202cc205866d079a080c8ab834b00123b4452e4c7f93f2058a63cc5f52ee613643c94c738a264dac3558c7298eb507420c85130b2231ce06088890285058e621936f02c6007c1e683890752228449995c51c110146371865500a25e325e1c39d2eb5228e195839d2742444c1c046bf8dc61954be988a282c72d9c62192c70fc64ce438a871d028e590c1e683d30752455c0b1875d0932167c5e144998fc212640ad86be98e31eac3d983a9180a20925e1cf77292e3fbc5e1888698cf0caca3041c1838254b25f8d45128ca2cf24a4c3611161161ebd6858730da25225f5d0cb1f2d2f4e0ea97da977b5eb45d5d8690b1261ba05ec0bd14e911865f58bf117562f4c5de84e7083e1182632c3cb06a2076476d96f902bd0e66159839907a528361ce83eb141a0f3224cd6f9093261040bd4c638b722a72630d681154505c620584030d2600d42978171032502de69880b71a8510864bf8420854701b449b94f485430a841514c5f8b7633fa0dbc7930c3206dc62ac1e101e5314606084d09897287c5b74c49a7f2613cbb583ca8afb35bc1af857c847f11f4096823f0dfa13342b04c438e1e4ce2451d7af11460a4a5c1c7bb28c218a431546538ca2194c38a86e28543093415044f1970613c261fc7db076606aa61ec4fd0eb51116389844490235ccc1ab453d811e022c06480d50a79033627e8c230a4e186205ac60909fa0edc40840b3816a02cc00d80cc9863058caa88618985f18b4c4148239046505a3aac7570eaa0392615c5b90b6e32225abcc3b0b822d5a614ca6d0b0229aa425c6971095308e27e84aa8433494410c4bef97de16ec73c4c1f838a4d1a308c61108f216cc2d69713031a3076bb984aa98370b9c56c4c19abc637a260bce0d0b72399a2f9c4e70be530565f785c11c29304e3e587c91ca5238e20f88e28ad723d42b54c0f8d3a27d25d2c22904560012507cba51d0d216e5078034901f1f6c1aa98d710211bd662f885b000115be37a880e819b03340bd4123806a048c08e856e9437139450d473b87721cea2ffc3130bfd06060c0896087031a6c1c04a0f8c22283a094c1e9025200d2606d6172f0216ba604c7932a2609a2603d06f2b5e4e6a602c7db076e46fa601c6db075930063ed81e90f6e60f411482d897ff1f143e38b16933750244cd44019ece10025fec7e10bae5be497c945897f3186c16b467f8cfe4524b114bf78c3a199a5fac59f0f351a3e26c823e89c71a3c271492d925a35da5efc77317b713744db487f8a8e0ee42ed8187076e4c84bdb480fb09e203a362c5db0d8a088c041887e97af1c448a04bd5951216ec51f4bcf8a3661da2ffd72f0bfd2f2e9c792132e964f549d24bc78a621aac8fd4bc5a8fa11f411f4bc390f21cac3544bc18b861c8c3394bbf825e03925dccdfd0b7a38825d6cb41168a1c9c5a447e98a664dac3d696e889471fa425143fb95be0fec57246f38aee493413341e3836e078c30c46358c6a1bca5d3d45d20162cda5d2cd4704f2328a505d62d09591bce0f486f3011e282a3f4d8170fd2562a2c2c08d0b0a50825d1c5d70dcd2e7e59d872b169114860ba8521090a16ca5c6ce411c761cbc7244b7f9c2216e473748e38c3a19949cc863e8bab2dd42db85d51c0e2e3447149c99c82272469e4b75973e579c71b46338c6604a60948b748dfb033c06887648de71d740f486fd0de603545bf431d85a20c7243bce0910ee456c4994b9f9c8e38f47214b9d8db6001c84242d78e224aec16b8702944b42d451246b78d6e296a5cdc01f2295285e2db8a4a8d6f16ec59546b1942e1adc3588b30973329645cbc5c115fd2e4e6048a588e7b1b3c7f0862d08361cf48194b919666588459049c7938e38ca5c6c72b1cd50016145800497170f341e782fd03b20392267c4cf0e152e1e43d86a910f241bc4434b818b7e2c3a1a6c7c906992dfe3198a0b21ee1d925bac47b25752dbeba785ae96db120c97e447f84aa11fc1f24b658da613bc5ee93cd2bf92d8615582b30e263a922aac555272d2d4e58898051615181e275860686ef1c4c1bb4b51a79a221a222d2a1088915a651c856893db310c2db8c508fbb42844f68f2c862f0c5c3ee4b4fa29a12ba5a5cb4b04a6091c8144b4b9dda08ec77d47dd8fba1f4c34a45078c32184c08792ad0997132c28343878aaa0e1a568cb3107f22c3251cc0e301a20c6a11ec23d1d5d1116316851c83032104757844518be000451c81811f491476820851d00692a967eb8fd9088a3f7251dcf2b1d9528e67da84451f6d04e6316813893831f744e08574946f29dc2c58a6c945702842844a2996822d148538b48944b37946d284e91b950f9e1f385ac943b1c54b4c4a1b95d62b742748ae2847b059411e882e8bcb61042f244e589ca2c9c2738af4820b041499f4a19a1ea4f749b0447f88fe039250bcb450d5a2cca2bfc6df2031099e2bf8266942b032406a831a86ef0f4c1e6804f06ee) (ReplayFast.packedGroup 6 0x580c1db92fe89973d9c2ed868683df100c20585130b2222240f7433d8bb2120c909421f99760cf465a4171b10e070c201840b0cda189cb82821f02e1131e02892c709331f8c238d49508c317042484433a58e54fc2c58421ae3e2a8a207c7db0f76070c313840b080619b460085190f6d0f862c188f306be2a82168c2d11b0a36046b087af1aa90f5e66c85c116e10e0e85c835f2ce90d8e1eb836307050f5e4f8836113a50d2ec4381c3111e07c21a2c16108e10cf66618cb72e3232fa190cb1b150e249c579430d9b0a3604a658d60843f08a410f42d19b062aa2166c50f2fc90ac61a2857485371f1c3e2887313390a26b3a8361185106e628a937d25d22dba0b1c7b1126e14da059c7b107ad01aeaeb8aa880a300242bb806b00a21f8c9b780b302c61562059d1290372619a028d885001215dc6218051013e02ca0fcc513080622240f8c40b03df100c4de40b3af664e049c583df09a101ae03580b3001215dc3f18b6702c7265419986f326d6102c201813b137902ce03580090aee4b1c05989950666144c63986bf0a6102ce963800900d602cc08cc94f0b822542085c1d92fb502cea0e84190f9e31d40a180290d7d01b628a8c4b10b101ae00487e300a22d9c7fb40519762002462185770fc622bc1e240099886002402883a90fb65594059806b26de1b04036406b9886002402883a90fb6559405982d10fc601ac38e830b0612195476b96a303de5ebc045875881670b44188810b1dad01ae621805100121f6c1d4806b00db28540f8406bac8e0c340fc4051b10a1f8c028811900da002462193f72ede01ac18782fd07b6504428a897f02c61684b398403084219b4059416392fe504423f89bc80d74dbc51c8a1512fe05bc03584030caa0c849b78a15147205bc0358515080659cc1ed897f0efe14c41c397170ca61f7c83893f70f76058c97485a9079e4a242ba4163832a4e5c1e482cd068d01ae4bf866d0c5601aa08cc05100da0024a0a8119061e0bf49af83a70a2a20dc07241198f764e34028800926de27bc963801f2ec645742e188bf12a901b6c42936f0012310c08c87df00da1b2c117892502c609b208cc05126de310c00482df258e007c036830f05fa0464a0a935f074e039415881610512177c8ae84c707c90a269af838903be0fac9b783d50fce25144a588a710420a2414d42b183be513a14dc5d922ba13743bc897b1c8d0a264aa914b0b862dd48ae85bd09ba34d43bc910719c101b69b78c4300120b7c00f806d0233228449993cd1c1101b600487e300a24dbc4f781df0c3245742eb859e80a36214004805100da042cb238a150e6901b603680510c4a002462181192ede07f4b2392c70216046450a866b0a3906e608784ca80db310c028964700120b7c00f806c82c71f7c365822f2b6e0bf44ed84330ec5042e365822f0ef901b635c8b510d5101460048c430fc60144036871d06060c2c18482f90caa1b8c98b840b2d925f4c15887ab0526023c08b877e80db0024621936f00da0ea43ed956505a22092036cc4326de002416f801f0fc601b45b2409f86560e745e688a30f564fc2036c05100124b1c63a806d02160f240ec809f067a5f440af85190a6d027e004810b00da0c3c62192c700a231d445183d526de0b7c00f87bb07e2102c47a8c510fea4e04325860b04de484c10d846b013e3204230409f91fe027c9e68b388217310c963805118ea228c28e8009079e0e9c036830f00a21eec205950b0fea0a24325864904de0d2c42c406d98864b1c0288c7511464dbc00487e3142a28e44f7806d0792042c0ec920f00220d4432992f9135501b6963801f0c2a170c1e7838912aa5d8a035c5f5090e484a028c00918861f8c035871d06060c2c17c80510dc60ac476296c92c0a1eacac4406b976201b43f1936f02c606e40ec800902160f24621936f258e01ac036976f1002007c14882fd067a0a6c13183e08537051c83c905b1f1a3fb414d949687c33e5c24c8c7d28d90cf6bc4835104c61942035c06b176106ce0d9835083f30ea43ed956505a23b5c18887832e5200440fc406ba6de06e483e806d1db6076400483c90f761fd4325849910d201aa0dcc00926de01b43dd87e30a0e058e24c859e80db0024621832b073a4e846f59645222600bc1a881b906b1002662187bb001218943ef833d02c61c7415682b300da624c05283e1080616521f0c7df2d46103c1f083dd2c76569476a869482c7310c19e80090ac62d9c9fb96470c4a1eec3f1893d079a058c1e983a5074e07f40ed941101ca1dec2d0851308664a244e0493d8012158ca0886be8ef74e0409f877a8d7f102c20187df0c4a16522b1c009067a4b1c5b3835b07332524431433d8f764e3419e92c71886002408c83990a3b31449be439980120cf462181190c4a1eec0b181fd282219aa19ec009067a0d6e36597fc867b4b1c148c8cb2f5907f6196833c834f147401a87b5086215d20b1c7df22ae444c148828f219a04f40fe80e3135e0d6c2b181a682331f7c195839d274237ac889986306b500267648008816708a4b3540098232310c00487e302c62d9c3dd83cd06d20e943fa941101660f6c28a897f2ce611fc3bf86d88167102c05941198fc600240b1936f0dc6310c5b38503003e4ce4a0881190dc61d74a4e84030816192433693f10b4210e4857893d08a9))) (q (ReplayFast.packedGroup 6 0x51f44134793a1ce4d723c1c43521a213548ae477d8e222f12252c4a525c1047e08f97648ef71c5c88b46fb841a2aa2256ca3921bd05de134950b237212b20bac47d025a4a0c0ba81770df51d6628a84c68ca311f4bd941b78e220c4427d8793036e1c8c32885772b32452a1cfc7c131160e7c5c5475784824e6a02cc47d02ee1c44a0f87f500b21f043d2823f028204b23aad875153d1d0e12890268e83566c62f8b768e7f170caba47338b762d32369d14b17822552361c4fb2c52212220bd419082d015e28a805722211b0639189b680b31c7ca0f87f50f521e9402c44178e3e11f492887a70f4a16b42d9812d037a1d0c07984f7082d1afe28a847d03a241841f8802f17f218f2343d65f278119ae8058d0e819b13ec44a82870e2e11f49bf87410e86167c066428789f62254a0c871703da1e4c2b0847509710166143933700b24edc1cf465183b23152318d007266a569c99f874103c2003203bc077282d1836367810480cf4b1c03384988c071b0ca3245e387c25a4a2d2c3b90fb61d54406948b0bc6214a164c5c1292909f66ad8cb504fa0b22278c7db0e9e08bc61743658fb60ee439f92b306c901363de8515009a25aa21fc62d0f0d0d96398865110190c869c4843f29cd053e1b08a9a8233336c1b08c3481ff187448289112c124e72033c06701fe183457a40ff8b72053a024c06702e201245d940bf9c0216ec5da4049809202fc2c58067060902fe05f806715e902fe033863a8093007c03395fd023202bc11b8067077a51444a2894b1286229c41090c1064218ec27783f5052a0c0c02485bb136a26cc28a8935102653e43898a1309e20ab41398283266649dc0b083890b5e16cc1e580ff017d0126181829500ce13bca2889432182252c4108237077a05c43f18a21144624d43698a1300920d921fac9030b4a16ec1fa8b5e8b4b240c64583f5834225c48134321823202bc033863b026e51444a2890300ce0c14bff83210b762d7cb618bb48643322cb618e00829f2bd42dd8a4882334b1c5b98067a58e019c0a7866a80cf019c0b887e30dce51d408c42ed83c220f208cc1191902296a08cc171118a0fd405783210232019c96385c505da084400f9451128a240c9ce86310fbe08bc2d245c5947e170454145a5803e51444a289030422409c0d0863f07e204c430d88150a6d0bb62bb801f02e21f8c4a789511c3e0bb404a82110f5a1ec43da8f7930e660f21fad2c70cd5087e316821e87af187444b4119a58e05c434380af919616945254067a8ea02bc963817100ce0464148414f86c2299c2e08a3c82330dec04f848080cf02bc00f92c702e20c44bff96610e660fd419088c500ce053c08c94510c62251430e89030c7e0844540855d1505053e5778a9514b62c0459e8b1f083e08441fb80951ede5b547b8406780ce2a6c2c18aa080cf0f540b8806728a20f5c35f89451296120430e890312261c3431e86c107e233249be841f029e19a4391821b1811019e66a8ce519f6180c68783f7083e2404484861d121a234c334806708d10fd696380af0e660c440b887e3028e10342cf83c50b8a51c47ed8af7160e0fd457245c582e21f8c206859f078a194c2e28c3111f22f62057d007085a109499f95a703b207841ce83a501ca02bc27c801d266a03ccbad473994be2a9c34f8a7a8e675ffc394d66117f90fee47c83fa8dff0ea43ed945b0dd655943ab822b18e2200a375c22f2fee5c34c6b46e786064cac3e0839d0dce0d961b282688dcf0c0c02488f514260aac00e975a8d8317042ae8b6a8d7f337c2e08b768d0f1644415466b953a17045204655861e0bf43cc80e48ca723542de8c988c6320ec529451f847605aa176c5330d560bb4298447f805a11fa110c5910441145e018851e83fb18c40fe40658a2e01920dfc405037d194638c87388c9303244264063859e018a315d42d0dcd008e0119306826b04d437f86ea87fb1ee41fe424b8daa092a0a7c7c7029d01a65d780688c33205c9c0460399ca343c2ae89908adf150439487f30add15d609d81e8898f505441b8bbe89474cfcad3910501fe14d2240c51518a2128c28e40178c5a215401893070e66120400b80e5009e5f6a219c7bd2645103ea0086dd1da10c86a1e979d26f90ac6395942e82e34b1c02881710546003cb4842a382e2014496387e3020e5a3210fd4110a2a1e1a0f7d4610a360ac2083d6470d960d6c11795b704de041c18e417180a24b1c3f184c70aea087c9b78491028a220c30282a30f8a05c4a9f830d0e4a07bc030430d95520d7c56a421f80a24b1c00f87e30922220c3e2936f043e070ca9f8605061a0f843f3806112961c94489882106422b52186c57500a24b1c10f87e309221f3c168c5b90841087e3f184c70aea0144963814526de007ca9f8171043e07be21981ef07c1087ea9f83f111061f143f184910fce252c468891310420c3419082d10c32087a190c35f0c060c8406e8aa8861b102c3f18145080619b45c14171a58e01442ba953f07e21f8c263968d028a4dbc441801f081e0d2c0b8971d07c251444a190c1061a4034b848602861b54fc1f094511296208446888830fc6124410f830d0c335c64b08457580a24b1c3f185748bbf57e467645958e66230a2bac8990ac716f42484507a82214540c385470bb613442d683b709a6148a268c1870a8e) (q (ReplayFast.packedGroup 6 0x12c078822f2a7e109420c889907460fe475490c505f503c602582f30fc65a3400f88832a7e078c30280f1113216241fc860281e31f1429d87e30cfa1f3cb8e83f10e5603f480582391202111c486829680971f8cb46801308420d94117842504de012c2db8899022603c41fe4425845e0eb21fec3650fc65a34009953f0842007c11784250c0a13ac248850307ee0e8c84643658fc654fc44184210b1644f44a289030aba124438f894b10425a3400f881301560d94333860486cb13acad98778868308a413542f38fc65a34009801f05e608bca9f83e1068222642cf83f90746423a1a0c0130fc65a34179822f02260c861d1826f10ae0eb2179c36511061874a9f83e105e61f8c0a2968d0026007c38c830709761e5c3c884910a021cec1fb964f2e390bcea9f83e1110618745ff83650fc60514b468013003e1814b0089451296240c4898821068219bc2ae83f106420bcc248971d061a1c7c1dc85a509fa58621b2c7e32d1a004c00f842107060d9411784250c0a1684a9f83fd09d642948628502884b1f8cb46830704d50d96009801f06fa1f8c2108883070651944a289030c3a54fca2b84910b42252c410968d00ca10e484d841f06ca181418380c703ce606c80f43658c3a13ac31e90a50ef20fc416f82712a2614e205ac3b90fb602d21b1c25708fe1cda1a0c22b11f50b466b38cde8027004c3df94df05a10466072874b2ff5004e00987e32d1a046431c836305a20d0499f95a703b207841d280e509f21d1c99a4119a58e0b44009801f0fc60d04b4695a707520e941d383892ec604dcbd685870b7a452c391933509ee16dc08c43638fc61b821a0d00706c50b4600987e30c721b920d5c39d0355004e16880130e321b3c1a081e30f82598499f95a703b20e9407284f90c620d943a641e3860e1c64963801f0fc618e4441861d0f8a109427d86c30e46245415980c703c646e42bb82690fce086cb544425a58e1f8c38c84910b7a450444c401385a21f8c31c86db045e004c41e830316ce1f8c31c86e6802718e43f186db045e0b4400992c72d26051430282fb0e3e2454212971d0f8610b444c8bc908a74dfc186442d8f861f8c0a287e1003e164420c80650cda04e41a9830d0712113a212d195077220d217dd2c70fc618e424885bd113216442898bc7107d0b4616883030c420bec2168425018e128a17dc2d10c42569c1d383a50e32598418180670e9a0bec3fa845306c9188616887e30c721b6c11786210e1220f638f874c8e131f8c2d18ff71079188600982d10c721f8c36d87bd0a2611122a0c1430c411116513822f06061d341348713079a46e41e1975b05550b4696382d106fb20ec21042d185a21ef494b92c70fc60b4438f96930842162c00f860506fa5c74a288bd712960cc4186437da58e004c16884210fc618e436d814530620b6c3de851307861c7c3f0934f059611142a0847b0cd90b6e2dd9494839316e4248401385b6213445b870905b6199c3f188690b3e4b1cb4983e1028a213438482db003e181406382df05ee0724b8e880d279a252c186882106fa004a0e4c3b9039121a617a8708909b0b6c38480ab0e3e57bc38492c708420bd441dc5b711311c2616d883b116e20ec96387e309221c242de88988e1304dc96387e32d260fdc1f0801f0c721b6c30287df045e139c384971d0f86090c030830d0e461c4c61747098fbe4b1c8a08713061a1c2430f8723300520ee16d82d106062f4c41d884d2cc21c6480395a706d20e94072842d0e9a56943fa84538f4a114a429ce5d02be0e542d6484d8fc61684199883d8a0618e420683fb1436422a41dc13705b60b4418187e30b4218e436d87df045e4e0409d975706ee1d3240ac7e70f8e2c7a168c7e3258e0b442484667860e031a16dc63905b6019c38f88150ccd20ae11787df07965fdcb869592902f1c7c40ac22f0e99199e38f9839258e007c3f186db200e569c1c483a5074e13dcb2f8723026e051c1e2859f229628bc24cce9f0fe90d96ad2842c85b74b1c00f87e32d2652540a283e106ca1f7c367822f1002181424c871f102a0b6cb8e880d128a252c4108817061a199c2df8898902f1c9c5ef46678fbe1f8cb4983e1003e18b4617983d0e461ed4c3b90c285b71c7c3ef9831038e0ee42a284f105aa0b6c9da80e486cb4b1c3f1969307c2007c31c86db0536220c38c83070c3a019c40a86c30e460d94b8e94511736430c4a583890b86244cb2e866704360d44878826886cb1c643f18145003e1f6c398900313760ee41b28527061a308c494846b07e2511a40ad2c710271f8ca4a85bb08412036730954085bb038c16e95c8900b254c401ca17149d1326bd2988b01c90cd6264835f06692006017832d04525d5a0ebc1e90259014e20980531cd9004ea0f92c7240e004c23b811f03ae200208fc0ab1a26047c0ca48018a460b6c14182ae8e071c442558703257602842e8470188fa1c4438045218a4218ca347c68f0e0505d69b487b102e91ebe3de87110a2a0dfc23e934f26ce4d740b981e9025a201404b462b9cba18aa3b6c0ab0e2257ba332c0650d251336098876c889f1c9c9ca89e717b6256207ed45112962084489894512061f0c30e939d20164e24afd872b0cce199407e919f089d07fe38880e308ee13340ff47a987121b4a266c71108ee1334253479984aa) (ReplayFast.packedGroup 6 0x63c128c7df0c5a200416b404b84a2012a153c7e30bc6036c54c801314fe007c1538acd128a55aa153c9030fc65a3400f821104de4e743d687b50a32220c117975685070e24bf5426f92060684b32902681b705d4009801f06be29ec06d889904de1f8c2de849126fe4f4c975830d0a0a11ac13c94e52d2509be44c801306be29ec00f87e30afa2a843e385bd0fce12444a2894b104209bcb8e87db0772061c26587232d5e1812137c35f0026007c0eb8a9702db05b43d494aa83af0d7c3f1968d071a452c369830d11c21cbc302826f1105036e0ba80db03ab507409d80338442106429f80331745036e3f185e306be2a843e38175003e1f9c4a2894321820754009801f0fc61454c4581d72e3a1f6c2a380db0bb60edc05a87d683af145448d835f0fc65a340eb830d02da1af4282888311c209bc30241d78fc60dfc369838d0a0907563de81750fc6124428a812f2d260d7c55087c7003e1f9c4a58821128a240c0098a7b0fc65a342ae83f728ae220c091861b0fbe08bc0138b8f0e7a249c30241758fc6108416d84211076075428987bd0026075c53f84210fc65a3400f86390b721244a3e934f04aa54fc2c5829102ea266c196822907863014601888301ca13dc38b87c5014212bc1f8812282eb004c3f184210b721244148830d0c3e54fc2c58513269e29fcb46801f2e3a05d4a2889451286246c860827d194e01e435e82790276220c0ab86ef0c0a1c8c14142918a264d3c9b3852102e614fa13ec9030342409c09883f129e64daa0ebc4211076075421087e303921ef428d801306be29ec00f87e3269e31840eb8baf1fd606944cd850508d60c341e1861f04f2220cad586f083af0d7c53d87e32e3a05d4a288505128a0e3445389550da6170c186952d02c24dea0eac4210fc60b6c210883b0fc610840ea85b909225a343ed88010a2a4d3c2d0866483ab108441d84210fc65c7400f8383101a25144a190c103aa10843f185b909221ef42108013003e1f8c28a868102ea4d3c098813b03ae068453f41d78fc65c74b468cbb08ba1c8c13e86050506075c66042838fbe08bc36784a084fb171cb5b931111060c343e986330f0d07561af8aa102a646ec54b83892955012e3f38945120623a4025418f84fa063c0ea8cbe831f063c1fc804b8096190a137c71709f61b3c3c788490d822aa20eac2a7197105d60ba816c831f177cb618c7682471f9c4a2890316c6409c55440fd8f86361a025c04b0c79032e3678b5c80971e741af8211067614a463b40178b72117470b4013a58e004c00f804b020a005c07e80bd02462d9c0dd941526be15dc39a8389074e5d8c3a588e52bf601ac13787130fbe032a091c0fd05f6048c38f8290824703f417d97ad0026012c08280bd003e260439a9763024601ac5d588e4824703f4025812306120bec0a38013003e4c8c74d8ea0824703f417d804b002e0f4c1e681d903c20e9414890c7099103f6025801706062d9c179804b0606004c2fe40178096005c181818f01fa1c7c1cc40fd9302012c00b8303031e161c0918013020a02f416f80fd0fbe007c39a976307324f34a2880ab00d6252c06588210e961de40ea84dd023e12ba0c7c1230026012c0828017060602f407e91410e2601aca0887bd003e1cd4bb187c311ca237c2bb82891206213c9b5851328ba5c5409f83f12941048e179880513021ef4009804b020a005c18180bd061203f43ef801f0e6a5d8c3e1818f0a26019c1e1828300d6239419887270aee25743fd936b00ca1aac2e1812285071f7c31680cb07420be20c7c0130096041400b8303017a0b7c07e87df003e0a24a2893cd129601ac410862d2bea1c8c98390f50d15005e0c78341002e031c1cc40178682012cc4987352ec6004c08280bd01fa1f7c00f87bd002e1c4c1e683d300d60e741d288e50aee0a249b5851323be2d8200bc18f0f7a0d0402598930e6a5d8c0098105017a2f4c07e801f06ca144c15682b3018e574c13980a50786005c0358bc30e4e587c1e583f1009e14da00bc2830282005a1b2c3410096624c39a97630026041405e818f17a603f43ef801f0fc618e4144945112960cc403580cb0bea1454909935d0bd90d0607e80132ff9063e402818f05e71c7c033418f809603f4c4987bd031e144c03382ad056602a41e182f90c5a18bc3e98bc305e50be628987bd2e2a15043c3418f8026012c07e818f31261cd4bb187c3020a02f43ef801f051206ac3f3894b066201ac31682858a2a01b47d997da831f3d8c1e683d3074e600207ec0130096041400f80fd05be0c0c05e826f0f8a063c2c387e712962084afa87230e565594bb1418f809603f4181826f0c3a004c08280bd05f20b7c00f87e3031e5d8c39595f5125e24c448189470c7a2fc41f886f2831f1f6c8a0956507521c4c76b40fd86ca012c0098105003e624c0638735068202f413797630f8a0e6439580fd0e260f341e9806b07125714ae08577051209cc0c7936a81fb007c1b28013009604141a098930e6a5d8c13780bd0fc618e415682b3014a103c142853b01fa28dc532428584e65d8c39582890b92430c03585c3050a18aa1a0c04b00260d0413888f70e260f345e191b905550d9640282fb85ea019a179c15b0f1909be5388361154d078e3fa87a7098d03c633483890a9e086cb70404b8026007c3f1968d05e6))))) (q (q (q (ReplayFast.packedGroup 6 0x51d402c80af11ba084c3aa937f040901660258003040601e40099475003e1f8c05788dd04261d541028169019a01620b4c01f28a2251448182050422068423e8251273a05a2109ca3f0b7e2a12102d451128a1f0c10881a12846470a101c0790096000c3f1817996ce06ec9af836905fa0e9c07288370a36167a03cc003009601e42bb801301df06ec07787bd27165ecc24f80668247007c5b3935f0e6a0e241d283a72ec605b4b78895481df1ef404f925100cd01e6001804b0026007c31c80790246055c0bc97630f865144a118945129601ac4818881104218fc321861b07e2048c00f80ef00ce010c01240ef8f7a1f8c0be8b6727220b7c05e8779054a1b9407d80ef1de1055e10896ca80f3000c3de804b002601e43fa839d013e4d7c388806680f3080c02580030026007ca2889432182252c4108913128a240c3e18237077a01e44b68969031e055c2e28a870d7e2a3c540893513ea2a44bff8a8c80f3007c0c79451128a246c481851504de2a5c52085c1153a1afc554861f00f209e4b7b86b28407012c00187bd04060314ab283a9108a0ee4176873b0dfe0392101c0030096004c00f8a95155e063c0ab8815128a075e28a826e831f2d9c060c36905fa1d62001d2c700961cd40018559000620140608003023761fc54f40c18006012cb56801301822a142db8a888183007c10880c1160a2caca28894512061d0a060c013003e16dc2dc97ad16222bc43e194512846251458589030da611f431f939d0712186c58482d70fbe08bc19683528007012c39a85150f7a000c2bb93810d56063c14487e1023603041cb866d0db20474a6882c30405046e009818f0246000c144853b2ec615dc9c0813127160fc428a86ab0f7a012c00f87e30c725ab408d8489103a01943328291017a1b948da866d078601ac393944904862f2c3ae90a112461142091ca7b06c2297208dc1230235063e28a80030aee1aac9c0818f01820e5c336811d066631cc0c9c22f16f1063e00180130c72064c0c7828a832714542bb86ab0f7a1f8c40e866504520f0c601418f80965ab40018577270204c49c583f1003e3184091c211204e242c44d821d157216e455a40038a2a012c009801f00065d8c3e19451128a240c091806700861afc035818f2db609bc3998c0a8247007c001976328a2251428a801302460a2c137811a8247012c00197630a2a004c00f87e3103a02f4472806b052211f4388935d0b425c4c6638c1c8237318c55140038096004c00f81930006010c08d9451128a240c35f8bd5003e51444a2891b0a2a09bc55480792a5611ac3a093252d625ffc13c87271961046e00186b680872f5c04f4003832614543de804b0026007cb5680030fc20a443cc813d023620740218a8f11ca2a42021c81d28a22514244851504de2aa4472891b266214541378cb113fe010c668411b80262a5402596ad002614540c9800305221e649a78123155d010e13c861f1206229c48d863f28ba0fcc3779325042608141f8846b097e4e2c9be921323c611b409d91d502c2063446c804306ea046c40c4123803e1f8c13e8211158a2d0c4a2861f04f22fc413d96d1045e04c4049979304d1000e02581930026007c0eb812328a2250c8608a89150e11748dd8723071258d454896b711ca2a340018a8e82471f0c28a934f0f7a007c3f186390b4259cc33283f104520f0c09193911805075e009801f102a251454a89030a2a007c1378515269e1ef400f87e30b4259cc33283f1078619aa0c9c067003e073ca2889432182251448d88a712061f0c009804b02de5ab428a828b04de075c12d8193053e048c55486bd0ea609e4992848f19be5ffc670429f827604fc5b6853f104e12148f1818907a5064e0b7801f00f24df455483f103262db431e8161104e1e7c1b883890796076c0bf9259045609a2145ca890b722a0a0ebc1cf0026012cb56801f02de1f0c3f18681027e075a12dccad0b7232aa0ebc5150fc618e42d0967308220f441f8926d0bea048c07184d903ab0a2c2c641cf965616e4580402588fa4444a2682d7003a00920c7c9cd06c22d642dd8c6882f31cd4025417588fa0b5a0b6c10f01ca13e418d40db94fe298c34f8ad280974b1c0ba804b01fa036a0abc7e1083250740a1832f02b60d5c1178c7481fb1f8ca4a968d0b8216fc24888990b221064a0e8c7500ca050c336979e81b7036c3f1804b292a05d4b468013003e18e42e085bf092222643de8515026a178c07e851514fe1f9c4a2826f1531036e3f1804b292a05d4b4686390b8216fc24888990f7a145409a85e301b504d6c4587db07721dc414f86c5030e589c26f92f90e8a0ca45bc40db86be2a843e3801f0fce252c48989450fc6012ca4a85bf1132170424881752d1a18e4b8e81d7152e0cac06d830d00f254fc4fa88830fbe08bc5bc811d2ead036e19585153116007c369847d26ba4d9c09a805707820efc460817906b2182402f825a8097036c44c804b02ea1f8c2de849126fe0c340b681572e3905b6a3e937f0bc2073c46380b50eb5055e3f187c317925a4a06dc04b03aa05d2025c0db02ea1f8c1538bf511321f8c2de84912e36004c53f801f2e3a03f44068945009605b448d87e32e36004c53f801f194e063c18681230c3e09e41f886f102ae11ac2208604831f23a448187e32e36004cb46801f08fa) (q (ReplayFast.packedGroup 6 0x71c09c87470e92088c1d7832b171e140418997572ed212ec428980b07c5088eb9b92c3072a303209cc7df10921a34bf39769301504d606f8113026a2fd400192c7168a04e4b8e8b3b161e2c742879693078a0fe41eb8331062e243a09ac003168a037c08987df045e04d45a08003258e2c3c58e96930b3e56a448090c10f365c743e58223272904d606f81350c5a1f7c1178003258e2c3c19588292eae006c01886392d260f142cf84131d4d088e1c481c79f2e0d9209ac62d00064b1c06f8b0f022616f424885bf0e2211f4096949509e609443a88523023e5f5a06fc11301be08843de93910226037c3e783f1258e19f4b8e859100062d1409a8b3b027218743e4872b0cde2404860890d2b76504ca738bf70712170c1b6413581be044ca0e811d0065037e06f8c3f01be000c963971d026a071c1bd8222848b1a74471422396822cec58e872f0f964b1c14085c30ff6256c4888c0f2d25071e06f92c72e3a04d40018b1d05b6000c5a28245167504d600192c7163a1f2c19587df045e270c5c7983d07120ec401d87b10c5a14dc5a0969307e204d45a286cf064104d639387fd0d5a5bf206fc003022618e406f81c71676088c15783b90fb61ef428a84cb026a126a157c50710fd088e001822306f62d12111c61d258e14540c382230e460aba0e3c7bd0006071c1678b410c3e061c16e874516890b762a2822f07724b1c28a81870a8e589c391976906b22de42488c3d06f10b3e11787db09e219e43a7871321ea245c2b740df80064b1c58e81132e3a037c59d82cf05b64b1c5a0872f0c3a1f2c1ab87bd0a2a0b74a6f8a9285bb09e437795c1123a0e34662832529010b6e00192c716825c743ae8003258e04e45a28b3b0e5e2c7408986390a2a0b6c248988b2d261b6c21d866285b71cbc30e8358859f000c3de824527222d12122d2c72e3a1cac30e8245055f0b7424842458a2a5c749ae96930b86107c12240df81be1b3c11787df0a2a0d9460682cf1f41037e00192c705b62d0430f971d168a1c9c1ac8491258e5c740018b41168a1c9c30f87df100208bc58e87cb06ae1454c45836507120454bad8c0d272a570406f82cf12b209e448d8a930dda1c7c157846b089e212cbdb4365ae1a0d44bb498d70b5d0d6696382ddb0065a4a16dc22f0fbe18b4c1e87b50f7a0b6c06f85dd181a1a6c2d742db8c5a08bc3ef802706a25cdc1dd93550282163416e41138006280c16d811286af141468e42f987ee0dbc2ae42e78a2a1a043288169269e15d216dc003258e2ca42dc881d0921044e3de8003258e044c59485b90b7612441b5949482270b9c0894139968a1a6459d411380064b1c5a28113165218e4b4982670db6001c2d084eb214a25f428181390fb6200416d82c580ca1a4c203813f0a7104e6bb9851526ba0b12089c0031406044c09c800316521b3c1ab4109845e1b3c232849528d21d1439887e50be21e5408482f886af08bc28992c70b7216ec2489495269e0eb209cc7bd0226000c9638b29168a5a4c35684eb06ae0cacc1881392e3a2d0412183f7092216ec093949486af044c173d2c72d26000c9638b45155a1ab40018b2915862b645c985b915fe0bd4549829104220b9c3bb8b4083272ca45c985b9269e2bfa089c1130006280a089c1930b421b3c08987df100208bc3f483410a620474bab803507ba557a0c9c00314064b1c00185a104ce1f7c400822f06820b64299811d06ae050a08ec32f023a064a1abc6650b32124428181a12146331c2498f868683006c35587b52ead01de10880768677240448190c1125e0a2a19cc33722c50cc66628d1505e63432194c32512c90c5e48188e90c860cec29441a7a7a25aba094c129006a069c2188316863b0bbc5d842fb84221a1213dc8a11c1209ec34242f98d9e3d8a065c7df045e032a179c3d7122624444ae893105150a96152892a858751340ff8a2b22210ab63378903125e240486082ad1afe0a2c72842ad8cde24244768901121a1874287857b0f9a0f5c40f85290672340a145c72b05150a9e231866e854b38b406e428b930e56ea144c6970fe2001a13ec4eb0b8e3ec213dc8b1042230ac4bc8c9284b7412c826844b140108b637e831c843b13acc0242138e2e13dc102972f0d0d081638b84f701ca0eac2b042038a2a4df4433806b3066605c6b841bd8eba140c00386db04c242ac0d0ca251cf227146f24169a6ba04b4023936710c206f42e840cd87fe3e6203ccc191d2501ae28a8b6e80971c449ae847d0d1d004e73e85b91c31000e31c87e30026000c04780190052022c06480d500f225bc02592c72d1a27ec0a4806b282a019ca07941900023ef418d8f9e80d7012c0018019005201aa03cc00301aa1f8c963814500f2505403394190096507c06687db018a0ea4a2d86eb10490336025807900064b1c04892eb017326b43f18145282a02346f580d3012200a400f815f0b665edc05c85c3071226344aa407980064b1c0148019009601ae0a4966d1009012ea088002804b0b7c3bb4003a58e01e40128bbd00f2009402580030aee08b402cc1bb0fc2175cb7c851b0b6a184c75d8c7d25f248ec1159588804b007c02c804b000651d4bb19451128a240c3e180790026048c31c80672f5a1f8c2df8b552846190c31f806b07e2186c0668711141a009202cc20300f2000c0258013003e) (ReplayFast.packedGroup 6 0x2d0a081cb3d16462cdc275824281bf2d1c59f86bd1671037635680150c3e254c5888b05156e292c39385b909d60c941c68af116a605341398112802b2c2c2db8b24801b032c0428103002a183c31c89d501621b4434b90e90aee30fc4dc87b9258e081c0068acb15aa2b3454c8ab107f20372006d2c7137230fc4ea86970da218e4058860f01be1f5440081870bb6151c268887f0e465f1472e8389038a077400684012b26030cb3d856d0b5a06240c5850d072a12c41328055150e2a3c53d8a7d07e21f341944207a58e30fc06f8b09154e2c5c56985bd07f2143c57c8317218a151c26888b5151a0e2460f40df8c722aac58d8b0d167e2ce45608ad101bb1f342878328802b032c04281030f7226e43ea90e90aee275434b86d10c7202c44eb859b100230fc16a92c705021454153801501be2b4a00ac01515460a9455040158c3e1c94c01801516262bcc495892f05ea09bc54340158e4a187c3e682a501ba09144c9898f121e244419b8207042a240c48d893912622e9c1f98511002a605206fcaa701be2af417a8a8d042242da153cb1915522cdc5928abf083e18742dc84eb15f60a9c86283f1151e13349be428195562c6c5938b3f16722b0420f85b915fa4314548821104f240c2081c08501961f544dc87b9258e040c89987eb2ad2165c34b822385022b2c56a8ac715b62b341118ad285030a04190833105e62c5c16e8b0285e71c9c31c87cb06720bcc19d8a9b2b2219bc10883fb218a2a0219cc61f15ce2c2455395a9300616fc287890115f2294cbf2812715790cc658c8b3705e62ba2190caeb16362c3459f822316710a065a18aef168e2c4459e83212b5109fe3ea87b90f621ed441441c1aed2070403541398e4e1f2c2e3845d2dfe25642758903101251741f8813a822708443b58a848207032c4dc92c70c72040c2cd8bb7051209fc09c4103819626e404287d50f72040c08981b195aa2b1c5678adb159a1ab40d241138a2a4b1c0898ae915c62b845778a9b0c3e1c9c2dd87cb0b8e1174523945312b201a423588a715660d142d9411393721f5440086ad2ad2044c14083210cde0fc409d83310b7606c4595413ba6fa14549a7813b006a11e430892130b665c4c252977309510cc63568a5b05e62932190c901067624345a180dd163d0a0659e8b3716462c5c0d2c5c709d61f2cb7f41099602090c57d41038a2a4b1c5a38aab15ae2c6c5938b3f0b7216ec30f8afd14ae01a4560832502a6256c320821105962a42042c0cb021202144ea86d10faa1ee42f481a51fd6370444880d1a71e07ba042c0cb0faa200431c810913aa02c4368869721d215dc4dc87b9020614942cd85a5055e0a041fc85a501a2033c29281870bb61c8c04284dd0fae1b14057428187f24b1c5538b170a1e0c5c49781870bb61c8ca17877315f2137438882808207032c3ea88010c7204244ea80b10da243a419081030c1e1694584861d030e176c391980315e21c4405a828188fa1922081c0cb02122754874859b0da2275c3ea88010d2e15dc4dc8281066218e40588b13083e43a42cd89d50d2e15dc19c83f107ee07a457a81030d110ce61538bd714350cc631c80b109d616e42dd86390162145419883f1010a0a9c391841f2b6a44bc57986f926ce0bd49d1433183d21a245248103a222513408190e483d34df409f813b03d2216a140cb2301be16ec1408a528643032c4dc8b0d019626e4084860f164e16e42dd8afd14ae0a0617a87ae8213032c4dc8109270655a43f68135064222b4140833107f216dc57143318d3219bc2db833b159d0c865828adf161a2c4427582391f622f3c47c4135964616dc584410981961f544dc92c7026a1facab4869702110b6e304935c82131ee415682af02120b7416d8a9905e62a6a16ecacd15c20cec1fc866e85b71cac3e4861d0a1e0b6c56383f90672091216dc2f306765644c158806821318742928aef155e2b6c58f83f90a1e1f3433785bd11ba240408481272fca2b12157c5bd24a22bf2156c7b90b7a494457c427f84fe0abc2db8ae307f20ab2157c52511590a062db8b2a84ff16dc591413581961f544dc813522661facab485970d2e2b7c5848b03161a2b2c1798b10826b032cab489b9026a04e20d8c2f3162504e656f8b09160a2c0c586827d162104d6065956913721f5431c80570227037c32e869d022616e42ae8903125e04d46c682b11b1504d6595833b164d044e0848d631ad235b413e8d6082131a7457e8af305e62c0206fcb230b722be202bc51502d24d749b387b310c25da4872835500ae44da065d2c70006044c06f8b0f019604e409a8b41232a1c8c963800325d611acb4983f9288e1a743568b3b02122d1209ac135161d04e60658003258e037c58781132e3a04e45a081b116761cbc975846b2d261a741fc94468363000c09c811301be2c3c065827f045e1b3c21484652df24bac2eb84872cba06c425d41398006044c06f8b0f019604e413fd2c72e3a000c5a2827f16821c9c00192c716822d1430f92eb08d61bb448e89052b525a4a13fd2c7026b4dfc2b140cb81be044c5fa8003258e032c59d8b1d01be2c3cb8e813516825a4c111c7cd0d3a517c9cc89f4826b000c08980df161e04d409cc6390e1a4b1c2de85bf0922525420b84fb08fa4444290827e819704d44c5813502261b3c065822f0fbe))) (q (ReplayFast.packedGroup 6 0x44d4ab48189110e21e435c830322b61f041e9846b24925eda100d3830faa406439a932b038e0624131810b040107665b3935f10ca0c0c17e8a0703d901660018173014e05e40ec80592df2146c1cf8bfd0916080e1178b7906f25fda0ecc00302e605e4053812903b207bc10083a509fa03940f088e683b307642ee96f2840307bc41383cc83df176423a97b683db0f24c40882682e718e40b991350b361f5489a95690f72146c1b3887503da2df4271831d116633bc245906128b211ac39f41ed86ce26e4ab4836910ca07b41c483a501ca0f94a3e846b10ed07b63dc87f526560f343cc872082e737d401f81730606031a0b9c03f0e6a37d4963863903de51f43cc825504020f341d2974d01ca44640ed80a103da05cc0cc86db304a09c2100c2550f3251f4117820301ca0e941004203a58e44640ed80a102e60664c12826884031e641e641ff9cfa16dc72441ef807e5ab496381d503de2e347248c9719e238ec7108427042209146da41ef8b6e340473a8d451cfa32847278325084e39ea0eac22f017e0e9c0e297ff0355071611781bd0fbe033434a41bd8f625f9cbb48b6e819b43d406688528357045426c84d310a502fe11787df2fee1bac7cb97690b5d021e00a800d017e059c043419ba58e032ca0e8419023a050a043c639031e1ef496382210252120486285150c72063c963822102521204c458735037a021c18882870e2e17fc08582052e9a08ac632801b0ad5021e31c8003031e08840948515258e1204c45845b086a1cd43ae8261000e1b6c85081ab0db6001c39a875d0a2a622c110812905da2e74043810b01d7224c135408780ba1454c4585f7077a5dbc413907b0336076444a85dd010e0b0481092132162127426080eb1f1d06f631c818f044204a428a92c70902622c3ef822f06ca06ae1d283a70f820392094c39d2656228a05fc00d0e6a005400681290fda1f5440090192ad218e40e080bf05de33bc0c5845b0c6e01b41d3808981120d420c5c51510ca4d3c09d8b6f07fe265a05fc7ed0faa200480c8697137255a49638639031618ec05f932b03560e9c6288202831714543f689b90f7a18e443287f516de1c84181932b07a62f0c0c582aa8253003400a81bd000618e45c980ed8a2a1ef4b56881d038a1f8416587990fc22074b56817d0a2a1ef41de8237027a033c3ae8261000e1b6c841827120ba41ec15b91b901da3e3a067c7990fc214549a7881d2d5a1ef411783c304d246e487588f5032a06641e580cf02e60e3c9448128838b14543de85a104ce0b141e1875d04c2001c36d90ae837b000c5ee96ad0a2a1ef431c81c503de075409b8445037907deb0e8e7483df14541c3938b0d5649b41ee873683ab1f8412a96ad0f7a4e4cbff93572c6a0da41d280e508fe179c4ab81ef25d218dc936937c838b14542d082672ce617b41e8938113565c4c97485f52ee64d5c26c8aed09ca28a200ac00d0e6a00520c9c2db0e0106269c187d5137255a4963863902de21e444386a91192194c1088b872736301c1c4821b0f6a0d920b7d38320322d9c1b482fd04c609fc2634113a58e029c089813326fe4b1c08981470e2205362cf83c5093104d600386db1fd9044e3888b6710ca445c17e882709fa11dc381915c814f05e42c74053ad5a18cc02984132222513416181ff09fe4e449ab96350a6a2194b92852680a718cc388847d003a029c16b944d09561ec43bd879300a5012e21987bd0a2a4d749b3804b0ca2182cbb487ab2f12312437c40158006005400640bf860a13bc05f95fd16e60fd4395890f125e0f5c4ef877282075ab4315816f274a17d426c81e901c6075420840df865a08a49fc820081bb564c1aa40cd89aa17d2042ce790b72385201ec7bd007a10fc203934f03a100f6316843108f600f2019c369079a0e9412b4015802a26e41bd8a03161e5e444e84015a58e00540198085203260ac34b80df019a4e0cc03827a819b040c06f87b9019a0372081cadf0b7a601c56e40cdb05603342de83f920162404486980715e60f5c58040cd96222a7c58180cd1509037e1568b0881bb0abc5864085961e16f457f8711222e433c0254033aad2289c5018b0f0b7a16fc57f8a5908fa1db49bf8250802b4b1c00a803301961fb404240cb8b2206ec63a40858a262ca45c981930b722bfc388877d26ce05cc31a4033a58e00cc80c913530561a5c2cb808501962b8c5708aef15362b9c54085152d6e09bc4ac40cb810a60ac0658b2b16462a8c5898a89019b1f2439582110489032e04285b90196601c579827d1601032ec038af8810b2c9c2dc980715f900ce5a28aad16762d2421982fb152500563de87df045e55a431683e3307a1ed400a80330c5a2ca40c985b90a7e2bfc21880cc807b0ffc1f74015845e4b1cab48aad144e10cc54987df0c5a60f419687b5168a18e457686b104de24bc4ac80150e461a5487a870b222a071a00acb49163a1f2ca1787fb30ee2bfa006c0cb001a02144dc9569002a17a491781f71fd500560658085001a55a49c189b901be22b409a87a30d32227c00a92c70236254c31c810307f60fe45888a4b01ba1f24195803d2dca113a06fd383137218e42c985132b0a0a241f88ba71202430448c80df02062ba457786bd15cd040e5d38903125e2404860810302260ceca0982390bf22b3a089cb2b1256) (q (ReplayFast.packedGroup 6 0x16a49ba867b040e2d2c10a84b701f1068e29d817d0aae156c1a49053040e2d2c10a80f981f2068c30094ea830b18e40c2820b041a5952119c00d023a07f6006809a83f70004018800d0c7207f40fd401183b628e40a8920f002107f680c91350dbe076c43287d50f721fd4390947d01ca0e9411983cd0023004412141fba26a060c2cd4189828208c408a41838c72406400686df00021fb40188cef0f72060c0b9d76f02e503a643281db02a203a20c1ccef0c72406436f87ed0f720f348ab817383fa045200dd13520321f543dc832f0966006a08eca7514da29e4532820514e5045639a87f503161c82000c115023a00020b2c7d50f7221bc1a8411da0321e249334115823a44d480c800d0c721b7c2cd81152aca0ea4a2d8677068d045689a811d0b3600040068a390c72406436f80390136051c446803119de1f543dc851b0916059408a817300fe6134a8897e682e7146c9cb97b726ea287c87d416586a20d542218a1f02ca200a0b5c639081a0fec0c4411d801a000444686390062406467787d50fda1b7c00e8059a03255941d48677013900e63ea8a09220a48440a8872d111a0d541a8912d18fd000600083d2803b040c338806c800300c400691350f72547412d912d00b2166c000814100720cb40fd946080030034504910504b644b489a803100b2166c00089210a4e007411a8250800318e4006803104b601645fd8cef14120a3ca8e87b900024a5c206816b207a060c7b74001828e05cc0008573053a3f2a02cd12d19de282400686390faa1ee43f680dd07520e9c08e80b300b109667df82591d7d096e12d8265001a5474134c1410d41099689a825b0b36003431c90190dbe1f543dc86770cf619c428d984d0799096e0188cef0faa1fb412d819f07520e9c081425b801a18e40188cef14120a3c80c86df03fa441489a951d0faa1ee433b867b0ce2450439083cd05760e9cc2688550a4e14b4295805480b301640364251874e05741a84239a07a09647744223849a094c76142078dee3bba018c9bf006106ce8a1803881bb1f5406e8235033f06cc04e40dd805e0cb406e4157863604040cc813f0a5a0f0c315414182ae081a074c3cd013a28e49074031801a18e489a9019077a1f543dc803102fa601c28180910c5a006c11187ed04720504a848243079e0e9410e831b020206640a4803701d2067c127ca1b1695067e206816b033d090e0a881db06a24ac48eb41418c5a21941e983cd03b60e940a096df01c908e611180910c5a00c4432800d047228e4907824f03b60d0c1e74239812208cc111803107a6076c12b42238f7244d404880310e6a219404c87d50b36088c13f809d0786613c1d2823903b621841e98101033204fc31542398c5a050407284cf0d29088e01880910f7218b4432809920321f5400686770cf6008c1118a390886483c0ed83cf032a16acc2642238faa44d42cd83cd04430d0c42c42178a92091c5084215a022091c76f42078cc21a0c7714157849a08ec1298ef48137055c103403181225d7404887b9226a18b400d803101361fb404c800d111a05ec90890192a1215a410a83cf043a0e549b38220842b08541e7409b8faa18b4006888d013244d4036859a8063024431691350faa1ee4018809b065a08c4408409b80621fb40a3853b0f7244d4048862d00360264006863920321f541e683a7222a05ec10a82170cea08741ca93670a061034110925b2a3a088c04d94971436173a04dc0011f7a3f0c7e28fc10ae6026a111c40d16aa1bd428f882e844318e42068a1b07f603a4826421d8aa64a2210bc62d0aaa1a5210ac62d0f7208461a19460840f29741068a7a82e7525c95c8eb481d3286c0ab8b4b14b900c689a80910b3618b404c87d50509006e017801b00625c5442a859a81234064006943a81135c3c10b8350807308d4ba987a0801b000c00689a9001a02247b3800d003202244dc8039258e00acab4802d005252643ea91330b2e02449c187b90042088a048c639003200b420980290192035447a808f283e17944c1982b12de25cc1fd821104b5022601c89b9001a006406980c903d6501431c80d70122022c01685090112104c4fe4089a822003201cc9b9001a035c06a80d3019200b40148019258e08dc31c9569226a10dc47a8089282a4e0c2cb814328da104ca0781730ec2559406a80d70ec218e40458001003200b4209808d007203a432f85bf16e903a676780e91f5a3e748f88ece82e7032400c88f501aa00a4047941f0bca05cc4c14089801a03544dc80d72ad202243b095651db102260068029040e40641d482170111081e00689b92ad2023c04880d701aa1d942c28706840b1ab410e4201968201dc52c41e9acc61f8445141d98b7e2dea0ded7f7056a159c3754189943641320b9caa5147504d60d085031fcd04a67fb85a30269020e23e935d0b621eb43d887b52ed2020c1aa411d804e447c0af4111ab26447c0134103837a01b2043c73510020f2408181e9027e217a032c7df100208bc2d0806506820b6401a811d0a6501ce00386db0b42099c856405981760af200ac32d0aa100360068003002a021c0b9807300b10276b87968280e74e0c09487d5100226e4ab487b90e6a18e40ec820107120e941d3818908b613f40f7863703da03940f08073134e1962039c073013a04420c4d3830252) (ReplayFast.packedGroup 6 0x200dc001001a259a000d2c70036623c04d80010faa44cc2cb807b00b205441fc87eb00361b3434b8577270617dc3dc800d01e250c44808909121623b445c88850b7e05ac25a8083021e0ee4265408391de0fe40418aa1154e2a6454b850f1e260b8c1c6943f0a5217341e385bd0399020e1ae8ad3159a2ac430e87c9059901ee3ea80010fd6006c89985970f7201ec94b80ae80371ee400087d522661fac04d8639001a1b7c00d81510b2e01641fc8083218a16f425e4083801a130c34b80f10632082c1729431207a240ca4e892f02823b9c33d903f08961de200dc0010faa44cc31c87eb001a1b7c04d86970b2e15dc3dc801b01061fd4c1582ef015e21940ef935f16ce0e94184874b0552131c2ec81990a1a457409884dd01620fec29488eb120e190ca2e86fa81632c3454f820d16a5020e00087d5226618e43f5800d0dbe026404d86970b2e4e0c3dc80770fea21940ef935f16ce0e9418d816d020245740ca819900b616a4b0a81a90f0612a4011872080ef003431c80770b7e2d5431c80af147e290c52b808305ca1ddc52a4077949618e454280af153e2adc04180771615026e00687d500024e0c89985970fd6026c36686970aee29a45328a7107f218748058901121223bc48688d314d6143c20f87cd21663c4c234854d0cd20a5c07a81ad0239020e22d808281374b1c00087d52266165c3dc800d013629a42de90c514cd026e00087d5226618e43f5800d0dbe1a5c2cb87b90162130c53485bf0b7a054c533812701c629745398a63013642dc53040e38faa44cc2cb93830c5a11f4290819305ae08c413f40b180021f548998597001a18e405885bf0b7a28f443281df26be2d9c1d2831b02da04048ae8195033216a40d484a914cd02c60068a688107020c304870080f74b145b34059953e0d74565401ba7060ee402c4001a58e006c000800d030a1cd4c47800d20321a5cc1587b9016201ec17780e31c1102c600690190d2e60ac05882ef1656038e59380e3076a2aa466d861f0e4e600a071c20d164a286cc0240db8f96237c4818e3e816330946278c53189a187c393980305ea30d200dc01b311e000200dc7d5003644ca034c51507860b1200dc5b900021ee4006801b00d24314048c4bd14cd01a62dc873505de2c0200dc5b7001a006c0348a69153e0d7444f4069801a006c26187f7012216e43ea87b90b2601a405880db154214541e18a9d0fee18e402b8139155101a600685bb02a616e400087d50f7218e428a806914ce015c165401b8b720004070801b05de2bf2070c5b70b720bbc578407ba18a218a00dc00101221fdc07090190d2e60ac2dc859305de006c09f937d07e2286c084401b8122000417785030f7214541e187f70382006c432806b2282003404c90190d2e068cc1587d500f61f4c01a89a301c60ddc974874b079e10bcc2683430355038e01a87d30a2a1fdc9be839b07e20f7c2ca85f501c61364149984d079a0b7c0d2953529361c9c275880a834b08341298aa92cfe1ba20d1d82b0b720bbc6108c33034a30e2070d82b013240643ea831d0b2614540e0801d00360bbc070906118a2562a0a9c16b1479047616388708223623c36f40ff8d5e1f2439580ff12621dd41268756821f29e4b858aae81b70d740d140b18d5e1ad4668835d1ab9000696381110002003408e811b0faa1fac3668697226600340c286390f721fb408780f101b602c44eb815306ba0b8c5508aa70e721f3430e841f120240fc48695091e4219a20a9c63901622b3456982f9252e2b22078ca7f06ba29ea06dc577001a061406d835d154260a454d8aa70e722abc48090c111de16ec0a9854b02d62a5c286806881b715dc0068ac7159a2b6c06d8ad30f96171c480861d083e4304477890d01e246ea087c7ed0c72043c05887d50fd61b3434b91330aee00345358a5f14e21f3430e939d048a107c4808723114a23bc486948b2b6a19a41c483b30b8629842a79107127649da087c7ed0faa1fac36686970faa1ee40068a6b14ca29e40878a710f96091439781c10a2a29cc0598168823b0034000811d023706c444f835d023506c681b8184823b003400084c3030a18e418c81110f7204744ea80b10d2e13ac0d881d705d20d74a4d8779208616ec1f8892f0a0605ac481836b282e0b0c55441d7898613ac54c8a7f05ca075c3bc41b1823a000400684c3030a18e405889d50d2e06c42758a5f14ba42f40ebc1d7125d06c60068a62823b000408887d50fda00342618319030a04740d882e906ba60a454d904709d621848729042836300342618185034718e40d885b900ae2b2208ec00d030a16e431c811d00ae299a0c2ca6d159e0d74551416b948a0d7452041518f022b1a088d2c703f903e6505850280034b1c80c87b901f20004018d2c507a5000680c80f9225a0004018800d0f72547408887ed02d606146af81a303f60544180816483f718e420683fb0471068e96283cd069205020c2c20b041a25d20b5c1110fda00346af8862822344d480c800d2a3a44b443286390faa1ee42cd816b228204443c480b303070f34110814082d744b434b8d5f021f29b45358a7114ca0be453340f980021cd4432817d0062003431c9019226a0ef40c181fb07a60f3ca848a39074a1d8c18d810f020208cc4f9853b0dbe06140d1816b033213d411384a90a36)))) (q (q (ReplayFast.packedGroup 6 0x55a459090190faa1ee400883cd10660504019c671042100c6000802528561f4400ec0252ad200744a080010f72406434b9135004a50acab4912d164202642c9801d006200cc0b991350b2644b4a1587b9031100ce00e8865226a164c012912d2ad21ee40198a3901d217d41e783a502ad00ce89a85930f721f54012862d225a40640008697285655a45908183006331746138c59188a13ac2e387cb0b725bfc61b925118ad007689a80250132164c80c87d52ad2017c1d3801c804b009480c87b90062009499e80010066357c4184033a26a26e4a8e933d00022c843ea87b90b2600cc1d28063103a145407b81410b7230da019c9b9079a0c0406e40258066406489a87d50f720094034859b00720f3c1e983a52a1215a492a851b01ee01da01cc039004a01a443280330f7254740ed806d147215a4907925500ef093c43140458476091c022406d8072076c89a8025203201a42cd88650faa1ee41e683a501ca1fd41f285e70c8a034202ac2150476094c7704025807221940198735226a40643ea87b90b261b7c02a8025147254242b480e90bea0f3c1c483a5063604040cc87f50a5a1c6c2d680f708d6093c5398a7122b629e2012d019226a1b7c2c9809910ca1cd41e980250371015601281c2807340640348033226a1f543dc809913c6017c1d283a701ca01dc01c9509020201b42cd814700aa02ccb8a817b0a3603dc350823d100501de01991350faa1ee41e9951d00da166c28d81b304d101560ad821d0c8e01543bf406d80d202644f2802503861472034c0330afd017e1e78039079900ce80e87b900be00cc18782fd00d21e643fa82570e4101a602f91350b2640740344033a26a017c2c9901d0f720f341d283a700d20da407280330fea51f4390406980021f4202fd01d0e6a40643ea87b9100227cc02f826300d20e9c036811503160334043406d80d20e9c4f980990faa040a034c19f079d017e4f987d51002026439a8001203a1ee41e683d307120e941d3805f06d2039428a806b022a062c0b084830b5a170c59a8c130ffe01a44ac8cfd23823502034cc130ffe256436385b9114e441c66e405f900202ec28a914100da01ac0dc85ad07da18dc7d48eda8083081c37b8704807b088c12c4025a26a406432387d50f72102c29584031035003688295f7169d000e3ae8261210500069638001000626a4006402183a61b74824401b84ea1b94824400d8002003400180211822017c0208021001a0004b46801b000618e4012830b267e1cd438c95a7020a042c0f08d150712046427c803d266a2aa43918747200234344ae93e6804b01040018001001a0084b46801b004a33c4034839d26be0762034c003000200346088c6d04165a346598069155234443bb82df04822d9c0a381331f7a432c7dd406980020034b46870d00d22d9c180831503c501a6000800303b233c2012c003000200340108c1118da082c020801b2d1a01ec659806900ee0094554407b8f7a4e4404f40778002000c0108b7b008231b40068c11003601a45548d110c3e612c480890b1232221437882a108d6024c04a8ce30e2e13ec327856080bf1ad4669403d8e320c2caec841b0dc1008600680010006008402f8a768043010400d800d00025a3431c802106164cfcad38105021607841d280e509f24cd43a386e08043010400680012d1a006c0018021041a00f43868069140a2d9c0ef88650fea0c0418a84b90f4a05b407981f50c2900f654981e9168200f45618025804a2d9a034c37b003500f654981e900790106020807680bf1ad45764041803600040018b290b72207457f403d84022b0a00dc00100062ab400d800d00025a340018021168a0834357805f037629640208735007a2e042198b41175a27dc23597b280830004001801b001a5a3402f81bb14b22e0400080210006003402f8b450d5e083431c8b452d1a0104576405f80ee000c0008021168a2ca4006968d00360004001805f032e2d2202fc7bd0002000c07f8b3b0b722e4c0348afe803700040018aad00be00840018001001a5a3400d8b0f0e6a01ec2df85bd14b22bfc5b3886501561e2a03dc00300022d1454982e5001a2d145a480ff16762c3c10686af0c721b942cf8aed07f23e148288723175a103406c86730abe064a02fc00300022ab400180010042006c5768591168a1abc006968d0c72083458e80410e6a10cc5a480db168101063728a9305ca412407d888d14723bc40958443241e017c7bc81e120ae405422b804120a1006e000801b0b4501de0018001140500f69d0986504e62d045d6882280370034000968d000616840108b2915da2d1403b87350b7200f4b2b801b19c500f62dc85130002000c1068b9316922bfc10296ad01fe2d0401e8b3a80ef000c0008aed001a5a3439a80030002008459485a1155a16e40008003041a2e4c5a28b4915fe08141488b4080430004006800314ed006ea3e82550e96031a000d2c700020324006801900ea035c06a80d3011600b4014802b011a1f543dc8639003601ec9c1815f22661fac2cb8435082605244c4802102a20fe403b86cd046a05940a080630322060203bc0c9003201d406a853d063e03c44fd82388043000403d87d52266165ca0a8977000201ec3ea91330b2e505404c93830036008403b82ef015d01ee03d9407000101ee89a859b2822) (q (ReplayFast.packedGroup 6 0x250c860803f0fbe08bc02986cb0c4a56dc020826d0e46210c326801680a70004598403f8012006c01f801100c5011e38d8627008e11f411f816904e61a3c2d896ad0f5a1ed40b08ba500a60d4c1b98d4c80c7020c455403f803e162c19f87e71296244c0008e8b1cfe39542db89f50b7238c47428bd71c15006e00d8011001239e4000936f1ccd00e63e58a312b2e27d200dc001002200242db801b26de16e42db8011000238cc40e8e0c80373a245f780851c8a1eec4bf840500be21ac9be86d908f2097c0c691e2802714543dd87db0e1e189c27880df10b251ec50c832f065619b442d83df012d00367fb85a3161e079ca4a81472b462b62004c00d00260d84551800d002608dc00880090e6a5a32004c5b70b1613ac1b082372f5a0004b46885d2ec600249e58aa680270044594800d0d7608dc008800109d616dc00d8013007e37d46bd8c9719e25ab417282090ef224bc440969504e6272431380468027004400685b90ed2004a00dc2370ed21b9465186a505ca415c2b4801a802700045998aff046e00e2006c013001a29b2029c01f0da605a4023838917d50026312936500110036009806308421cd43b4801300c6014c03d80410022003400f8b2b164615642d1872b218601de2e1807716b500363b4801300c6014c03d80410a76007c0088b2b001a2c8cb56807f010e15dc0fc86f2810f1cac3e193cb2bf6430c03080b709da13840d78a2114460e4496e407f8a861e642bb83cd071257ea006c07b00822cac00f8c730c7615dc5f8894321822bd40208c730aee144c00f871b080a4de400682bb2f4651f49b885eb104e07a40a583cb050654b2029c0630026108439a801300c61da403f80410022021c2bc8053100a2cac59195ff128643044a58821003e1cac9e595fb282602243ba84ed09c206bc51a8c9b14660b8496e4089abfe250c860894b1042244c00f872b2bf6504c05687750712170c10d82df1cba0d445e9815e810f01fc0318011010716842a182a280ff004c03dc001164101de9c792fa80c7004c0088b2880a71f1c3e28e4c8083010402940138022004cb46800100221da400985b900c6162c2db97ad002201ac01c800880d7000442e406398b627b461d8039880a258a009c4eb0022004c2dd85b70b7201ac2c5803900e6018c44c801109221c6c9bc8405292a04fcb4c899a80c7007c0318cf328a24f2c4a585df10425eecadb406389221014b8e949502c64f2c32686cb110500e62dc80110922018c03b806b0022017c01c806f8d961894193979680730cd42c5801f0b6e13ac3b4829b0bbe1f9c4a2894b123620843b9806f0e462ebc01c8c952cd224b2031c07700d6162c00f85b909d61da4008880d129620843b987232b6e01ec16893cb00c659a46b6407b8e46017c01c85d480ef01ac039c00108dd01b66758d7280d700440008b330b724d442484069843602b2032c22f09e21d3c33c87f328ce1354167406398f60d7c63740138e6a004a020d45b07521f6c36581bc802701043b480530022004c0319351039d018e2c5801f0b7213aca2893cb129620843b987790e4e0b7c03185c30b8e1fe4032851b0b5a2be423e8b3680cb162c6fd86d31cb1018e2c59451129a23f44aa93290c0d004e2dd87bb00c607fc0098bf30a2a1c6c9a784052ce621ac36c853704aa01a2031c5b70b761da402987bb00c601945f48b7f1c7609544bf871b26f2101443586d900d35d2423c825f031a5dd2032c7e109d61a8c3e4872b004a0d343b985c3071224bc48d851b28b24e5c2d6812508d64e3c24b964d03e24df403281e90c4e28b2032c15d25f24ba414f83cb0f3207da031c5b90b6e13ac2138063004a2dfc02f8e3a80c7171c6fe8e2100bf1454202967280a71f7c36586252b6e08bcbbd84d706b60bf4413876304a209b421140418e6a01042dd85b70b72014c0008af714a2033c5834053808200442dc85b70b7613ac0008b3515ee017c0298b2c80bf00047198be5052203b2029c58b279501062758769002200042dc804115ee01943e8805303a901062db82670b42001c36d90a512fa3b4cbb9909b00e617ec020901f11b63874b56938125d201aa020c5c7083e3a0a01cc627025900c613c9074804b1cac41c4011802200940c280310fda018a018c025002200c44ea8001091a0614874859b0b7616e40a9805f26ca0242012c001203a00943f68056804b4074000801100662cc45909569008200c4874859b0002407459080250b721ebc57b4031802200e401887ed0235018e2db8058806300c44f9405980b229a2018c001002200e424687d52ade00040088039091a061401887d50f7216e40e0851512fe02cc3db866d065a100c09d809080bf191c0b14039a03a55a400080570fda000401c8057964216dc5834039800200440198b310002004459080330faa00e4020c041139e2b92020cae5162a2cb41528b2e8073000459085b900ae2bda019c00113724cf42464031802200c400e901d030900c600880250b76054a012d01d003b000446b4011804a40640089565075219dc0444011804a55a401889410002406489a8025285655a48968b21003a00c441988650b361ee400883d3079e28e42b483a501ca0404019805516961804020807f00b6155cbf3962a806700cc1e74011804a50ac896803110ca000400e91350b36) (ReplayFast.packedGroup 6 0x77c5b3935f10ca601c51c83a5140e0c6c27a87d7014216a4bc181a909510096004800102ce2332005c00500421cd4005402180021232005c005001600045998009000240640b392670f122d9c1e99471028e547401e8a6e8017000436f90190dbe34246518c5b04ea3a047468e8904120b943958021095a4172002c0050082041c00580090082407400280250cfa2c3c025d3510ac50096020936f0012010480e800500161f845a28b3b2d265c743e4804b0922139c01285c3009a16f4587404d8b221f3c289893f2895012e5a28b3b2e3a1cac3e48a930f76011c58785bf292a4f4c9bf96f90a360d5c09e875d16820584311827923963e8c66283372075011e2c88070805f1f6c1dc90030e6203943f2850108bd002e020936f00820014083800a80274e94c1183e70871002e0048041203a002c5fa800500824074005971d163a2a4c5a28b0f16761cacb49859f078a107c2b1871b002642741168c1b20fd004ec118ed32daa129a005c04126de0014020810700120104005802f0026141a017c00900821f6c9a8804c801700240b38005163a5a4cb8e8b4515262cecaa2872b0d46002cb5781a712620e241c6891106ae02b4195821b0701002e002800902ce2cec0209693168a1a8cb8e872b163a551401780391ad6139c1588025069a24c428a812f0b860e244888e5d015a057c0054039880a058c9b2402f96762d1435195452e3a52542e08491005e36544fa8039121e170c48d94412425010600480412706011a020c001000a012c0208b33000200243dc87d5137244cc3f5956916622c544008b070d2e143c0358467166a30fc2de85db030e151c391838900c632f4635806d19b9018e2a38389030e1c8c2ed800100c62a2c57b806d818602d4b7640639b1e35943e6841f00c501ae287800116621f2c2de806b197a31ac682872b034e0e241c694ab195d01ae3e5800100d62a2c596872b034e0e241c694ab157501ae3e58d591b1e359420f872b00c60cac10c40639a360c94912861b0c4605d46c8404b808200044664041800200240b38b32800b0024002804b018a11640319383008231d49a880a680970024002804b00c74e0c0dd859102f1012e9c1800117ca066c035400580120014188810b00961b5422f84f90a0203aa025c0051372011e0008b32800b0024025901d0f760104002873503be2d9c9af886507d60b7c4138389031e4d445dc88370fea07b4aa287ad0f6a1c3c26e8ed30f0a174c023826105e2005a002c04b0082002480e80050b1e51d4017803b8b3e04cc1e28147007d00be38d8627047d0016020901d0e6a00c49a880050a3a09844d58161007617045f68be9170a2dec0178b688077338c69c8e111922384c017c3251175001680e93510a2a305439a80310082189c387833d28f6195408580050a6e14cc1f88577172e2ea45f48bd117e62eec351872b285e5c644678930800b050c01d802f0009012e004804b0376063c0b7859e809700240008735009651c40a380632ad2271a035c5bf1c65018e39a80630226167c1e2803e80c700044d8887b0e6a0264c03845b0872018c2df8be317ce1d7403185bf1742572c5f040638eba36b47178b751fc5012e00081671a123a2472b8be5166a1f2c2e08e0d0a2a010c22d988b1a8e004421a83251d0e283c393804b017e0e243b787fc8097374c74080070db61d74331404784c23a646f48d151cc63a4c7248d4f1d2e01e4aa286a30a1e0c943119224807f09843ae8fee80631eec3fa870f1145005e6f28ca51cbe3a446a58e95083e00c2008c7bd03a2012c203821e8013005c0048011029e2992008c00900222bb200dc25d2cf2006c436921e802f005c0048ae2802f005c39a8046802f00fc9b78017008f00240089692802f00245778047007e018c00b800915d616e42dd875f15ce291c03f8adc808f00fc00b80090022011a02fc7e71296208433f4047808e16dc6db85b900be369a023c0410b6e16e403580471b52017c6cc404787aa007c2c085c70fce430c4a28455114e1cac0238da280d7211c02f8dae807f00240008ae4802f002400880171b95006e0aa967904ee0e4a00bc01726de006a00bc0090022334c0088009002e018c01f87352d25018e004801100825a4a01fc009002237a46f28c87007e005c6ed80631bc201ac69693f707b101ae31187c90e560c940aa8fa3123e05844ae97710ff5018e2db834b1b6900fe00d8009002200fa002cba51152001201fc5b90b6e369402f8db48037004400480178002374a004c00926de005c03d4009802e00245934017807e018c00d80170b6e27e444c4063802e018c00d403f8036000423780178e6a006c01f801726de01aa01fc01b001202f400bc01726de00fa01ac7150daa2e2420483270069018e0048604807f005c00493510b722bf200bc01b00e600fcbff803f002e006c2c5801f002200040318bf1166a168cb1a89430712430403b913a80c7000401f881d00a716e457b403f8012014a00bc01726de00fc035801a807f005c9b780170036000401f80630b6e01b2031c001106200043e8871706222f4c1b490cf26ae58d463c85ad0b5e0e9423a817e807f006c00b8001007e018c2dc84c480c7207400b403f80220c44b30881d0a2a17b42d085b327024ba41e940178012006c05e801b003e162c004833f0fce))) (q (q (ReplayFast.packedGroup 6 0x140018001004604dc4184023800a000cad383a507124cfc0da80250e6a00044dc801f09ee4cd4391881d0af2452c71a8022804b00149b78025000a26e4001800108e60c1c4dc800116ce598408587c117ca04642e081ef1c190096012936f0009009600289b90006000473385b7026e38ca011c0011cce362439a8e68804317cc2748d9c802316ec41640058006621400240098e3a0c0c146838526561f0445e9317069e2f0a002c005000200442398167160e002400dc5bd15ed00260008011001211ca008c00500060c0c5b380110dce0004001800500220c0c5b3871f05ea051ca38814c80230c0c5b3800102ce0bbc43d4007851a045c14940058006621400280030002004413384730e6a0c0c59a8bd30036001c4158389182e007c8a587230389001e28182670b421b6c00390a5166217cc572401b8002004400184730606031c002401180020024006c053164100261778002800b002400e8005203a11c2004c0050006007400485a104ce150c1be800b828e079c5948133001a3ee43ec8cc480131f5436b95f30fde10142cd4005800a002c4f9859d028e15e40048051026604d2005c00500061cd40058385203a168430c938b10c24c5a005c005001300045d94005800a000c38f8303052a4ce44f98579028e16741de8237000251c40948fd30cae08bc4158fc9074e0ae411291ad11160bac8bc80e71e4d00160028543203a1682002c003102e1cd400080090fc6007c1998ae5162a2fc42d08b351296244c002986505cd0026001871f0002499c599400380061f8c004800100160044237801b0cfa012c44c401b8012000c008800108de009400587e32d1a00bc30287bb07721f6cb49801b092230fc2de889900420a6c11786cb2b6e18940328691004e43d41a8844d242500860308723030d006e001801100024d4423740118e6a002e0018001001611bc9b780030016181400580030fc65a34000846f0046041c441801109225c7439587c3003e0024b4984e700c2443c2c485c3009a2262008c0030fc6002cb8e801f004251444a190c11296208448989451236002401180112d1a08dc14595fb282606bc00d84528047000c005800108de4dbc001800b0fc6008c248971d003e0094a28894b10421814a9f800108de1f8cb46801f056250bc1c588828047000c000800b08de4dbc001800b0fc6000423780252d1a00c42cf806f0006002c0088605000211bc38d87e32e3a007ca2889432182252c4108913128a246c00480232d1a08dc441872b051657eca0993890eea0e242e181af09ba0b7ca558e5d003656c430b877f061a077423e8ba502ed00c60018001001611bc01c80238006002c3f1949500461182012c3e12a7d008e00187e300165c74000846f2d1a007c004871b0042008c30286d509f600d425d856510922e54189872309a603948a5815907125e2a011c00b0042000c000846f0e3600243f194952e3a1f0cb46801f01fa16fc44c8405057614540e5988b061a10d4ae2805f0712220c36582b48043000c000846f0fc615dc2a188990b125a4a008ca7f06be29ea005c0030012002c00881bb0aee048a008c00300ce0004001800b26a22172005c0090006002cbc880490012002c188810b2f22000c00f87e3000213ec25d845f0d9e2cd40db8213074a58d2005c00900061f8c008800b0092000a005c00900061f8c0089351001500465b380c102f1002e004800b26fe5be40f492f904062ff2005c001119a00040018b15166a002400f82bb0a2a03bc0218011311615dca288ae51296244c00280bf07120e941d3895501ca170ca3940058f862cbc4fa8b2c800700240058003000a5a343078059004216f4048400b80060014004800b27065a32005c00300160014b46810f0faa1fac99e86970d92130c2f78013002e008c27393510121008e39587c9221a1dcc1c48931038e2444034401794d62a841ae8acc802729c4569835d154d000e00280090006077c5b3935f10ca0e940b686150bae0014004800316ce21949af83a502da1cd4009800b1692077c30a85c326be0e941c48b6705be0fac0dd87bb26de167c18d80fb02021fd40cc805b0e1e14bc8ab8b41002e21f426d8b44802f170c9d286e304c2112400b8dd9041d000e39a8013140a002c00182ff00262e62001c0090006032c009800b26a2163a001c013140a002c3dd93fd00060024002801300160f3c1d283a70dc606fc5ab8b4515da1aec1e98a3921be05b4c7c843b173e1f72001c00b0f764ff4004800b0062004c0028a9314ee2d14172802308562d143dd86e315da1aec3fa870f0005008e0f08b450f7601f43718aed037e1aec1e68a3921be1fd421d870f04c227bc3ee401380120ef400587bb000a00043ea9383203244d404c816728564cf434b857728ea008c0be81df16ce4d7c43282df1472437ca848389074a1fd400980e502da495438786450c96040430a83db22ae009cbc181950b8605242d3803701ee1edc191802500aa01142b884551502085c780402594e629c43118025188e30b44788c40804b07cc53c4023804200240b380ae80434d44005c0090002002c9c18b328017002c002802100022ccc00480010f7202640b3912d004a23340ef8b6726be27bc1d287f50c2a0c6c39081012f06065402d96150b521e0c0114025a25a00240b387b9004a) (ReplayFast.packedGroup 5 0x99c4d489ad134a57ec4cf4007800600044cc4003a58e000a002c7ab0165000e00280030002002480c80068013002400280030002002c003d885000d002e00580030002059c3648b0724ce1c7c00d400980126214001400b800662140058005000600340008006801b000459087ed01c1002e0028001091a0014000800700061cd40048001225a4064c15869716422c5459a87cb0b8e0bbc59880212dfe2cba004c0050006000400381112031001e42e8b32800b000400389b900120014bc8936f08e5001600389b90012000c2858005000211cc30687288013001c9b780071372000423980090006001c38c830700160012004c00d0006001c38c8307000a004400782490d4e1b540b882b30c520fa444e80352e860022008c001002a00340088d88802b003400f8003000e26e400087352b4e0e2499f81b5166a07945c8810d22e6452a006c00726de008a005d33f2b4e2f4c0ed83a501ca57641f240098f2a577c26c824a800f000cc4280030016001c45b800527060022003c00b000a001c07e800d000e0014005938309224e0c164400d801a001c002800b2706011c5c09494801b00140059383000e00260008472800f001400580030002066c0038b070036000c00283030f82042ca3e8118800f001c004400b8016000c002800d02e2001c007801f002a1084302953f11060c342c589852279005600a8024800f1c743a6838501520a343dd87e1045208ac012800705261dfc633400d801600045988001001a00043f184730e6a2cd43e1801f003a2cbc39387e316422b945c884eb05a5007600180010fc611cc3b6801c804b1eec313834f2b7e196a005c003000a008c013800b203a0724594400b800600140118027001e245401789e51fee168c0058517018e1dac01285cb05ee098ca49853524760d42017d01d0045009e013901d070a1c7428181a10e9a08a4115802f2ba602941b1402f8e3a1d341158229203a00bc7fb81330b46051c7f3402f870a0a3418187e10696001c5e181f10796013c9be4027870a02a418180c7203a1cd438e800f0f761d34114822b004e3fdc09981210b4600fc313865b069d009e1c280a90606031c3f093790696001c0a140238002008c23980050fda000402b402581561c7c08f9207122a03e2011c0010046305c0028001226a164c418402380061c7c181802301560aca011c30307a64cac1d3871f03ca028c15940058006001418380250046142c063817080470094000846f000600140118025003e0c1c00087352b4e042c59a8ae5162a1f041c483a501ca160c8a584f922e5008e00180050e320c1c01186d50bf9008e012800108de)) (q (ReplayFast.packedGroup 4 0x51ac03a8013063e130c0029383030a07ac28485ef293213ac00587251341002e84b906d20ee3c9480790811f12406c02e841d057e091c0ce8299231100160008003028a00cc00480130192006406b80d301aa51ac00398870ec21eec045802d00520234a36843d002e027413f80052b5a0eec87495b5282217bc0a4811b083e182c420819112c100260018007203a0512000c003000e0004a158009258e002a004c003000e621c06b80d5045e1b2cadb800904d60c441b38762801308bc3ef86cb1f5e276a000d2c700060024000800b92ce26a41b089728003002c00180c90032002403a80d701aa02346f58007310e022c0158001267a4e0c3b09565001a1c74bd7400d8192035c28480d50ec2034ca35808f001a0c6c20a89e113d227ac4ee89d913961cbc2759076801b0c6c0a0400b8006035c06980c901aa0024a35946d072a5e92004c003011a0024b7c800300520064006800b000e407400180d7310e03543b3922b310e035c06a876728223fdc2d1966d01a60324045808d03ca503c4af865f1fdd002e0018007310e035c06a9565075258d43b0400980063adc0058008801b50440a4400b800600a41d4880e801300243d697a50005002600180d50192035c069946d06aa0e2400398870ece48ac80e8009282a504405c803a8013) (ReplayFast.packedGroup 1 0x96380010006001c0a287d52ade000400181450066001cc4380d701aa034c064808b010200b40148019011e00ac04687610012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43090 : (runProg 6 (evenMask 217) (s43090,get4 s43090 0) p43090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h91 h94 h100 h109 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s43090 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3235 u61 61) u64 64),Z7287,(R u1 Z4 1)⟩,⟨(R Z859 u82 82),Z4310,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1744,Z5070,Z1744,Z1744⟩,⟨Z2463,Z5733,Z2463,Z2463⟩⟩,⟨⟨Z194,Z3528,Z7726,Z194⟩,⟨Z1051,(R (R (R Z4772 u12 12) u76 76) u100 100),Z1051,Z1051⟩,⟨Z1909,(R Z5251 u100 100),Z1909,Z1909⟩,⟨Z2655,Z5855,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z363 71),Z3775,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1217,(R (R Z4858 u12 12) u76 76),Z1217,Z1217⟩,⟨Z2076,Z5401,Z2076,Z2076⟩,⟨Z2764,Z6817,Z2764,Z2764⟩⟩,⟨⟨Z654,(R (R (R Z4002 u12 12) u76 76) u100 100),Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),Z4968,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2248,Z5620,Z2248,Z2248⟩,⟨Z2910,Z6988,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3335,Z7488,(R u65 Z24 65)⟩,⟨Z940,Z4525,Z940,Z940⟩,⟨Z1779,(R Z5127 u100 100),Z1779,Z1779⟩,⟨(R u57 Z2515 57),Z5759,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z288,Z3585,Z7832,Z288⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4790 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1962,Z5296,Z1962,Z1962⟩,⟨Z2671,Z6162,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),Z3809,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1234,(R (R Z4883 u12 12) u76 76),Z1234,Z1234⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5522 u100 100),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2821,Z6875,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4036 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,(R Z4996 u100 100),Z1582,Z1582⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5659 u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7055,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R Z7516 u82 82),(R u1 Z40 1)⟩,⟨(R u28 Z975 28),(R (R Z4735 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1820,Z5154,Z1820,Z1820⟩,⟨(R (R Z2585 u54 54) u58 58),Z5784,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3635,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R Z4823 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z5348,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2689,Z6736,Z2689,Z2689⟩⟩,⟨⟨Z485,Z3854,Z485,Z485⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z4899 u12 12) u76 76),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2198,Z5566,Z2198,Z2198⟩,⟨Z2854,Z6894,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z749 71),Z4098,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u28 Z1612 28),Z5015,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5678 u100 100),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3018,(R Z7087 u82 82),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3473,Z7586,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,(R (R Z4754 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1836,Z5190,Z1836,Z1836⟩,⟨Z2632,Z5815,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z3690,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1186,(R (R (R Z4840 u12 12) u76 76) u100 100),Z1186,Z1186⟩,⟨Z2036,Z5370,Z2036,Z2036⟩,⟨(R Z2716 u100 100),Z6780,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨Z599,(R (R Z3976 u12 12) u76 76),Z599,Z599⟩,⟨(R u28 Z1409 28),Z4927,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2228,Z5599,Z2228,Z2228⟩,⟨Z2874,Z6928,Z2874,Z2874⟩⟩,⟨⟨Z804,Z4172,Z804,Z804⟩,⟨(R u65 Z1694 65),Z5042,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2433,(R Z5703 u100 100),Z2433,Z2433⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7156,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3256,Z7299,(R u1 Z12 1)⟩,⟨Z875,Z4434,Z875,Z875⟩,⟨Z1757,Z5078,Z1757,Z1757⟩,⟨Z2485,Z5737,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3546,Z7801,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R (R Z4777 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1924,Z5258,Z1924,Z1924⟩,⟨Z2659,Z5860,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z367 71),Z3782,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,(R (R Z4863 u12 12) u76 76),Z1222,Z1222⟩,⟨(R Z2081 u100 100),Z5406,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2770 u125 125),Z6832,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z679,(R (R Z4012 u12 12) u76 76),Z679,Z679⟩,⟨Z1553,Z4980,Z1553,Z1553⟩,⟨Z2256,Z5632,Z2256,Z2256⟩,⟨Z2917,Z7030,Z2917,Z2917⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,(R Z7496 u82 82),(R u65 Z28 65)⟩,⟨(R u91 Z945 91),Z4564,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1789,(R Z5133 u100 100),Z1789,Z1789⟩,⟨(R u121 Z2541 121),Z5771,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,Z3594,Z7847,Z292⟩,⟨Z1118,(R (R Z4795 u12 12) u76 76),Z1118,Z1118⟩,⟨(R Z1972 u110 110),(R Z5328 u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2675,Z6622,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z428 65),Z3824,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R (R Z4887 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2160 u58 58),(R Z5528 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2828,Z6879,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4044 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u91 Z1586 91),(R Z5000 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u109 Z2336 109),(R Z5663 u100 100),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u121 Z2953 121),Z7063,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3427,(R Z7520 u82 82),(R u65 Z62 65)⟩,⟨(R u28 Z979 28),(R (R Z4740 u12 12) u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1824,Z5172,Z1824,Z1824⟩,⟨Z2592,Z5788,Z2592,Z2592⟩⟩,⟨⟨(R u71 Z318 71),Z3647,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z4827 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z5352 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2694,Z6742,Z2694,Z2694⟩⟩,⟨⟨(R Z490 u76 76),Z3861,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1384 91),(R (R Z4903 u12 12) u76 76),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2208,Z5576,Z2208,Z2208⟩,⟨Z2858,Z6898,Z2858,Z2858⟩⟩,⟨⟨Z774,Z4120,Z774,Z774⟩,⟨Z1640,Z5019,Z1640,Z1640⟩,⟨Z2408,(R Z5690 u100 100),Z2408,Z2408⟩,⟨(R u57 Z3029 57),Z7103,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3498,Z7615,(R Z162 u12 12)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z4758 u12 12) u76 76),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1842,Z5201,Z1842,Z1842⟩,⟨Z2637,Z5842,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z335 7),Z3708,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1200,(R (R (R Z4845 u12 12) u76 76) u100 100),Z1200,Z1200⟩,⟨Z2044,Z5375,Z2044,Z2044⟩,⟨Z2735,(R Z6798 u82 82),Z2735,Z2735⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z3981 u12 12) u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1447,Z4935,Z1447,Z1447⟩,⟨Z2234,Z5605,Z2234,Z2234⟩,⟨Z2878,Z6938,Z2878,Z2878⟩⟩,⟨⟨Z808,Z4180,Z808,Z808⟩,⟨(R u65 Z1701 65),Z5049,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u109 Z2439 109),(R Z5707 u100 100),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R Z3118 u128 128),Z7165,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3260 u125 125) u128 128),(R Z7398 u82 82),(R u1 Z16 1)⟩,⟨Z882,(R Z4472 u100 100),Z882,Z882⟩,⟨(R Z1761 u100 100),Z5086,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5745,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3551,Z7823,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R (R Z4781 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1931,Z5266,Z1931,Z1931⟩,⟨Z2663,Z5866,Z2663,Z2663⟩⟩,⟨⟨Z386,Z3787,Z386,Z386⟩,⟨Z1226,(R (R Z4867 u12 12) u76 76),Z1226,Z1226⟩,⟨(R u57 Z2099 57),Z5413,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z2806 126),Z6861,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4022 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1568,Z4986,Z1568,Z1568⟩,⟨Z2269,Z5639,Z2269,Z2269⟩,⟨(R Z2926 u128 128),(R Z7039 u82 82),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R Z7505 u82 82),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),Z4586,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1805,Z5138,Z1805,Z1805⟩,⟨(R u121 Z2548 121),Z5776,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z3611,Z7852,Z296⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4813 u12 12) u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1977,Z5337,Z1977,Z1977⟩,⟨Z2680,Z6716,Z2680,Z2680⟩⟩,⟨⟨Z440,Z3828,Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R Z4891 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u110 110),Z5535,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2837,Z6885,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z733 71),(R Z4076 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1591 91),Z5005,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5668 u100 100),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R u121 Z2961 121),Z7069,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,(R Z7544 u82 82),(R u65 Z68 65)⟩,⟨Z983,(R (R Z4745 u12 12) u76 76),Z983,Z983⟩,⟨Z1828,Z5176,Z1828,Z1828⟩,⟨(R Z2610 u82 82),Z5801,(R Z2610 u82 82),(R Z2610 u82 82)⟩⟩,⟨⟨(R u71 Z322 71),Z3656,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z4832 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5360 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2701,Z6748,Z2701,Z2701⟩⟩,⟨⟨(R Z515 u12 12),Z3868,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u91 Z1388 91) u92 92),Z4911,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2217,(R Z5587 u100 100),Z2217,Z2217⟩,⟨Z2863,Z6904,Z2863,Z2863⟩⟩,⟨⟨(R Z783 u12 12),Z4139,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5027,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2425 u45 45),(R Z5695 u100 100),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R u121 Z3046 121),Z7121,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3505,Z7639,(R Z166 u12 12)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z4763 u12 12) u76 76),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R Z1895 u45 45),(R Z5223 u100 100),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2643,Z5846,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z339 7),Z3722,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1206,(R (R Z4849 u12 12) u76 76),Z1206,Z1206⟩,⟨Z2053,Z5380,Z2053,Z2053⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6804 u82 82),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z631,(R (R Z3986 u12 12) u76 76),Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),Z4943,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2239,Z5610,Z2239,Z2239⟩,⟨Z2897,(R Z6952 u82 82),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z814 1),Z4264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5055,Z1712,Z1712⟩,⟨Z2444,Z5713,Z2444,Z2444⟩,⟨(R (R Z3123 u92 92) u128 128),Z7172,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,Z7469,(R u65 Z20 65)⟩,⟨Z887,(R Z4494 u100 100),Z887,Z887⟩,⟨Z1765,(R Z5115 u100 100),Z1765,Z1765⟩,⟨(R (R Z2506 u110 110) u128 128),Z5752,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z269,Z3568,Z7827,Z269⟩,⟨Z1079,(R (R Z4786 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1951,Z5276,Z1951,Z1951⟩,⟨Z2667,Z5872,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1230,(R (R Z4872 u12 12) u76 76),Z1230,Z1230⟩,⟨(R u121 Z2119 121),Z5511,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2813 126),Z6866,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4028 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1578 u27 27),(R Z4991 u100 100),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2289 u100 100),(R Z5654 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u57 Z2939 57),Z7048,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,(R Z7510 u82 82),(R u1 Z36 1)⟩,⟨Z971,Z4619,Z971,Z971⟩,⟨(R Z1815 u100 100),Z5144,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2560,Z5780,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z3619,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z4819 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z5342,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2684,Z6731,Z2684,Z2684⟩⟩,⟨⟨Z472,Z3835,Z472,Z472⟩,⟨(R u28 Z1291 28),(R (R Z4895 u12 12) u76 76),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2188 u110 110),Z5540,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2850,Z6889,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z742 71),Z4082,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1598 91),Z5009,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5673 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7078,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R Z7560 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z987 28),(R (R Z4749 u12 12) u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1832,Z5180,Z1832,Z1832⟩,⟨Z2619,Z5807,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z327 71),Z3665,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R Z4836 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z5364,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2710,Z6759,Z2710,Z2710⟩⟩,⟨⟨(R u91 Z531 91),Z3882,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 Z1392 91) u92 92),Z4921,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2223,(R Z5592 u100 100),Z2223,Z2223⟩,⟨Z2868,Z6919,Z2868,Z2868⟩⟩,⟨⟨Z794,(R Z4144 u100 100),Z794,Z794⟩,⟨(R u1 Z1666 1),Z5038,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2429 109),(R Z5699 u100 100),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R u121 Z3056 121),Z7147,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3521,Z7683,(R Z190 u100 100)⟩,⟨Z1032,(R (R Z4767 u12 12) u76 76),Z1032,Z1032⟩,⟨(R u109 Z1902 109),Z5242,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2647,Z5850,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z343 7),Z3756,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R (R Z4854 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2064,Z5387,Z2064,Z2064⟩,⟨Z2755,Z6811,Z2755,Z2755⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z3997 u12 12) u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1485,Z4948,Z1485,Z1485⟩,⟨Z2243,Z5614,Z2243,Z2243⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6957 u82 82),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4286,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5062,Z1726,Z1726⟩,⟨(R u46 Z2456 46),Z5718,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3231,(R Z7207 u82 82),Z3231,Z3231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3237 u61 61),(R Z7293 u82 82),(R u1 Z5 1)⟩,⟨Z869,(R Z4376 u100 100),Z869,Z869⟩,⟨Z1746,Z5072,Z1746,Z1746⟩,⟨(R u46 Z2469 46),Z5734,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3530,Z7732,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R (R Z4773 u12 12) u76 76),Z1053,Z1053⟩,⟨(R u109 Z1911 109),(R Z5252 u100 100),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2656,Z5856,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z364 71),Z3776,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1219,(R (R Z4859 u12 12) u76 76),Z1219,Z1219⟩,⟨(R Z2077 u100 100),Z5402,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2766 u125 125),Z6818,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z657,(R (R (R Z4004 u12 12) u76 76) u100 100),Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),Z4972,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2250,Z5621,Z2250,Z2250⟩,⟨Z2911,Z6990,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7490 u82 82),(R u65 Z25 65)⟩,⟨(R Z941 u27 27),Z4527,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1782,(R Z5128 u100 100),Z1782,Z1782⟩,⟨(R u57 Z2518 57),Z5768,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z289,Z3586,Z7833,Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4792 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,Z5301,Z1963,Z1963⟩,⟨Z2672,(R Z6386 u82 82),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z422 65),Z3818,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z4884 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5525 u100 100),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2825,Z6876,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4038 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1583,(R Z4997 u100 100),Z1583,Z1583⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5660 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z2949 121),Z7056,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,(R Z7517 u82 82),(R u1 Z41 1)⟩,⟨Z976,(R (R Z4737 u12 12) u76 76),Z976,Z976⟩,⟨Z1821,Z5155,Z1821,Z1821⟩,⟨(R (R Z2586 u54 54) u58 58),Z5785,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3642,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R (R Z4824 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z5349,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2690,Z6737,Z2690,Z2690⟩⟩,⟨⟨(R Z487 u76 76),Z3858,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1378 91),(R (R Z4900 u12 12) u76 76),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2200,Z5567,Z2200,Z2200⟩,⟨Z2855,Z6895,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z751 71),Z4106,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z5016,Z1614,Z1614⟩,⟨Z2401,(R Z5687 u100 100),Z2401,Z2401⟩,⟨(R u57 Z3019 57),(R Z7088 u82 82),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3475,Z7605,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,(R (R Z4755 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1837,Z5191,Z1837,Z1837⟩,⟨Z2633,Z5816,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z332 71),Z3691,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R (R (R Z4842 u12 12) u76 76) u100 100),Z1193,Z1193⟩,⟨Z2038,Z5371,Z2038,Z2038⟩,⟨(R Z2717 u100 100),(R Z6793 u82 82),(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z602,(R (R Z3978 u12 12) u76 76),Z602,Z602⟩,⟨(R u28 Z1412 28),Z4930,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2230,Z5601,Z2230,Z2230⟩,⟨Z2875,(R Z6932 u82 82),Z2875,Z2875⟩⟩,⟨⟨(R Z805 u76 76),Z4176,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1695 65),Z5044,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2435,(R Z5704 u100 100),Z2435,Z2435⟩,⟨Z3071,Z7157,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3257,Z7300,(R u1 Z13 1)⟩,⟨Z877,Z4450,Z877,Z877⟩,⟨Z1758,Z5081,Z1758,Z1758⟩,⟨Z2487,Z5740,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3547,Z7808,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z4778 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1925,Z5261,Z1925,Z1925⟩,⟨Z2660,Z5861,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z368 71),Z3783,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1223,(R (R Z4864 u12 12) u76 76),Z1223,Z1223⟩,⟨(R Z2082 u100 100),Z5409,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2771 u125 125),Z6856,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z680,(R (R Z4014 u12 12) u76 76),Z680,Z680⟩,⟨Z1556,Z4981,Z1556,Z1556⟩,⟨Z2259,Z5635,Z2259,Z2259⟩,⟨Z2920,Z7031,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R Z7498 u82 82),(R u65 Z29 65)⟩,⟨(R u91 Z948 91),Z4566,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1790,(R Z5134 u100 100),Z1790,Z1790⟩,⟨(R u121 Z2542 121),Z5772,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z3606,Z7848,Z293⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4796 u12 12) u76 76),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z1974 u110 110),Z5329,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2677,Z6694,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z430 65),Z3825,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4888 u12 12) u76 76),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2164,(R Z5529 u100 100),Z2164,Z2164⟩,⟨Z2830,Z6881,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4046 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1588,(R Z5001 u100 100),Z1588,Z1588⟩,⟨(R u109 Z2339 109),(R Z5665 u100 100),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u121 Z2955 121),Z7064,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3428,(R Z7539 u82 82),(R u65 Z63 65)⟩,⟨Z980,(R (R Z4741 u12 12) u76 76),Z980,Z980⟩,⟨Z1825,Z5173,Z1825,Z1825⟩,⟨Z2598,Z5796,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z319 71),Z3649,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z4828 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z5353 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2696,Z6743,Z2696,Z2696⟩⟩,⟨⟨(R Z492 u76 76),Z3862,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1385 91),Z4904,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2210,Z5584,Z2210,Z2210⟩,⟨Z2859,Z6899,Z2859,Z2859⟩⟩,⟨⟨(R Z779 u12 12),Z4124,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5020,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2411,(R Z5691 u100 100),Z2411,Z2411⟩,⟨(R u57 Z3030 57),Z7107,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3500,Z7624,(R Z163 u12 12)⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z4759 u12 12) u76 76),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1871,Z5202,Z1871,Z1871⟩,⟨Z2638,Z5843,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z336 7),Z3712,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,(R (R (R Z4846 u12 12) u76 76) u100 100),Z1203,Z1203⟩,⟨Z2047,Z5376,Z2047,Z2047⟩,⟨Z2738,(R Z6799 u82 82),Z2738,Z2738⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z3982 u12 12) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1458,(R Z4940 u100 100),Z1458,Z1458⟩,⟨Z2236,Z5606,Z2236,Z2236⟩,⟨Z2884,Z6939,Z2884,Z2884⟩⟩,⟨⟨(R Z809 u76 76),Z4188,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),Z5050,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u109 Z2440 109),Z5710,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7167,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3261 u125 125) u128 128),(R Z7403 u82 82),(R u1 Z17 1)⟩,⟨Z883,(R Z4476 u100 100),Z883,Z883⟩,⟨(R Z1762 u100 100),Z5087,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5748,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z247,Z3563,Z7824,Z247⟩,⟨Z1075,(R (R Z4782 u12 12) u76 76),Z1075,Z1075⟩,⟨(R u46 Z1933 46),Z5270,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2664,Z5868,Z2664,Z2664⟩⟩,⟨⟨Z387,Z3789,Z387,Z387⟩,⟨Z1227,(R (R Z4869 u12 12) u76 76),Z1227,Z1227⟩,⟨(R u121 Z2112 121),Z5415,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2807 126),Z6862,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4023 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1574 u27 27),Z4987,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2271,Z5644,Z2271,Z2271⟩,⟨(R Z2928 u128 128),Z7041,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R Z7506 u82 82),(R u65 Z33 65)⟩,⟨(R u91 Z961 91),Z4593,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1808,Z5139,Z1808,Z1808⟩,⟨(R u121 Z2550 121),Z5777,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z297,Z3613,Z297,Z297⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z4814 u12 12) u76 76) u100 100),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1981 7),Z5338,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2681,(R Z6717 u82 82),Z2681,Z2681⟩⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,⟨(R u121 Z1280 121),(R (R Z4892 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u110 110),Z5536,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2839,Z6886,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z736 71),Z4077,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u91 Z1592 91),Z5006,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5669 u100 100),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨(R u121 Z2962 121),Z7070,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3445,(R Z7547 u82 82),(R u65 Z70 65)⟩,⟨(R u28 Z984 28),(R (R Z4746 u12 12) u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1829,Z5177,Z1829,Z1829⟩,⟨(R Z2611 u82 82),Z5802,(R Z2611 u82 82),(R Z2611 u82 82)⟩⟩,⟨⟨(R u71 Z324 71),Z3658,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z4833 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z5361 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2703,Z6752,Z2703,Z2703⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z3875,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R u91 Z1389 91) u92 92),Z4914,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2219,(R Z5588 u100 100),Z2219,Z2219⟩,⟨Z2864,Z6905,Z2864,Z2864⟩⟩,⟨⟨(R Z784 u12 12),Z4140,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5028,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2426,(R Z5696 u100 100),Z2426,Z2426⟩,⟨(R u121 Z3047 121),Z7124,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨Z179,Z3506,Z7641,Z179⟩,⟨Z1023,(R (R Z4764 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1897 u45 45),Z5234,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2644,Z5847,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z340 7),Z3732,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1207,(R (R Z4850 u12 12) u76 76),Z1207,Z1207⟩,⟨Z2055,Z5381,Z2055,Z2055⟩,⟨Z2746,(R Z6805 u82 82),Z2746,Z2746⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z3988 u12 12) u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1471 u30 30) u61 61),Z4945,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2240,Z5611,Z2240,Z2240⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6953 u82 82),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4266 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,Z5056,Z1715,Z1715⟩,⟨Z2446,Z5714,Z2446,Z2446⟩,⟨(R u126 Z3204 126),(R Z7202 u82 82),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z7482,(R u65 Z21 65)⟩,⟨Z917,(R Z4500 u100 100),Z917,Z917⟩,⟨Z1770,Z5121,Z1770,Z1770⟩,⟨Z2507,Z5754,Z2507,Z2507⟩⟩,⟨⟨Z270,Z3570,Z7828,Z270⟩,⟨Z1082,(R (R (R Z4787 u12 12) u76 76) u100 100),Z1082,Z1082⟩,⟨Z1953,Z5278,Z1953,Z1953⟩,⟨Z2668,Z6022,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z401 1),Z3803,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1231,(R (R Z4873 u12 12) u76 76),Z1231,Z1231⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5515,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u126 Z2815 126),Z6867,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z705,(R (R Z4030 u12 12) u76 76),Z705,Z705⟩,⟨(R Z1579 u27 27),(R Z4992 u100 100),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5656 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u57 Z2941 57),Z7050,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R Z7511 u82 82),(R u1 Z37 1)⟩,⟨(R u28 Z972 28),Z4730,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1816 u100 100),Z5146,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2576,Z5781,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z306 7),Z3620,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z4820 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z5343,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2685,Z6732,Z2685,Z2685⟩⟩,⟨⟨Z473,Z3839,Z473,Z473⟩,⟨(R u28 Z1302 28),(R (R Z4896 u12 12) u76 76),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,Z5541,Z2189,Z2189⟩,⟨Z2851,Z6890,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z745 71),Z4084,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,Z5010,Z1603,Z1603⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5674 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7082 u82 82),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R Z7562 u82 82),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z988 28),(R (R Z4750 u12 12) u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1833,Z5181,Z1833,Z1833⟩,⟨Z2620,Z5809,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z328 71),Z3666,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z4837 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,Z5366,Z2024,Z2024⟩,⟨(R Z2713 u100 100),Z6761,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u91 Z535 91),Z3883,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1393 91),Z4924,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2224,(R Z5593 u100 100),Z2224,Z2224⟩,⟨Z2869,Z6920,Z2869,Z2869⟩⟩,⟨⟨Z798,Z4154,Z798,Z798⟩,⟨(R u1 Z1672 1),Z5039,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2430 109),(R Z5700 u100 100),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7148,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3524,Z7687,(R (R Z191 u76 76) u100 100)⟩,⟨Z1044,(R (R Z4768 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1903,Z5246,Z1903,Z1903⟩,⟨Z2649,Z5851,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z344 7),Z3757,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,(R (R Z4855 u12 12) u76 76),Z1212,Z1212⟩,⟨Z2070,Z5389,Z2070,Z2070⟩,⟨Z2757,Z6813,Z2757,Z2757⟩⟩,⟨⟨Z646,(R (R Z3998 u12 12) u76 76),Z646,Z646⟩,⟨Z1487,Z4950,Z1487,Z1487⟩,⟨Z2244,Z5615,Z2244,Z2244⟩,⟨Z2905,Z6978,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z853 65),Z4292,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z5063,Z1729,Z1729⟩,⟨(R u46 Z2458 46),Z5720,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7215,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3254,Z7294,(R u1 Z6 1)⟩,⟨Z871,(R Z4422 u100 100),Z871,Z871⟩,⟨Z1755,Z5075,Z1755,Z1755⟩,⟨Z2472,Z5735,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3534,Z7796,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R (R Z4774 u12 12) u76 76),Z1056,Z1056⟩,⟨(R u109 Z1914 109),(R Z5253 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2657,Z5857,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z365 71),Z3778,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1220,(R (R Z4861 u12 12) u76 76),Z1220,Z1220⟩,⟨(R Z2078 u100 100),Z5403,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2767 u125 125),Z6824,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z663,(R (R Z4006 u12 12) u76 76),Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),Z4977,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2253,Z5622,Z2253,Z2253⟩,⟨Z2914,Z7012,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,(R Z7493 u82 82),(R u65 Z26 65)⟩,⟨(R Z942 u27 27),Z4541,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1787,(R Z5131 u100 100),Z1787,Z1787⟩,⟨(R u121 Z2535 121),Z5769,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z290,Z3589,Z7844,Z290⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4793 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,Z5310,Z1969,Z1969⟩,⟨Z2673,(R Z6394 u82 82),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z424 65),Z3822,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z4885 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z5526 u100 100),Z2136,Z2136⟩,⟨Z2826,Z6877,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4040 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1584 91),(R Z4998 u100 100),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u109 Z2332 109),(R Z5661 u100 100),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u121 Z2951 121),Z7060,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3424,(R Z7518 u82 82),(R u1 Z42 1)⟩,⟨Z977,(R (R Z4738 u12 12) u76 76),Z977,Z977⟩,⟨Z1822,Z5159,Z1822,Z1822⟩,⟨Z2587,Z5786,Z2587,Z2587⟩⟩,⟨⟨(R u7 Z316 7),Z3644,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z4825 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z5350,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2691,Z6740,Z2691,Z2691⟩⟩,⟨⟨(R Z488 u76 76),Z3859,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1379 91),(R (R Z4901 u12 12) u76 76),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2206,Z5570,Z2206,Z2206⟩,⟨Z2856,Z6896,Z2856,Z2856⟩⟩,⟨⟨Z758,Z4108,Z758,Z758⟩,⟨(R u28 Z1623 28),Z5017,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2406,(R Z5688 u100 100),Z2406,Z2406⟩,⟨(R u57 Z3020 57),(R Z7090 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,Z7607,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,(R (R (R Z4756 u12 12) u76 76) u100 100),Z1006,Z1006⟩,⟨Z1838,(R Z5196 u100 100),Z1838,Z1838⟩,⟨Z2634,Z5840,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z333 71),Z3694,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1195,(R (R (R Z4843 u12 12) u76 76) u100 100),Z1195,Z1195⟩,⟨Z2041,Z5372,Z2041,Z2041⟩,⟨(R Z2718 u100 100),(R Z6794 u82 82),(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨Z605,(R (R Z3979 u12 12) u76 76),Z605,Z605⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z4931,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2232,Z5602,Z2232,Z2232⟩,⟨Z2876,Z6933,Z2876,Z2876⟩⟩,⟨⟨(R Z806 u76 76),Z4177,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1698 65),Z5045,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2437,(R Z5705 u100 100),Z2437,Z2437⟩,⟨(R u28 Z3091 28),Z7158,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3258 u125 125) u128 128),Z7303,(R u1 Z14 1)⟩,⟨Z879,Z4457,Z879,Z879⟩,⟨(R Z1759 u100 100),Z5082,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2489,Z5741,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3548,Z7810,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R (R Z4779 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1928,Z5263,Z1928,Z1928⟩,⟨Z2661,Z5862,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z369 71),Z3784,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1224,(R (R Z4865 u12 12) u76 76),Z1224,Z1224⟩,⟨Z2083,Z5410,Z2083,Z2083⟩,⟨(R u126 Z2800 126),Z6857,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z683,(R (R Z4016 u12 12) u76 76),Z683,Z683⟩,⟨Z1557,Z4984,Z1557,Z1557⟩,⟨(R Z2264 u12 12),Z5637,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2923,Z7032,Z2923,Z2923⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7499 u82 82),(R u65 Z30 65)⟩,⟨Z950,Z4574,Z950,Z950⟩,⟨Z1791,(R Z5135 u100 100),Z1791,Z1791⟩,⟨(R u121 Z2544 121),Z5773,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z294,Z3609,Z7849,Z294⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z4797 u12 12) u76 76),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z1975 u110 110),Z5333,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2678,Z6713,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z431 65),Z3826,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4889 u12 12) u76 76),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2166,(R Z5530 u100 100),Z2166,Z2166⟩,⟨Z2833,Z6883,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4048 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1589,Z5002,Z1589,Z1589⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5666 u100 100),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R u121 Z2956 121),Z7067,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R Z7541 u82 82),(R u65 Z65 65)⟩,⟨(R u28 Z981 28),(R (R Z4742 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1826,Z5174,Z1826,Z1826⟩,⟨Z2607,Z5797,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z320 71),Z3651,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z4829 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z5356 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2697,Z6745,Z2697,Z2697⟩⟩,⟨⟨Z493,Z3863,Z493,Z493⟩,⟨(R u91 Z1386 91),Z4905,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2213,Z5585,Z2213,Z2213⟩,⟨Z2860,Z6900,Z2860,Z2860⟩⟩,⟨⟨(R Z780 u12 12),Z4128,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5022,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2420,(R Z5692 u100 100),Z2420,Z2420⟩,⟨(R u57 Z3032 57),Z7113,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z164,Z3501,Z7626,Z164⟩,⟨(R Z1019 u82 82),(R (R Z4761 u12 12) u76 76),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R Z1893 u45 45),Z5206,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2640,Z5844,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z337 7),Z3713,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1204,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1204,Z1204⟩,⟨Z2049,Z5377,Z2049,Z2049⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6801 u82 82),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z628,(R (R Z3983 u12 12) u76 76),Z628,Z628⟩,⟨Z1461,Z4941,Z1461,Z1461⟩,⟨Z2237,Z5607,Z2237,Z2237⟩,⟨Z2885,Z6942,Z2885,Z2885⟩⟩,⟨⟨(R Z810 u76 76),Z4201,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1704 65),Z5052,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u109 Z2441 109),Z5711,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7168,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R Z7409 u82 82),(R u1 Z18 1)⟩,⟨Z884,(R Z4488 u100 100),Z884,Z884⟩,⟨Z1763,Z5111,Z1763,Z1763⟩,⟨(R (R Z2504 u110 110) u128 128),Z5750,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z267,Z3564,Z7825,Z267⟩,⟨Z1076,(R (R Z4783 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1937,Z5273,Z1937,Z1937⟩,⟨Z2665,Z5869,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),Z3799,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,(R (R Z4870 u12 12) u76 76),Z1228,Z1228⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5417,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z2809 126),Z6864,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4024 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1576 u27 27),Z4989,(R Z1576 u27 27),(R Z1576 u27 27)⟩,⟨Z2274,Z5648,Z2274,Z2274⟩,⟨(R Z2929 u128 128),Z7042,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,(R Z7507 u82 82),(R u65 Z34 65)⟩,⟨Z966,Z4595,Z966,Z966⟩,⟨(R Z1813 u100 100),Z5141,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2551 121),Z5778,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z298,Z3615,Z298,Z298⟩,⟨Z1129,(R (R Z4815 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z5340 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2682,Z6719,Z2682,Z2682⟩⟩,⟨⟨(R Z462 u12 12),Z3830,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1288,(R (R Z4893 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2186,Z5537,Z2186,Z2186⟩,⟨Z2848,(R Z6887 u82 82),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z739 71),Z4079,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1595,Z5007,Z1595,Z1595⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5670 u100 100),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u121 Z2963 121),Z7074,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3446,(R Z7551 u82 82),(R Z87 u82 82)⟩,⟨(R u28 Z985 28),(R (R Z4747 u12 12) u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1830,Z5178,Z1830,Z1830⟩,⟨(R Z2612 u82 82),Z5804,(R Z2612 u82 82),(R Z2612 u82 82)⟩⟩,⟨⟨(R u71 Z325 71),Z3661,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z4834 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z5362 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2705,Z6753,Z2705,Z2705⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z3880,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R u91 Z1390 91) u92 92),Z4915,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2220,(R Z5589 u100 100),Z2220,Z2220⟩,⟨Z2865,Z6906,Z2865,Z2865⟩⟩,⟨⟨Z787,(R Z4142 u100 100),Z787,Z787⟩,⟨Z1659,Z5036,Z1659,Z1659⟩,⟨(R Z2427 u45 45),(R Z5697 u100 100),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7125,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3517,Z7672,(R Z188 u76 76)⟩,⟨Z1025,(R (R Z4765 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u109 Z1899 109),(R Z5235 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2645,Z5848,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z341 7),Z3750,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1208,(R (R Z4852 u12 12) u76 76),Z1208,Z1208⟩,⟨Z2058,Z5383,Z2058,Z2058⟩,⟨Z2749,Z6807,Z2749,Z2749⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z3994 u12 12) u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1472 u30 30) u61 61),Z4946,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2241,Z5612,Z2241,Z2241⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6954 u82 82),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4274,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,Z5060,Z1723,Z1723⟩,⟨Z2452,Z5715,Z2452,Z2452⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7203 u82 82),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,Z7483,(R u65 Z22 65)⟩,⟨Z924,(R Z4508 u100 100),Z924,Z924⟩,⟨Z1771,Z5122,Z1771,Z1771⟩,⟨(R u57 Z2509 57),Z5755,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z286,Z3581,Z7829,Z286⟩,⟨Z1088,(R (R Z4788 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1954,Z5292,Z1954,Z1954⟩,⟨Z2669,Z6030,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z415 65),Z3805,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,(R (R Z4874 u12 12) u76 76),Z1232,Z1232⟩,⟨(R u121 Z2123 121),Z5519,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2816 126),Z6869,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4031 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1580 91),(R Z4993 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2291 u76 76),(R Z5657 u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u57 Z2945 57),Z7052,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R Z7514 u82 82),(R u1 Z38 1)⟩,⟨Z973,(R (R Z4733 u12 12) u76 76),Z973,Z973⟩,⟨Z1817,Z5150,Z1817,Z1817⟩,⟨(R (R Z2581 u54 54) u58 58),Z5782,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3632,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R Z4821 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5346,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2686,Z6733,Z2686,Z2686⟩⟩,⟨⟨Z476,Z3840,Z476,Z476⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4897 u12 12) u76 76),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2194,Z5549,Z2194,Z2194⟩,⟨Z2852,Z6892,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z746 71),Z4094,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z5011,Z1606,Z1606⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5675 u100 100),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7083 u82 82),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3471,(R Z7566 u82 82),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,(R (R Z4751 u12 12) u76 76),Z989,Z989⟩,⟨Z1834,Z5182,Z1834,Z1834⟩,⟨Z2623,Z5810,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),Z3670,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z5367,Z2030,Z2030⟩,⟨Z2714,Z6764,Z2714,Z2714⟩⟩,⟨⟨(R u91 Z538 91),Z3884,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u28 Z1405 28),(R Z4925 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2225,(R Z5595 u100 100),Z2225,Z2225⟩,⟨Z2872,Z6924,Z2872,Z2872⟩⟩,⟨⟨Z799,Z4164,Z799,Z799⟩,⟨(R u65 Z1689 65),Z5040,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2431 109),(R Z5701 u100 100),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u121 Z3058 121),Z7153,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3525,Z7708,(R (R Z192 u76 76) u100 100)⟩,⟨Z1046,(R (R Z4770 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u109 Z1905 109),(R Z5247 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2651,Z5852,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z361 71),Z3762,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1213,(R (R Z4856 u12 12) u76 76),Z1213,Z1213⟩,⟨Z2071,Z5397,Z2071,Z2071⟩,⟨Z2758,Z6815,Z2758,Z2758⟩⟩,⟨⟨Z652,(R (R Z3999 u12 12) u76 76),Z652,Z652⟩,⟨Z1490,Z4951,Z1490,Z1490⟩,⟨Z2245,Z5616,Z2245,Z2245⟩,⟨Z2907,Z6980,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z854 65),Z4294,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z5066,Z1735,Z1735⟩,⟨Z2459,Z5723,Z2459,Z2459⟩,⟨(R (R Z3233 u61 61) u64 64),Z7227,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3255,Z7295,(R u1 Z7 1)⟩,⟨Z873,(R Z4423 u100 100),Z873,Z873⟩,⟨Z1756,(R Z5076 u100 100),Z1756,Z1756⟩,⟨(R Z2479 u64 64),Z5736,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3545,Z7798,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R (R Z4775 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1920,(R Z5256 u100 100),Z1920,Z1920⟩,⟨Z2658,Z5858,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z366 71),Z3780,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1221,(R (R Z4862 u12 12) u76 76),Z1221,Z1221⟩,⟨(R Z2079 u100 100),Z5405,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2769 u125 125),Z6831,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4010 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1499 u125 125),(R Z4979 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,Z5624,Z2254,Z2254⟩,⟨Z2916,Z7027,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7494 u82 82),(R u65 Z27 65)⟩,⟨(R Z943 u27 27),Z4562,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1788,(R Z5132 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2538 121),Z5770,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z291,Z3591,Z7845,Z291⟩,⟨Z1106,(R (R Z4794 u12 12) u76 76),Z1106,Z1106⟩,⟨(R Z1971 u110 110),Z5327,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2674,Z6614,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z427 65),Z3823,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4886 u12 12) u76 76),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u46 Z2154 46),(R Z5527 u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2827,Z6878,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4042 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1585 91),(R Z4999 u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u109 Z2334 109),(R Z5662 u100 100),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u121 Z2952 121),Z7061,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R Z7519 u82 82),(R u1 Z45 1)⟩,⟨(R u28 Z978 28),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1823,Z5162,Z1823,Z1823⟩,⟨Z2589,Z5787,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z317 7),Z3645,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z5351,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2693,Z6741,Z2693,Z2693⟩⟩,⟨⟨(R Z489 u76 76),Z3860,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1381 91),(R (R Z4902 u12 12) u76 76),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,Z5575,Z2207,Z2207⟩,⟨Z2857,Z6897,Z2857,Z2857⟩⟩,⟨⟨Z773,Z4112,Z773,Z773⟩,⟨(R (R Z1630 u30 30) u64 64),Z5018,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2407,(R Z5689 u100 100),Z2407,Z2407⟩,⟨(R u57 Z3021 57),(R Z7092 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z7613,Z141⟩,⟨Z1015,(R (R Z4757 u12 12) u76 76),Z1015,Z1015⟩,⟨Z1839,Z5198,Z1839,Z1839⟩,⟨Z2635,Z5841,Z2635,Z2635⟩⟩,⟨⟨Z334,Z3696,Z334,Z334⟩,⟨Z1197,(R (R (R Z4844 u12 12) u76 76) u100 100),Z1197,Z1197⟩,⟨Z2042,Z5373,Z2042,Z2042⟩,⟨Z2719,(R Z6795 u82 82),Z2719,Z2719⟩⟩,⟨⟨Z620,(R (R Z3980 u12 12) u76 76),Z620,Z620⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z4932,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2233,Z5603,Z2233,Z2233⟩,⟨Z2877,Z6934,Z2877,Z2877⟩⟩,⟨⟨(R Z807 u76 76),Z4179,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1700 65),Z5046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u109 Z2438 109),(R Z5706 u100 100),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7163,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u125 125) u128 128),Z7391,(R u1 Z15 1)⟩,⟨Z881,Z4466,Z881,Z881⟩,⟨(R Z1760 u100 100),Z5085,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2498,Z5744,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3550,Z7813,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R (R Z4780 u12 12) u76 76),Z1073,Z1073⟩,⟨(R u46 Z1929 46),Z5265,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2662,Z5864,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z370 71),Z3786,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1225,(R (R Z4866 u12 12) u76 76),Z1225,Z1225⟩,⟨(R u57 Z2086 57),Z5411,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2803 126),Z6858,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z689,(R (R Z4021 u12 12) u76 76),Z689,Z689⟩,⟨Z1563,Z4985,Z1563,Z1563⟩,⟨(R Z2267 u12 12),Z5638,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z2925 u128 128),Z7036,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R Z7504 u82 82),(R u65 Z31 65)⟩,⟨(R u91 Z952 91),Z4582,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1803,(R Z5136 u100 100),Z1803,Z1803⟩,⟨(R u121 Z2547 121),Z5774,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z295,Z3610,Z7851,Z295⟩,⟨(R Z1126 u94 94),(R (R Z4798 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1976 u110 110),Z5334,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2679,Z6715,Z2679,Z2679⟩⟩,⟨⟨Z436,Z3827,Z436,Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4890 u12 12) u76 76),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2177,(R Z5531 u100 100),Z2177,Z2177⟩,⟨Z2836,Z6884,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z725 7),Z4058,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1590 91),Z5003,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z5667 u100 100),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R u121 Z2957 121),(R Z7068 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,(R Z7542 u82 82),(R u65 Z66 65)⟩,⟨Z982,(R (R Z4744 u12 12) u76 76),Z982,Z982⟩,⟨Z1827,Z5175,Z1827,Z1827⟩,⟨(R Z2608 u82 82),Z5800,(R Z2608 u82 82),(R Z2608 u82 82)⟩⟩,⟨⟨(R u71 Z321 71),Z3654,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z4831 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z5358 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2699,Z6747,Z2699,Z2699⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z3866,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1387 91),Z4910,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2214,Z5586,Z2214,Z2214⟩,⟨Z2862,(R Z6903 u82 82),Z2862,Z2862⟩⟩,⟨⟨Z782,Z4136,Z782,Z782⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5023,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2423 u45 45),(R Z5693 u100 100),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u121 Z3045 121),Z7114,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3503,Z7627,(R Z165 u12 12)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z4762 u12 12) u76 76),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1894,Z5207,Z1894,Z1894⟩,⟨Z2642,Z5845,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z338 7),Z3716,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,(R (R (R Z4848 u12 12) u76 76) u100 100),Z1205,Z1205⟩,⟨Z2052,Z5378,Z2052,Z2052⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6803 u82 82),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z3984 u12 12) u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1469 u30 30) u61 61),Z4942,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2238,Z5608,Z2238,Z2238⟩,⟨Z2888,(R Z6951 u82 82),Z2888,Z2888⟩⟩,⟨⟨Z811,Z4214,Z811,Z811⟩,⟨Z1706,Z5054,Z1706,Z1706⟩,⟨(R u109 Z2443 109),Z5712,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨(R Z3121 u92 92),Z7169,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7440,(R u65 Z19 65)⟩,⟨Z885,(R Z4492 u100 100),Z885,Z885⟩,⟨(R Z1764 u100 100),Z5114,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2505 u128 128),Z5751,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z268,Z3566,Z7826,Z268⟩,⟨Z1077,(R (R Z4785 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u46 Z1942 46),Z5275,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2666,Z5871,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z392 1),Z3800,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1229,(R (R Z4871 u12 12) u76 76),Z1229,Z1229⟩,⟨(R u121 Z2117 121),(R Z5509 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2812 126),Z6865,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4026 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1577,Z4990,Z1577,Z1577⟩,⟨Z2280,(R Z5653 u100 100),Z2280,Z2280⟩,⟨(R Z2930 u128 128),Z7046,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3385,(R Z7508 u82 82),Z35⟩,⟨Z970,Z4614,Z970,Z970⟩,⟨(R Z1814 u100 100),Z5142,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2556,Z5779,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z304 7),Z3617,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z4816 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5341,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2683,Z6720,Z2683,Z2683⟩⟩,⟨⟨(R Z466 u12 12),Z3833,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u28 Z1290 28),(R (R Z4894 u12 12) u76 76),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2187 u110 110),Z5538,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2849,Z6888,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z740 71),Z4080,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1597 91),Z5008,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5671 u100 100),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7075,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3449,(R Z7559 u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R (R Z4748 u12 12) u76 76),Z986,Z986⟩,⟨Z1831,Z5179,Z1831,Z1831⟩,⟨Z2613,Z5805,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),Z3663,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z4835 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z5363,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2707,Z6758,Z2707,Z2707⟩⟩,⟨⟨(R Z519 u27 27),Z3881,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u91 Z1391 91) u92 92),Z4919,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2222,(R Z5591 u100 100),Z2222,Z2222⟩,⟨Z2866,(R Z6918 u82 82),Z2866,Z2866⟩⟩,⟨⟨Z788,(R Z4143 u100 100),Z788,Z788⟩,⟨(R u1 Z1663 1),Z5037,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2428 109),(R Z5698 u100 100),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u121 Z3055 121),Z7145,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3519,Z7681,(R (R Z189 u76 76) u100 100)⟩,⟨Z1027,(R (R Z4766 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1900,Z5237,Z1900,Z1900⟩,⟨Z2646,Z5849,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z342 7),Z3754,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1209,(R (R Z4853 u12 12) u76 76),Z1209,Z1209⟩,⟨Z2059,Z5385,Z2059,Z2059⟩,⟨Z2751,Z6810,Z2751,Z2751⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z3996 u12 12) u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1484,Z4947,Z1484,Z1484⟩,⟨Z2242,Z5613,Z2242,Z2242⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6955 u82 82),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4278,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R Z5061 u100 100),Z1724,Z1724⟩,⟨Z2454,Z5716,Z2454,Z2454⟩,⟨Z3211,(R Z7204 u82 82),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,Z7484,(R u65 Z23 65)⟩,⟨(R Z938 u27 27),Z4516,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1773,Z5124,Z1773,Z1773⟩,⟨(R u57 Z2512 57),Z5757,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z287,Z3583,Z7830,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4789 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1956,Z5295,Z1956,Z1956⟩,⟨Z2670,Z6154,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z418 65),Z3806,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1233,(R (R Z4875 u12 12) u76 76),Z1233,Z1233⟩,⟨(R u121 Z2125 121),(R Z5521 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2818 126),Z6874,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4032 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,(R Z4995 u100 100),Z1581,Z1581⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5658 u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u57 Z2946 57),(R Z7054 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R Z7515 u82 82),(R u1 Z39 1)⟩,⟨Z974,(R (R Z4734 u12 12) u76 76),Z974,Z974⟩,⟨Z1819,Z5151,Z1819,Z1819⟩,⟨(R (R Z2582 u54 54) u58 58),Z5783,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),Z3633,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),(R (R Z4822 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z5347,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2688,(R Z6734 u82 82),Z2688,Z2688⟩⟩,⟨⟨Z484,Z3841,Z484,Z484⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R Z4898 u12 12) u76 76),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2196,Z5556,Z2196,Z2196⟩,⟨Z2853,Z6893,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z748 71),Z4096,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u28 Z1611 28),Z5014,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5676 u100 100),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7084 u82 82),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3472,Z7585,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z990 28),(R (R Z4752 u12 12) u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1835,Z5184,Z1835,Z1835⟩,⟨Z2629,Z5814,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z330 71),Z3689,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R (R Z4839 u12 12) u76 76) u100 100),Z1182,Z1182⟩,⟨Z2035,Z5368,Z2035,Z2035⟩,⟨(R Z2715 u100 100),(R Z6779 u82 82),(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z3974 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1407 28),Z4926,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2226,Z5598,Z2226,Z2226⟩,⟨Z2873,Z6925,Z2873,Z2873⟩⟩,⟨⟨Z800,Z4168,Z800,Z800⟩,⟨(R u65 Z1692 65),Z5041,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,(R Z5702 u100 100),Z2432,Z2432⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7155,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3527,Z7714,(R (R Z193 u76 76) u100 100)⟩,⟨Z1049,(R (R Z4771 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u109 Z1908 109),(R Z5248 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2652,Z5854,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1215,(R (R Z4857 u12 12) u76 76),Z1215,Z1215⟩,⟨Z2072,Z5398,Z2072,Z2072⟩,⟨Z2761,Z6816,Z2761,Z2761⟩⟩,⟨⟨Z653,(R (R Z4000 u12 12) u76 76),Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4967 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2247,Z5618,Z2247,Z2247⟩,⟨Z2908,Z6987,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z856 65),Z4301,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z5067,Z1743,Z1743⟩,⟨Z2461,Z5732,Z2461,Z2461⟩,⟨(R (R Z3234 u61 61) u64 64),Z7273,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43090 ok43090)
