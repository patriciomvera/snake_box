import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 109955994976296) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595131529) (lf 828747002958528520) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093896) (lf 8560181054193896308774) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 79791760533807327459983364) (lf 109960491499560) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 15033172012) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 8781316788803793485836) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523817079)) (node (node (lf 11879456909) (lf 119852807454744) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 1026943867054456896) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354475966664) (lf 7305649324896429572116) (lf 136354475966664) (lf 136354475966664)) (lf 3326221)) (node (node (lf 18143888236565) (lf 126450682658844) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 128658162139236) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 828750302701420570) (lf 57731139018789) (lf 57731139018789)) (lf 3506497))) (node (node (node (lf 1597573) (lf 9060024331) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 524328) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 6493992579054663139336) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742821) (lf 8781695110963702595632) (lf 7315742821) (lf 7315742821))) (node (node (lf 1269899) (lf 1138732) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 13422362676) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 7305631306099873546252) (lf 6107603027) (lf 6107603027)) (lf 206716307161204)) (node (node (lf 10403094675) (lf 360472) (lf 10403094675) (lf 10403094675)) (node (lf 2031801) (lf 8634103157169387765832) (lf 2031801) (lf 2031801)) (node (lf 6241869909) (lf 891813891221798932) (lf 6241869909) (lf 6241869909)) (lf 3162395)) (node (node (lf 4228112407) (lf 12214255644) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 747674512212148236) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 936849888300892192) (lf 61029942616135) (lf 61029942616135)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 119855827861528) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 1144030862041055272) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 7305703361494888349704) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 7674737355146901635140) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385055) (lf 1105984) (lf 385055) (lf 385055)) (node (lf 11879694480) (lf 1144037459110920244) (lf 11879694480) (lf 11879694480)) (node (lf 12544308434414017740820) (lf 1044936278015803404) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 14093884496544902529086)) (node (node (lf 83417800140907063963435012) (lf 13690830872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 96114251527134608588390430) (lf 8412724216084984234060) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357382577569822) (lf 8191291198819703324692) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227943)) (node (node (lf 35736342732825) (lf 1008918473160097820) (lf 35736342732825) (lf 35736342732825)) (node (lf 13893181639) (lf 6051162634893771505672) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526599) (lf 8560036937906308562980) (lf 131407143526599) (lf 131407143526599)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 109960491499548) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 426028) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 8781695088973470040072) (lf 7449731143) (lf 7449731143)) (lf 1007667)) (node (node (lf 1695903) (lf 1035953267949748324) (lf 1695903) (lf 1695903)) (node (lf 1387172460461588500) (lf 8412670160794827784246) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005335) (lf 7674539170375017906196) (lf 14967005335) (lf 14967005335)) (lf 3318163)) (node (node (lf 12282224791) (lf 2953117724) (lf 12282224791) (lf 12282224791)) (node (lf 5570617411) (lf 128657088397396) (lf 5570617411) (lf 5570617411)) (node (lf 15101206689) (lf 7674584207470803320854) (lf 15101206689) (lf 15101206689)) (lf 3244337)) (node (node (lf 2617548835) (lf 1026943867054456860) (lf 2617548835) (lf 2617548835)) (node (lf 12101532530700077006856) (lf 8191020976244990836744) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 57731273498665) (lf 8781415882289246978086) (lf 57731273498665) (lf 57731273498665)) (lf 3309929)))) (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 136347495268392) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638012041) (lf 6493974564656153624584) (lf 15638012041) (lf 15638012041)) (node (lf 109412288176133265261609034) (lf 828759099868315690) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 79174032212100) (lf 125353654517800) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 15435874348) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 828744804203675660) (lf 123709085573325) (lf 123709085573325)) (lf 17114800375)) (node (node (lf 14026940553) (lf 139646432673816) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 15301640256) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 828753600833699860) (lf 50033349713947) (lf 50033349713947)) (lf 3260687)) (node (node (lf 10478164982626875818004) (lf 109955995041820) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 97926681115941660810297348) (lf 136354877866086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 7674737332057157451802) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195205))) (node (node (node (lf 1597575) (lf 123154362793995) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 13422362664) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 8560027915313891016712) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 936856486981271620) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 116557561364532) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 1008918473160097844) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 7305658327697637818380) (lf 14295916739) (lf 14295916739)) (lf 16712016057)) (node (node (lf 12013723795) (lf 125351036878872) (lf 12013723795) (lf 12013723795)) (node (lf 12819259563) (lf 9371981927318366765128) (lf 12819259563) (lf 12819259563)) (node (lf 6510321741) (lf 7305766418486741418004) (lf 6510321741) (lf 6510321741)) (lf 3391773)) (node (node (lf 10805829783) (lf 116553870213148) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 101165002874900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 7305766425083811184672) (lf 61029808136231) (lf 61029808136231)) (lf 3490125))) (node (node (node (lf 2483200005) (lf 1105944) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 1117015860944044072) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968260748) (lf 882806691161735176) (lf 114362968260748) (lf 114362968260748)) (lf 140203773452495)) (node (node (lf 1187979) (lf 1008916276754251848) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 15704342580) (lf 3691421747) (lf 3691421747)) (node (lf 14295802005) (lf 6051207677487115059220) (lf 14295802005) (lf 14295802005)) (lf 140203773386943)) (node (node (lf 14228299922) (lf 14227767320) (lf 14228299922) (lf 14228299922)) (node (lf 17114325175) (lf 125358016593996) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 8191048005539336503318) (lf 14967070927) (lf 14967070927)) (lf 3457321)) (node (node (lf 53330676293657) (lf 13690830876) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486430125394151096454) (lf 7305541231908302716936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 828759099465662500) (lf 135805726941351) (lf 135805726941351)) (lf 3277151))) (node (node (node (lf 188423) (lf 123154631229468) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 125351036977196) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 6051198665889813790732) (lf 14966989007) (lf 14966989007)) (lf 2023651)) (node (node (lf 1140957193) (lf 1117019160754192486) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 125356540198966) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716375) (lf 6125039689778361270292) (lf 16577716375) (lf 16577716375)) (lf 3514795)) (node (node (lf 18143619768329) (lf 109955994943516) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 123159932829786) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 7674638250666331865110) (lf 7181475939) (lf 7181475939)) (lf 3424565)) (node (node (lf 11476967587) (lf 1117015860944044060) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 5903633718300100444168) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 855785095410728998) (lf 66527500738633) (lf 66527500738633)) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 116553870114856) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 7305631303900850290696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 1044936280029069354) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 109960827576454) (lf 1105960) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 17046683692) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 8191029985643268849676) (lf 123709085524113) (lf 123709085524113)) (lf 2089207)) (node (node (lf 7674638256168252833928) (lf 116553870016536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076626847213796245654) (lf 17046683712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 8560036929110215540756) (lf 122610245066955) (lf 122610245066955)) (lf 3162391)) (node (node (lf 1302559) (lf 123151745187868) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 139654620758136) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 7305658338692754096160) (lf 125909316706469) (lf 125909316706469)) (lf 3211591))) (node (node (node (lf 1335443) (lf 9060057112) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 1008918473160097832) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 7305658325498614562824) (lf 51132458688525) (lf 51132458688525)) (node (lf 61030076833839) (lf 1044943977549987910) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000834017453136398098442) (lf 425995) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416605737) (lf 1026937269984591924) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 8560054939110678544396) (lf 1728659) (lf 1728659)) (lf 1007707)) (node (node (lf 7748434236364146507923) (lf 128649974513688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465551409306) (lf 139651399532616) (lf 104465551409306) (lf 104465551409306)) (node (lf 6241755165) (lf 8191237155624174780436) (lf 6241755165) (lf 6241755165)) (lf 3178785)) (node (node (lf 12819095707) (lf 524316) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 936836691678330912) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 7453376406470775062560) (lf 128108608643271) (lf 128108608643271)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 139647037456408) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331929636) (lf 15435874344) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465227) (lf 1044936277747367944) (lf 5436465227) (lf 5436465227)) (lf 9372022478413690945710)) (node (node (lf 1695889) (lf 1035944471588290644) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 12214337590) (lf 12282388643) (lf 12282388643)) (node (lf 1728663) (lf 7231799298206673846292) (lf 1728663) (lf 1728663)) (lf 1148553160883421374)) (node (node (lf 30238247673875) (lf 15033171992) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356162593) (lf 9371999943915899535436) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 828750302432985110) (lf 1843297) (lf 1843297)) (lf 3260715)) (node (node (lf 87046201075363972919787536) (lf 1008922871206674460) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 40136939708425) (lf 6124985639985762959368) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 936849888569327652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440993))) (node (node (node (lf 1237127) (lf 1138716) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 954875276826345516) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 828743704692031500) (lf 16040714443) (lf 16040714443)) (lf 1859763)) (node (node (lf 2214731785) (lf 16644104312) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091763) (lf 136351656640566) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745097) (lf 7231844334202947633172) (lf 1745097) (lf 1745097)) (lf 3227913)) (node (node (lf 1261025489527668744) (lf 123151745089564) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15235342531) (lf 139652607492186) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 8191210135125922136086) (lf 15369789635) (lf 15369789635)) (lf 3359031)) (node (node (lf 12013854883) (lf 15435874332) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 828744803935240200) (lf 15638012103) (lf 15638012103)) (node (lf 13282196222757368004680) (lf 936849888703545382) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 954863182198259752) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 8560009900915381501960) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139946) (lf 882806693846089776) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 221195) (lf 109960491499564) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 125351036977204) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 7305604284502109274124) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023607)) (node (node (lf 1812127763) (lf 3490021400) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 119860189937736) (lf 16644513974) (lf 16644513974)) (node (lf 122060489244826) (lf 7453277320681902964756) (lf 122060489244826) (lf 122060489244826)) (lf 3293463)) (node (node (lf 6375612447) (lf 136347495333916) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 747672312786239496) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044961022799544484) (lf 7305703374689027883040) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342663))) (node (node (node (lf 1089541) (lf 109960223064088) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 1144026463994478632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 6494019600652427411464) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538449985582) (lf 999913478834339920) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385041) (lf 12214919222) (lf 385041) (lf 385041)) (node (lf 11215908654132681310224) (lf 1053962166686400564) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995625029) (lf 882806691430170636) (lf 51132995625029) (lf 51132995625029)) (lf 1711434936395595868)) (node (node (lf 46731190542357) (lf 1053952271081603096) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956087) (lf 116561923440716) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451407) (lf 8560181044298291658772) (lf 69825364451407) (lf 69825364451407)) (lf 3326241)) (node (node (lf 14966841503) (lf 1053952271081603100) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 5460866824533992112136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 6494001601647080685604) (lf 131407277777063) (lf 131407277777063)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 9328492572) (lf 11074117765) (lf 11074117765)) (node (lf 25841543503907) (lf 100059182432300) (lf 25841543503907) (lf 25841543503907)) (node (lf 5302214727) (lf 8560172030501967134728) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 1302663) (lf 1035951068658057312) (lf 1302663) (lf 1302663)) (node (lf 29140480991253) (lf 8043699250522946633782) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 8559964871516177481748) (lf 2023623) (lf 2023623)) (lf 3227907)) (node (node (lf 10256632915856673923078) (lf 1117019159478976536) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1597507) (lf 119860995244116) (lf 1597507) (lf 1597507)) (node (lf 1585320401323032608) (lf 7674566193072293806102) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3457325)) (node (node (lf 123156108132496) (lf 14227767324) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874309) (lf 7231790284410349322248) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 8560226089090658467876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845))) (node (node (node (lf 40133852209157) (lf 9328558120) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068532859376786292772) (lf 981901273039798316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 7453151215494289850380) (lf 1712209) (lf 1712209)) (lf 958565)) (node (node (lf 5436088337) (lf 2953019416) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 954875276826345536) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040009) (lf 8560009907512451268628) (lf 2040009) (lf 2040009)) (lf 3178765)) (node (node (lf 10404368998033136959498) (lf 112155286667292) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 128657893703776) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 8191246163922941165590) (lf 15504007331) (lf 15504007331)) (lf 3309887)) (node (node (lf 8338730055520019054755) (lf 17046683676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035269) (lf 7674521149379438624776) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608659657) (lf 7674728331454972461094) (lf 128108608659657) (lf 128108608659657)) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 116553870049320) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638077641) (lf 7305604282303086018568) (lf 15638077641) (lf 15638077641)) (node (lf 136355080077512) (lf 8781541983078813581350) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 79791760605864921497911300) (lf 112159246352424) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 1144037459110920236) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 5903633720499123699724) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147495)) (node (node (lf 14026940557) (lf 125351036682264) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 1053965465221333056) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 7674584206371291693076) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 18143888236557) (lf 360476) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 136354743648356) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 7305631313796454940698) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522881))) (node (node (node (lf 1138823) (lf 100064618266635) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 918844280247222312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 828752500516749320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742797) (lf 1044939579503476798) (lf 7315742797) (lf 7315742797))) (node (node (lf 1400971) (lf 136348770959404) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1144024264971190324) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 7305649320498383061004) (lf 5704933395) (lf 5704933395)) (lf 206716307144808)) (node (node (lf 12013707411) (lf 109955995041816) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 125357748158536) (lf 1564843) (lf 1564843)) (node (lf 6241869901) (lf 909828289731313684) (lf 6241869901) (lf 6241869901)) (lf 3195163)) (node (node (lf 6375596055) (lf 1144014369366392860) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 101164466003980) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 999900283084193824) (lf 61029942616103) (lf 61029942616103)) (lf 3293515))) (node (node (node (lf 1409392645) (lf 123154362794008) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1008926169741606952) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 8560081958509419560968) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994799) (lf 8560226106682844512324) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 647199) (lf 524299) (lf 647199) (lf 647199)) (node (lf 11879694480) (lf 15301640244) (lf 11879694480) (lf 11879694480)) (node (lf 12544308438262509764628) (lf 7305766414088694906892) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 14093884496544902398014)) (node (node (lf 83418980732527781374738436) (lf 981901273039798296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732696719070564040734) (lf 8634085144969901506636) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321435) (lf 8560226080294565445652) (lf 15101321435) (lf 15101321435)) (lf 3260711)) (node (node (lf 53328528777241) (lf 1026932871938015260) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007486189767) (lf 6272523563778688778248) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 7231889378995314442276) (lf 131407143526567) (lf 131407143526567)) (lf 3162463))) (node (node (node (lf 7231862348606289805445) (lf 116557292929052) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 136347495333932) (lf 15772016811) (lf 15772016811)) (node (lf 7449862223) (lf 5534689831825006821388) (lf 7449862223) (lf 7449862223)) (lf 811059)) (node (node (lf 1695919) (lf 1053968765970890854) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 14161600663) (lf 8191048004439824875540) (lf 14161600663) (lf 14161600663)) (lf 3326211)) (node (node (lf 819742003734659206) (lf 3489988636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6644359235) (lf 9371999948313946046548) (lf 6644359235) (lf 6644359235)) (node (lf 123709957996704) (lf 828753600967917590) (lf 123709957996704) (lf 123709957996704)) (lf 3309873)) (node (node (lf 2885984291) (lf 1035951066443415580) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 8559955857719852957704) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 828759099599880230) (lf 66527500755017) (lf 66527500755017)) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 100059182432296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560226109437932765320) (lf 828750301493461000) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 109412288176133265261609002) (lf 7305703380186586021930) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 900799099506311300) (lf 126453166161960) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 15704342572) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 7231799293808627335180) (lf 123709085556937) (lf 123709085556937)) (lf 16712130791)) (node (node (lf 11879587985) (lf 4295295000) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 1144040757645852736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 7305658332095684329492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293455)) (node (node (lf 10478164982626875817996) (lf 112155286732828) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 97926681115943859833552900) (lf 139653412798566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076773038304034852) (lf 7305649331493499338784) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3227973))) (node (node (node (lf 1204363) (lf 9059926040) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1117002666804314152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 8781388844198808289288) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 1044942878038360132) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 125353654517812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189365801) (lf 1035940071326974004) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 7453232280287582666764) (lf 14295916691) (lf 14295916691)) (lf 136905708339384)) (node (node (lf 14161207443) (lf 426008) (lf 14161207443) (lf 14161207443)) (node (lf 12819259547) (lf 128656283091016) (lf 12819259547) (lf 12819259547)) (node (lf 6510321693) (lf 8560145015501272629268) (lf 6510321693) (lf 6510321693)) (lf 3440925)) (node (node (lf 12819112095) (lf 119852807749660) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 936830094205911060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427854647335) (lf 7305793446681575456800) (lf 65427854647335) (lf 65427854647335)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 196619) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 1035953265466703912) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713499443340) (lf 891813890416492552) (lf 112713499443340) (lf 112713499443340)) (lf 1076488969238724782)) (node (node (lf 1187975) (lf 1035937874518523976) (lf 1187975) (lf 1187975)) (node (lf 3557187619) (lf 1144042956669141044) (lf 3557187619) (lf 3557187619)) (node (lf 117112082825364) (lf 6124994653782087483412) (lf 117112082825364) (lf 117112082825364)) (lf 140204243271902)) (node (node (lf 116558232961156) (lf 14630469656) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325167) (lf 126457528238156) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 6051252714582900473878) (lf 17114587355) (lf 17114587355)) (lf 3162411)) (node (node (lf 87045020344130017658339344) (lf 1117004865827602460) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1646665) (lf 5534689829625983565832) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 7305703376888051138596) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 319495) (lf 126453166161948) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 524332) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 6124985642184786214924) (lf 16040730831) (lf 16040730831)) (lf 2023635)) (node (node (lf 2214731789) (lf 15704612970) (lf 2214731789) (lf 2214731789)) (node (lf 65425170161703) (lf 126456051843126) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577519767) (lf 6272613642368306118676) (lf 16577519767) (lf 16577519767)) (lf 3383707)) (node (node (lf 18143619751945) (lf 112155286634524) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 125358956118106) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 936849887629803542) (lf 7181492323) (lf 7181492323)) (lf 3473717)) (node (node (lf 12013838499) (lf 1144037459110920220) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 6051207670890045292552) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 882806693175001126) (lf 66527500738601) (lf 66527500738601)) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 123151745187880) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 7453205256490795139080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 1071957877793341482) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 109960827576452) (lf 327691) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 918834384642424884) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 6125012663782550487052) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114783927)) (node (node (lf 1204243) (lf 123151745089560) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 8265060189303468556360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 828755799856988180) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 2214846491) (lf 125351036878876) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 630578722877046792) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 7674593220167616217120) (lf 128108474179749) (lf 128108474179749)) (lf 3227975))) (node (node (node (lf 1597587) (lf 9328492568) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 1026932871938015272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 7674593206973476683784) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 1071965575314260038) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 79174300680324) (lf 1138740) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416605713) (lf 14227767348) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 7231916387398939181068) (lf 14698569923) (lf 14698569923)) (lf 1007725)) (node (node (lf 1220629) (lf 524312) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8265096220299510841420) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7453376399873705295892) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 14966579355) (lf 139646432968732) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 101166210785318) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643239) (lf 7674737335355692335136) (lf 128108608643239) (lf 128108608643239)) (lf 3293521))) (node (node (node (lf 11074084997) (lf 9060024348) (lf 11074084997) (lf 11074084997)) (node (lf 10920940888539839889416) (lf 15704342568) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436465223) (lf 1071957875511640072) (lf 5436465223) (lf 5436465223)) (lf 1007733)) (node (node (lf 1302667) (lf 14228217940) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (node (lf 1827015) (lf 7305586274501646270484) (lf 1827015) (lf 1827015)) (lf 3162371)) (node (node (lf 30238650343447) (lf 1144037459110920216) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926223028272) (lf 136353133035596) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 7010483406417541988374) (lf 53332689952801) (lf 53332689952801)) (lf 3309867)) (node (node (lf 10805821584) (lf 1026937269984591900) (lf 10805821584) (lf 10805821584)) (node (lf 57729796874311) (lf 6493920521460625080328) (lf 57729796874311) (lf 57729796874311)) (node (lf 8781695141208057757862) (lf 1044936279626416164) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490145))) (node (node (node (lf 1368199) (lf 136348770959388) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 1008918473160097836) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 7010429357724455305228) (lf 14966972615) (lf 14966972615)) (lf 1728691)) (node (node (lf 3288473609) (lf 16644137080) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 139650191573046) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040021) (lf 7305631310497920057364) (lf 2040021) (lf 2040021)) (lf 3260681)) (node (node (lf 1269787) (lf 327708) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 125359358771296) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7305793441184017317910) (lf 15369789603) (lf 15369789603)) (lf 3162431)) (node (node (lf 15235080355) (lf 15704342556) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 7231799291609604079624) (lf 13490512009) (lf 13490512009)) (node (lf 13282128667113555558440) (lf 999900283486847014) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 12214255656) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243971) (lf 8781370829800298774536) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857655943338) (lf 891813893100847152) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 352267) (lf 125353654517804) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 524340) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 6272613637970259607564) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2039929)) (node (node (lf 3422740499) (lf 4295327768) (lf 3422740499) (lf 3422740499)) (node (lf 16644513974) (lf 8634085142770878251080) (lf 16644513974) (lf 16644513974)) (node (lf 122060489179290) (lf 7674638249566820237332) (lf 122060489179290) (lf 122060489179290)) (lf 3326231)) (node (node (lf 2080595991) (lf 139646432870428) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 891787500862357512) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909249589412) (lf 855785095008075808) (lf 125909249589412) (lf 125909249589412)) (lf 3457353))) (node (node (node (lf 872488965) (lf 112159246352408) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 981901273039798312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 828755799051681800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538181550126) (lf 1044949475108126800) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647185) (lf 12214951990) (lf 647185) (lf 647185)) (node (lf 11879694480) (lf 14630469684) (lf 11879694480) (lf 11879694480)) (node (lf 51132995624981) (lf 891813890684928012) (lf 51132995624981) (lf 51132995624981)) (lf 2089087)) (node (node (lf 46732801155093) (lf 13422362648) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956079) (lf 8265123241897275113548) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913153249393756454942) (lf 7674755343157132083220) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195173)) (node (node (lf 8191210140627843104918) (lf 13422362652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736542807803314182) (lf 5534653800828964536328) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805324288199) (lf 828753601907441700) (lf 135805324288199) (lf 135805324288199)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 9060122652) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 4295393324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 7674737322161552801800) (lf 6375989323) (lf 6375989323)) (lf 974899)) (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (node (lf 1387172460461703204) (lf 8265060179407863906358) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1630359) (lf 6272586620770541846548) (lf 1630359) (lf 1630359)) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 1144040757645852696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 123159530176596) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 8191075027137100775446) (lf 15101321425) (lf 15101321425)) (lf 3522861)) (node (node (lf 123156108132496) (lf 1008926169741606940) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120437257) (lf 7305577260705321746440) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 8781695104366632828964) (lf 1908841) (lf 1908841)) (lf 3424613))) (node (node (node (lf 40134926016521) (lf 100059182333963) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532857727317475340) (lf 14227767340) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 7674512144379207122956) (lf 53331750395977) (lf 53331750395977)) (lf 958549)) (node (node (lf 5436219409) (lf 3489890328) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 981901273039798336) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101239497) (lf 6125057704176870785044) (lf 15101239497) (lf 15101239497)) (lf 3195149)) (node (node (lf 14698143899) (lf 116553870049308) (lf 14698143899) (lf 14698143899)) (node (lf 46734143692867) (lf 9371999954911015813216) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442819) (lf 8560181045397803286550) (lf 15772442819) (lf 15772442819)) (lf 3350935)) (node (node (lf 1351717) (lf 3490021416) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 8191029983444245594120) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 8191237165519779430438) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 128649974349864) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399305) (lf 6051252706886319079432) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 8781559997477323096102) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605869319544422404) (lf 116557292929064) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228259887) (lf 15301640236) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 6124994649384040972300) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8121147447)) (node (node (lf 10805715081) (lf 128649974218776) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 15033172032) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398212635) (lf 8191093040436098662420) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 15944730714125) (lf 100059182432284) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 139653278580836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 828753601236353050) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567))) (node (node (node (lf 1204359) (lf 109960223064075) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 954873077803057192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058123378647646346) (lf 7305649318299359805448) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742765) (lf 891820490707484740) (lf 7315742765) (lf 7315742765))) (node (node (lf 1663115) (lf 109960223064116) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 954875276826345524) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 8560027917512914272268) (lf 1745107) (lf 1745107)) (lf 16712130793)) (node (node (lf 14161191059) (lf 116553870114840) (lf 14161191059) (lf 14161191059)) (node (lf 1564827) (lf 9150611991234194735176) (lf 1564827) (lf 1564827)) (node (lf 6241869853) (lf 936849887495585812) (lf 6241869853) (lf 6241869853)) (lf 3244315)) (node (node (lf 6375858207) (lf 109955995140124) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 936825696159399948) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 1044936279357980704) (lf 57731273252903) (lf 57731273252903)) (lf 3342667))) (node (node (node (lf 2483134469) (lf 125353386082328) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 1144034160575987752) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362968260804) (lf 8781442887394336833544) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203773485263) (lf 8781560015069509140550) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 647215) (lf 918844284475113544) (lf 647215) (lf 647215)) (node (lf 1450128) (lf 1117018059967332404) (lf 1450128) (lf 1450128)) (node (lf 14295916741) (lf 7674737324360576057356) (lf 14295916741) (lf 14295916741)) (lf 140204310388959)) (node (node (lf 10000416900) (lf 1026937269984591896) (lf 10000416900) (lf 10000416900)) (node (lf 12819292335) (lf 123158993305676) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 8560289130689348747284) (lf 140202833862875) (lf 140202833862875)) (lf 3309863)) (node (node (lf 35736342732817) (lf 1035940071326973980) (lf 35736342732817) (lf 35736342732817)) (node (lf 15503794375) (lf 6493884492663606050824) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 7305676355290286866468) (lf 127008828350631) (lf 127008828350631)) (lf 3211615))) (node (node (node (lf 1105927) (lf 116557561364508) (lf 1105927) (lf 1105927)) (node (lf 15771984035) (lf 1026920777309929516) (lf 15771984035) (lf 15771984035)) (node (lf 14027448523) (lf 5682263784414951669772) (lf 14027448523) (lf 14027448523)) (lf 679987)) (node (node (lf 7600842271574581133446) (lf 15435874315) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307680295) (lf 9371900852629469298742) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577716423) (lf 8559982885914686996500) (lf 16577716423) (lf 16577716423)) (lf 3350935)) (node (node (lf 18143619768341) (lf 100059182333980) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 136353669906516) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 7674593214670058078230) (lf 1859683) (lf 1859683)) (lf 3326257)) (node (node (lf 2886000675) (lf 1053965465221333020) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 8781316786604770230280) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 7305703377987562766374) (lf 66527500754985) (lf 66527500754985)) (lf 3359083)))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 11074289796) (lf 4295393320) (lf 11074289796) (lf 11074289796)) (node (lf 1663051) (lf 7010483398720960593928) (lf 1663051) (lf 1663051)) (node (lf 109412288167125515646877738) (lf 8560081977201117233194) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 900799099506311300) (lf 128652189450280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 1144042956669141036) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 7453160222693544607756) (lf 114912724066449) (lf 114912724066449)) (lf 16712130743)) (node (node (lf 14027071633) (lf 109955994943512) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 15704342592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584816600607743361050) (lf 7674593213570546450452) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326223)) (node (node (lf 10478164980977407000588) (lf 116553870114844) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943860034904068) (lf 136355146301546) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474425541) (lf 828753601639006240) (lf 128108474425541) (lf 128108474425541)) (lf 3342661))) (node (node (node (lf 1335435) (lf 9328361496) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 1144024264971190312) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921869) (lf 6494001586253917896712) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1071964475802632260) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 126452897726516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 13690830900) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794259) (lf 828755799320117260) (lf 1794259) (lf 1794259)) (lf 1040507)) (node (node (lf 12013756563) (lf 12214255640) (lf 12013756563) (lf 12013756563)) (node (lf 12819194011) (lf 9150639012831959007304) (lf 12819194011) (lf 12819194011)) (node (lf 6241820749) (lf 7305793440084505690132) (lf 6241820749) (lf 6241820749)) (lf 3490077)) (node (node (lf 14966595743) (lf 125351036977180) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 936830094608564244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 7674728328156437577760) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 1138712) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 15301640232) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362968211596) (lf 936849886690279432) (lf 114362968211596) (lf 114362968211596)) (lf 1144045712696787118)) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 16643981364) (lf 3557187603) (lf 3557187603)) (node (lf 1827027) (lf 6493929535256949604372) (lf 1827027) (lf 1827027)) (lf 140204243271870)) (node (node (lf 14228299908) (lf 1026943867054456856) (lf 14228299908) (lf 14228299908)) (node (lf 17114325151) (lf 9371981929517390020684) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 6125039690877872898070) (lf 17114587343) (lf 17114587343)) (lf 3195179)) (node (node (lf 87046200935750735069642768) (lf 1144026463994478620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453701) (lf 5682263782215928414216) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 8560081973902582349860) (lf 135805189808295) (lf 135805189808295)) (lf 3342687))) (node (node (node (lf 581639) (lf 1105948) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 918844280247222316) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 6272559594774731063308) (lf 13893198023) (lf 13893198023)) (lf 2023603)) (node (node (lf 3288473613) (lf 1117021359777448042) (lf 3288473613) (lf 3288473613)) (node (lf 65424633159703) (lf 9371981917422762115126) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568218308758) (lf 6493974571253223391252) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178761)) (node (node (lf 1261025489527685140) (lf 116553870016540) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 13624729795) (lf 128657491050586) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 999900282413105174) (lf 15504023779) (lf 15504023779)) (lf 3506485)) (node (node (lf 15235063971) (lf 15301640220) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 6124994647185017716744) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731139051561) (lf 891813892429758502) (lf 57731139051561) (lf 57731139051561)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 426024) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 7674566185375712411656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 7674737340853250474026) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1138699) (lf 1138728) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 1026920777309929524) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 6272586616372495335436) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2023655)) (node (node (lf 1543675923) (lf 125351036780568) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8412634141893413404744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 828759098391920660) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 2214846487) (lf 126450682724380) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 666607519493423112) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558718603460) (lf 7305676353091263610912) (lf 127558718603460) (lf 127558718603460)) (lf 3260743))) (node (node (node (lf 1597603) (lf 9060122648) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 13690830888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140421) (lf 8560036922513145774088) (lf 51132727140421) (lf 51132727140421)) (node (lf 13503584176538450182190) (lf 936859785516154954) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 918813498284261508) (lf 136348770959412) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91880723694654925561987088) (lf 1144030862041055284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 7305703363693911605260) (lf 14698569875) (lf 14698569875)) (lf 1007709)) (node (node (lf 29139004465171) (lf 139646432968728) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356211759) (lf 8412670172889455689804) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701915) (lf 7674737328758622568468) (lf 69825498701915) (lf 69825498701915)) (lf 3244321)) (node (node (lf 12819095703) (lf 918844280247222300) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 101166210834470) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726957799) (lf 8560181050895361425440) (lf 135805726957799) (lf 135805726957799)) (lf 3342673))) (node (node (node (lf 13221568645) (lf 9328459804) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331913224) (lf 16643981352) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6376005711) (lf 7305766411889671651336) (lf 6376005711) (lf 6376005711)) (lf 1007735)) (node (node (lf 1433739) (lf 14630871130) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 9371846809433940754486) (lf 1466531) (lf 1466531)) (node (lf 2023647) (lf 7674521155976508391444) (lf 2023647) (lf 2023647)) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 15301640216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223028256) (lf 139651667968076) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457348688) (lf 7231844335302459260950) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391789)) (node (node (lf 123156108132496) (lf 1035944469373550620) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120453641) (lf 828743704423596040) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076843046387410583718) (lf 7674728330355460833316) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795))) (node (node (node (lf 1630343) (lf 9328492584) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 13690830892) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 7231790286609372577804) (lf 16040714439) (lf 16040714439)) (lf 135255098540210)) (node (node (lf 5435957257) (lf 17046790270) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 1053952271081603136) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843401) (lf 7674566191972782178324) (lf 1843401) (lf 1843401)) (lf 3293449)) (node (node (lf 10404098780955983101962) (lf 3490021404) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235375299) (lf 126458870415456) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 7674728322658879438870) (lf 15772475619) (lf 15772475619)) (lf 3244351)) (node (node (lf 12013887651) (lf 1144042956669141020) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147913) (lf 7305586267904576503816) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757367775272) (lf 1044936279760633894) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 123151745286184) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314784459) (lf 6125057697579801018376) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207784521898) (lf 1044936280431722544) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 614411) (lf 126453166161964) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 139646432968756) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 828750301761896460) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1693419988264583272)) (node (node (lf 5570224147) (lf 112155286667288) (lf 5570224147) (lf 5570224147)) (node (lf 16644513974) (lf 123158724870216) (lf 16644513974) (lf 16644513974)) (node (lf 120410617757850) (lf 8560081965106489327636) (lf 120410617757850) (lf 120410617757850)) (lf 3408153)) (node (node (lf 4228112411) (lf 918834384642424860) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 666609718516678668) (lf 125907571875973) (lf 125907571875973)) (node (lf 127558718357668) (lf 882806692772347936) (lf 127558718357668) (lf 127558718357668)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 116557292929048) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 14227767336) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 7305676339897124077576) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361574202983892762670) (lf 1071984267011932264) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385035) (lf 1116992772475125814) (lf 385035) (lf 385035)) (node (lf 1450158) (lf 1144034160575987764) (lf 1450158) (lf 1450158)) (node (lf 12544308438262509879364) (lf 909828289194442764) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 69826438225983)) (node (node (lf 29139004465157) (lf 1117002666804314136) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823350956063) (lf 8634058123372137234508) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664121374) (lf 8191264177221939052564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162407)) (node (node (lf 1318945) (lf 954875276826345500) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347334) (lf 5682227753418909384712) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805324288167) (lf 7305658340891777351716) (lf 135805324288167) (lf 135805324288167)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 9328558108) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 112155286732844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 8781541966586139164680) (lf 7449731147) (lf 7449731147)) (lf 1007715)) (node (node (lf 1695879) (lf 15033171979) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703188) (lf 112162400469046) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023575) (lf 828747003763834900) (lf 2023575) (lf 2023575)) (lf 3260675)) (node (node (lf 100615985488019) (lf 15704342552) (lf 100615985488019) (lf 100615985488019)) (node (lf 5033730115) (lf 125358553464916) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 8560009908611962896406) (lf 15101321377) (lf 15101321377)) (lf 3178801)) (node (node (lf 15033704592) (lf 1053962166686400540) (lf 15033704592) (lf 15033704592)) (node (lf 57729259970569) (lf 7453151213295266594824) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 828755801064947750) (lf 66527500755045) (lf 66527500755045)) (lf 3457381))) (node (node (node (lf 40134926082057) (lf 109960223064104) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786243596) (lf 14630469676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750363153) (lf 8191020978444014092300) (lf 53331750363153) (lf 53331750363153)) (lf 958517)) (node (node (lf 9731940489) (lf 109955994845208) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 14227767360) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950549) (lf 6493992585651732906004) (lf 16711950549) (lf 16711950549)) (lf 3244301)) (node (node (lf 14698111123) (lf 119852807585820) (lf 14698111123) (lf 14698111123)) (node (lf 55530505150531) (lf 136354475212896) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 8560226081394077073430) (lf 15772442787) (lf 15772442787)) (lf 3408193)) (node (node (lf 29140078338083) (lf 100059182366760) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638012101) (lf 8559964864919107715080) (lf 15638012101) (lf 15638012101)) (node (lf 136355080093924) (lf 7453376409769309945894) (lf 136355080093924) (lf 136355080093924)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 360488) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035209) (lf 6125039683181291503624) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076604459) (lf 8560226090190170095654) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 79791760605869320014209030) (lf 123154362794024) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449485359) (lf 1117018059967332396) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 6493929530858903093260) (lf 114912858317001) (lf 114912858317001)) (lf 8523800631)) (node (node (lf 11879456905) (lf 229400) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 1144037459110920256) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 6494001592850987663380) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 18143888187405) (lf 4295393308) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 128658296356966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678058756990325784612) (lf 1044936278955327514) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178821))) (node (node (node (lf 1335431) (lf 112159246352395) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1053952271081603112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 7674584199774221926408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693645) (lf 909834889216999492) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 116557292929076) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 981896874993221684) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 828753600296828940) (lf 14698586323) (lf 14698586323)) (lf 16712130745)) (node (node (lf 10403111059) (lf 123151745187864) (lf 10403111059) (lf 10403111059)) (node (lf 1400987) (lf 126457259802696) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1044936278552674324) (lf 6510321749) (lf 6510321749)) (lf 3277083)) (node (node (lf 10805829787) (lf 112155286831132) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 720657312494387220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 56631493189671) (lf 1071957877122252832) (lf 56631493189671) (lf 56631493189671)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 126452897726488) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 15033172008) (lf 57727112241161) (lf 57727112241161)) (node (lf 936861435992506508) (lf 855785093397463048) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485231) (lf 8560226107782356140102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81605370723245044590002182) (lf 954873081225707592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 15435874356) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 5903633724897170210836) (lf 14295916693) (lf 14295916693)) (lf 140204310388927)) (node (node (lf 116558232961156) (lf 1053958868151468056) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292319) (lf 9371954907919625748556) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 5903651740395191353366) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 53330676293661) (lf 1053954470104891420) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503777987) (lf 828739306377019400) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941383) (lf 8560054952304818077732) (lf 135805726941383) (lf 135805726941383)) (lf 3244383))) (node (node (node (lf 73735) (lf 123154362794012) (lf 73735) (lf 73735)) (node (lf 1053937981793255562) (lf 12214255660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448519) (lf 5903624713299868942348) (lf 14027448519) (lf 14027448519)) (lf 111830139851395718072385586)) (node (node (lf 1187857) (lf 15436177510) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 119858981978166) (lf 30239992635415) (lf 30239992635415)) (node (lf 14966907031) (lf 6051252713483388846100) (lf 14966907031) (lf 14966907031)) (lf 3449251)) (node (node (lf 13745439023113) (lf 4295295004) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 139652204838996) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7231916392896497319958) (lf 6913040483) (lf 6913040483)) (lf 3391797)) (node (node (lf 11208532131) (lf 15033171996) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 5682272789415183171592) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273269289) (lf 8560081975002093977638) (lf 57731273269289) (lf 57731273269289)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 15302172834) (lf 112155286732840) (lf 15302172834) (lf 15302172834)) (node (lf 58829979623499) (lf 7231844327605877866504) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 891813892698193962) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 109960357789828) (lf 327687) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 16643981356) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 7674521151578461880332) (lf 123709085556881) (lf 123709085556881)) (lf 17114783975)) (node (node (lf 14027202705) (lf 112155286634520) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 16643981376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 8191102047635353419796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195157)) (node (node (lf 10478164982626875768844) (lf 119852807651356) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125907571876035) (lf 139653681234026) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425509) (lf 7231871362397781671968) (lf 128108474425509) (lf 128108474425509)) (lf 3162439))) (node (node (node (lf 1597579) (lf 9060024344) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 954875276826345512) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 828753600028393480) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 936857586492899398) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 126453166161972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 1117004865827602484) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728707) (lf 7305676342096147333132) (lf 1728707) (lf 1728707)) (lf 1007723)) (node (node (lf 14161240211) (lf 125351036977176) (lf 14161240211) (lf 14161240211)) (node (lf 12013887643) (lf 136352864600136) (lf 12013887643) (lf 12013887643)) (node (lf 6241820701) (lf 7674728321559367811092) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 10671579287) (lf 128649974513692) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 101165808181280) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777123) (lf 8191237162221244547104) (lf 131407277777123) (lf 131407277777123)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 136348502523928) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 1117018059967332392) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 999900281473581064) (lf 1695823) (lf 1695823)) (lf 1144045712428351662)) (node (node (lf 1433745) (lf 1117002667811340360) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 17046683700) (lf 1499315) (lf 1499315)) (node (lf 1728711) (lf 828744804740546580) (lf 1728711) (lf 1728711)) (lf 140204243140798)) (node (node (lf 1237015) (lf 1053965465221333016) (lf 1237015) (lf 1237015)) (node (lf 1144019320927797406) (lf 128656551526476) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918371161129118) (lf 6493974572352735019030) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244331)) (node (node (lf 87046201075363972919820304) (lf 981901273039798300) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729259987013) (lf 5903624711100845686792) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 8781442902787499622436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408225))) (node (node (node (lf 1122439) (lf 229387) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 13422362668) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 6493920523659648335884) (lf 14966972619) (lf 14966972619)) (lf 1859795)) (node (node (lf 5435957261) (lf 1144042957541720170) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 128655075131446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 828750302298767380) (lf 1843413) (lf 1843413)) (lf 3211529)) (node (node (lf 1261025489527685128) (lf 119852807553052) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 14161600707) (lf 136354072559706) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 1044936278686892054) (lf 15772459235) (lf 15772459235)) (lf 3522869)) (node (node (lf 11476983971) (lf 1053968763756265500) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 6493929528659879837704) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 909828290939273254) (lf 66527500509225) (lf 66527500509225)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15302172804) (lf 136347495333928) (lf 15302172804) (lf 15302172804)) (node (lf 120410416455883) (lf 8191075019440519381000) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139978) (lf 8781541985277836836906) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 106507) (lf 136348502523944) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 12214255668) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 828747003226963980) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577781943)) (node (node (lf 1812111379) (lf 327704) (lf 1812111379) (lf 1812111379)) (node (lf 1515702) (lf 116561655005256) (lf 1515702) (lf 1515702)) (node (lf 122060489244874) (lf 7305703368091958116372) (lf 122060489244874) (lf 122060489244874)) (lf 3277079)) (node (node (lf 4228128799) (lf 426012) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 666607519896076296) (lf 117111747322053) (lf 117111747322053)) (node (lf 127558718603428) (lf 7231916398394055458848) (lf 127558718603428) (lf 127558718603428)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 9328558104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1117004865827602472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 8781397851398063046664) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503516619794991923246) (lf 1044946176573243466) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 900819990092513334) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 1008926169741606964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 8560081960708442816524) (lf 1744981) (lf 1744981)) (lf 893021)) (node (node (lf 29139004497941) (lf 1008916274136809496) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356211743) (lf 8486457149184428113996) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701855) (lf 8191246162823429537812) (lf 69825498701855) (lf 69825498701855)) (lf 3277089)) (node (node (lf 14966579351) (lf 1008916274136809500) (lf 14966579351) (lf 14966579351)) (node (lf 12027628456416746422278) (lf 114361558327376) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407277777095) (lf 8560226086891635212320) (lf 131407277777095) (lf 131407277777095)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 9060057116) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 17046683688) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 7674728314962298044424) (lf 7449747535) (lf 7449747535)) (lf 974947)) (node (node (lf 1695883) (lf 1117012563684425818) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 7822338321638029361206) (lf 1466515) (lf 1466515)) (node (lf 1826967) (lf 8191029990041315360788) (lf 1826967) (lf 1826967)) (lf 3195139)) (node (node (lf 10256524826167014998022) (lf 15435874328) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926222913568) (lf 8634058127770183745620) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457348640) (lf 7305631311597431685142) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440941)) (node (node (lf 15033704606) (lf 1053958868151468060) (lf 15033704606) (lf 15033704606)) (node (lf 57729259986953) (lf 7010429355525432049672) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 7674737337554715590692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375461))) (node (node (node (lf 1122313) (lf 9060122664) (lf 1122313) (lf 1122313)) (node (lf 11068262641749675245580) (lf 1144026463994478636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 7305577262904345001996) (lf 16040845519) (lf 16040845519)) (lf 991349)) (node (node (lf 3288604689) (lf 2684583960) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 13422362688) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040033) (lf 8191075026037589147668) (lf 2040033) (lf 2040033)) (lf 3326217)) (node (node (lf 85232590831888008332066826) (lf 109955994976284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 9371981940512506298464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 7674737329858134196246) (lf 15504007363) (lf 15504007363)) (lf 3277119)) (node (node (lf 15235113123) (lf 16643981340) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 7453160220494521352200) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 1071957877524906022) (lf 136904835916005) (lf 136904835916005)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 9059893259) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 125351036977192) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314768067) (lf 6272631650169745866760) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 8191237171017337569328) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155211) (lf 360459) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 918844280247222324) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 7231844329804901122060) (lf 1728595) (lf 1728595)) (lf 1693419988264583272)) (node (node (lf 10134659219) (lf 116553870049304) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 8486529204579442917448) (lf 16644513974) (lf 16644513974)) (node (lf 6510321755) (lf 882806691967041556) (lf 6510321755) (lf 6510321755)) (lf 3490073)) (node (node (lf 6375596059) (lf 1008906378532012060) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 666609718919331852) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 891813892027105312) (lf 1892455) (lf 1892455)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 116557561364504) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1117009263874179112) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 828759097586614280) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485287) (lf 8191237178713918963774) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 385031) (lf 109960223064128) (lf 385031) (lf 385031)) (node (lf 11879694480) (lf 15033172020) (lf 11879694480) (lf 11879694480)) (node (lf 12544308438262509879316) (lf 936849886958714892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 14093884496544902529118)) (node (node (lf 46732801187861) (lf 1144024264971190296) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732417495893667069982) (lf 119860458373196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913288357932668928030) (lf 8560199058696801173524) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211559)) (node (node (lf 35736342749213) (lf 981896874993221660) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736546106338197510) (lf 5903588682303826657288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608413863) (lf 7674593222366639472676) (lf 128108608413863) (lf 128108608413863)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 9328656412) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783114616842) (lf 116553870114860) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989319) (lf 8560226073697495678984) (lf 6375989319) (lf 6375989319)) (lf 1007699)) (node (node (lf 1433759) (lf 1117015861950873696) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 8043735279319965663286) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005383) (lf 7305604288900155785236) (lf 14967005383) (lf 14967005383)) (lf 3293443)) (node (node (lf 12282159251) (lf 16643981336) (lf 12282159251) (lf 12282159251)) (node (lf 5033746499) (lf 126458065109076) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 6125057705276382412822) (lf 123710025113761) (lf 123710025113761)) (lf 3211569)) (node (node (lf 1335331) (lf 14630469660) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 7674512142180183867400) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 7305676356389798494246) (lf 57731273498697) (lf 57731273498697)) (lf 3457383))) (node (node (node (lf 79790579942186610048679940) (lf 109955994943499) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 1144034160575987756) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 8559955859918876213260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023543)) (node (node (lf 10805715085) (lf 116553869918232) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841255) (lf 14630469696) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950537) (lf 828752501322055700) (lf 16711950537) (lf 16711950537)) (lf 3260685)) (node (node (lf 981871590588432522) (lf 123151745122332) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 126459138850916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 6272613645666841002010) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 55528894275619) (lf 4295327784) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495625) (lf 5903651732698609958920) (lf 13490495625) (lf 13490495625)) (node (lf 128108541542600) (lf 7674737338654227218470) (lf 128108541542600) (lf 128108541542600)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p32606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e443cfc8090f3d3e96051829501c91c0e03380c70e06201c3768083000e085a7d1c5a91ee51e4e06387030e0e201c3fb86ed0f26020400483b6884f0294213478f8f1e201c3d584849f4301cc14b80e49f3f0f6c23f4f9b833a02647cd4f9d88ee0a94326474585d21d127cdc1191f330ba47864f97885212027c3cf87084d3e5601d80ae9f27154429f470b818e1c2c3e587ef0c753dd607984591ee93e3e228806706be3e3a7c8c0671f1f0f541dc4f8d81e6117c2d28f749f073e0c0634f8b8f5612027c4c06707aa0ef27c3c02901c93e16150864c9f071c1c37880829edb03840668f6c9f03158424d470d8e1a031a7bfc6bd0a81055e033816902ad3df630384149ef70b8c1194f798aa639a27bbc6f10f5d3dd612783d70db7019c36d4f738dca0ef27b8c703018d085e10b82249edf1aa418d4f6d8ac20fac24d4f6b80ce08fc01f807e9ed31bc43b04f6782d203c412182830e893d96033804107ba02027b1c35105713b9e2a984848e8b019c78c87cb0e8a088c00880071dcd3c6603386f50e323c62788cf1104513d86033816902b11dde3f687769ddf031c77781d09ebf03347aec0df05853d6e78a87249de7005c0638ef30dad1d4e3e587528f171fdc3c547998ef61e62793cf27018d3d6602c8f5783d20832382c705018d39a606384851cd21c0a7aac9d706ad3c0e0f38f029e7f017479f4f538de21bf276ac0731da9096e04d825a9e8f19dc7a34f5185620d5a3a8c7ed0ea13d3e08082be9e9b1ed43bd870093af1ff43bf46e18dc21ed24a3c947026e04ec4eb4947928e04fc4824f4b852e08ca34fc69f1e931ae43fd880f10191d263f987488dd31ba43de4ed5852e3b527a3c6810d3d1f0640787c08ffb1ffc3fe4e9f8e16031a3dbc80f0f6d1d2e3a58e9f05693d162ee8e5a9db303fc76c4f4388d619327a0c46b01c91cf607e873c9e7f079c1064f3d81a2193279dc071036a0be40b1474d818e3bcc3a64f39900e1d2a754c0531d513cde0f285a904551d063fb87409e6b1cd4378c7f70de13cb603582431e593cce03481569e1b01a47864f31821a3cbe2b081da8ebf1d343af82b69e5b00f403f46fb90121bea795cedd056d397633386b91cba1fd2375c6770dd63b2a794c8090e993c4678887409e3b01ac78e4f278e06201c37c4f0b81da09bc15b473d813e013c05946e58f321b8606386e50e191b5639e87450daa1b8437687971e153c9638380c68db7031c38187070daa1b6c37687931e173c2c0414f2386b6031c1dc87071e431fdc3c94f1f8e8a1f2c3cb4f1d83ca089278dc35f077d3c6603f800502a939de0298e768ebf20243af4f17814a11940724f139e26031a787cf0f018d3c563fb87149e271c54788c7f70e0d3c3e3848e9502a93c3606387070db61c540ad47638dc21d8a785c00907713b6604f8ed88e23201c3884f09840a2982776c0691dd93c1e034803f01e205a4782c07f1db7031c76d86ec9e070a8c780c07305ee08ca77fc7ed0e4d3b8e771873c9dfb066c0aa4efb85460c4277cc8070e791c8e40487229def201c3c74ef5818e1c1c36d8793076d3bce40487049de31cc40e64eef9db61cc2776c1191dd7031c38386db0e2a055a774c11f02c51c5e38b87ed0e853b9e0aa807f1dcb1c44771c8070dd91c3e404870e90b3060c42c4e89814a3a22770c6e10e89085e3a280c70dc21c2a107c20f003e085a76fc1e504453b76063875d1db7201c3814ed980ae02ca76bc07305463b560f38232811f01bc0474ed38992052a768c6810d82394434e4e61804200d4106481980aa3982375c8190dd6202e40586b8811304140444ecf83e207cc33a46e98dd2200a766c52b0386155a765c6810ed13b263fd8767901e1d9a763c1ed006d1b0e34386c29d8b07241aa477190361dc2761c7b7101e1f3a760c1c706a91da635686c28dcf1da41aa86e70efd3a2e16e86b91d161da2350c6770d411ee63ff87b89d7f1a24366471f8dd21c7a75ec7ff0ed13aee0fb82a104cd3ae614e82669d6f0e7c2224eb5883a1112759c555093b1ff43ff87d08927124c068849c9d63007401983a89d5f028c0f4829f04cd3ab627384df02613aae037810701113aa60378409011d3a9e09181449ccf0db47334ea5814a11b41b684269d470adc750c73d1d3f201c3ae4773900e1dca74ec0d101c2075274dc0750d2a0f2274cc06f020a022a74bc7951d2b1fb438b4e9387923a462d885bb0ce93a3e06b80dd006d3a3635c87db1d171ffc40841ed83d607b433a4e8988de109a743c6a90a013a16037810d080a022a741c47701c93a0622884829cff04140d481d49cfb041473dc06f011139e6082806f07fe022a3e1c8070f85077606580d903b1075e0ee80cd03ad39de0378407011939d62af8e7388d2126a738c06f020e0232737c06f08020232736c10b058539ae23f878f1cd3201c3d54e67814a11b42104e5f814a0d9c72f4e6588ce01d41f183650791398e037846707de0f22730c06f02120fec0454e5f887a11942104e5d9036202a72dc6770d3e161472cc7fb0fb3203c3ec427984f2395e35c87590fe6204a29cc6b10a72143c22e86be9cab172c7244e538cee1a0435685d50bb2176c316869f0d8239463fc8e4f90362062726c6770bde1a8a725c6770d0a1a82255c4a9095600da724c1ef053a08ea34ec6770d39) (ReplayFast.packedGroup 6 0x1e641db474d81360a2c3a64ee39dc60892835c561092541a614c905aa0cf119c1e4506589920eb2831c11702e940ae0f08f6b1dc6088a113d02b044d41861f9808ca0bf041c82ec4090121416e08782c2a0b30f9c1e4505788aa1f5282ac071036a0392829c7ef00620512828c6910a8e1b3a827c03b07b610e4040904d9ea602b2825cf3b2093007473d4ef18e223bc2823c56f0b29411628f86e28e1301c43845043853239b2820c50302f140fe2af81d8a07b0a640dc8fba9d0706e4741503b8c9e19342ba861ca0730d6c1db4fe3836a01c47f15037839a02b437d8732a06b3efc1d65033844a00541dc501388ee404a818c307060219d2817c2830b4618da741c2a71d0540b62b7861ca0573c7c1de4f359e6a0732809c6c9202540a621c80aca04f0ffc04744018802023a812cf331d2a1b72811c6a90c0540862cf86009fdb3fb4376501f86ca0ea280ec7d50e1a1bb43cc8083203700241db4ea38506168c7518224a0331d1c3cc83baa02f1f5477850158faa3e2a809c2a70c9d40462ad849aa01f1f2c31c500d804e0832393c1750e4e0982805cee31dbd40263788082a00f014c73d500585c60c5a801c5a520030d6c1dc4fff836a3ba27fec19b02323cca7fdc2a708ea03927fcc3ef0a113fde1b283e707593fd63d5847e9fe71b24153834e9fe3164c1d64fef8e463f8277ec7111df93fb638881568e97026c13481e30e953fae37e8fe99e2a3cca3afc28103c61d7c12e4fe78d721e0c1aa4fbf86d60da433a4fbd833e1f527dbc07f1dca3bf27dac6910a8e1b2a7d7c0511cf53ea640887d30aa91ea63d488109f3f1d0c74a815a9f3705a477e4f958d5218027c8c69906193e3678a815a86271cfc794826086170c2c33683129eff08a47becf1f07713dd608c815a8e0f01cc383474b85021d2a7b8c0971f6d085e03582169e2301ac7884e9380ea3a4a7b3c0fb1f693d8e04e8f749e6f0a0c7c64f1b88b23eba36ac06d0da93c1e0ca8f069dcf03d47cf4ed188aa3b9a40dc2851ec5205e04e8f7c902b02747d4481388c63dfa407c28f1f3520360368f369013116c78d46eb8d5a1baa403c0751f7d1ffe03a8fbc82af06540ab47f7832a3d9a3f9c4531f211fc604b8f948fdf017410647ed8d5a3b42361c6ad0d85020e033808280ff019c03f408580ce0212040c0670101021e03380868c1b1abc306460b8d5e182a304c6af0c11143e358850e8a171ac428545878cf2161a2c4c6790b1105d604c8174844701ac11140af812e02ba12ec09b04b905de04c817682f302640bc43bb80da0eea1dcc06d077102ae04b80aa8827027420943b780da0eda1dfc06d077d0ef603683bc844f01ac113422b80d608aa112c06b044908a6035822882b701a40ad415980d205620aac06902a9104604e8410815b025c05640b1812e02c216fc67d05bd0b7633e82dc85c319f417044c18cf61302261c67b098512fe33d84be85b719f416d42618136098220ac09d08291afe35686be8a1b1ac428646a38cee1a8a25ec67b09791b0635686c084bf026c12f458b8cf2162a2c1c6790b05161633c85848fb71ffc3ed47e9901e20323aac80f0ea91ca640787288db31fdc36c47d5900e3dc2369c8070da51e7640387e88f0b201c3ce47838f0a1e0a3b7c7850edd1d6e3c2875a8e5f1e1439747d38faa1f4a3dec7d50f791ea63ea87a88e5b1f5439647e78fe61f9a3efc7f30fbd1e9e3f987a68f371fcc3cd47dd8fe61f72333c81b0ccd1f9640d87e48ef71dec3f847e38ef61f8a3e6c77b0f991ed63bd87b48f1b1dec3c647cb8f961fba3f0c7cb0fc11f263f687c88e6f1fb439b46d790121b5a3c4c8090f111cee404873a8d73205c35c4811902a1ae2406c80d0d711fd640986b88dc7204435c46678fea199a00bc6e3002d1b7e36f80168dbb1b7400b46d98db2005a36bc6d7002d1b4e36980169dbf01ac76f4efd823201a477e4fe183263f827a5c0731e953aee0518eba9d73028c75c4fe580ba3a9a73ac10d1ce9108605284209cab01cc72a423380e608ca211c0a5084510960528424847701cc11d423780e608da11ac073046908e6039823884cf028c13343c980ea0f220b1c07102c502460378090816b027c05a40b3813e02ca046c06f011905fe050817e9ce3014c7384e77821239da73cc0551cf139260398e489fc70a9c7a0474b8e960972774c0711dd13f8604c8117030205d27efc57b006d3f7622184968eb31fcc3ac4f2d81e63cb27edc12906613f6603881a902c53f5e14280f706a20ad2044c071035202227eac23d056d3f4e1e58f809fa306b47e7c55d03a91d46256851c8e4f1d443934fcd821a125a7e5cf190ef31f2c3bc47a58ef61e927e4c0531d551c8640387209f8f025c076826f008a02aa7e2c0a103663eea7e1c07303520bec0b1470983520392063c0c70e121fb43e4853a8e9b1d341304e5d85421942284c06f00a60232282c5090a0a3972045c06f01153a160278e849f831c240634e7d80a639f2045c4f501153efe1fa808c9f7b043c23380e49f77043c7dcc46901c93ede79380ae8113058c00e80889ef70a6c16147158aa614ea383c067018e019c38387f70e2a3dec0aa4fb587aa12027d9c09b1e193ec677b86ec9f5f019c04e86e51f1d3eb639187909f5710a424b4fa986be3df2788cf11018d3b7e1448ede9f4f)) (q (ReplayFast.packedGroup 6 0x36c06582c290c7216c43151af80e601bc67c8ce9048e2f3a6ecc2cf062936fe039806f182a364c1238db6984f01cc0378dd9235e36fc1238c26a35f01cc0378241049a30ca6ecc07300de317c703823f1bb146b6611823d187d46ae039806f185e378c1248dbaa353090c11f8dc8a34f085c8d2c015077d468e121882ea34301d4039919f8ada17528cec07500de312c1218e1aa33700640138212a3330374065849aa32f39ec00f8232a32b1bcc3ca83d5076e002404046158c2618542e7433f832e0cfa8c9cee502b1464614182168dab1b54112518f83c2402614882248feb11fc80487ae809f013c3fa502780aa409a8c6c78b0f413a3e74783c8a31711d41e451898aea187a8c3c5bf225d46163648650a30711048c0c367084145fe08b818502ed45f614380ed1e4945ee76782329eeb141c0bc4ab183363dd24c9c06903463a7a4a2c5131ccd24a6144822a917306840ad4549882e15223fac0fd01191f9e11287470ef618da324d0b90d45103e82886850692268433b86850d0641447da854709de0d2457182a711760d3445c8aeb0c92039456883330cb214bc2078add091e158c0de892d02720d5425f87b90efd103e7da87e70c5a195432b8623081e202c3f289288fcf2bac31f8aee8c1311c430783750845103e32a8657081e188c3fa87e70c1124a67da862d15d62b9c31f907915de103430448a7914e24a4481813b13a524a609b813f1289229e494899302722ac2431c82b107a04fc41a485b914e216c09d8862914f04e409b88a6a2f301cc11a802d01c945de3fd87d90b0545d625291738d3219d28b8c051011d45be2b48582a2db196432d9150a2d712b428b83af09d945a60d590faa2cf107422551598ada456286ec5970b2a018486e450b8a3e14d42855165871e0e7401b516386720d528b0cc2f1bd60f446f6515f9bba37bc3038df6a2bb15b41e285d49dc73b8c041515b9c2233041358e1ca2b317e42ca515786be3bca8aac0d5229b00b41194c9b9022155a245c0a5014640b404f802f0036122a64accef19ba060c638448b8896112424583ac872f0e5c24d48ab85ba1dbc40286a08fbb1f743b548a9859204dc16e488985920b72432c8650402081c444486590f2080c455485d8146325442e8183030a33aa42ecc95013e028c6368181193520fe05280a1229920de42e8865106e04fc41f4865827204dc454485d905a217409d8864a2a7128425f5151897e453e16e87bf8ede1efa8a6c4a70a39452e00d802d0419452601d807e9aff16bc33a4cdb8fea1f742c14c95813e028c0508c951afe061c66d509f88b2427a8a3c56d0ce923ae47586251141451624d84488dd31ba425f514381aa032415f50c3a1861b8a3dec7bd0979450635887e8a27f19dc34e87fb227b1f643f4865d0b0944ee14e81ef046944e67b291379dca055289ac297225d44ce33e87670fd209d417041f583ea07dc33a513181360a0474f512f83ce08d2896c45906be0efc7d384148da701ac0f086d2a0b30d9482c512b88ba0d7c2d483bea25316a41de5127a176109a892c09d08b61f52891c24f1be9448614781a51e49447e085911d8356039288dc10b035a039288cc467092d445e2f48b26a22b178c2ee8b229cb3396434e5113885a10ac63a51118cee3d24725508ba1160eda887c4750d95443608680ff18f5426e22983d521360ef2885c4d306e21b2c2e083c8a213181c3af5107807610b405651058a0e1042881c05d029544067bb848090231f4c40850ff81ea114477550fd8c0e18e287dc0a3053e039287cce5f18f143de08a811918c93bae0348eeaa1eb09ac0f2825aa1e70184878c593042543be0308036a1db15dc34b8674a1d70a040f1826904b943a623085a10771439e07180d1046a007c04643af88da0eba872ccd709a6334a789c1951e2605623e8c5270aaa1f3c3e887b70ffa130c25f83cf0cb21a72162c4ef09ea0ea215ec2c5019e0af2871cebd0efd4386566814d942a17ac5614149829a00740a443af86da0f221d3c3a700420eba86fc103016943761b383a8a1b70b243b782da8f7b1ef440850d98a6a147c2ab460d8c42183286bc4a7099543561cf84caa1a71a6427650d18d320c3a867c66f0b2e16540308369075143361cf859aa19714cc28c50c98ade185a863c41d0a2d43162b98036a1871ee425f50c18d021a8285fc5730ae200da857c52b215d42f62538516a17712b428c50b993ae0d5285bc2a70c95063609f818ca16b1ae432a86a0a16707a4133460d813a026c30650b19e921a82857c099012e062e0e3818a8c1b15a430650ad80d61e5c7908ee11e4a003411250ab813a11743ea50a9813e03fc07250a7803a0832852c05b0169428e02e8212a07f043481f50a18df61e4284fc35f07ae42761dc909b9f62020a7dcc1ad021a3ee284cc06910123a5c0ad50978e221be284ac18701550cfe1428351067d424e02080f3049e0f7404150918aea185a847c28506a23a7c3bc833ea11b01041e883b921173ec40405089809e02d2843c1271fb115262a49085895a145a841c5750c9942062d08636a0ff041c737c0551cdd41f60d082e902a941ee2c983fd075541e625685430a2d41de0778047087202ba3afc2690ebd41d62018f949fbf15f47ef50738b82171c33a5071820e41be202809086df0dc41b78674a0db) (ReplayFast.packedGroup 6 0xbb403a806f17b6237c69a83df07b601bc03a8bdb00e2334c69b855d19e605a469c8d210d52213c277883d0a8e150c42888411e8e14843fd87b70985237e03a82ed1a6e23662ad90e485db0f2c06e80cb05da0f541eb88d91a8640446a248d985da175c1e588d92332237a5cbc243110d237e1e883d511be34ba5cac84300fa221a46fc8df1b06340a46fc0731a1a08fc44348d987960bb41e883d511b1086e0c1821a91b301cc03880650052006427788d91a82343c66b8d310ac20b147f88cf7237610f468280f11ed6207c83c8d3d007e07843778db706be338c08c86d691b313bc03980710a86156c66a8d0d1a5e3fc42ae8d031b6e33d467080f1237204647f68f6a85db0bb427b86a485db01bc5f085d705d920a624d8bde85db01bc0398bd100e22f2c26684d505da151c2a1855d0ab62f3c5ef819501f2114c6ea8db7179a026408c880f1e1a2f5c1718da685db01bc1e588df21ca2f7c6bd845307a62e5c5ca902110520bb446c4b9581b2032c03780f917292e5e038806f179603640658195172b076c5e742ed80de37545cb807317a201c45e58b9500ca0b9c1768be5058e35fa6eac06f00e62f4406d80cb05062f4e1618bd285db3c9479083bf00260d8c1b08f0d05da35da173c5a905223c9479083bf00260d8c1b08f0d05da0b9c6bbc69d0cce1fe22ebc06f0aa221b42eb8c4321ca2f7a62bc7951e423a54792800b1e65310e0128019028930d61e78c568fdf15a431085848fa320bc726884e8b5715b42cb45a7988630d208ec6030c0215b42cd411b850601943828e9f23221b5c77085ab0b4e046c08e82230cce05443fc869d109d175e43683cb0d4a01cc03885d7235a1f446bb83d11baa46646fc87ef1ae9375635291ad01ba032c24d81dd1b5935de06e80cb00ea35dc24d81dd1b6535de06e80cb00ea01cc038849b1bfe35dc3f7c23f02d220ba3e8c5d7079621b401387d107a21fbc06e80cb00ea126c6eb47d18bae0f2c35291ad10da03740658dd50bae0f2c35291af0a021f4401390a30b1e0c748cec2cf22e9375624d8dd49c830a3c3a247d18bae21b41e587d1233a0f7435280dd019601d48d6849b1c8146761e580dd019601d424d8e468fa321b41e580dd01960f441eb87d10936390a3e8c5d707961a948d645d790da0f2c06e80cb0fa2175c1eb8eb38936350a44bc76705c1220e8ce83be8baf21b41e580dd019601d444145d38bae19a42e947d190da0f2c06e80cb00ea1f44441c49b1a691f4643683cb07a2466469787d111061a94301488380e634342ed86a5073e164c681823f112e220c35185291d651f461e583d1233234bc0398d0d0d4a3fc4681823f0fa147760ca8c62a35f21b41e580dd019646bc24d8d24a35f21b41e586a501ba032c03a85010992126c8d5ce2f23370f4471450e5879646627f8c02900323fc2442d1a923551f4644b87d11109360e2c9919a8437025c01d80ad0dfa1be43788f150faa01fc10d8154993332646c18185194132660c38181193135ce388815490db21b41ed91af07961a9403a8071109243940ee91ad1ae605a46d550e5909221b48d780d9019601c487281d523b543960b5816921c9476e03a807123b3355c0b38cf2a1ab129486a51d78d2a46828eac6810d7d474e20e8616a3970ba41478f1290db01d48d7806f01b2032c43681d5182121b642481c310d91b9637283bea35f0f4c42486a511e21a8c40187d31d9a21b28d6c4c90a0146767d384109f470d7c2084eed83363bb26dbc0d9004a05fa6d3c0db01b20d3a411c06505d20a3c4118f129b371fec5ffc76705b5231e4638bbf030a2ffa463c18703022ef2448c0d90196076c77946a59b6e231c35486a509e6036c065807500e6366c6f68891058646726cdc3cb01b6032c039806f005200641ea83cd185e31241d688910b260b0c8d648259c4a312a352d1cb118e1a94354807300e220941678310904b13e406c80cb03b6231c3548db700ea01cc038806f00ca209445f88b71b3e36346058d511b46114c17480f502a6366c7f98da705223e8a463cdb7109213e427988c69af701d403791ae918f036406581db00ea01bc01280190296231c6bd91cf17fa05948d7cbe307a62f6a463c0250032052c06c80cb03b622fc46388a5235e21f28e8c015000e42728d7c13b235d2ff603a807100de2ff41e98bf49af701d403883df07aa35ec0b48db4a39f01d40378c1907a630428e6c6890d55472e27c8838a3930e1c3c486eea37b01d48de83d507b634b28dec07500de2f6c1e68bd89de701c403791bc82a3054c0a88ef29c4b0f541ed8e24a38f1bb477b83b6a38b428405651c39ed61bb411087d4a11b0d6c8464dbd80ea01cc0378c311b7a09246f247dd8fba0b6a8e0cf69056d21de43b813b1109420e2ea90830bad36de038806f109213cc0ee8db71b7e46f666791bd17aa01c403791bf82ca2fc28dec071199e01bc6054ccfa37a05a40b58ccea37b33bc0b38d509b6f212427c80dd09e6032c0ee8dbf093636da7cfcf9f045536de354807100de36dc60a91b797f205945ef4dbf804a00640a54db780ea46dc6db8db31b7e46f28dbc07500e205a48db88bea37b0f5c43e51bb82ce05a467b4c43847a310a464c76705b922fe4648839039222fa8dcc16902d633528dbcd7707ae35f28dac5a517a146ce1228c20a363))) (q (q (ReplayFast.packedGroup 6 0x312460583cd0ac23132251c4a30aa20ed403c82ed079601d40378199098e312c624845f079a0d6c6268bd917ba34c45e34bdd8e020374065806f00ca025c07580470e1a0a3c1448497188e30ec21480ad03062f6e1968c0097b301bc03a8c4b08be037406d87990f9a0efc29f859f0b521aec3278c52898f0ed403a806f098e2f4e6218bda97a334c45e44bcb80ea01cc34a85d4975b01c40378bf3079a2fe25d5c3d31869131e03c83b5098d23c603791bd17bd131e263806f079e20a66218bd8898f131c3a2c0192019131e1e584c70d520472263c06f19c62f8a251c3b500e601bc6718bd0876b0bb429983cb00ea01cc1da84a307ba1d146f68d0b098e38023a2c4a300820f741da82ed0a660f2c4788bab0ac22eb40cc8551188601d40658019016631dc0388cd302d2408407880db20b6345c12188290e8a060c694832519bd2eb603a8cf31b3e131c6da4baba1ca23c625183dd07b60ed41768533079601d47178d35098e391a418c2e90fed20a60b48f3500fd131e354807500e2009400c814b098e1804404c69509d9130613780ae89470ed403c8075188634b21dac4a307aa0f4403c882909460ed41e8807900e215842608cd102d233c2260cce309470f541e880790796310c40443b587ae0f541e882ed00f20f2c06e80cb00ea0ed426091ab0936117c251482999c634ba404d1991a5d130617683cb00f20f441ea83d7076a117c06e80cb0946126c697807907a20f541eb80dd01960f2c176845f076a128c24d8e43043714cc404821a8947068c2a884f709de213c41e86a30ff61edc26084a309423ccc411c53b0f9a1c6a404c07500e21a5427684c71b7d0ed603880250032051466842e780ca03c40b4881f109e208c173885084371aa466b4079879603740658029003220c403c83a90992086c1da83d507ae087c6a143b580de0f2c01480190752132406e80cb1af62f7c10fc2c50929086e00c83cb005201e466e86a907521314176853300ea01c42768699063901e601280191da601e208dc07100de06640d18be880f310a4176883108be01cc0328bd30236087c0d18079076a0f5c6a18d11087a110c2b08d3f18fe33e404e80e902d2086c8e58ce5064a34aa1dac1a30aa210a422f80dd01b601cc037806517be2f446808be3087a110c2b085a517ba2ee45e7880906be03ac3c887951e421e7c3e48f25082614fc14886050d7619345f2407999ba2f4c1bc85db0d5201e41f0879b10021a8c478407999ba1aa4176883117a6046c10f81a308be01cc8d883b51052110c2208d0d175a2eac68d8d3b013a0d7c03c482980e6019463d8c6b18de10f42b08c7918ce02740b48dd8876b10a410f81a30d5246c4414843d0ac203a401d80970346117c1e5807300ca180c30085930b3e2f2c663807d02d233a41da8ce6998f01cc0328dd919f609244174bcb80e601946838ced1a3233f40b488091f623daa414cd331a35087e21480db00e23354221856118c6331c0cc821f20b6333210fc07100de2f2c074803b07ae33640398ccb00ca00640138243076a43c4664411b97a60bb4418845f19ba0f2c039807110520f5c67b86a9233233546868bad1756068c69c8c7b088234ec1af91b11a36027403cc283048603cc1eb80651bb23c9403c8f2102360efc008821f1e1934e61e59199085234cc8d88d1a9a6703a401d80731a1a019400c802704860ed48788d0299ef03740658eb2905301bc06e80cb10512f4e176883108be33741e5806f07aa0f4c5f18cf7073e2f4c2a88e8697a701bc6808dd500e22f2c0d1842901b6032c03286e101f62f4a370c6e10905340604b809d177211045ee4cf790620f5466e83d300de2f8c5ebc6a917ad20c666e82ed01b2032c03a883119ee34d468085510aa6076c6794d0180ea01bc5ed83df1a724084354807119a6068c22a80f500e6342c1e580651a663b2479287410c06164c680823f03c2088c171831a9a67140c03a806f17b640840388cd30346115407a8065018e032c03a8019012e027463b8d33088202d2810c07300ea342c14191b11a2d3b2606e8075012e027463b91831a65387e03a80710cde19a4276483185da439467b807500de1584038801917b6334c67981691c3e437c63b883b105602a44184e1f80de01d45ed807119a6068c0398d0b00ca10a421e84431a6631dc04e845b0436337c037807517b603c40388cd300e6342c06d80cb00ca0c941608d291a2e0ba4847421b82d203c410d4d238ede0b8266eccdd1d9236fa66ece1f079600a400c8ec9075210f417680dd0196348c24d85611de641e46db88410a0e3372764ce1f07963b2278ec56123313b2606e80cb09de126a70fc07500de387c2648e3f97aa34841ea8d249c3f387c67b8d249c3f38fc03783d51c3d38fe03a8cf71a41387e6df8bd48437046410d4df98d3a3b2416e4dd981e6090c1418da78faa3bac376800500fd0b9e17387ec9a8b079410b4d4185123c7269ec23f205534de15482431b790ed614181e104de0ed2698c0cb003202ca1dacf71015e0ed437e87410449343e11e91908baf14848a942ed85da338c2eb4d059b560f546d64cf7899236fa671c4ef1b7d338671f90691c3d335e1e5860097c31a646ec45d78bae236a5ebc3cb0c052e5632d82dc91bf1fec3b3888885db237c176807500de2f6c2eb8b9491bf) (ReplayFast.packedGroup 6 0x1f444008f330f363a5437982e721aa21142f483e1007a03c403f8213072e309a173c54700f2059435f87d110061f4c400879b109e19dc2a883cb0a0213140ca801706f20dec06e80cb00ea01cc0388495107614a42aa853308be387c2768bcb0d321a4442388510bc61ab41f082e71c0d1afe279867f90c601e22a3c07902ca210c27b807902ca210c1e5819506f204541bd80290032213c27783ad107a3ccc38d87cd0cfe151c350845f0a7612863fd852109422f4233fc67f0d0646844234547879601e40b2884f09de20f40148019075a207c0ca801706f204541bd807500e61a843fd88010ff21edc3cd8e4f0a8e21443b486bf0c5a118414985d31dd6211c07885a107c1151e03a80710d22151c8d084ed22d6127c42085210979005e03c80290032005c0b2886d10861b5c1624853808623c236bc0790dae0e7c43146d780f2005c0b283cb10da210c014801909de0eb20a8c1e11a1d005e1bd83d5079601e410f813300de216c00b81dd239e2efc354850110a643541bd83d5043e2f5c8e7401790b60dec10f807917a600a400c82c507aa01bc8e780170092304200bc06f07aa2efc2208c1306be02740398c070796473c35491b118120a0c07d845308f2045403286031d6e164c60281e1047a005c36b81510e7e088a442c6a90641216e03c837b043e216c279832090b7029c1ea8479181a2f4c2b185431b6e216c4424c0d8796140435481dd239d005e1e5802900320ea42148453022a037406d806f00ca304c8e7809d06be3fc48d88c05181201240f080fb0506005c77587990f4a068c0d0912b077e104c60b8c0d1836167c3029184902320442ac4c119b063012601c51302fd1b4e0ca86d2977b026404b809b00de34c45de832717852fc638c8be58ef20cfa5edc195022a2f6c78a8735039a061c82d8cb297b7236483e8ce097b3025c04e8caa97a31edc25e488580de231c41546d381ee3baa10fc21f00f204cc5e98ef2843f2f4c442806f043e31341bd845300f201c45f881151816207c0ca80f910da3fa4037807117e206540398c2f00ca1cd479281cd051e0a240c08c4717b630ea10fc06f00e222145f88073185e0dec10f8c4906b62f4438d86d31816065487285510ab62f646274bd187963c74037888500f201c45f8811518160654799421f87960374065849b043e10a403c806f110a0f2c4438bc7008601c45f881150ac2302c0ca8feb17b9087e1e580dd019600a400c821e910f03740658fdc910b221403d882e910b0dec1eb83d500ea01cc4438885235637c471d8f6b1b063742442c079110e0dec1e880db019601cc4428deb1e5a0afc70c488580f200f4443807f17a22f8c6c1888497c7036c82d4bd186f60f5c443807900e637d479691b11c39221e376871106f60f5403c8071110e2f446b5811503ba157446c8e3897a31b4c443c88700f201c4376871106f60f546d08d6b175706545cbc1151e65221e1e580dd0196126c379873700f201c42a8855b110e35446b68199039a061c6988c88910f01e43768711022a221c6d188d983463cca443c88700f1214e065801901690dee5e9837a904f09bc05546d387963c721bdc07510a60dec8d88d9886f701e403a807110a6355c08a80731b2204cc5d591db1e5a0a0c3768f390e2241f46d4837b1a62328464c832d21ea36521bdc07500e2355c08a813323b601cc6c88f2d0dda1bbc38786fb01e600f41e58065028612dc46c8db3172e36ac1bf837b015a2f8c6508d951eb2362c369809d104e10fc6d84b9780ea00a400c83a90852110c0568ca091b301d407983cb019600a400c847907b634141d48429015a02cc6504867822a219a436c55110d9221e08a8fec90cf3fb479648579e5a0a0c76d485391b201e403a80cb0032214c2b1886710ae02cc64c4867975601e40b5882a90af150c6db485391b2215c5d580790e8a214c436888723622f92429c07500e637fc6c48dd7030208fc4294857975601d40398d3110ae3314654886d23622e5c65a485780f2061c03a886710da0c9c42b8bd11c293006436818710cd2f46135826d180123665e8819500e201d40cc88d91af12f461e580dd01962f4424d4c0180ea1d148d88dca97cb34dc03a8dbd047e372a5e8cbe51a622f425fac1151fd12f465d5807902d603c401e87350de21ccc37d83cb01ba032c5e88bf51f5602b25fac07501b601cc6548f2d20b632d25e8c16b01b6032c03a8073030e32a47968bd097cb15445d5807902d603c406d80cb00ea07340e881871a6232641928cc306a22f4615d8cb4975701d4037807901b6032c5e98c1117562f4407b82bb18812f462a8806f00ea01c45fa816517a12eae037807500e22fd403c8bd31822065408a81651e663c5439a83cb2332316c07c886d17560732436c55310d92f760c38bdc97c7026c0f286d697bb03ac0564bd381b2032c0e94bd180de01d40388bf5032a04540398c3117a2073439a87331e2a1c8c83e8c55064a3f846014bd180ea01bc5d5c18717a123c60c390369053165410dc66f099501e61e580dd0196086c24d8078898f14041dac4a5099501e61da807911e1128e03a806f181e30541e68c1085db2eac62c83cd18bd086e1da807905da01d403784a3098e2f4c037882900de23c42b08bcf079e086c60c48f1988623c2263c4a3076a01e403a806f1896)) (q (ReplayFast.packedGroup 6 0x1a4c3684d118d1e1762687c39922b134360d7812702fd322635087fb0ece1edc6444d0b8cca12fa683c10d093534066cd86a28dcf1b9c4444b958fd21b8c3fd8ebd172a1a722fbc5f70ada3402682c1c7031d340634585ce99f7225c3fd4cf7806e0b5c674c4b10ce9339e33784ec99cb04fc4ee4ce38962057c8694ce1896204c266ec0fb2029275e1ab89d70d393366010821299af12743514cd583d2166a669c3990b35237e46f8e4a99a342e47254ccd93ee04fc5b24ccb9d7a0b72664c1a701c9331e0348f1299871ab43f487fb1e8d229600b88a499670a54161492f838624ba655c4c30f7e0b82650c1c7031132460e488fa991f1a243674c8d838e2c3a645cac70c5e2b3a644c4bf0cca0b72643c6ad0d0242c2642cf490d452b2e35686af15951fd607a87f4990713648854c5f80c241ea3a6c19d0e9900a62ee802880cb03dc032485381d6214a62dc0f52329316604b917c98ab03ec15c4c4f80d64482623c0f52135310e0d1909886870a2c1a14c3588c24202619c2451d45309e22b8f66983703d478d49298ce224a2260c045098130660cf8f74982f11848944c138bba445a608c0ef2051303614c911e980f010c84a4c0181de413a5fec28b04b52fbe07c8ed0903703dc40d481788ba205a40ac4591029204e0d28812901b0a3440648ff83e223fa5f6c0610e8910462288410894706cc2514beb8366300a5eec04317b92fa614d8e6c8d870ce43614be383723fca5edc1ad207d2f5e083904a97a7041c40347f181d21fc210fc5b3043d2f463088eba979716a436a4bbd819e0344133803508452eb60f38232964b0b3c1864b1f852e08e24a1c031003a084a3c9c7930006003c84549299d760cc247fc2f3046d23c60f3823691a31f54456c00f076d221e33885d490ef15bc2cb486d82d23902433c0f30da9216e339831090af3b94040485184d23f5a424c4710542184c32546d5a3a21b52423c47703721b242a7484583ca24a2421c54b217520ee290883a908338dc71e86071c2120ee297852d137d20be4a1852511fd20ae34b856d0b9d209e08382c2903f2c9488a8b1e8fa31014027476981fa42223a2c5930e7707a410846d7894e146235fc6751f7e1a9e2bc803688230d7421584108d4b16dc8c5467f83de3ae22aac10520b9151e02683d90b020e1a251c46f0a26153a250c1271e750e5e2bd841b0c2d0dee052807106120c0c767867506ea00da176c6950b9d0b9e0da834e843f19a43378ecf052e08d2105cf5b02f1046e14280fb1cd1037602d80b281b70d6c22990770dfa01e679083b680531a0c2b391770d39009e2d49008802f00a400b837b07960374065802706f20f4424d8bac804f00a40ee807100de005c1bd807907960374065802717d22fcc06d8bf9092a221c214843d17762fdc021818708b20d7c5ee86f90e421e1420885031b6e2f9c08b819302e9036e037801700e2036c6988bba81b7300403c402783ba01c40998073007a0f541eb90e5004e35f46b28d831ac235648dc80f11ed61bbc37d821f00e201946988c8e80cb061c4134029802e0dec03c80db0236156c2b08071005201940c98197033235241928d7080cb01c46ad819f034a351c1928d5280530f5c1e8803d0ab6158403883cb00e601940148d551a9a35746ad888717c6117c6418d4f012e03a412182830e0a1f5437d873b0dda01fc6c18d4b03c209bc4138137041500a61e8855b079601c4078816b05ce00a41768d3119150bb6038807300ca221c21e8c85192232345f1845f013a215c643402980e200a400c90df058a322a173c16b01e200f42a8807100e6061c47881cd08521cd4378807f23621d1417382430492357a173c3d100e200a400c82c51acd046e038806f002e34c45de8bbb00e201bc00b80db06f615842ad8bfb0236117c5f48079008603ac0c3806f00e201cc5f6806517c62fbc14187050df6209c3a28bea81b7005c06d807100de2fe45fe837b004e0b9c6c18bea85cf01c400b806f01b601e48d88bef00e62fb411e882f09de21da06dc37b002e01c403c813307aa2f4c6ac91b9002e0dec03883d501b6087e8d88d6881b7005c038837b07aa01cc8d18d64804f01c45d683d107aa35d200bc21f06f6009c1e883d507ae005c06d88851c85036e1e58f1d07960374065849b00f2009c0b3881f06f60f4400b80db00e615442ad82e7032a03c41768dfb10ce34c45ed42ed8aa201e4013816706f60f5c1e8811508be2364277871b09ee20f43e6884f0a76128435142e780e601946d78d8f0346117c5f18dd91b2d009e00b8079043e0dec1e5806f10920594173802705da11e42b0855b181e387c1e783970c061d142cd42ed802e01e4424816517a6128a173c3cb00de1aa417684791e3a0e5c1e78c0e804f04cc1e584c7079601bc35484f30d4a0bb429984791c3e2f2c2a34017843e221400b837b00f2009c17383cb02ce155406e80cb00de13bc0ee849b182915560148019075a475c2a3c07300de0e5c2a385a518663c74603454791a204ec456439780de317c78e8c1885cf0b9c279821f05ce1a9c013801706f201d4038883d09ee210c35285270a6613b424f84bd0f6e1f3c2ac42e78cfe009c00b84ef10861f4440187d30ab214ac4154027802e0de403c811502660f2c06e80cb0032009c0b281950a8e154435f8501109e) (ReplayFast.packedGroup 6 0x315e0348c569e3f16a48958f1f045147961ed8041010144ce3a186f300fe001c112508b82d2316c1ea8e9502ae004c002908a9ddb02647764e1580a63b1a5a7cb4f04e71acc13991331c292d3e3f486e30efa3af45a783569b2b19e46ca513d8cf244f28f1c5230dc54786028808c915704dc45551df8536446a8edc1c70a56155a8ebc5ef14a5474602a808e9e7b033c79e51cf813e029422551cb8142029428e51bf82be0c428ded11f229d46ee39186eea35f172433a51ad8d2e17527f4c6991fd146ae6678c0b237e2f5235fc4a50d7d33a61cf844c8f530e5425484ca8f4f1a54674443b88f6149c3d3843b0cbe1ea244cc62b08f614a44084833906621d403e8898a32b02948ca51a986420c328d1d11f22e712b48b94ff3819a3fca8a2c56f0b2e45148d0c0610b2930460238c10a33306bc0938162a14f00c4853519586ce00da8c2c6771985460e1b98420a2fb0a8c11a516f854e194243ec017184621f2524ca2b149211ec51b516d8d2e447c33a50e58c5609f26b8c5291ae1308e8728c23235236ea8a9c4cd09aa07b28a7c69919d145162b7861d1eae165a88fc2d1223d44a617a8674a243137487fc4d10ce915ae33b856aa1cb43fc872511f85a600da88bc4690929445615282349bb301ac6ec510b8a5211ec2ac50ff849208f461750f598a243c670e82431be943b634c84b105a619d2872cde3235230fa3c9c06d0f25438e02f814aa1bf048c0928674a1b743146f18247187d0dde2578376a1a707943a650c5848a093c61750b98bd6281a85ac6810d0a2bca858c0cf019a0d3a2efc5df1711428e2f485eb14512b66290852d15b1426e3408b70a1330d2482850958d2e17425b1c6ad0d5e2d8a840cb590a462ce21a9c33906a541ee7a68482a0d32a3c1038acca09f123c24480e48fbb1f742c246a78d2a19d42bbc5770d4d0e461c884ca8fb718a43ed504b81f240523edc679040e1b8c2c4c7db1d7a0b8416d81330cc61624265503f8bd6295a806c6790c52403281bcf4d08fd40ae07d8480a05319c417650218f0a1be2806c2071e3928662f58a189f0f02947c34d2b859234aa685c13b0dc63a2c3dc8d0a9baf375c3128621150916261bc85888c1715a43054d2d89e62d62243c4871a594026152917a9fe7038424a4ff18d1e1b327f6c4af1a653fae00b88cc990f19dc6434d6b839235ac35c4fe9895e19d27f3c6b10d5e2cf27eec5330666323a6b8c47b1ae13f5e18b91cc85670acc1568fc09ed711bc2114f498ada3d227b3c2a504653d6e0f48ea29eab15b42cc4f49878a0bb23ddc5330d9d1e9e1bf847b097a10ec3d387ba9e8b1abc70f4f35803e00d41d44f2d89c219d278eceb30ede0b6c330865b21613c6e5458d018cfa3402789cb610c4a29ea5abc6b10d5e2d5a779ca470bde2c7276dc2b106a53b4e04f80a50192035c8a24839802e20e2576c6810d0a1a0c5764ab98d621abc55c4ed1942a17bc5504ec98bca2b1a642c67719093aee2528d3285af0b5416b80369d73027487f4e8b8cfa3a2a759c8052169340635187fd1a0219843714d379a6e112a751c29504cd3a36339866b06920c3a743c367084539a616a85730ce92e3e5c7862515212a2e54586230c4a29d272dc47b16552db65b6862514f939665c68625151d395e10082da9c8f18945404e438ada467271cc1ed0419387e3428d509c2b1df41ab4e07838e3806397818e969f09bc1704a8b969e18ac5454dfb8a5614a44e34b81970217a45954dd7970218a45454ccb9996195433088aa97ff396c3fd866317fd1f7632d87dc9bab33ec351418983860622397c67d0e561cbc75e86b90cc20b726e8c5291aa132862958ca08dcf04dc0e086e69b7f1a5c2bc86749b7b081c1028a089b6f0e842264ab79b6e26442928ab69b6f147c295898e999719dc6654db5859222aa6d8c67721611a7e33b869e93af071c4eb49e38a52278a665cd510dc6196c6654b4d8d021a0c5a646bf8d2a1afa6d7c2c91a012d065a085290a56270a5a3c53112e12d065a0853113c127364e68b470a6227aa4e6c5290a562732554cdaf155214c44c84daf8a5214ac4c54dab894e018402e84ca9b5319f46ae4cd599aa099a6d1c66d0ba9366e16783309b33188472c916e9b2b18a43f44d91840e08144ff44bf827612fa66ac57319a9363e11985d49b1701841d64d89827632226c1c1c70dcd35f629789d09af7453c2614d798fc21e5a6bbc3791955159e2b386831e8935d62ce8597074643126b8c1c9102135b634b83109ad71e0c7a84d698d32451a3dec67b0f79359e1038d499a92392a6b2d0e305c1249e0e381c1124d358634486ca9abf0b2416d4d239a461ae26aed0db0d712cce72b827a93a304fc64449bd9aba2ccc4de852913a12cce29585311665357629685270a5e270257ccaf90a6226a26adc1c71fcd32268b68c889aaf19ec85846e786721b9a6a9c3490d261b3a6a8c67d2161353e16790ec9a9b0db423684229a973a342c24d498592366a6a3c6950ce934fe232849a949717bc2f18a4a929b071c0e0894c9a7333ec3504d37884e1194226492f925e26b2482c1c7120934ce3488674919f005c467411d823a1672698c109011934b624680e49a5704ec16e46c19eaa1a82343c68706721b02694c375084d345e1a48d169a331a542ec456b8d5e15ac3418d769a2f)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac1368c208ba708542ed868b0bee1d4493080d510c2174a3a8c21524c223b435788bd01aa028c01680a10bb623a411d8751066222d433986711146472c2cb88730c4a235c0fd85251ab917de10a80d5005a176c2fb868910d615b46c7486b9d7e498406b80d50c951d465cd85a5173117de10a868b0bee239c06a821524c2035c328802d04761d4461845f7a4c2035c06a864d0bed1d462d2875090c32eb42d5485590aa21ac2f3886090f319b444345d38ba6028c05083311252368a43ac09f014631b4634826918dd2196634858118e9085610a868b8192006c73d45e1814602841a48d9a842b1a2c5e480d5003600b410a88830b4a178444d8865046a30722f0cbc90b4a006c01682150d16178406a802d046a21e443a82071839220e00d802d042a035406488e1115e2274103823511160aec8d98c1c8ea3035406b864f01aa00b411d8c370b42239a345c0d501a630e434587510d2e0d3a3a8cbf317ce1d440a785db1106339c2e748839872220a5f9cc39014a02842ed851d0cd619bc2e7888381ae035405280a320751d464418be7014a02843a84be79872380c4794bbb83060732441c8830bb630e434580d30056058c06b80d50d2e0c1484148838b3e2f2405280a117ce2fec5fb850708be0d7c4418bfb014a2fdc0508be70a0e027c5dd842d17f22fcc60f88d697e702945fb809f1776035c064802f003610a42178bf3075613fc24c468b98721a2c4794f019e420ee26fec7991bf9380e06b80d309ee153a345c5db1c061a2c06b80d522aa420a701c0a3188302846cd4c39987223cc75f85db184a1a3c05180a11b36032406a80d701a6008c05085db229a24a42ea4c399872176c8e688f2987b3eb460c4c398bb630e42e986c91aa60c5a61cc0d5005a3c0260fc0a50142146a5e1cbc3183e09bc61c4c258d1e15d47014bc9803600b41098c25013e2f240518c3d04da450c43a824b188130c662e85a31861499e1d790670891086e1cf821b2199499635786230a621fa2931c6b71bff17ac6ff526181460294816525f865e19d209ac2cd026a0b7292ec52b0fd1496e33182daa4b33ec48ff5257887e040c2328496a37b18a48de43898f0e0e2292ac0150449494e376807e9cd7114c73591fea4a3110c852524f8df602b2926c1a1172d492e07a91e4a49307a49064edd81f63b72923c5750c7e1862922c52f1d15477e1b98511084d07d60fa8266a37b081c3ee4e038c7e173a6ffc2050fb9379e08281d49bcb46f401b4dc188ee477a654c68f0c7e1742614c4ad2305169e65485a7185132a66548243047e3732654cdc10492379a12fcdff1c06379412f8ca8a48703cc07b80fb1829073e2a981cea483019c07982811f8148fe268917a9ed3489c1248f68a3ab14d48ea518d830e010c07580ab0c562f7264bc35d082646341c34b7fa47e2dfc64b41258242049428c523f830e325a649c1870302324a8e4c28f04513dfe2d2828f1efd2f2e2308bca9c8b01041ae842f2392381607480829bfb065c07c870c9ba737f46e98e1d047a37d26fecdfd049609046f14dfd9b9209146dd4d818cf614bc3f44cf399e637f42d08e0499e716942d18e44993b327463b4cdf8042023264eccf30306337a64bcc9d0302325a5bfc1851b012996532923f14a92b165278a17040e282254ac20104062b12532cb7f2482293252cca59152a08045324a59840a080c52c52418bba29425bfc5e50bd62dfa91fcb830bc22e2291ec5ed170545368a680e4a44f00fc913523b849e021a91cc03f010144ce1219132a46f08e411a82fd1d9d48d601d80aaa467148c4ef5231823205da917c46f0a264602916c46f230148ae0f785b904693da67b482b49ddf0a1477752298b6619d2913c24900fd48961af84590771488e01d8080a443033407084969d0f11947434cc588ae11846624edd850e3b7462a474b98de31a43a58c6ca43f0594638506f8f1a1c02583c10920dd27ae029820c936707bc14e82328fc7168c8c787470fc617ca4a9d0ad077224d60078015042d24264848b07126a070c4d94909921227ac0e08952921307240e38908a43b189431b521b86ce3daa177c06900d60bba90cc41d0a39485e2a28518a42b0a9411c4bff8a5e36c23eecbff0cae1f725ffcbff0d3932262978c88a38303cc8e08082a4271144240513f845e083264dc52b1935352e33c913f0cae19546a552118cde146428e83751ed5483e23784208f8b14ec0bb87230f89330e33b8531198548360309194a1e301dc86d90f0a41716a42d18e3090cf0a0c43347a38c4628d212fc607050e1174216825f04d60024003841304ba1d4c3d1425f885a09ac303828701f602bc37c8f3904bd48261ae804d0db93e0e0338f82a40f16fc82c5205807a045c0c080f102ee46ec04045478856151a901c1a3172d4806051829d01c947fe22c835f076d47f608b819302ed47ee0938beaa3f3068c0ad4f858c263e128fbc10308ca10fc05a8021084147d62b786188f770ccc3dd51f381e6020a8f8c527191147be2068616a3db184c21151eb827e2222261c52f098547a603980710ce219a418846e98dd21a728f3c5cb22290196021806498b7114c62d4c55850e31521a1c19d06852eae0b28baa8c17188430544c181da1302603c0eb180d470e03591c28a0b1ac42824f0f80d23c3a847c197211d) (ReplayFast.packedGroup 6 0x1e5c7e487e110ca17c434d832118e1307607d848497f70f541e68bb917f339e463a4bf78b3e027463c809b18da046c4248c8097e709a47ea47eb966e31ac0f380fb0fd63c843e5846100da2f5c2cf913b225e31b4151913118e60684631823717cf0bec6384bd787aa2f3623083bc979335e42f94bc5975a31a25e1c9b317830bdc6384b9b813635125ccc4d718c52dfe122823d048631fc6348bb9166e39dc63d4b37823631fc52f8ea91771239e47387ae94bf03ec148824307aa2f2a50fc43d1d0d287607b81991105259e21e8c748dd71bac6368d410e8e1dec31b86050c0e31e4494c5131d491bae23981b900de43ec0828c67032a1baa405c0b70b4609146a087470ef6247c302860718f2202c752491fa05e24662308463122731dc485c4d318f9220e2d18245110623e604d809911df31b41968c6491070a0c10b81e5064631b23f3c5a30fce220a405c2450322030c405847911da44346338193033223ba476c46d00ea168c122828321f631b40f28d4118661d1c77c82690ef61bb463486370c0a353421e8c7521263fe45dc480b818631ec08d8c7711da23d44058c7291ef18dc2148605084523d60d2819d11df31f42898c6491db0db42368e67084e10a43028481205e1f2c3d9480b98f6046c63b8283101631940cd819f11d3318c40ec4e718f9202e2d180c30a2631f41968c6d1a821d1c3da877b090a14dc31d47e78006003477146eb89ce318a306c4530dd61fac3ce8f210f560ee48158359002a0d6c214860d18e91bae0c8828701f6114c31b863b0c0a1aec37583b91e421ebc8158485085215447b584a3006631940ce819b18e6318c18281628dd706441ac8e890a2631940ce819b18e6318c1518305069d183608d8c7f050e114c9168f6b0a2618146328c5f033a066c6348c7318c6183463585a9047a1f9a306c305101917d61248c6882370a1c07d845300da0f4c47485f518aa093c122824b177231c46358c691cfa3c0c6338c73032e18348748359001e0d7c386811b202a31e43bd8553085230d463e86051ed5183647485f518aa092c634824f177231c473e8c67048a31ac7818c73032e03ec143845300da1e5c79087cb1e4a30d404d86050cfe31b22fac5f5049e09141258bb918e231ac6348e7d1e06319c1a88c728beb23a42d083d3050e03ec229806d173a2e7c15b86eb07721e5c79087e10f961ebc2f985f5186a18ec90e902b090a14a46ca880b103a1f943068f25067a14dc76546eb850e03ec47482b70b420f4c229806d001e0ef43cb8f210fc21f2c3d78f250bea18ec90e902b090a0cf429b85290dd523a62d083d308a61d84473cf21077920364068c671fb2238609388d798ca067c46ac4d718f920360c9919918c902260448c7f04823f2463440898bee0f2c83f8c7507ea101c63b8cc50b520d6c7be907f18ea041c04d829100d616a4406846106b60b8c0448c6718e22f5c63980910796101c1dc8dfd18f5234e2d4835b08c20efa463c5b51afd0f9e1f386a4917b2dfc64a48bb89b2133c33a44e589be139476744eb89d619d245ad11f21a122be45788b512f604ec4ba48b5826e04e452f48af923e23e409f89189143228469d842f18f5228621c842b18f122761ad90e891373c545d5489580420f22443c42b2425220e14882470e0521d67a6848090e70c84868487188c63c1a435c28d21f921a67758c5710bf004c1db4855a1b643d23a8c751109b21340e481c312cd213650e81c112e11d46489890b038e23da2d3c5a710aa1d4442685a710aa1d44610485d8212478242cca0d1b22287a42ac5a7049609341208c2c909b091460e4833820e20ae02a808c8bef041c04845e18a5e14c459b451b894a351a160c3e30b2909d635686af11dd076605080a50a36027c73a8448828f04fc92240239166051c01181d904ea20fc46a852510e109d601181d9107e235435882750ede201486088f50bc2392c45d427581aa0324015801b05c20b740fd865b058222846d8814504ea21d20ecc84d11a604ec6448870828f213409b8870804723cc011802f0056006c016814709f23a3a0a3c4f301920354161882b003600ac0a3883710b221ac06480d303b200b4106801b019202342fb883310aa21d242cc0d301920764051885d19d620b442f81c910d117de04f80a1179a2f3c2fb8859177121ae1e2802290ab09b41358cfc905713dc47946ab814a028c8c442bb8a56356a10ad03b0c35008e10a88f3112a008c34685db0d56028c05082bb05ee366a011c31700450aee06a80c9003600b415d820d0ea1008e01180d301ae032406a914d0bb6035406482c321e222523a8c247049e09346dc468b88b2455a2e9c6fd04bf3c848ff42158ba600b406a82352286085493080d70056006c32588f30d1620ac27f84fd0296239c12f85610ea22152415c68b01ae0354930864b10c200b406a823501ae032424c88e704bf097c4158c3690c33b4c1cc91ce84bf028c43080a519e6027c2d185a104bd218643085a30b42377a430ce170b4a3782415c5a518b91d4604f80a1118e46d43a845d38ba608542ed856d105646b4479926101ae035432686970bb6473417b82f30d9e13346b445d3a2861a2c2e94751993232722e9c5d3003600b42ed820d0bee3f5c45145d38ba60354069834e8bef027c0518bc30bee2f041348bc48bef)) (q (ReplayFast.packedGroup 6 0x31f48ef90838c0a098281dcbb901e2064481d8c69007e3a1c03f503b9efa32045dc80f118e63fe463b83d71fae021c63e86ed03661c44817cf9b18c92f967be8c81177203c4639819101be31bc1278fad05c62f9478c4fad9772093c6398351050a03c45d68c69007e3da41348c6d03de3954724826718ee167c309909f18f13df65dc80f118e6064406f8fad1efa31940d98c7d0d7a3d7c637824f1f96206c1718761175a1bc480ad22718d13fee4d9809b18d93f2e0788351049e3f2c1a04ff981be172c8974fd781e2064406680df07ae117c3c982851fab0afc6374f7d9f5a06445dc80991efa31dc2d0846107ae1b6c383824d03ce31a27bec1bd029e05cc0dd84e502323eb406f8bb90e0e115c22e8c7b18f23df41b6819101be03640118bb9175a0b8c89c8c7500c239948ca911f0b8a453a383c1190132064406f87069f5b038406680df01b22ee405c828d05260a1c6368c7318de07bc8b481b50362319c6318c6502d239f47becc69007e09347db8f6b85c608ca73ec3471da923b603382910b46085c3ea800724a5202e03a802301ca43ec13f82a3053231b46358c6f013607947be822501e646443a3880b0ef60f7c8178c7b0c0e23b463c4e6381ea3e0a438c1ab0372319c4388c7c992b07c42bc8c95117631da64ac01f011a013463381ef18da3204146809b0af20ec423082ed0b7a101c7678c7b099a03e463e81991da52f0e30c91de903b0a34640828118de207470b4715978631b230ac285052631bc640810f08d63e82212c107052e08d42128e7a8be71e5474a8158884b1a5c631804d18ce311c63f80210072014c02a886518e20bdc6398b0718ea31fc63d83d9009a319c07c8069020e02441f98c7708a60d6c64a87910f2a3c843c487c919fa0e1c6368429114218547b5842518fa140c38a455588a20d74209404d809a398c63b855518fe39f463485f31f3f2c1c63d4e63820a2fe61f980908fc70fbc66f8e62858731ac2aa8c7f020a0b0c6408bf918de3f240488e7b18d20f2c02a824110ca1f8a161cc6b058631bc5fcc55518fe0914026c55518fe041458380911cfa31ec1f98c6918ee01345fc4f7d804616942d18c771ff632027bccc8108ae03ec2cf827f09b6318c03481a11ee631ac14e8c6d22621f2c31d86bd12153dce0d0806905d23b8c7928f0d0e8200441154ee3801600347cf4ea181f609fc151829f18d631b459b8b7f18d235047508bf29da7167c1e583c518ee01b47b94ecb813607940a8919118d2090c2848bb89ce73204067845708c2118c22e8c7b18ee31f463c8e730aea1862739c3c51d4a150c7394a0184d209245004e999d3e1de4171833e988f06540cb8c3798c60c14639481d8136172c63b806d0b7231fc07380d1019a033c064881d177204240828d5b18f6319c6378453050209a41258c371e5520762e58c770b7231fc073803f07ae093404186ed0dea20743b18c6f056f0a0413482b6903b043c63d881d08a6115c63b85cb190120760878c7b007e167c40e8c4718ed20760858c6701ce019c04d85cb19020a3478387d518c6066440e4e79821e31ec2298455103a31da70bc1071772042c633810f18f6039c0678e1718d639e473a82349d0f3b947b04e7981ce041c5dc810f18f6042c6338e1718d6033c7438c771cf208d2743c10b18ce041c5dc810f18f6039c8454e7981ce041c5dc810f18f6042c6338e170be231aa73ac45308aa31dc2728c7c9c2f026c0b48195051208fc69e8f071c820b8c22a845718e631f45f18c809c0705a46fec16318c5096e140826904b537860d1819f0332318c632908718cd377e1518031025a377c33a914f0d2a08ea6efc0310546170c5e0823a9b733bdc5e08e551c9231dc2cf85b9077a0f5c63f4da3855211e40de83f30221366e22a8f789b1f0fac63d4d7f98e23c0c6344d79802208926aec3f50b7e439c1e44d5b80de041c0724d4587aa156c63d4d3b832e0a143ea4cfd81360a2c7924cf3847e33ae63882fb18d5339e7df90ee998b01cc913807f18d200e40f38041006e3efc63a4c9d8342326663882fb18c532561dc90e90b3e16946408c6b222a322600f8e7a98bb03ec1e687af110d30e66198c3898ab06545cc4c3981f201b4228809d20be31bc61a825f1e4a30de0cc8195173231f261ac27f05020a0c1438c6d18d648ac6404c33879a31d402a83cb011d30c611e81e10506114c03680fb01a211dc2388c7d18f202746188c670332464479285a51e4231fc8ff83cd1cde31d2618c09d08a601b45fd91ff0f2e3c847708f250446068c0cf82e318c6421c6324bf797f631bc07d8249007e020c3768ef717ee31ac52f8c3097ef2fec63780fb049200fc04186f50ec61bb477b8bf70b3e30b4618cc8108e247fc63c4c2d98de092407d828722760adc60fc26918d92fde7c78c7908e22f5c64047e1820a44345dc8bfb049200fc61045f183e607c445d4547803a3a62026c35b17f6114c1db8581009a0d6c3c887890a8e17c463c45f3849a092c5dc8c1f18dd17c63cc86f70f2e1f845fd8c21177217c460f847118de2fdc2f94c2181ea020a5fbc5a11902169463582a500e61e6437b8f210046114c03680fb21262fdc5dc810501ca06440d58f25050a31ca5e4cbc90771307e2f882c38536041416145f19cf231d41ad8bfb1902046c2d090e918de) (ReplayFast.packedGroup 6 0x109a679c711017601ec63581911cea31cc6798c7d036e06b4631886d90da319a73ac1ab036a06c46338c6321ee055a679c45b18f22f961f583ae97930f7c679485181ee03cc38acc67009a2ee22f9c191036a06c438a8c6285db0a1c15c41f381e6489a0aec1ab036a06c4633902f18c501ee176807b17722f9c0f9407b85da037c03d8f07190231c417d82390b9248fa03dc15d05da06a463380f1036a31cc03d80cd01be01fc37a87630be608cc4d981e718da31a44288fd48be72f9c176415d85da037c06c80d3007e01046348c7503ce08d411986970606057467342ed85da033482e85f3190201ec0668c7f17ca31dc2d08bc897cb07cc2f980df0be208d421286970b8a31bc6388c81050e013463382e300f6064417b82f318e619d41a8881b0eba1dcc1a086bd09be31f2438cbc118e51c1e2f885bf04690bb62f98c8118c62ee478382ed0e0d17ce631807b019a037c4388235046617cc8f3859f0b720b8c63b8bc9177205a463381a7035a06ac87b8c7d18e62f948fc4bc998fe39ec048805300aa0f2c63a8865160e0d6c63d8453179121c6066801f1cf621c41768c6299e711547c14be58e261c6c794879917ca077c0f381ef18d231b45fe8269191339b46374be5846a479c2cf85b918ee31fc22f83d707791c1e63381ab18e606b463e81a718ca01ec43885f31902118c1498f5f0e0d21c663381ab034e07c40f7833085db2ee403d80f102d20bb464085f303ce07bc6348c6d007e01fc37686f50e221d8c4388c7310a23dea438c19117c91c5687b8f3285db2ee40b480f100f6064448c887105da000c002803f1e1e31a41438f7d1cfa31ba176c16900f621c4078819105da01fc005913685db3c1c033807b032203c44388fb71e0a319414981b118e507ce06f8233019a322203dc0cd01be0bb403d919703e63262176c1f318c6033406f82ed177239ec00f8be704650bb60f98c6301be3c1c6408c71213e0bec5d641f381be07cc1718715177201ec783816900fa3204633909f034e06b40f3912f21ee31f48f3859f18ee47e422f903a83e7033406f8233003e079c0f98e7b17723c1c84f8c8083e7037c11981f103e622ec06f8233003e033403d808d0796013463389b318da026c0f38c690472167c0c88c7705da16e463f824b18de245463d80f908a60ef4434879505163a546398be59e6606c487b491581be416a176cc7701be08cc00f80cd00f602344d98c6d013607cc11c81911902118414682ed07960134633840718f603e443447158e2a033482e822f029e31fc2128c6f0496401c6344715819a037c644823482b31184640407b8322037c5dc807b225e08d489d823918d2427c63682e3049233cc640809b051a31bc6318c7105ee416c7eb8c7b18ce39d407a81a721ee3c3a03dc91518fe2ee403381910b3e16e42df8c8118ee118403d8c63036a06bc0db81a918e6319463e8c6705261af404c80f10e1501ee48a8c7f0b7232042df8c7708c22ee403d8bb9019a037c11981e718d209247ea407b98ee32042cf819105c6056438d8799077a0efc03d800f00263c3c149828d0e2a31ca48acbb9019a037c1278fd48be7037c11a85b918fe479c63b823305c6167c0c880cd122a2ee41eb8be518fa117c5f38c630be60ef25f2c1b7037206b46318be518cd245663f8e7b204e014c7aa88651229427e63482491ef73dec637503b8e361e641de4ff98f921e52783cff91e0e319a7fcd03b18fe037c0b48c6318e23fe463582fb047208cc2de84d11d9d3fe648c816918c6136c63b80f10322019c0da8c73052606bc63280991e4a1d047908ff9182e0efc03e92549ff316a48434f079232037c0d481a70356318c6328c731e0e31ac40780f301ea3fe4637503b98e224642ed862d01be40ec6358f0718c60bec119823903e6136c176503b8b46091c14881912076318c0d48c6701e21f9c1eb908789b631da81dc291032205a463381a703563194639809905d23c447afc0f31ebe31ba783c16918ce01a406680df1e0e03cc7ea4f07835631cc14981ad18fa1af423181a718ca02640c880df1f821c343bb877b0c76167c11c913b05c60d0c6364c9588063e02438c62d05c6033406f8233136608e40f38c6d18d2026c1468f0710e232545dc4f0785c626cc636828d0136037c11981e718d207cc00f82390c5a06440668f07011a17c41e58c7708c221a407c8c7b080e0bb2783cbb917ca3c1c63f84610b7e31da7ebcbe518fe2ee40788c730322037c0338fd705c62eb44d9823918d231b42df85b9049231dc6408c6f08c233f4378923907aa3fe682d8c7a9faf2f9463f8bb901e231cc06f8f7d18d209246378f7b19020a4c7eb8c770b7e08d489d8c6d09ca026c63e8463198d3dee0668f7a9faf0644149846118ae331c04d8f9b801e31b41df859f22753df65f28c7f177203c406f81e7230e44bc63b859f0b723204230908d21e631d25f2cbb901e231cc0c880df01b2034c7be8c8117ca40ec1268c6918e2079c5d691351ff20bf417982e30b3e170c63b867507ae3f5c63e81b318ca43dc7cd91390e363a5463a87990de6339c04084b500121fcc1dc8c7b08b243e281dcbe51efa32045dc80f118e6064407080df00ce40ec1718ed518d200fc90a8233136601fc2cf85c90b96077c63686ed0de23b3c63b828b19fa3ce484f845f18f2))) (q (q (ReplayFast.packedGroup 6 0x874424901318da31cc04d819705163c9437891e511db05a45cc485788fe10a4413c5f31ccd1f9e10e847918f22284228847e8e2b11d403d829b1ab6006c0118bd318fd1c0e14180f7032a078411287431dc21f242698c7d08aa264c2a98b9b013a31b463c86131d4a17ce281853a8587167c2d28c7f08123e52148c2a7104d090663581e118ee009c3a387411dc21e6423082910b5201ac0268c6711a60efc63a800f00aa090463e8b0718f6087462a8e9e8483013463381991e4a039c046422785363d02110c23d048a31a473b8c7e836f0f3479141b198ae0eda0aec07b04fe0a1c6ad8c6e81b309041228c691ce231ba05ecee1108901ee03d8bb9017a0f2c48a407b817a0f2c06c8c7b043a06dc63b807b18d603841ed83df18ea31fc82c84d30b3e16dc26d8c7d1902318c6278f0705223dcc7768c730362319205ec0d918f602f422a8c7d036e05462698c76817b036463d821d02ba08845dc80bd01b231ec10e81b718ee01ec6358191019a0fcc28485f718d2054463740bd81b231ec10e807b18d6026405e8c65035e06c46318f7318e508861108c6701b231ec10e807b18d6089c04c8003001631940d781b118c631cc0b4885720f9089e06c8c7b043a057403d8c6b0322089c63f82470be61c0a113c1b718ee089c64085b718e20fc47ca422781b231ec10e81b718ee01ec635806b03223c1c1488f250de202040028eeb1fad088606c8c7b043a057403d8c6b03220b0c0d481a703562ee46318c6521ee31cc04c828f05d21c0c78782431e0e31bc5f48c80843b03d407c871482bb167c0db8c7702ba2ee41f981b718ee03840668cdf079105762cf81b718ee036463d807b18d601ac0c880e102ba089c1e483af06b20d9463c8c75013a444c0208f251f061e2c123838718e231fc2bf902282bb01ec635828f044208746398f7511da0572113c59f036e31dc03d8c6b03220fc41f28c7f18ea091c3f3804119023e0c04d809d18da212463c41b780f631ac1138c63036a31cc1478191035e319404c80d918f606a463380f9036e31f40358f5f17720f542298fc10f923c94790855301c2037c73a853e9ebf3d7c48a4f6d879a40e27afc0d918f6114c1138c63035e319404c819100f631ac03581a918ce03e40da8c73051e3c94790880e9ceb0ef460b86bb0b3e193c640480f879610241ff8c7f200631d2113c0d918f6089c63380f908a601ec635806b032203348458bb91cea31cc0d88c650132203c7af8f251e420ef41e580909ebf203c06c8c7b044e319c73a8c73037231f42a9845301f2422c5dc807b18d60644070829105120a0c6408c6d18de3d7c1e583ff077a31d43ca8f210f921ebc29f847f0d763e144504f5f81b231ec1138c6708a603e484585f71771203e06c8c7b044e319c22980f921162ee403d8c6b019a203a73ac0d918f6089c633845301f2422c5dc807b18d603341478f73101f169482e8c7e844f036463d845300f631ac16181a703562ee46328c7301ea203a06cc0d918de089c8388bb881b33d7c63f822717720134633807b18d60644122828301ee03641e583ef07f631dc63a85a506b6254c80c8e7481b301ec6358f5f18fe09141138bb9019a0234010801d0a123d7c63f881910ca036406992211aea2932627c45f189e31da7afc2271772101c48ac0cd0121089e48a8c73035606d40d88c6718c643dc113886d9d2a055a113c22718fe245463981b918fa3dd40da8c63036243dc0d58c6701e23d7c7b68c77189e319404c807b18d601ac0c8886d1f81313e231845b1902313c63c486d80f631ac06f828310d93db648a8c730362319404c81b918fa06d46318f7500f631ac0c880df08be37644364f5f87960fe463a804110ae2362627c36d0d4924566278c630352319c07881af18ca02640db8c7d00f631ac147806b0322136c63b845f0faa1d7448a8c6f0486206a627c22718fe03840668c4f02d2100c679cf8118cd313e03d8c6b01be313c121886c989f01ec635819101be3904079886da0b631ba113c07b18d633cc43680f118ce06a463181ab18e6089c7b68c76844f0ba412385a507ae3dfc00a822690db33cc03d8c6b048e06444368c770b4a0f5c4a985f3851e31cc7ba85f311db3b94043486d80f631ac123886d18fa33cc0c88f5f18f202744768f7518e6313c3a08f7d1faf136c6314f7d851e0ba411180111e193dd60d581b518ce05a463148ed9ebe31e404e807b18d6091c4368c7d19e6064406c80d311da32047ba8f6500fe31d401c83651cca1a5426785c11ef70b5c33a4f75813a01ec63581910dda1bc43908c4f18e606d40d88c6318ca43dc7ba4f5f87d63d7a3f3c24705221f9a7afc36d00f631ac123886d0bb603841d78e9b0b3e3d7c63a804107ba020c3768ef91a8231b47bd8ea502f6449a7bdc5750c2617427afc0e1019a39f2679c07b18d6091c07080cd017621b463e845b18f233cc1e583dd18ea39f621e849699e7246464080bb10da31f422f8c7719e61bb422d8c7906da020c01c804107d631d421e82c51fe521b603d8c6b032206dc0dc81ad18c621b46394e75818a01ec63585a508be08a463e81b70372318c1748c7299e73be43908711018a01ec6358cf30b3e3504112822918da004473a8c6305d231cc0d5815718cd39d60c880e1035e06dc6328c7d08b631e41b686132082) (ReplayFast.packedGroup 6 0x4ac743803105f63df411b42e5849e31fc63882fb046e16f491442178126033c82440278126033c00e802704862dfc1228bb918ee201c63f402790a2135c63e846311c201ac0938c6501323a1c7928f211d3e3b8426d8c770b5246940134093a10e085c64082e50056009403d809301ca039c2e68c6b024e319404c8e870b5211841b18c67032642b48d3436381ce01348868bfb17962ee210bc4150126193c03d81290256085c63984eb06c631e483984e918ed0d8e30783630ce913ae20a80930c9913a6015802500f6024c07280e70b9a31ac0938c651d0e044c22c88d500d602640cf8fc11dfe306220ac02b004a01ec04980e501ce085c63985cd18d601ac0938c65013204ac0948e8700661aec36386c90cea31f40cf84e918f2116c2838fc10f921502172c02b01261734635812b025200cc1a18c7f05ca31dc1f88e9285cb00ac012807b01260394073821718e61734635806b024e319404c8e87022600cc1728c810b522dfc2308c6f1ab630340878bb918ce31ec0c98c711f823a7c60d82f91dfe1f2c63c90b102f21aec281863d0c0a109a172c033024e04a409580930056009403d80e50b9a31ac1a18c7f118e13ac073821718e601ac63280991d0e0d8c33a84150d9231f40cf8fc10e1a1f243d282e518f213a63078b9e882b01ec1a782f918e10d8e3638307069d0b960cf835f0a0e1054302916f0d761502049c09300f6087463d82e5177203c4175cf3118cd0b9610e8f9e8127085c639809318e20be44064093889e03442e68c6b00d6049c63280991d0e00747e08e9f1e4a3bfc7708f2105ca3204175846d08ca31dc63d85a9012600540138b7f1fa9024e22780d107721fcc1e5809317710bae0938c6501323a1c22785cd18d601ac7e08eff022631e460c88d485cb044c1754217824e3194089821706c63bfc17282eb88ee11c47a08c7c85cb0d8c77f821706c2049c63285cd18d604ac094802b00620b942cf9073118e31dc63f834309d20bac63644e9833a3a1c089803303ca2e6c6a0817908b21cfc2818c791e52420c213434380f609141238c6f1ab62ee2175c2670c22351a172c3631dfe085c1b0812718ca06742e68c6b025604a4089803309d6363c1728c7912b2410474442e58066085c6c78361024e319404c8e87033a1734635806b025204ac2758e9f0ea60d8c3bb8eff022600c45ce84e904ce194463686bb0d8a07941a18bfd0cea1d340bc82eb05ca1594312850489d301ac30284e90cea18444094d8f842e0d840938c650b9a31ac0198129025613ac1b18eff022631f47a08c6512b22e7e28c842692b301ac30286131027434c63644eb902631f422f845b18ee31e473a84ea9027139c63b895908b231e21b1c21706c2049c632819d0b9a31ac0358099025604a474380331f82204c63e836308a6139c63b4363806604a40958217024e31940ce80991d0e1734635806b06c23f04015802500f6113c072881318fa1d0c0188c7b1f7604246378bb904860d8c63b845918f225642cf8d4118da184c13349598c96193c30786c50ce9204e22a845f18ee0d8e8398d8f23150d86012802b00f6039c10e80e508d631ea10bc12718ca17346358025005601ec640821701ce08740728c7b08ce11a42328c7718fa31e4283912b1ff2204a10bcc81024e31940ce85cd18d601ac04c8e87173a2e7c7af8ead1d3e3c947708f2109b631dc2d488d3182e0efc63a83cb002a0d8c1b0821704560bac17291d118e2199c5dc87f907ae01f434e8c7f0d5225627afc695024e0ccc0958129006219d42ba826706613ab6094812708c6118463e8ead18ed17365f38f5e8b8b17142e686749efb39dc64084610b3e026434a86750b6631fc1eb880d0db53dd601882349ebf00c41194e87987a09fc0188e8704653d0660c8c789d0f30f47438c81052621c2791c15b1d2e47fa783c3d518662ee2743c02b04fe009461e8033003a00c416b84b1046a39de2e191ae987b31ac250c28918da0a3c1918c7285cf14cc2508f3b18ca044c09484b109b6137463b867507aa0b9c63c8c3d23fd0b9e79d803305f2128413f82e71cea35866b0831e9ceb11c430791269c2f069440682f918e5366e0cc8d9a94cb17f45328c7e99bf115c230845d18f631dc63c80a50ffd0d0635d8c67032a0b8c07380c918de0a9403d807702d2044463882f718e618541a88fcb068231fc3ba85b90de244bc80a4c5583421bc4034821d19fa31b43768ef7029e002c00987d5051e0a146358c6f18aa2ee489d859f0b961fcc63b4c5583de44ec4d985b908492fa60d0816917a63a1c10fc21d01020f541ef8c7718fe087c45d4bd3834201a410e80030012001401f815518d21c6c78a91350f32167c3f98c770b9632045e1c45705263c9248ac24323e523b663b88ed0b42102463f48ed98ee0d6c22983cb07720dee79087af17dd018e63a8c7706b6114c03680a50796087403d846f122a32045e98c6700c601bc0838d5b1f423e9414c8c6b18da31cc2d481971e0233f2031c0a508de24546408bd318ce31dc63a847900f62ee420588ed0b3e16a46359135052e3e8410f8c6900c644ec58f823518da00c470b8bc306f6318a476c453043a23b25e9c07b02163f3a48acc7718ea0a6c48a8e6d18cd245603d846f0536356c5dc8453043a24542cf88ed91da423248ac45300da)) (q (ReplayFast.packedGroup 6 0xa4463e84e9025631ac0498c77004e318c0348e87003a06548458f2517723c84407415b852231f405e84e90e2e31940498c77004e318c00e802502b631bc7e28c7b084a319c8458eab1771109605e8c8902b7024c63b812b18d616a41488c7d017a13a40138c631d0e00940158b7f0e7e0654633804d1f722ee452f8c7a817b04ac635809318ee009c6318e87084a02f43638c810b523dcc6398299053e31bc6368b7f1d42350463d87470f3244ac4698c791cbe31d205ec0e3025631ac1488c7d012631dc0138c63022602dc10e885118f631bc258829b052a056c6408c6d0e3216a405e46c7825631ac0138c631d0e044c15382a118e631b40d082e91f6510960958c6b052231f438b8c65004e318c74381130a2631e404e84250d8e32041538c7303423e62363c4250e2e31941488c7d0a2631e4281812b18d6024c63b802718c63a1c2d48f73225a31cc303829f18d91096071829118fa009c6318113016e08744288c7b18de12c414d829502b6320463687130f3e1b1a095c80718ce01345dc812b0b3e009c6318069084a0a5c63788511d0e0a74636809b054631cc0d08f251e421c5c632812f025a024c63b83bd0d2a0f5c3d24807884a04ac14e8c6d01363a1c14b8c6f10a2009c6318069054631cc0d08f251e2a044c00e815717723b4c04746c78e2e31940498c770a06144c40a8c788257109414b8c6f10a2009c63182a318e6068414e8c6d013604aa212c29118fa1c5c632812f025a009c6318e87022600c42748425190239dc1b0823b05c63c340d08ddf18e51096363809318ee009c6318113006210945dc83d51eea167c1de87951d2a08cc17188b910e1109638b8c65025e024c63b802700660074012802b006208cc11a916d0b6631fc212811b18dd1e9633a85b318fd1d362a8847e8d8f0a4463e84e9004e318c012802b00f631ec7dc846918ce03940ca8109177205a41488c7d0e2e31940498c77004e318c74381131dd61e4c04e83d118f231d42898e5e89d30094015807b01ce0874072846918f50a46018829118d613a41518f6b052231ac27482a3004e318c0d1871718ca3a1c08986c71e1a026c1b146c780621b1a274c29118d600c4274874d10a231bc14b86c78d8e167c11a474d98e61d340498c770226009c63184e923f21c6c3cc8f15052231ac0d1871718ca04b40348e8700623c3467e800f18da0efc14e859f21a208ea3a6c09318ee044c0138c6309d247e438d87991e2a0a4463581a300d23a1c3a68f0d19fa3e6a3a6c71718ca04bc4288c6f052e48dc2cf86c689d30a4463582e3004e024c299871718ca04bc0188809046d0a460138c6305220ba43d28c7285231d34637809318ee0a4464085a909d2009c63181a31d0e044c3638ee31e191e963a68c6f012631dc1488c810b5213a4299807b05c631c46b0834e89d3009c6318113052a0a646368c7305d213a48fc42918e9a31bc03d83610522319c08581d286c31c5c63280330f490a463a68c6f05360d840138c6303463a1c0898eeb1e1a05a41748bb9052231ca3a6c02718c6068c0498c7700d23a1c00e88510e9a2ee40268c67100e1c343cc880f901e023a403c09b100e31b2409c5a916fe1cfa403c71718ca009c6318113065a31cc1748bf123f11d36428802718c6068c0498c770e2e3194743803304861cfc2d485a5190231fc3a687a5813602746368c7908e2184c0be84268e9b009c6318e87034631c40898f0d05c63dba39fd0ad126a0efa38bc02b004a009c0b98033003a0b5c67046c7812631dc0138c6302260094015807b01ce08740728c7b08d2119463e8c4318f11946151864d978208ca31ec10909a631ec22a8c7c8b9b172c2e2c919190113ae63990fb18d912c60138c63004a00ac03d903d021e31cc7d082e918d5024e0498415a00a31c21b1c32d18d9024e0138c631d0e044c049844f08e611b42338c7d18f231ec0d1809d043a3c32049c01d01260d8c63d84151a622ee220ac41518de0d8c63d8033012612c41e4802718c6044c2698c7d0346056c74a84eb02d2319c8868f8089d721442cf802718c63a1c8998c6b0b8a172c0968c8118ca118c776441586c631ec019809307920094015807b082a043c3ff82271f4a39ca1b1c90b043a00cc04983c90b3e12c40138c631d0e044c0d184551e1a02647718c6518d604b42e2409389d63a5437983f317721734635836318de0f941f8809318e918469038c7e86c700c403d8415052e0d8a2e6c3f3177213ac74a86f30e323b841e58e870a82173463780bb082917361e58e870a0a091c1f88c7e8a0b1414041454184862454282c007044513ae0138c6309d6068c48544eb804e318c089815a882b009c63180691d0e044c0198415052e0a6414a8c6b18e631b40d0809b1f1a3c9410e8c7b07d60f242cf88b909d31c5c4224415804e318c743811300660094015807b01ca1ffc6ad80e7021631ec5dc8c6702d206540aa8f0f1d2a026400186f318ca0204096812f07960f7c7498c7e86c7337c64085cb04690b965ed8c7c842f11cc2368c7d0a0e31e2095ce87022600c478682e3046d024e8498c7e804f024c0138c810542049c1538fda804f024c0138c6f024e0a6414a8fda804f04ac0948031004e31ac10b8c770b8a057c11b4217804e31ac4288217177200c4094812b05ca31c40938c650252) (q (ReplayFast.packedGroup 6 0x31cc3758c6487eb08f463f802302ba013463382bd18de214417a881b18e6246444142f580d608f463f802300de00743b0875d0e8242ac112918f18f2077c634836d00a600da161c04d18ce007440d8c731e7631c2120c28308a60f4c2d28c1d0f5e3c843a09032847b0904640823d18ee0fd43528021011d08f61208c8120be31bc61a8b0718f608740268c6705ea318c0ca806908a61024362921f23a23aa463a8c69079a08f47928f210d8e1c5c1618c6a847b026c43f8c6d047a31ac2dc913a8d8b013463382f518c62c1c63d821d20be31bc61a840908a606543b986c510d11dce82f8c6f186a0bd46318b0718f6114c0268c67032a0874204800f03621b161e691d118e9090682f8c6f0ee631dc5838c7b0d8a31ac5bf82408ee72c1c63d845720be31bc61a821d05ea318c1fa8c710ee631ac3ba809b013a02646368c7918ca0ebc2cf8f73065a31ca3bac90b160e31ec10e845705ea318c034905f18de30d40268c67032a1c343e683f50aa61b842148775104e31e23bacb0718f6474488947738b7e357447f85f106e23fa411b42f585ea31ec203c4070212024217ac8d509b6115417a8c6f20fe31d438c821d18ee0f341ad878f076d0cfe238829b1ab50bd600e807b067e31dc63883f50122058c04780d109c60bd40108e92867f0cfc63a840180aa100238cc04d18ce154c46a433f88a60f341ad8c71009a319c00e807b02c63cec1718c73076e1e543bb833e8e2f114c1e690008d8b10240268c67187231e4229905f0122409c04786c718de033c0688c75003e00843cb8f21050e0f3411a87cb0f5e40ac2cf88f6848331dc08d8c7f08121b146358b37048231a2362c11b18fe102436287611e421b1e2298091204e023c0678c75003e0f341ad82350b3e0ee2362c04d18ce206c6398c7105ee3dba282c04d18ce114c23b8c7d1866154c60e43e798ee31ac1f38c690d8a320452f811b177231fc204824087cf0a0c036821d089e2cdc640847108ee31e463e809d06be3c1c77a801d00f606640d18c6718c601345dc91ff0f2e1e6477086f707ce1412362c283055211c463c847718fa3c1c04e821d089e30c45dc803f17ee3e0c326c19918cd16be640847118f211dc63e8f0706be0274036821d089e07bc63682811dea13a61848de0884b31bc428847508da320463c823503ce07bc6348c6d04964422184c1a3034a30da14bc21d05460a741528c7318da32040d0809b1785006e638830918de0a2c04d84e501e20b8c17d842518c631ec663810f052e01ec2278cdf1f42006c64043098516095c04d84e5188e03c4171807300ce00741548309049e092463f8c691d32079c22785af0d8a02042748c7500c21932362c44f00e6007401c804118ea19368ca920718f2116463b45af8dda1dcc19f44e987960f446278912861331bc5e08c731882139462382e310a20074167833f0eea1de43788f19198a0c2463144e582d23262258cb1f0216319c0878c7b090f31c4212c2e305f60bdc1798c6317d231ca1f3c2e302c50d062b7859a852300fc14388511796020c63586ed00e63ce403d828721d62f2c636920118d508860b184d109ba44a205ec22102122ee41488c6f18fe11ac6388361068231ac121828318ce214400e807b07ce167c2db85af0b6a31dc20186a90c0602f436a83d118ea164c63481e1044a3be4376922702d2380c63182f521fd02f605e8c7d005a2e621f3cc7f20ea31c21a0c0cf0b7208e432782fb0682318a110c46b18fe01ec212829118de0a0c63f822118e20d84633885108d6100c354849b0c02156c2cf85b718fa31dc05e81990e7d0886235807b07ce31ac12182211771109663583e7854a16e48bc4361821a11ac64a42ed86ca0f9a148c29b20b5089e14b864c841717c411a415b80f601cc9008c6d0dea1d8c376879d00ce008c0728fa1054a0a8c6378c8118e62144127845d21560bb419e886a825f0664892412b87c631d402083ed18fe008c1e5846700ea01ec07287ff090e039c6378d4d01061814376879d123d02f622f8c7707da313a05dc02d18fa117c63b845b18f2319c5dc816907d6313c2498c7f087a31d41ee890c8127043c113402d98ce2ee401680bb236231ba016c01b00f6024c14d8fba80370074016801b005e02940118c7918fe116463b85b707da3a3a05dc073017a31aa049cc67177231bc013844f00f6039405e8c6b012602ec1a0855b05c6319c5dc80270186113c03d854f0256140c87b8c6504163d8205dcc7306a22ee40138169017603147d68bad18fe31a42dc8f691c92307a049cc67177202f463580270d92156c049812b894631e422c8c770b96139411a4093a1ee024c63240bd8fee20c41718be318e5024e06188470a06082c0ab4027854a0a9c635883118e50076019809318ee1c5c632812d025e0074227846108be11642298c8118fa31e463d8513084e183c33a86c50ab6128a00ec71718ca009c6318e8702260094015807b052231f405e815b19020d8423b80e5003a31ec8868fc50212319c6378bb902d21b4a00ec12b003a319a095c09318ee04ac6358bfb005600940ad8c81052231f46e08c6f084a01345dc88670b3e009c6318e8700d202f42748361203a06848098c72884b056c640812b18d60a4463e802500560074633804d1b822ee41218c6e803b02f40ad8c8106c2) (ReplayFast.packedGroup 6 0x31dc08d8c810b5e11dc238823b18fa31e4171830919323c8c8ff80050f321bdc10e43c3809a2ee463f83df0572093c1fc8c77078628a21fcc59f089e01345dc83df057201ec08d8c8108ee11c463e8c791f1e3c843d78c1d17de15440ed8c6686e70ae40268bb900f61c1c63b845306e6167c2dc85bd0b66320414383f5042209246348c710fd63c0c5d682fb0c7618dc63982f318c6181435e8675034231f460d8c7908de14447c34211809a2ee410e8039008200fc63a8c690b26079c10843f5809a2ee43768ef717ad0dce3838c7705720aa40268bb900f644bc634803f0492087437a8763185a08d42d79178867f31cc17fc2e91bf90bd630382608587385c0d18c6285730af4637424587f239f2120c2e3101a318a11ec48718cd08761ea8c20811b380c63340898c0e11e422e804107b6228464b857f0bfd01ae767823480c70f5c36a404d811a167c0268063058631ba031c04d011a167c0358c7700c6320411e8c7f004601bc03d808918f611ac40c80e518ea0a9415083cf06b631ac636824520323502044c04d011a167c0358c7700c6320411e8c7f004601bc03d845307a6022415280e508e2141463c87af06be3c02026c08d0b3e01ac63b8063190208f463f802300de00740678107021231bc63d845307a6087463585c9009a092c6348c7100a62eb40f382f3006e39dc673835906e631d41dc8c791e423172026c08d047a31fc0838c6f021231ec0358c7707a6114c2cf804d18c61c64120404d847a31fc0838c6f021231ec0358c7707a6114c046859f009a09064738c1c809b02340318c81043a31ac2e1810918f6041c63780e70b3e01ac63b823d18fe013463385510aa631f41208281050a31b463989b3108e0bfc8b94241832a0f4c229806d04823bdc3ea800f077109060ca83d308a61d7415c81c918ae0ef210ec06b18ee08f463f810918f60f4c229810718de039c06880cf011a167c011804d18ce0d0c14182f5048102360358c77047a31fc011804d18ce023463585a5043a033c06880e7020e04241a18c6f18f60904141845307a60bd638c91dd12a508760358c77047a31fc0468c6b0b4a018c6408023009a319c037807b01120874637408998d601ac0318c81047a31fc011806f00f6091404480e508d60f9c63d4089847a31fc122806b18ee16940318c81009a319c15082a718da31cc0448d40858701ac63b8063190208f463f8023009a319c037807b043b024c14d833f18f6039463c821d08a60f4c23b835f18fa0ee42a98f210f5e11fc889829980aa39ea046c0631902013463382a5242a44ec88a912f188e31b400f8c691cf6026c0358c7700da08f463f80e7020e04246378c7b050209a412584531e5501ae0318c81011a01ac63585f1222901ae11e8c7f00c6320438a8c6f00d6042463d82c318d2092c0268c6705321ecc3b1881b18e61ebc3a0808d10a211d414181e117e6088c63682e31b462f4485883c906523fb2161c05307e6023a14cc08d047a31fc0318c810e2a31bc035810918f6214423a80d907e60f22046c23d18fe018c640871518de01ac0848c7b10a2008c037801d0b3e172c6358283048a02343b087650e821ed411281df03c231a4029820b806e03661b2836d18ea31e41ec8886811b0234636806319021c54637823d18fe172c63582450b3e01ac0848c7b009a319c1618c6301b21c0c63440d980a63d5a046c06319021c54637823d18fe172c63582450506167c0358851009a319c6a087410ec20b0c63181950c7a2e6a035c06319021c546378475047a31fc011804d18ce01bc03d80e504fe0a9415082a718d631b4639824503ca01ac2cf822501131d043b0881a80d70134633806319020a9c6398197054231b404d871518de08f463f82a518d60914035827f10a2022463d881b0ec21d743a087d51dbe115417488e880c708f463f80630b4231dc2d18c6b0b3e0234067820a811b08f463f80630b3e168463b85a318d60fcc04690e71129022608487e280c73e7c0448c77047a31fc08d8c6f0bee022463b823d18fe046c63783d3043a013463383ff18ea1c5c4768f2118fa1ebc031888718f1022611e8c7f01120344233846d18f631e414c8c6f01b20f0c738882b18ea111c8898f5510ca0f6458a40d9811208f463f829918de0bd41f980d921ce31aa17aca5108da31e42338c7b01a208f463f83c31ce220ac432844722263d545194299811211b463c809d009a319c2398c7d0332119c63d8553043a113c06882870532294444783c30dc220ac889429985520344071823d18fe09141258c6b18d210941e18508811308f463f82f5011231bc122824b18d631a40aec1e713d5022617a823d18fe008c0ae804d18ce01bc03d81071f4a356c7d08c6d053231ac04d81e5011231cc03580d918c6065c1f782e918f608ac10e874117850bd611e8c7f004601ec17a8c6b07ea31bc0838fa087eb0bd463585f1009a319c3288c73032e0d445838c7b08ae31ec449888f1db90bd611e8c7f004605740268c6707ea31f40cc86c518e61b1c637885105ea206a363c3f518fa1b1463986bd009a319c0cc8463047a31fc011815d00de01ec0838fa518da35045cd8743043a1f2463d83ef1f26126a362c463047a31fc011804d18ce01ec50e8c6f0532356a1fac23d18fe008c0ae804d18ce0fd406181970326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f46338d4503b5054e171801d00f6054c6fe4063805e31ec0268bb90572214400d8c6b0506090c08d8063017a320436a83d118ea31fc78f8c7908ca091208dc5a902b502260448071036e116422f8c79023631f20dbc02f18f60ae400d8c6b050601345dc824310a21cfc409815b8b4a02f4640411b805e31ec234804d177201ec78b811b07960f446a289670929046e0178c7b0572006c6358283009a2ee412188511796320405e82a10b4a31b46a087471df21e6437683bb00122452044c02f18f60ae400d8c6b050601345dc824310a2318c044859f0236320405e802307ae018c22f8c7d005a157c0ad8c7303ba3a0a0adc24305d247243a18ef91d2a1bb445c80051229046e15c801b18d60a0c428811a81130ae400d8c6b050621440448c8102371184409408998c600bc63d82b9003631ac141804d1772090c05e846b0b4a0f5c47288671ec63cdc63c8c7d005a157c4248c6d1a823be4376909318ea0fdc21e8494805f0ec415c801b18d60a0c0268bb90486214403d8a5f07ce0f542298c810daa167c0178c6d01460a84072807118c6046c4108088823706840ad8c72805f006c635804d17720ae4121828308a621441ea86d50b3e297c64083b107ce00bc63982a70236056c63190550142235a0adc1a3202631f208dc01b18d6026c229804d17720f5415c828304862144044c067203900be00d8c6b03ca026c229804d17720f5415c828304862144033901d08a601345dc83d50572006c6358283048600bc11187471df21bb448a800920d900be0d0824080370ae4428804d1772019c017827f054a0a741518c8118da31cc04d801b18f6115c0448c7707aa046c0ad8c7f18d2079c3f5820b0b3e18ec31b86bd0c0e31f463c90f30c1a06dc63a420b857200bc1528c81003631ec0448c77023631fc1058f9518e10226105801b18f600bc14e8c6d054a3204071804d1772084490385bf18ea0ebc0448c788423082c15c801b18f601345dc8c7f049e0f7c514420b805e0a9464082b9003631ec22b829d18da026c1518c7304fe03540398851009a2ee41e5815b18d2079c116821118ee0fc463f890b009a2ee4033801d034a2f243ea80390f56082a108c3cb08ae21440268bb90422167c478823b03ce01cc0268bb9003a00e4020803718ea0e3c1094211823631fc1fa8210845b01345dc82b9049e31fc1f88c77061231d40268bb9057231c41278c7f10a200bc1528c81053a31b41e5815b18d2006c63d845700ce0d6c11688f105f6318c03c8296845b01345dc8067003a01ec2cf85b30fe60884790829718c5006e01782b9009a2ee400d822d049e100c63f422d84fe0a94640829d18da0a8c639822d01c601ec14882610eba206c1754261813621440268bb900ce01ec79c87850f3a1f5469d8639034a067463386bb18fa31942af854f04c2128c2818015102e31e2148c2a50b8908b60268bb910a20f2c04d8067003a18143038c79143e31d402080830dda1bd43b1881b18e2319c7e18c6303421f5423182e482b700fc12480830dea1d8c15b401b805e0a7463682a519020ae4428804d1772006c63f824f02b631a43af82b70c0a181c3b08c790de2287c8498c7482b70ae400d8c7f009a2ee41278073003a079c0ad920d18ea0f74514415b83ce0ae40268bb9049e00bc14e8c6d054a320413f80e301aa01cc00e8c790c0e056c8498c7500c200dc1b2836b18ee187c1eb8a26803700bc14e8c6d054a320415c801b18ee16fc83383af06e231e430f8607045a23c47f488ff18e108b6636804d177231a412482c2803700bc14e8c6d01360a8c63982a5190209fc15c8851009a2ee40338461003608b463c8a1f06ce10f472f860523ea0eac47a80611d3e31a43a990ea845b00bc14e8c6d054a3204303801b054631cc07182b910a20aa40268bb9061208b4634874b05220d447e98c66861301345dc824918d208b60f390f2803701345dc8c7507a208b4017829d18da0ae400d88f1140231a200dc04d177200bc14e8c6d054631cc00d8c6718e21aa42b084c6847732747c1422d805e0a946408461053a31b404d82a318e609fc07182b910a201345dc859f0b6608b41848c79048a31d4020835b07a208ec84e4309990231b404d804d17721034303835f0c3e08ec51383d118ea43cc63482c384d2281211dc59f08c221440268bb900ce007403d824918d231c48798c7507a20ee479082211e4a0684631402f80e60ae4428804d1772019c03d823b18f63c5c63c809d005e31dc161845906be093c12480bd18d231c4640912f1e062eb417d82870b3e31cc63181a10dc900be11d8c7b00e601ec23380e5005e008c63f85bf07da419a161c23b18f601cc15c804d177201ec1618c7d08d248040728c6d004602f4640860706120f2c1488c69225e1aac446430988d201345dc849b1a8a2202161c23b18f60ae40268bb9003a01ec16183d7017a3204184828706be116404e8851009a2ee40338f251e420efc1438851009a2ee403390ab0dda007403d859f225e31a49138f3118ce139470142c388b2027411d8c7b00e60ae4428804d17720b0c05e8c81050e13a436d8f830b3e00fc8978c6886130c240d18dfc85870ae40268bb900f6008c072846b190216841438f63058631c211dc07305720aa40268bb900f60dcc63f8023049e0f7c07283c3084a) (ReplayFast.packedGroup 6 0x202105c1f50132319404e8c79013631b400582e3004e318c0d0801b009a2ee4105910d18ce05a45f8815484170aa400d804d177211e41ed811104163bdc10886f70f6a30742a881d68423006c067804d1772076c849824918fe44ec63491870421082e0268bb907b6006c06886ed0f56424c63f913b18e216cc34b82f30cea40ac28a8429230507d6171802718c6068400d80e7019e01345dc80670faa3c943768f21041606dc0fa8c6f18ea076c849824918fe31a48c3912f042331dc2cf87168417006c073804d1772019c63d910d021e319c8478c6e83eb009c63181a1009a2ee4033801b01ce1f5437680d10196032400e8479036e31bc0888c7105e60bf40ee8c69007e09243f08f8303cb31dc1ef861083bb079c67341b7803601345dc810b0479038e07187d51e4a3c3c3768741000a00448f28081045631d41ea859f20b231da071c01b021e31ec0138c6301ce01345dc809b001631b40aa8bed1d2a31d437991e48113009c10c8be080c713e419040278036039c0268bb900ce007403d8027021e042c63d8c6700c63bdc0db80891c0613946388c6b05f2136c6398c77032e0a3c1ea88d0811302240718c6a836f006c73c80268237154c29f408997ce009c00d804d1772038c63584b10d2a0222071d08700c63bdc00d80270216319c0878c7b01ce01345dc83d508a6305c8ff83bd190231e42cf884918da0a243c9819911a902260318ef70036009c0878c7b019e01345dc84b10b3e45ec2718c771cf23e22031c01b004e01345dc806318d612c434a84d11d9e3d2c67580638f561bb40268bb900c6091c11f8c7f18d231c400d80270216319c0878c7b01ce03440268bb9003a01ec26d84d109ba135c354822118ee07b463e858f07aa114c879855308fe31d421487e714ca0dd42ba842280c7006c013810b18ce043c63d804d1772136c26b8c7718fa114c0cc802f051e31c41738c72804f421c637806318d60a0c0268bb9048602243768ef71df2009c071811b044a00541dd40e381121bb477b802718de018c6358283009a2ee400d82431df2007463d811108a60edc00a822305c63f62013c0890dda31bc0318c6b050601345dc83d518f6046c26b802718f9022600e807b02c631bc0318c6b05c62354141804d1772090c00d845f005e0664633910d17f608742a0800920da1d1a017c01b01ce01345dc80670e7e046c63d83d5005d018e00e807b17ce058a017d01d00060872013c45f1dee006c073804d1772019c1de83bf07aa003c886864d0fa9006e00d802f18ee018c044401b836e31ec013802f18ee01d415c801b18d60a0c0268bb90486214400e807b03ca31b40718c7500820f6c0ed8f830dda02740068ef918f2088c23682e321f60cfa071c1e518da028c0db8c7b004e00bc63b80750572006c6358283009a2ee4428806700f60d940718f25013a31e423690fb01ca31cc1508c811ef200bc63b809d18f211b400d8c6b20b223942d18c7e81c7079463680a3036e31ec0178c7700ea0ae403d81dd01c60f2487d80e518e60a847bc40e38e8201345dc806705722144013801b18d60a0c0178c7708da31e404e87050e46090c07181e518da01ec1058c7303ea1aec1a782e3065a088c6328011042e05e20fac2b9003631ac1418851009a2ee40338027005e31dc2368c79013a1c343bd84751902038c0f28c6d0c72181426784d903e9082e15c801b18d60a0c428804d1772019c013802f18ee11b463c809d0e1a1f34121847318fa44943ae847519021af440d853f18ce154474e41e5836e31ec013802f18ee0ae400d8c6b050601345dc824310a2019c04d81e5173644c4792859f0ea61bc40ed8c7506ca07741d7918b18f20bd464041dd809a2ee415c801b18d6090c0db8c7b0de2076c63a802f07ca31da0edc04107b630820dbc027005e31dc03a82b9003631ac141804d1772090c428806700f6119c0db80bd004603941508c6d0136076c7928b9b0de2167c8498e6518e9076e0db802f18ee01d4233807b017a008c07282a703b906de0178c7708ce01d40268bb90572006c635824310a201ec10581dd21f631b4108859f1cca31d402081b70f421bc43a0807f02a63b7a0dbc1db005e31dc23382110b3e0f241ac81b718f2320403d80750416077487d8c6d0c0e009c7d58412842306dc63c8c81005e31dc233807b00ea082c0ee90fb18da181c00d8c6b03ca0ae4141804d1772090c1898d40841706dc63c809d005e31dc233802700ea0ae400d8c6b050601345dc824310a201ec1088b9b041613aa108c2b9003631ac1418851036e31e404e804d1772019c013802f18ee090c03d859f1cca31d402084db1e0a318c0b482ea8417009c15c801b18d60a0c0268bb90486214400e807b1e220b8c17f41dd98e606840d288e883b700bc1f58c76836f00bc63b8be50b3e006c0178c77057232040db8c73004e31ac14188511ee63f5a0dbc02f18ee119c0138075009a2ee415c801b18d6090c428807b21f6202c6368c7f07da0ebc2cf8ecb02b7136c044c4d318c6068c63e402780c6318c227802f18ee01d415c804d177201ec48c8c81011231f422a845b18f631e41f58f17004e33ca044c02f02a1018e843802f805e030c044402f803a01ec03182e31bfa02240268bb90572006c6358243050600bc63d811b10a21b5403d81a3032a)) (q (ReplayFast.packedGroup 6 0x2ee40068c6702d2001400d80e7001631bc088828705020a140038c8118da31cc63b80bd07ae48ec19686ed1dfa3192005c01118d600140138c6300360074639800b18da207463481e7044d002e00e8c73002231ac005802718c601345dc800d18ce05a400d80e703de0cb46328fb7007200fc1068c68803b006c0878c7b002231ac005802718c601345dc800d18ce05a400280c50182039c1498bd3190201fc3768c551ae5004625080048017001461e800d18ce0014062801b019201345dc807b001631cc142861518de31ec243801080170014062800a801b001400d810b18de0a14639828118da0a1c640828318d603140268bb9001a36e4376400d8036042c637800718ee00141428c73050631ac3f08d7e800f00141428c73050231b41438c81050631ac5e08e54800b006c003802f18ee003400280cb2219003606c8c6f009a2ee4121801d18d50016003804d01b2006c088802d18f2319c0178c77004e318c0678bb9001a31ac00286ed0e223be40448491025602ec6404089875e167c6bc8156805b009c631804d08ba116c016400598ce0034635802718c601345dc816901b2006c0888c6f011a001c0178c7701ce01fc044800518ea39942cf886d22650036046801b019e2f140138c63009a2ee40b480d918de006c07392270dda3ce40a8800d18d9054637a87630dda1e7406c8c6f011a001c0178c770036392472a859f1902206c63990b10cfe1aec3028634803b03646378007009a2ee400e85f481b3001c00d810f01b231ea071c3f10d49023600382e3011a31ac06c802718c6006c0268bb918f644340878c670fee31ba046c2e30186009c631801b01ce01345dc808d18d2036463d910d021e319c63781692326489a06cc02f18ee032e22a890a811b006c067802f18ee079c2e68234805f009c631801b009a114c230845f18f64434016cc81005a31f200ec1e70036033c0268bb9046a0074637824f18fe461c2dc815918ed007600d80cf00f6043c66f8c7b1902114c2e58c7680172f040138c630036039c067804d177208e476b8c69049209346378c7f021e042c2df8c7b18ce422c63b4007800e31ac0058c7105ee0c5a006c1e304b5001e0268bb9000e31a40f0801b01ce002c006801d0dda3be4111802f1e720234637825b18da08940138c6311f20cb48e1819b18c900be0038c6903c2003400e86ed1df2088c005801b01ce01345dc806702a623e43ea401d800e31a40f0804d177200fc006802718c6006c07380d100fe020c0b48c7118ce443408581db043a0f7c6378c7518ee31fc0ad90590b3e46448028ee2800f00340138c630036032c0268bb9003a038c0b48c67221a054437681db18ea001c3a38ee10f3200bc04d809d18da492463c402f809a2ee400d802718c605a4633910d01ce264c63e84d318ee0f5480d821c800f003400d802718c601345dc80e302d2319c88681510dda076c63a8061000e1eac0858c6f001631c407382250446167c17181531ede00bc63f8c77110603641f2918b1901001e0268bb903b631d400d80cb019200740ef8007006e08741b28c7682a3002c0268bb9004e318c071800d0036039c0338ef911f21f540a9819b1dbe23ba071c08d18de0034005802718c6006c0268bb911f2038c0cd81a3032a319463e8c67221a05443768ef902b631dc52f8c8117c60b8c76f836282a3006c0138c63032a319c88681a318fa039c0268bb9010e2fec0a840e3811a31bc0138c63009a37645dc408d801a002c47c802718c6006c0858c67032a039c0268bb900ce369a006c00b004e318c00d80e701a2033c064804d1772019c1218343047e31bc63f8c6918e2043c0858c7b18ce05a40ca88f90faa1bb400680051dd5003600d80e701a2032c064804d177200748f2808118ea0f542c9806118ee3fdc354905906ca0c7c88f86be8017009c631801b01ce03440268bb900ce31cc0d0800d18de043c0858c7b18ce05a40058c6b05d239041238d3d18fe038c634400b801a31bc0058c73002301345dc8ed518d200fc00d802718c6042c6338169021e31ec0d080e700ce3d2c4d981f118da33f4378821e801b002c0268bb9001a0924121815518d2079c635400d8036039c0268bb900ce009c6318c730342003479287411e2a023463582e9036e004445c408d801601345dc808d007e31a40f3801b019e08ca046c00b004e318c63981a1009a2ee4033801b01ce00343ea86ed011231d4067801d00f63c147018c67221a2eb40f28c68811301345dc8041011900360058c73004e318c00d80cf0196007404d809d000600346368c79011231a40f4920d18ea055404686ed1df206dc5d68c6a836f0ba411141558036033c0268bb9048608cc635408d8036039c0268bb9003a01ec0ed807f221a0232044c00b004e318c639804d177209240448c6b05d221ea044cffb0017009c6318c730342006c07380cb009a2ee400e82e3011231ac0fa809b013a002c6368c7903de082c63a920d18d206dc63d910d021e319c637816902a906de00e809b18da07bc04e8c790036032c9068c690016000c171802718c6013423c81b718de04440f286ed0e2222e20f2c04d1772092400d80e701a2020c3f081e482ab05547729226841707d4005800305c6009c63181a10036039c0268bb9041631bc087810b18f6319c1ed8169226e) (ReplayFast.packedGroup 6 0xd9c2a590bc8113005c1d5921902fa0222329c83f094e1d1c38c41e58d5e2c842e584a702f6132c1bc86b50d66194c3fd87fd0fb21c1c0f24719802e129c265883f0e321ea41d28e6905ae00dc33a817d24211d1e00b87fb0fb21ff426583790d6a1abc35986530bb6079459087a9074a16347bd43558d6a1abc3308af512722c6c1aa8ac882f713cc0bd46e9802e3f7a0bdc1330b96129c348884302f61ba43a392470aea497a3a3c6b50d5e1acc5648ccb16591ba62a5869122d6354c77446cb8a8a1b2a1a5c34b0c8e1b322e5c6b11631172634890bb233245aa1aac5cb05b90c2e117909482970d6c1c240198caa197c37440178032005c03188cc816f114c1db40758a8645aa039c6b123c501c616485c8804b02dc040401980320094038883c804b009400c8834804b009425b886280df06640e640258e8e01bc00c84f5109e47c446d401980de009400c8071029613d4448407189e201be039806f004a00640a588c1114a1d1c467801709de22fc038874b116d01ce3a388cf118206f400b80710ec222da038c07300e20c2c8f48333002e01d403983550c921dfc2ed87fd235a1a8434188ca8ec322943a5ce4b100a1e0c6a4835703f60aa43a5475f8992438a037c07100de46ac41c474b80e601bc43e474789f23faa3a1c63f1a211d068e9866f218d1cfe338866d0ce6175480490288e330e7c41447159cd233da2b9c57303ce165a385c42d0fe11c1e5c08b8c8e07028466446db8db61bae8518b230dcb17bc52646db965e48f452a42df87d2474214ec5ab075906c614e813f05bd003e434800f03611446288846f230518d62a986348dab2a441588b108c0f181c20a46c785622a3a362c451085a11fc7a680ae8d833fa46f243898faa0e2225ac675096712d425980368d7f115c24246aba206438c2cd468b8a522d1a33fcaf71376071c58e466b8992052232ec3b9237601fa328c3e5075d193633e852f0c7b04fc69144dd89ba27242958b448c7711c48f6463981323ef231ac45101f204bc7fa40e1819a038424d461f9c96394434346158d5a36a2308c151120e04fc495460d88ae33722fbc575117501fe01e80f102d601fa2fac09b05023c9214bc297172117c62128fa723fd037622480dd0889177e314862714e9173e34985450d9d17363df85d68b971d9c2ab45c98d0a37e22e2c6771729170e1908cee8b7b0d5c360877d0cb623222d7c6cf0fa614cc8ed45ad8c7e42422c2c6630b5915f634185e50d39157e09f8ae28ab317e42d545578f9e1df40e48ec50f76155a275c0ef09d515364d88a9b026e24ca2a0c711175514fe3118aac87db07ec2d542c187da0b0229ac0d5223e1a6477d88b48a2b03a48a4450588ba3c32275c42d08a23dc2274c5b120b11396231828703320714795412b8256257a26ec5290a62279a0acc1370a5e05643328e8a851f1adc38f87d302e20f7c2ac428b851e0a2c6ee42e785ce2c0c4f281c1129d130e4a88933038e241a258cb7d191a27da250c8fd134a07244db44918c12145a16fc7bf05bd121e4f68ac316ba27445c1448182e6432a23bc54d221d0bfe0c982fe80f7064c03d447581364902239c0f32475113e22b902a831b14bc0c6418b8a56062a21dc2432245109622c8fa2867f0fac19f44158856155217dc3df05f50fe6087829087eb114c7b643e78aea32a21e1c0e924450eee01d8e04877306048fe43a1880a21721bac10324a10dce0378e1486d719ec21d40db879a036a1b1c67d1e390d3e33b8eb286870b446df433f88ce3f32189c823172d0c3e07f90a48613017476342ff81d62eea14fc26b2469032e03880a303d2047c02e8037053e06d4859832901963ba217ec4651cf90bee01f824d18410be6150861321650bd61e7889c85d719ac42d42e9834a1af438542a3904a38ba11cc2a304710b9e17381c3039226ba173c90512610b9666b8ecc85871a7c34e865d22ed0ae62b6919f1f3a173a15bc7d90aca160a153c56d2199056633d8158853b04fc2614297971218bc5c6429188d6126a132cf9102c5098610082031585096e30e86170542193a122c05f20c907e613281f880d70c3c18882a300d505a66c68d6302d230ba120c67b218508fe29a8ecc847b1a1434f423b8a9612b4863423388a61202116c047070a41bc056422b8c52081c3ec876724b616120b7c06900ce05ba113c5270cfa342a112c40309250886229908a843f06540e6407b82d64812026c56f00f60d048b381e900b2013210bc5b92429084e1cc859c842309bc1358dc284171a3c36741f588ca10820f8c45b220907be04e868a83cb1b8c32e858283c304840d3817e816b015c05a400b801607842f48a4a83c3177c5c141dd80a6023a0dbc3a10995056e32c86550a5e430a0aac155213505662978139218505562078b6882a700cc010814482a3054409c813b132d05464ec8137156500460088cb7194a09a4658412b93ee04dc5664111834e379a06cd1150c31032e2bd8fe8818b025c140826b1e5502f603981dc81770b24455408d8c5602a42988b32811300dc2be826500f7107430e404d8166033c0818eb504cd00be08180b2805b11540d287d4804f0a9c88e401d824205fa00dc05120c100460088e0d04da3732008c26f04d6371a006c0f920ad002e40f8c13165d001e20c9090800b10540138c63009a))) (q (q (ReplayFast.packedGroup 6 0x4fc46f8a668fcf147c4e045e1905217843f3482190422634296898a904314bc2988aa48d971b2c410485d9e921f941528f4290b72b8c4e889a090a325cc2f289f090630a444188a1a909f0a4457485eb1435211e5c38f4515d5211627881b0907f20fc4ec852b16b520fe293852f13cd20f682890b71f6920e614888351b621a143de8a971afa268241ac6af15de2d844048ac8906317945754821967214c44ec47e390421f8c4e948298bc2275240dc81b1a922aa2413c47101b9209653b85291505206e40d852b0a622b6a411caf90a5e14b44d3468b8d1628c4295896a904314bc29689c285d3118c174481d80ba00da40dc99d0a52267a40acdfb13c9204e40a852f10251f9634a915c8f7b0a4450c8ae08a7f1a146ab42b98a62278a0d8c1b105710fb6297813f1af50da6334836886df1a6c1b741b18bb606c41f682910d360dbc24887e50a7e2a7c29889888a7f0fb40d887e50f7a176c148869b06de124429f89ba8fcb1ef41f68aa107da02243f28e1e8f7b0fb43de47bb894a1f6a3d1c7a3246627223d1c5310a4a2cfa372c5450dc90fb60d884ef07d91bae20790b48dcb0cac367453f8d0a14c405d8940892315b440f43ed8bde06c414885db07da15b440f8a1b14a6206c7798a351da21a143d18dd087db17a437241b183622c5c0d885ef147906c637582910bb612442b683ed0361079629f81e489232b2454b899714c21abc24841b19a921eec0d886af15dd20263428e1f1b6a1abc09f89f28fcb2cac3128a6e8f7b0a4456947bb86f216520d8c1b11a9219945778a671342189429787e4836335240d889a08d9714bc29689c88b332b7c2918ad68a7f197c25e44918c4a14bc88843698cde151424886ca868f0e4c2ca42c18a7e2b22148c29106d23b2450a4291858213c416084f5052216643dd834714790a4616082910d261ef401185db0ada0f14876919f045e19648ac43438a9645aa160c2b90f7a008c40e84a5068620241ca82c0901315b4404481f873e165240ec291103e207409d91f121323bca40fca3d0bde2c5a40ec9170bde24ea40dc6af23ae022240bc54b2109203e4ae862512410a461b482b909ea0a421b4c69b06421ef42b685db0b2a203c3de856d102e0da46a748178046018438385db0eea205c11786c0902f1f3c1754815945e14c44b648138a5a25aa407c7bd0bb616aa250c5e517150a4614882b909e20a443dd84a0901b164436044a185221664250480b8d062e2a250c4a1147916662cc85e516be149c5ba47bb8bca255c5638b5f0f762dd22ccca470a4e28f2250ca15068f27444b942b9857228a42f28b26857317bc2f18a5085231ef414884a10ada1a5c01185db078a467c11783470cb2201c15c8ce2868f0d1c2cc44a18f7a15b401184a11cc20c2c252880900c21dd2404c5db0b2912863de856d0046176c7aa830b072a146c16882c086171a6c28042c18ada0e9425042918f7a0a442b686970bb616ac2ca82c1073a44fc8cf42918bb6124c2d5856d0b2a018421e820d228a0c2c79e8290900f15bc87640d9a27603623fbc3a50fd71c1c8ba47e78a5a27123f2c13f048100d601a8cd88fc714c459a47e1819a03442a747d7894e19d2250c4a10ee90d1e0ae840a868b0d141a380e489db19cc18184ec8f9f19bc27191ac84fb14bc6c4415b90a609f209cc13902b51ef634d86db8f7a13d436d47bd8d361ef42f586db148e13c451e90e10f76245a3dec69b0db613d43de8b728f7f08bc8d647bd8d362b0c36d89550f7613c45ae47bb8a4e36223d2c28500591e7609b89548e07047c18846a7878a3092243c69b090d0dbe36d836e8cff12bc353461792ee14c4536436f95a605ec1b787fb0ece2c8c55082c905b60814514460b883e185a1b7c69d1e8e1a1456a43558c82190c07242bb86de3a4a113c6291ad506de3eb87e50c1505ee57b8227164605ec1aa84fd0cf202244dd867f05762c720bdc9bb16461c0c1aa8b1d0a562cbc36d817a826304c40db80368f2f1e5c298852b16251e5e4db852913691b46347863f0da11e3e3c787938f2610b42158cb88f27389c21c8cbc8f1f32fc71a842f1c511dfe1408ddc8e0713bc11342bb99363f7415d4017802e1c0a25ac017096912ce00b84b28d83005c3604715802e1c52184c017061114d600b85348aef005c2bb46a7802e1a9a3bdc0171e2d1de600b8ce68eef005c9064093802e024a013c017004d1dd600b916c8ee7005c85f4765802e33da3b0c0171b811d2e00b91948e8f005c8d14719802e413a383c017223d0b5e00b82d68d43005c6ba4659802e4592329c0172235172e00b90a88957005c74140e5802e039201bc017006d128600b84aa844f2c5c2508b23163a2a8449d808906aa089a265c1c106ad128627b8b2f137635f455043558c5229ba0f2c7bd0cb236c20bdcc8501131ab45988089162e2a8435a86610cbe26ec09f9150811313cc2e584a702f6132c04483a503ca016c277854b03ae42f41aa831b17522e8c5d7818709410d568ce860f1a2d022600b85cb094e05ec265883f0d5e02240f287a905ae0d5459686890e32163433a435583ca172c0bd86550d421a4432941e58d5e24e456484ef03ca1a241aa8137137107963578655165a07943504089802e172c253817b107e02242b787a905ae34ca044c5cb094e20fc0bd84cb0112) (ReplayFast.packedGroup 6 0x8768dc91b6805f34dc02b802f016611140688d28807f00fc10e461b8cee461434f8683169a256c5858b291ae22dda305c61b01461ba43058036907720ec297852113bd2296452852f0a4a29e2452c97b0a4225f2450ca6b0c522c2212dc549083a096a0ddc55b0ac206ec38c4895912a2a3a44ec6291501112e69f844a8d9f302c44e8d9c897712ec367489d87a2367a44cc5250a562cea417c82f0a5e1484480461d883618722efc5df150a18ac5a448958c522e0a2ecc4e3062115de34a85770bb1224e05490e48f4f16c445d45d59176175233fc7a70cfe00da448c3af23164322447c5750a352236523847b1469220e233849a9103288c5158969198628b210bc9b3042e47d21eac3d5185d21fe7318f8301d232fa2d0c5a10b46169471945a19bda16846fb487d86821d2c81643d59bda0f546f8461b8c32186c05286e890f7386c70c83d1187d21c68c28a4090db3d740ea486b807a00ec002486781e2074241ec83d10ce0f7c1ec8c4890cf31441ed8e2a85470a8c433919b189921a623d8b5290cf38941e68c4890cb0a6c32548639c6637dc2d28e3c908f45f4188483d9c7631341ee8e2890772d6429289d88fd720ec84047e78ee61faa213c42704351ea629485230a62276a213c39f0f5234dc02c80b301a2040c2138eb68c4325ec2988a70878f188429883c68e2f25bc290896c8b9f0d242e746cf9352149457d46bf8a4a148c4e046b982f62a8a24ed10b093a3932350cae50a5e268a2cccad90b3114fe29f8dd486ff0dfc044468f809e30ba25dc52f097518be2fc862e8c7b189453046219316148c4c74481a3b6120465045fd89ae1b3a2a6c9970a4a2aea25dc521135512e634783898ad219d21a1c39f21ad04e609c8aef027206c4342869d0ff61d9c25d8ac8840b08146af4139827224b409c81b115a2286c54b8a6702df1a8c402878310021d241588f51040209540b58dd4827304e425c81b10d0a1a743fd87670cee241c932894102de25248f5892a82df24ac35c888903f604cc10d413983621a1434e87fb0ece1abc0b78863027105be27785fd097206c434d831f03ae15ac6d2816f0a0217e41a1416f8d3615ac18f81d71b4a1a1434e88030e3e05bc402878306ae334419b83350ff61ca431083890ece1abc350863d1ea21adc2a68a60871312dc2bf83cb0736100c20483f11b3a36849218c0b1b3e0104229835b0711188646e90af10dd17f60d887e6827304e430888888ad70704372454d8d0a22a46d889e70a5215aa25cc4b903622554342869d0ff61d9c4f688a9158512e60d886850d3a1fec3b387d90d5e18843f7854d0bfa12e447d8d81124917f62a681b10d0a1a743fd87670fb21fbc25c86210d5e04e65598139132d1536277869b03620c7c2fe81d70d0a1a743fd87670e2e05242a6883d0d7e229c677483d829218846ff86670ea3184467747178d3606c418f81d70fce1d4435f87168ea31a6c18f85fd03ae18846ff86670e2f369427886028bfb075c3a88da50c0617f4204840307fa0fc42cf8c0b1b4236746cf81db1f621c5a3f3c6850d3a1fec3b3854c8d431abc34d86770ea2140435089fb12c61f9c50946a18ece1abc6af888903f604cc10d883d11521a84487483d92d225c44b5889912c112e610284b9122222a44b648279b22216430fc20314b512ee4ae88a913e50d0e0d886850d3a1fe472787fb0ece1abc1a18863047a12ec41f86cb1f6a20f4068846b104d0d0e0d886850d3a1fe472787fb0c7a187c27886850d3a1fec3b384ef06862adc444813321aa137231ec6850d3a1fec3b386af0d3e1894311856b14c1184630881511291187e3b386770c7a211c932856b911204cc86a89c9026e25022a6ca9b0a9a222225dc1b10c7a222430f8d2b097615aa30fcb670c3e2d7a431c6251e26203c6958a608c7b18f43438ace90b7189453544b98c42392c3fc86af0d0a0b2425c8d5086871a441a191991085211e4fc861f13e121161e88c508ad7255c49582c90ad5199e49386668fcf189492e47e58fce26fa372c9b10392279a35fc6e5129a24bc580447788ee320a350c67d24c913b633684ec81f703ec35f429f81d20a7a08dc4550235073e07c81ce844303c41104347868e1a822b4c66d0ad112a62fc87e488ef1a4423b43478ae20d1a1c8c4a9072120e633e8b4e906b019c78241ef80da07ba062c0ed01891836143860c8f8b067c3e2436b86fe0daa05dc685017520a607b8d3a801b0664006411b8332046a0e7c199039d205604e92088dcb26b448181c913c1199e6488990878f149455340198362321400c8b5686ef0f1c1bb45698ce61b9490b44b98cee15a46cc84b90ccd202640489dd0a46271a404c5250a622cf23b7cdfb102a14c45a141398cee04e45ff462f8fca3d9c7a444a18942295a30fc62f0c3d1ae64968d49125518f66458ac88bcb28d42f28b4a8bbb0a447258a968a7f04cc86b41b1908a06c429f84f5107d14fe29f8ac90d5e0a445308a970c4a444229fc53f0d721dbc0d882910bb620d4423863d1c3e17740fd821315d11dbe0d882910bb61acc6eb821303f618f235cc1b10a7e343c6eb88388a7f2a2c14888350d722a5c29f8ab28d732a2c1488e1f10b518f631e8b6113a227ca31ec63d130627644d08625101118f633b88290d721dbc6af86770c7a2b8a414cf130c4a)) (q (ReplayFast.packedGroup 6 0xcd4014833702aa082415b4155901205546cc42b7852227d44f78f470d2e1fec15b87d6866f0b3c4be89810d2e15d43eb433581120a448de85310a520e044bf84fb0c2d0c6e29886270522266c55483c71e8e1fec3ec831b0052160c35f85650d2e1f5a18dc38109f6262216cc37f102508f6044829102de08f416c80890522189c16183790b8a04cc86b91bd230a0fb464242d98c4e46144cd8a9d05860de41c086b9190a1ac432a8abd0d3a129c86b87fb100613ec09987290fa61204560423d81120a4409a82910c4e46146ff82c307062902104cd990d0213bc4e641ff894e0da41c441798aea1dd209ac6271042461425a82c28113022409a926306fe13bc5544135826a02242f581790d0a1a743fd8767040a062e2f58a5d0d3e182a0bcca93084e37fa09ac0890c4e37fc0bc813506fe2aa41e384b909f6178209ac1790a62189c04481351bfe17ac4c2899b1e8e0ce440287831db625d20bcc627011217ac16183810706352c8c28dff02de1ae40bc823d0eca195a0bcc16f14b104d6044813524c614c44c341358c4e02246ff80890c4e17ac30f8d4a811328d40b7808909da04d4806849e826b05bc0a640898112204c277868a811305e4313818b0fba07fc10491bd058617141bc838307020df409982d906360cd4342823d0d3a1ac404487f90ee20bbc09a8a0321ae13ec5214335a37a27f218dc96d12ca435c11e86b112dd062e0bc91bd13fd05e60b781790a62258a0bcc627141a0b0c1c18381230a1a6c50586b9142208f427d831a826b1a1434e88050f061fec3b38729026a275c8578ec10dbe1b7419b83350ec63bfc0bc8f0b0315195e34d8a9b0637075c18d8667175d0b0e33b82c30cae195466d45e18c4e05bc1b78381005213bc2f0476589f62aca3a5d1bd12f11b164538d268d7f2aac29889948d3f18a43138a5c84571d9c11588a88c431884296852f12f117162e286550cc237e2322c7a90fc9187628f86be8af715ec30e4131872204c231fc5f910b90ba614982e88c4703e46cd42738d6e09ca30dd1bd140d182e1018d4a8b6b18fc7da45438c7e3fc2276c53112e512d61c18ab4896740fc5c2449fa1722a121cac38315650dfe931882083cb0b3c7468d6882df00640398e43003205bc34d83210ada01cc16783490c16082a0b7c0190ab21a6c00c88b702de15b403982bd06420dfc3f583951eaa26f48b990790a8635340f28d191e7a11c424b80910546308c511852d14490e5645b801902de01cc1bf856d0fd60c2c8b990790a860e546a684ed10f10e5683c85431a9a0d9c21181e508e234620f2c5bf09d905be00c834106f201cc2b688b703ca0e54167849f22e6208c410882f02de22921bfca8b06fd127e35187fb0f6e12d4463439586f21adc45a86a30ff61edc25e849f05cf0b3c6b442d584023722035c15f00d50b1607786c483f318b48f7401980e600640fc82e7072a13bc45b84b305aa006427888b7003212cc039839509de0b12173c54b102e46743048d16858b0b140eb84930ede0b9c64285b517610b567f386770d46321416a87fa896701cc00c8a8b072b49841a0880707290b1635784b283f30064278874b0c8a22dc0fc86a30ff62a2c26e82c483f31d2c32288b70d46200c3e9862303f2186c484869f1171186e35684dd0c35188e3118b2b16f20b9c885474b89de006234fc6af22162dea16ac2d50fc91916039856f00324984322834087db1ac453f4019917e01cc45b8a8b003226f464286550cc21abc56489471bf10066365801909ea173c1bf40198032321435886af157233945ab437fa30a321432a86610d5e2b2c5b1837f07da27d21bfc69d0ff61a7c162837f16c51c5e34e8f4710150e561d283950fcd1b4686f86aa80eb057c03a4645872a1fda305c6991e5a43422dace5b16f11476530862b155912d632f8c8489671374642431989de2afa16acfe711321fa2162c6770fd246143578b50842f247409b8a5c83f302243cb8c8480e704e41a088770ade2304039821707260e8c8e985b50ade498416b81f90969085e09c834110ee23042fc82c51d623cd410b80730c8a0af434d831906f215bc93088b703ca308c02a84b30e9621f430585b524be14720f2c6a30ff61edc38b81e4858b04e443b88c10bf20d0410b869b06320af416a813910ee23042fc821700e6191434d88b70e2e220418c82c5044a1a2c4468bb719090b1609c8341074a0e5416246458c8a12b42a587ef06521b423a1c6950ec901ce09c88c1068201cc1d183930ade498434a81f90ec901ce34d88c1027215bc43b8217117a1d0c1a082bd063217e445b86a30ffa01cc16ad1d1184507e616a81f880e719dc38b80730f464612039ca3900e629120f2c81303ca21c2463c4bd116a46145b348c1827222fe1a088770d360ff430048a994c2260c53388a9124122f62db8e67219107e643b821703f122e64e6861a916f176c43b81b08627068c18946c78d8e2952322c63f23e917f69308644862b1a4c2fe83148d8f1b1c58747ef8aea18fc1f38e911a2106de0db87ee8c8f0e4c08e46458c8e191407248b5967218ac53d48ab94ce18ac56e44b9894e0da425c44278c4e2b721a1c343084d1c5e503862b1469149638b85250a5e28ea416c8bd105922762ed904703611ba644e8b728b3712b469944458746166a059c01f0165) (ReplayFast.packedGroup 6 0x3de0868d8d0332040c6538097021230bc23180e7021e378c143836900ce3164378862d1e42148c8b0855701ee032402e84db1ac6133c26c86d303da044c73080368aaf0424086854d89b605a2291cc2f078605a426d85231bd906fe37786fb0dda0da46f5810f1bc60a1c0848c2f00ce040c653803b012e04346c680e7037e20a43ea8de9032a358c246842f09bf47ec6f7448d815e09ac1f3c32d1bb906fe073810f0212040c653810d1b1a0da46f581bf0dde1bec06880cd019e0324230845d1bda37bc1b689451252144c2148719091a2f743f083af1d36342426f83e70b620ad686f8308837f1bd43b186ef0df61bc46f18287185e019c6118dbb00ca13047e3826f1a1210bc0c182b51bde36140df812118b22fac2318df2806b018421d8593006a13f207bc097185e019c3ea875d0e0a1bec01d8de3184636ec07b883486d304346c683690a6b06640ca8df30a4f135c6b1436986d237b4230810f1bc60a1c3168109185e019c0818ca70076025c0868d8d01ce033462c87050de21bec293883500fe05a42618d0902be1d7a293c3f7021230bc0818ca7021a36340878de3019210ec611859300c213f401985770bfd13f61d5824508520f8e5ee8d0886d3043c6f18287021230bc0818ca70076025c0868d8d01ce034406483e306ca3a6c26984db099e37cc6b1816908c6066441a86d31846044c0f68368898b30bc6f883d507b641646f544c39b1a30bc0b4816b1dd23422219c1fb116d10c625384c28843193c2fe864a874f10f424984fd074d0ace078901684f3144c9074259830a010c08b809900da11841438fc10e0a3bfc37d8177015a140c214842083fb1bfc218843308b602740758c071f82072c0fe8259056609e20f8c35d085e07c481080ac875b13141d64523a0720ef471685a91bd5143e28387c48a172b142858a951b7a298a285ca4f152a2a1a276c69b0c8e05ba272c62d0d7a4324206850e871318b41c444dd95ee24ec5148aa114de0ac410084dd137512fe293813b0aae0b763b387b705ba199425f44dd826e3594265438387062c2225cc86b010112d63a38162825b19d40f6812d0eed0bce0788086854b0a9491b8e770b720bcc39f44b380da027422c8f2481ef03dc1378fc703820ad2115c22b10b22a641008a68894f1b940e1856b1609127e33e8d22826b1fec3fc87c11c9e04d2076c0ed0be912260a48cee890f437c881448188a210ac7734233879a08ca22fc7111dee117c42f88d888970104040924b01e2364a213c42712360ac44904427856224ca20dce9d1a0d106667a8c1502ce35621f6c06700da312a1e3cd2117aa0f4468f439782a605143838702872b0e7c2ce4019843600621c8cded08be37ca1c4c2910fd90e0e52682b1150908d61ce838f046a19621c0c7070d8101ae33785710d321c1c0358036846b057c161853504690dfe86c8ec30bad0b0e34c82c286df129c1b7437d873e04721b7cdab1c710da6030803686ab15bc8ce426d84da382a1a9c1e701b10ce642d8b0c866f16542cb80610d810cd633d867d15650c6e1c983a30e0d081e1588a608407080c7848a068407080c1038a1485df112c24942d989a240c2161c2d3237d0ae60a9839081bb034420c848901b908163498204856f2df44348b2e847b1ea444c8644845715fc413421786aa1862104c397006d08161a48b2483ff106c01b41f988ce341a0c5c035061105564cb852f156502260448155031615fc6b3849e8317022434d857f21c10556044857f109d0226044818b0d0a1a7411587fa8113062c342869d0ff6055404481390cf208ec0a6854d22822aea0aac1390112062c0fc8155011204e40c581f90d0a1a743fc877105920bbc8de88050f06393c3fd8767040a07fc535889f0d860d4c34384e522c507fe8de898283f32b3c342869d0ff2393c3fd86ad1536298436186871b2a14cc31687410a99062e54b91bd14cd05568de8a90829b18a45304135a3aa07e428540898afe04d42f58089146904d609a802903f636bc01481fb084e1f7209acaad0113022409a84dd029a00a40fd86270fba17a409c836f02aa176c35384b282ab1ab430a81551341053601481fb0c4e159c15c8362826b00a40fd80890c4e1f742f4836f026a13ec365413583f6189c1b14089829a189c01481fb1a9614c45548821011204d44cd4155836219dc371864d1d7a0b6c6af82c7111e1ef209ac02903f6159c6a5899509720f1a044c02903f6189c7a387fb0fb2162c1c086bb0fba44f409a898909f62aa2014c029011205bc5a44089831608240ff8089005205bc5a08155047a085c542423d82aa00a40b7894c842f02a43ce8e00831713bc0c5420982de00a4561418b805205bc3f1848682ab00a40b789ec811305bc584802981120a44014818b041246f40ff815514e614ac10b85c4841300a455641ff82de177a0c5c4ef01120a440c58821237a18820c5c02901120a440b785df02aa062c8de85c5027e29c20c5c18b141d05563a5898a8053055401482090a5214c40448693052207fc55491bd12fd07fe0ff87a2841300a40b7862701120a44161838102f613c40aac0890052055429885230a5a26f42e789ce82ab055404482910c4e46f46ff82c30706280a0aac8210112189c1488395058500a604482cf0c4e0a4411e85290a62148c16c831b237a)))) (q (q (q (ReplayFast.packedGroup 6 0x30bc611803f1b7504361af80351be2115403291c6819703fc6c681990202378c03680351be2115403280e701961bb437b86f11dee1ed42fa810d08fe03ec6ee8359085218ec6fb40cb8202378c01a8df108aa01940658c1c821b019401a8df108aa0eda065c0ff1b1a01b401a8df108aa01943d787ab1e42032c456800c819704046f18287050237dc6ee8613177a04046f182811bba0a1c6fb80fd185e00d40928df0800700d46f88df308aa000c0658def06da043465380fd020230bc6f182870502040c6fb8ddd0f5e18ec378812588820be46f58c2303b504366f980351be2115409286fd0e021bc43da81031bc6042c083810d185d04966f98003019637bc1b680c903ee30bc08381051bc6363414382811bee377431d861308523a942608bdd1b76342409281e9103907de0658def006a37c422a82251bc6042c0fb422586da01941438281020637dc6ee87af0c761bc421483bb05561fc20fbc0cb1bde030401a8df108aa0194073810d0dda1bdc3e187b510ad043603b806503ed032e01a8df108aa019408687af0f5a1bc43c5879f0df6032c6f181010216041c6538c2f03ef15341e140cb80ca00d46f88285050e0a046f48df71bba032c653842d098236ec0f482251bd60bb40308113185e04140fb83e31b190896208850706d107de06880c906ca0fa401b83c91d36170486f411388760eea065cddd0552019401a8df101fa03fc6178d8d022637d442a847305f601fc0b48dbb01963422089cdf700ca00d46f885db05da37ac020842b03b60d7420a8387049206da086c065006a37c4073847f085a329c0808c1d1bc5000e01a8df11be611540418ca701fa040407f8de3020630bc6c680351be20194073854d00ce1ebc3d586f1001a000c040410380ca00d460e8df0810700d46f88df308aa0194073809709b6358c03481a3010503de617803b00ce378c04b80351be2115403280e7085a0b1423f826b0f56377431c802d1b0a0cb46f440838faa031c3d5850308fe10a42168082818b342416c8dee80cb0f2c01a8df101a203dc0328df507be0f646178deb020e03f4082836509a6378c6538d8d0792136c2678df30aa606646b18069018a0a1414382811bd237dc6ee832920e5031601a8df108aa025c07386e1018e10a421685030107399c6f7406581ee0f2c01a8df101a2019417685b71bd6136c26984c5075e358c6f9810701fa04146f7879317b201a46f18ca71b1a020c37c87850f86003420a811b0502181435d8e5d1bb9019607b83cb006a37c407380d11bee040c6f9810d1bd641641b284e90b3e1e9c2dd84db099e358c03481a300ca03146f181010216329c6c681690aa607cc684805f022507ce0c38ef11755044e06482d6818b03240628ca700b60b5a062c0351be237dc14382a91be6068c034845701ce034404b899305d21f2c6f486370c0a0ca46ee915f018a449c0968c2280cb00d46f8845701ce041c07e81051bc6329c6c68287012e3c9c032410d820637cc01a8df108ae039c1ed8c2f020e03f40828de3194e363421c80830aa641ea081c4d301ef0f2c01a8df107aa37b41e691d11bd5019602a8083085210b46f7836700ca0ea42648d08810713047548dba80cb13f403285931b7500d6073810f020604340848de3194e363461780970076019c041811303e6020428a8dbb079614d421d80f71bda458401a859317da1bec3018ddd074e0a046f784590e0903de07b8df7021e378c0848c2f0206329c04181130a2a10ec01d80e7010204346c68535079607cc6dd80d1019e134c17685b70d4a37cc6f584db09b20ebc325860106b20dc46b18def0c0a13cc217845b090e104c6848bf50f41044e04180f71bee0424617810d1b1a040c653810f1bc611e407380d1019e032437686ef0de21e1437d8113079614d40fb8d09044a37cc201829d1bd60f746fa85b70d4a0ebc32583591bde1814217845b08250a762648e6506ca0bb402f85c70b820a7426782b4880730bc03380971bda45841c883d700be20a40768df51bd237743a28dbb1f8e060c1b4c32d1b090896617803b0ab6134c6f6916107ae017c6fa8225085213040578dbb04d6164c39d8ddc85b3060c6c2812118050a7e17c8ddc822704346c6853502260fac26e41f78de61cdc37786fb0dda019c5d98bb5030e01946038bdd231a07340e5829f1b7614a41568ddd05f23ea40978dee822737b43768711010603dc6fb8109185e019c0818ca7021e378c0fb8459072237bc26b8d631ffa3ccc6c2811317d507de3768ef70de203b46ee83b7207247fc1ac8deb1bde10f431d4083821230bc0338103194e00ec04b810d1b1a043c6f180cd019205a40b584c31a12047c26d84d71bda0e446f9819906d2020c37686f11dee20a40769039076e37a46ee8deb06b20b640fb805f006d0da60848c2f021a36340b4816b1a12136c08f81bf8ebe4582041c0e7010610ec20184dc81ef04246178103194e00ec08680e706d203dc6f9855722c206fc040846189ae05a20dfc5571bda118407b8df3021e378c1438109185e019c0818ca7012e04346c680e70dda06fc3ea81931b09155e07b852389a637ca07bc369021e378c143862d021230bc0338103194e00ec04b810d1b1a039c231819918b21c143ea8f210de21bec398852322c2155c41a80f71a12061c60382b10395) (ReplayFast.packedGroup 6 0x154c0cc817d025237a41a881cf0e621f0c29d412982520c040b1417d806a37c40628df301fe36342a981011bc603f4617806501ce03446b18169043e1cd439887390de2117c3da844b02fa37b407d8deb20b216dc6fb41f787fe45c2098c0030ce219b4339826b03ed031601a8df1026237ac11980c5185e492c3768ef707ea0892119c233018b08940988deb01fa329c02380351be210e41fa87910f3e1bec062423389ae04c46f580351be2134c6f680d1019a033c0b485cb194e10e415d4131806a37c40988453044b134c6f641f7a4be37720becc2f00ca0f0c1798ca702022152098c003006a37c409884d309ae37b46b1817d204e30bc62d8e951ffa0cac6c2417da04e000c61781671a12048c3af41319bd2032406880cf026236343298de3050a05f46538105185e00ec03380970006019407384d309ae37b46b181a1001e1c347c181670f32308c68491ff03d6048c3bb8dee826304c40edd027185d04c601a81311be105f601a8df101fa03fc6178d8d0263134c0ed8dec81db11446f740c581fa329c0828d8d17ba342407380cd015a03140c1850300f300746c24003806a37c407380791bda07dc65380031bd610e4119403f856a11fa001c03f020a36340838de303ee329c04b80351be201e46f6845300da000c07380d100aa0ffc0768429085a37bc1b3922d04f20ea42818d850992064c68483b904b23bfc6fb8fc1036e1dfa076c03f020e378c0fb8ca7006a37c403c8ded08a6019407380ed1b7621d426040ed807e000c03280d1019a03241ff805509aa135c26691531f7e0dcc33a859102f640d41d5824509de04c40be854e807f07dc65380351be201e46f684530006019406880cd019e032461782251b1a15743298de304ba03b401f82bb1bd60ff414e85931bde05ec2a785030be10a7e14f86fc857700d46f880e7046708cc15ac7af053f3c841fa403f9bc636ec01f8f5309810a761b383fd0aba01842c98d8b048a05ec1d683ab0946135c8a9813084bb03240688003019e01e46f681f7044a36343298de3185e329c03280351be210a421684391bde37ac1b3825d0de2044c62f803e84bb10a400181f7194e00d46f8842d1bde10e46f5836704f2361490d85110192034406780791bda08946c686531bc6114c03684d509ae19d46b1860f033631646fb4225985e00d40ed8df0844336149178dee818b039c0668bdd015a109406241f7806a37c400180791bda03f461780ff1b1a076e26b82211ac5049e77b83f480f3134c001c0351be2034406680cf1be6115400185531b1a04142e5810b185e329c6f1805b1bda01e4076810387e2136426782ba81db019401a8df101ce440408940798006016c6f680cd019e034401a8df11be6154c6c685cb194e10a421684391bde37ac6a685f70ca1016e06680cf01a200d46f88df30aa636342e58ca7020a30bc01d810b1bc6019402d8def01da10a421c80791bd637dc1b382870206470421d8c5f1845040e6f884391bd6378c137826b015236ec6ee80610e76164c42a897281db016c6f780cd019e034401a8df10aa636342e58ca7012e041461780670216378c22a806501da09bc1358dbb1bba0be48598df70c0a0a1c3068c270a6e403c3d940ed819a033c06880351be2154c6c685cb194e0414617810b1bc6115403287f10dfa3c843788113007e0fd41de8deb0b3e164c1fe85fe80b700d46f885531b1a042c6f180cd019e03442e58ca7020a30bc22a806506be016c2e9870a80b700d46f8842d00ca039c067826f04d636ec6ee90b30c0a104c3c28f8a800700d46f88df308aa01940018ded00b6329c0818d8d020a042c6178de30076032c6f7842d01ee0b1415587f481970414617803b0216378c06580351be2115403280e700f211fc3fa87ad18461bec3f8826b053d01e60858de3020a025c03680351be2115403280e701a203340648429087206dc3048deb1bba0d9c8c082810846181403c874f1e521d4c3788705132600fc0cf8d6300c2361409384b480f309ac140806d04ba43ac0ef80151b761ddc03c80ed033e068c6c281271ac5040e04b806d006a37c40328623019600d46f8845500ca049461781071bc60a046ee81030f5e1eb479086fb03b647fc6f741db806a37c40678613036e13048598dba836f10a421c863b06ce37aa092c199006a37c422a806501ce034408d87af0f8e11fc214842d087237bc6f585f32301046e03b81bd00ca00d46f88f210de20f0c0b4816b1a12047c1fa810d8ebe37aa065cdf70196378c0858d8d00da019401a8df1021a2fbc3d787ab024a1f0c319811a824b01947908bcc821b363404b80351be2019431140cb812e01b401a8df108aa019407380d1019a0aa414380fb0c461ebc3d687ab1b1a1bc437d87d5005a18e4082803f034637a46c28c2f01ee358c01d8def024e1234214843902c637ac1838c2903da1dda02dc0031bda01b46f98065006a37c408080ff1bc636340658def013a016c6fb82870c45016e6f7835f01fe36340808de301fa30bc03680351be237cc032862d021a016c6f5410d88aa0104240842b0fea1ebc3d68635218a09243c5879f05020e1c0db841480b737bc1af80ff1b1a06640808de300da00d46f8845500ca039c02d8ddd00f217d202dc05b1bde040407e80351be2033c086803f21661cec2c99144807f)) (q (ReplayFast.packedGroup 6 0x358c0b3805e803b000c6c6800100fa074c00e873d000636340d48d63185e059c684809189de052203ec00303ae363202fced91a11007603e805f1ac600746f58c2f02ce19ac684407d803a37ac000829880bf000c6c681a90002074a023c4db07a9011603e84dc80670f7c26e401d800200741e583db012230ba00ecca70006363400e8033008a03547364045800636348218de9008a30bc033843901de025c00080470f5a1eac3cf82bf04fe0a5414d87d5005a37746fb81a1033a37cc3038d6309be3612023cee70aa221b2019c01d185e329c6f180470f1600746178de3194e011c37881131e4210e41bc84790066029422388c507ea0fc46f6404788721bf43d087af0fe21304227826b1b7637dc6ee81e905f20a841338def0c0a1552019cde3185e10e402380971e421bc41dd81131846017c684803307ea37b426d80671ac6020c3068df701c60d6425784d9070e15fc0c540838346148a019cd0900ce00cc08f81211ac636140cd860d1bee038c1fa8dec80bf059c6b183f509b637b200ecca700be014c6dd80831bea160400e80ab07e637b2055c439008e0d6c1c381270f0d020e000905c80f31c740b8404588ae11546fb87611be5000e0008003185e01146b181651f5e342202fc0011cf501160018c2f008a37d402f8df100cb00047378deb09b61024754905f1bda013c6dd8de3194e09bc06d405f808a37d40018407185d01160018c2f008a016e5838df0808b136c81384d71bda37ac6f983cf06f60fd201ac73d194d00760008090800706f403b816909b601dc0de84611be605ac6848169023e03c46f680031b0a052425b84c90dae37ac8b0804106b605140a98057194e060c0f8822d087237bc21481f51be1000e03b81bd08c20e440018df3033205ac6848169023e03c40338001014206bc8cc8265003a329c04b8035038634341968503068a3774063853b051a1f246fb87b11fc611c46f883d51bde10b423f401d814200741a28549016900d66f6811f007601146f7875f006a37ac8ff842f2389011604b81af023e019c000875f006a37ac81c87911e421bec7928c1104fe1dec6f84003859e000a01ac11f0ebe01dc26d91608007000c6538077037a11846f9819902d634240b4811f01e2130c7ff84db01be37b41c881bf021a37a404b8067000240e47908f25050a003615f8de2800705ac68480571d4d000606480cd000619b402d8d8d0002329c07e8c2f001a05ac2618d0900ae0e5a006c001194e03f461781011bc603146f9805b1b1a00d46f88065008a00346ee404580ce026c1408622801b000465380fd185e019c0808de3018a37cc02d8d8d033200d46f8855308aa000c338866d0ce6039c92f83291b0a37a404c83511ddd00060628df300b6363401a8df10aa6115403280e7012e017c23f87ad0f561ec437d873700f2073c0568001008a00ec0068dbb185e3f246f182ad016101e60558d0900b6363404180cd030601e202fc0351be210e402f8dea815700d46f880c51be6016c6c6855308aa01940738043030e05f46f5805f206e02b202fc083006a37c40688429085a46046f7405b818a37cc06880cd019e172c0858ca71bc6017c684805b0e4a02ac0988d85033e061483140ab80b61bf406680cf01a2172c6538105185e00ec04180351be2039c83b870b015e37ac6f784292301016e02f8d09019a033c06885cb194e041461780c51be6019479086f10786059c6b184db1bda016c8ff80ca80bf020c0628df3000607846c2819f00be02ac0f5820c8157033406780d10b96329c04b8105185e00ec0858de3006a37c40628df308aa01940738c231b760eec43f826f0dde0a1c14086fb1bee377438580af036e37ba02fc10b1bc6033406780d10b96329c0828c2f00ca00d46f8805d00be308c6dd8deb077609bc7a990768107031400186730a06146401a8df1018a37cc22a8003019a0cac6f4832f059e06946ee8083194e03f408080ff185e378c6c684750aa60d4439b84c310cd020e001832b1bd20cbc1458ddd018a37cc0d280351be2115407380ab1bc6042c0838d8d185e154c033808319fa046c6f640ab800602ac1978ddd01360cac6f4828b018a37cc0d282a904d6030461781051b1a061c68480511d4d030601a8df1018a37cc22a80030ce219b4339806501ce01dc033803b1cc613ac7b88c231bde10e40968dea815700d46f880c51be6115403280e702c6329c04b81251b1a04140858c2f1bc6019c01d80c100b637b409484db1ac6087c9188d85026207dc0558de90f4a1be210fc03b00ce025c3928eff0de21bfc7e083bb055602aa0fbc32b000504a6062805b1bda37cc0d180f789b6358a060c1251b1a042c0828163194e03146f981290182020c07b8ded0197032c6f7412981ce00d46f88065018a37cc22a853b0f921ec4242412582c6329c01a8df1018a37cc22a800300ca039c06681bd0aa606640928de90252358c0be8deb0a761f1c3e68f150e722eac0e68d0903ee05a20bec439206e3042092c0c51be6066401a8df10aa606f40b18ca701ce05f40e681cf06a2378c0838c2f02d2136c0928dec82fb03146f98199006a37c42a9809708aa019407387310e721f0c3da853d08fe1aec35e842d1bee3cf46f786130516020c3ea806d1bd9058e01a8df1018a37cc22a8003019a040407f8de31b1a) (ReplayFast.packedGroup 6 0xf34229806d2095003e01f80ad006a10fc6f880131bd60f3422980171b1a03e40528003000206cc072827f09ae358c0ca800e807f00d421f8df1002637ac1e68453002e363407c84291be6154c01f40ad806a10fc6f880131bd60f3422980171b1a03e4214801b1a12000c23784171be602b40cc8553039a11fc0c087ab1b0a117c6868d62815f3a5c5d54035806a37c40098deb00061da4617924b00be1bb2056c05f0e6100d600b8d8d003a0fac92b40178002005c653803508ca10fc2b08498806b37c40098deb0006017c376924b006a30ba02fc0131bd63bdc38883f5015e37b201ac035002f004c6f5801b1a12005c02f8ded160e37c402180ef08720fd422983cd030a3c846c287af0e9a044202fc017008300045fc4017814e025c0098deb003634240018001185e03a402081851b0a017c236836d09a6136c00b8df31ac609fc016811503463a5477586f308c63d946fb80e31be9017e61780131bd6006c68480031bda458425c86ed1dee1c4481c80c307222e5c2934041985e03a400d8d09002637ac02580030002010c23285610082458403e842909310106021801b1a12004c6f5804b067e134c2148df3008202b2013c8d90e361e6481c4013804e004c6534047a4b20202021cdf101de006c68480430006017c61780471bde10b4883807d0dfa0f5478a80af89a600b46f940478026011a02fd027008f37c46f58003180230bc02f80471bd9017e14f8c10808f03bc00d8d090086000c1f984d309b637cc6b1802d022a1c4c37d870f182202b40a18deb085212dc02a901e80831bf478a802d8036342400184db015d009e00084412149004e1b380a50006000404b802d07960f941ff83f707fa37b461783ed1be237d407a83c308a6002437687af1dee0edc1de80130b42032c2388d6309ae37cc02f8d8d004e1c22016c01b1a12000c016804109a6136c6f98d6303462e5c74a86f30786076a016c02d1be2119421e801d1f9a3632016c02d018e30ba016c0ef008e37b4229801b1a12010c1b3800318b6020477f86ed0dee3bdc3da83b70026032c6b184d71be6017c6c6802d1b0a067c0c2817480bf006c68481870aa6017a016c3671bda011c07780030036342402180810dee1ed422986ed1dee0edc00980cb1ac606bc26b8df309a201b404b80a500024664066847101ca009e013827f005a37a2066cded08a6000c00d8d09008603bc04086ed1dee0ef403680971bee16846fa80cd1bd20a4c01640cd8006006c684804301de020437b87b50de2410c8188de30b1a03ec62c817b0a6e24fa065c00318b63a542298ffd11b236146f98f9704f1031e000882a808f11e481383d48083134c1e580011be6011c4158040808f0f2c2368001008e399c28180c705fa37c2063c01b1a12000c000845509b6358c189847d08f603048528ca6808f0f2c2368001085210f42208df1194e03bc22a80c11ac620ac02340c1812e006c6848003000204540d18eeb172e09fc38980170df62f746c64041985e134c00d8d09007a000c6c280c1085210f42208df1008e329c0778d63030a010405640c1a176399a05acd630163065400d8d09022a01a40c380eb00860274001800117662ed45d581f30e263c5474a85510df61c3c39a8bdd02860504214842f096e37ac02a83fb0752445c1ac8df303fa1b7200ec465000200746178405092d00760588ded0036342403b80f1016a1bb43798ef70e6e03040c38ca723ee0dd42898deb22c20072060c4650002126400185510ab607340cc8df2816b03c400d8d09007a1194001800101020f2c24b40b1803634240018d85022e06040c980b1185e00f407880c10e6a1ccc3788723010205dc05a9160818302c461780f10036342401e8d85032606042328003000207342a884950796020437880c0816336142328001080a12540589089194d031600d8d09085210fc5ee8ca68183006c68487251fc102d62818e5e8163006c6848551000615846c682ff1fde1cca057d2031ac502ae283917e8123492c7bb84808037024400d4087903230ba037c429088203b423f405f81d2000c1e1805f0de637cc39b806e80fb0f0c074904c80bf03e4001803b07861bbc37986fb0e6e02b488382ff08520882020d0971ff900266fa83b1185e000c79086f1078602040438ca7001221543f985a105363d3a00dc01b029100761c89038803713c400e8df1003613cc02f401b803a37c42648deb003612dc0018001126e4784617804124961bb437787110f12052c1c2838d1bda004c2bf817b09a624fc26d8df30a6e3ccc6b1401b80020f341ed8ded003630ba02fc4c91bd604cc0018435087210dc653804f185e0f6c4918ccb1279007600e84f10925016e8ff8dec803b10a425b8003074213246178deb0082007402d8ded22c2052c3c686f707863b64653405b87d607e200ecdeb074230bc0008d8d01e2007402d888322c1016e07880410006020437686ef0e221e240a583851bda004c26d81571ac50076020800307960fac0408ded0dde1e240a5400380be329c02d8c2f01d2019c04b801d1be2000c6c680010ac207547e88191035637a403e83cb07d60fdc6f683911bd60d6c1db8f211e4a0a141458cb31bc501f60018d8d000200746f8856101c2075202dc01d00b5017e00e8df1000636340008f2f0e7a30bc0018d8d0352))) (q (q (ReplayFast.packedGroup 6 0xcfc6f9842908b6068c01680c10e26361439180aa806b110c88c402589b6004a00ec01301ee000c00b8c2f1bea0f7c00d8d09007a03d404086ed0e22004c0418b96802f0104009c0131bda00246c6800f1bde006c6848003003a37c400b8e7f185e0f5401e80f5008d005e00e8df1002637b40078def0aa2005c39e8ca701de10b473583d300ca37d200bc01d1be2003c6f78ded08b230bc1ea8016803b00246c685610012363400981a90002075200bc0091b1a003c6f7801b1a12000c01e80f5012202046f586f70f6a11fc214842d061e329a009c0170026358c0078def1bda00948ff801d0e261e7c2128503004e37cc2838d85001236340d383cb0a8e05fa013c0091b1a06b40008fce803b003c6f78ded1ac6004c01291ff07960d7c22c80170036342408a806d013a000c00088d91ffa49346f98d851bd214246dd8049003a104c3d086d903c60f9a00ec001014212ac007801c804b006c6848115001e37bc1af8459000600043c887950f3e3a5420988d91ffa49346f98d851bd20284255801d865a457a00bcd631bda003c6f7801b1a12000c617803d002e00948ff401780363424617803d0026358c08a800f1bde37b41af845900da00246c6809d00060f2c1ea83d71bea0d846fb80431be6068c46c90250e261c6c0ef879f0f32104c1df860522be18c477580f31d46378a009c01b1a12358c0078def1bda116400180131be2005c6f5842f194e00746179161009640e4012c7950f323a5437b8025172d00760048e851b19005e0098df1085200246c683f720d5004e214800f1bde00246c6842d0856329c1878dea8013000400e8035194e005c6f5800908524292004c0271ac6004c26d8009003a00d46538ded007e013c1ea403f801e37bc1af8f21003a02dc6f84013803a004c6f8855301f2003c6f787af1d01009e00d8d09002600746f8855301f2003c6f7845b0906226c3d740178012007401a8ca7002637c42a9800f1bde000c048868e8013004c00e8df10aa6003c6f78003001237b400b8deb01220fcc617401780120f946f640098796005c0048dea802f003c6f7835f002600746f8855301f2116c215847f0f5e3c8405b40098796007401a8ca7002637c42a980f900020ffc1fe80090f5e005a00ec0130332003c6f7801b1a12000c01f8deb0096009c00e83cb080a0fac6178ded01e2020437884b2803b00fc6f58013001e37bc00d8d09003a329c2178bdd0dfa1bec78a805b005a37b200ec03f00aa37b400e87d122c10156013800f1bde004c22d8199013a136c0168d631d2a01a402a8fc0803b009c0098199001e37bc00e825f0965016e013800f1bde004c22d8199013a01b400e870480ab03c434740278172006c684803f1bd6012c0078def0006009c6b18055185e136c6f69161008d015620280271ac6006c6848055022e01bc6c24055804e358c02a8de31ce236ec05f80b9007e37ac0098199001e37bc00d8d090006000402d8ddd05160a340f18de91bee20547f183f90e6e028404f85511926073202dc0271ac601546f1827f007e37ac0078def00363424051805b1bee0a4c6f481b50ffe37b43e88ca720be10bc6fa8bdd21420bd202dc00f1bde004c22d801b1a12024c1fc81af0aa236140c0850e80ab00041428281050e37a46ee8df701463f8a013c00f1bde00fc6f5801b1a12004c5d58055185e02c4653804f0036342408a800f1bde116c00183cb07de009c6f640559d2a1bcc78a8735017209fc00d8d09007e37ac02580130332000c0008077010201fc8b083cb08ce126c2a8805b03a100fe009819900363424001803f00be358c5d58f151d2a1cd4379805504fe02e40e58819185e016c03f40558026017c6b1801b1a12045402a83cb001e37bc22d8199013a000c77586d301e2378c4198c2e80bf206402f8d8500f6140c686407b89b637b440c805f1b0a01bc0078def00aa206461780f100ce0f2c01f801308b6066404e800305661c142a8879f084a10a4249406f835e0284000827f01ca11ac6fb8293051a0f9c6f4405f985e03c400d8d0900ce00fc0078def0026116c0cc809d0006141c32e83b91dfe1c847e0873104fe072c02dc2af20b6378a02ac05f1b0a028402a81af010e003c6f7801300363424001800100ce00f407880810dda3bdc097827f01ca119c02d4055803634240018d6300aa30bc01e80f101021504376405587ee003c6f7800100aa02d465384430116124a02fc013001e37bc00d8d090a0e01ec043403f803634240c38375194d005e03790a4802737cc26980170026017c01a803f07a9017e6f98017008700042349010807f013c6534013802637ca01ac01b1a12061c021401d81d603c43478ca68027134c6f6800f1bde006c0098d08802f134c6f6800f1bde006c68483cb0027135c8ff80af1ac5003e00780350a45003e0078ca7002e363400d8d09030e010c0098deb0096000c00e8429160e30bc8b0807c806b005c6c68199001e329c00d8d09030e010c23280eb000600041f584db005a358c38981f30df615440628494801f00d421f8df1002e36340078df30aa6115407c8429002637ac001805f0dda1eac925847f185e0f2c027400f844a005c6c68035087e37c421480131bd6003c6c280990326030c01f80ad014a000413f80e5037237a4149828b1bee184c05982668187) (ReplayFast.packedGroup 6 0x75c0258a3d029233bc5d386a902b233e427c84dd051e1db43c082e106ae011c503404b89e6010a023c52b04de09c4703404392e6295450a8137008e28f40218291144207040258a470a5617146ea85bd04e2281a025ca5500961fec7a3869d081e295a025ca1514aa1d9c17081fb0052001427d837c809304dc2958188808f25cc50a827d14a9010e4b980bb1435010636a8a56807f158420d403d884e245a01dc6a91a4900de25680370a8a082c1929216806f173c2a284f50b9100d61908846805b04dc4f44027a19a05ba012c3210409008e1cd889c80030c84000401d80ba414a00dd1a10b2d005e29880158c561b8a008c699235100360088ab3002a2aec00687fb0f6e18442eb4015802e2b243578015058206c40088ab3155a14b4642401780222acc00a8aad0a5a005c567851d190d005e00980170ade15a42cd4017802600540b781fb00222acc556852d0cee1474530801b205a16b412b8ac70d06265c054808d04f6197c3ab87fd0f721a7400b84bc8037004c00a816f14c214740088abf0ade07ec5598aad0a5a103400d801f00c2014c02c889d142a265c0548c85069e0dac5c9875b09ba224c8ac824301b22e8200dc41f1166004c2b782d70b35005e1bc889c802b005411d8015002615bc459804d07460e4c256825b0d2a1c5200ac01102aa2b2435781b10c7a3212009c69b0009004600984ef157e00445568997142a12740e1892a802713c426e4011802600445614013802613bc1a18133073e22744cb8abf0a5624ac15c81c30d460b943fd85330e5206240c78173014e1b5c69b4013873e22742b78341009a2aec2778abf0d46200c3e9899721aa24ac7f2823f1d762b3a008c14d00262b3c0088a9a80270c644cb852b190d004618c899709e21a4455080090bd2178c2ed8ac309222b1a006c5dd0d4500260e386490d460ccc2d78802800b083c0028a8515860c84006400580220024101800514c21a8c3fd87d90ece225c16d81330cc6161c1bc83b514f635f44c14005801200440098203041e0af400a8a9b040e001200ac009002246f2009c61b1429004636d8008801b0af41c182d51499002615e86c7041e142c002c3211b91000e7238b7880030044254800d001213e41e582e305860004009801500060a447308b890b4a008c00e8a17003632b45e38cbb1dbe005c77c80370dda00e402e808509e2001409d8a3e803b000c008800109f212a41488b890b4a168c0098009001a21541238c4b18a60f0400b82350039008e008800d002612a434c81e9046a411c7578b24803700440068013001212a4001829109f228240008b890b4a168c00d8c4b1876314c1e0801704d608d461f801da08e219200dc0030022000427c84a905222e242d285a3001a004c17183cb0036384c70783c1002e08d482388650d8e382200bc69903d617640f64003802a004400082e300120f2c62880170006330400d8e10802b0044006801305861a6402c87731cc21c1c89083108007005c0048c51002212a4006801300020b8c2bf83cb03d23d6411a8cc1208e38ac01d83bb1eb6391437686ef1c3a38dc77c8789050608a41118015070e10a46a688490005005e0088009057a2152009c01100020b8c00480a10146025404f80a5004633046288e111c6e361c07482890026005c6b78e3d03360464282401ba0160eea009c009002212a40098001002e136c001401781ae035406980c9002212a42104013814a008c93080d70146222c471885510ca2102008c00d00120f2c0f380110b3e0f1431782e307da004c05080a3013e02940118cc118a2384471b8e311b0e03a491284590f2a3c8474a8ab11ade0c14711819d19f9004e008856d001a079c317800921da0f1432c90470816004c0f2863e80230034478912f01aa079c11a80110b29004e181912080230034478912f01aa079c89d913509f201ac02c805d09e200441488b65159a257c547813b000a344c1358d148023349c8ad88ae801b084c0b784f914aa1564006400f99fe34541248bd4801b0af443b84f9042605bc00682970d2218b400485a70d9a08e417b86c7187e38741268dc8801b002415e85a7001a15cc88a400d801a003c63082491bb5003e127824b185500367108c45049a373a004c4f9001a084c0b780090046027c05191430022228a004c063001a1674004800d073a165c2d5857300d608da004c73d001a084c0b7887709f212a400482990b3900265c480cf01a20424083864b1ba6002451b83e91a9a1e3a006d0a700a639ec064877307fe1652004c0170007482c431400180020f2c00b8c2f0026003c6f7800307d60f946f88deb01ea492c37b87b5110d00060138df3001a37ac00b8c2f002600246c68003000200b474a86f3249637c42338f80801b006c6848017185e004c0078def0006000400e82ed1bee00946f884d309b637cc6b1811503463ae413f828700190096009800108ce125c0008013006a329c233800f1bde00741768df708ba006c6848429004a358c27384e31be6145c24d8551007a34346c2403d822e061428740258002004c01a8ca708ce003c6f7801d05da37dc22e8025008637ca012c017185e03a400d8d09007a000c0d180c1172e36143898185249d007600b8c2f002600246c6800f1bde006c6848001003a37c423380251ac600d465380e909a6)) (q (ReplayFast.packedGroup 6 0x1a6c000800f0036498402188070aea0064030834109da0c6c02d817880c3006c40392610aea164c03082d10e0e02141bb4061a4c2006c40380190d2e15d433a805ba242014e19082ea80371a5c930857510ee411c00d8083063608bc2ea40418002498400780430aea467418540198b7208bc104400f80e615b404d862f03ce12a2000c69b003201340008f131afa260c31289f28003006419c80010006003c09c807b10061f4c0498009011a203a00cc1b1001e00048c28019107e024c11e4019800220fc09c80130d36014a007c001027201ec3fd87670d360064009804b0cee2e3c020800f00b61fa441f805390c213c41cf811d076a1a642528e61214e0c22007cb8f027201ec3fd867702de07ec044816f03f604e4412800f16a90006277801900022e3c025867700a6025c3fd87670fd2016e33086af151a395c56540538362014c3fd807b0d3a1a1435040538d6a2e3c4fc8d8116cd003e03d87fb0eaa224c4fc40018002002409c869b09de003c290806300fa0132007c1b11e2620ec8c24001800200a4009869b09ea04741d184ed00b60af409c804b011e0c840a480671846003c2c68601045e20dc1c04001802600042c78139059e45ca000c13900261a6c03a806100a6000400981b10d360c8404a40758272004c8a58e61214e1c1c3b9917280cf004c2cb85ab0cde19a48e58075068d00fe033803e8127004c278802d0d320dbc02d40198026024c005805b03f6006409c869306de002404f81b1157e187478d40938016016c09c8693068601742528e3880b71a6c02d8028803304e403d87fd0d26002c33b80b70012024c6eb8019151502de005869b06de00a402d800480bf22741cc805e816b210c00440b38a2e0022031c4b70016140c29080628163011c41c8e06808f1adc1398d050e561cb475e878105c2011c1ab40af94c204fc53d4037806e0022052c679044d025626e8595107a02dc2b8856d20cd01ce039869b005a07ec280869b009a1bac6a48d3915c604ec496402d89de025403981fb103601cc0fd869b005a013204ac07300261a6c1cf84ef012901ce0398012812b0074263405f89ba17bc02540098012017c5b74009957602c4277800880bf13dc004c05f016a00244ef8aff15761b9c4a5400980122b9a02fc00915ce012c4ef8b6f0026003402f8d7d113a17bc04a8b58801329f457f8b6913be071c55d800916de012c1008f510efa1d9c27982e1027e2d62004c0a50d260a4457f8b690012277a052c291015e2aec5b889df01662da4356807b0ff619dc92e835516d9017e02f80b281471fec40287670f060b840c08f5080e3092c025405f9b5e017c038409f89de002a044c7e90d661abc04f8ac880171a6c00581490642075c21887508017426434d81390112028c2da84f50bf6002c0a4831f0d89028e828813909ea137405180a50d220d2c2b786d101ba122c34d834d0646039438c857b23ea22443648563020a0c7c3088e3e814b491c19185428147003484c80a3005207ec01640a3805207ec01b90991a921662017c8ab1a0100b66a488ab06c5009e0168abe80330d0c00e82a7004e00641cf802e8143056c24f409f85223402049c6b12089022e7458665048100f6222816e80571a6c015803c80c701ec3fd82910cee1fa48c286b116e1013e00a8b548087013c8ac403f81260aca01ec697059e0c3419982910ada0af401e85f91c3a17441c48040807b0b3c6b68d690f9e0af401e811d0802018a01ec4dd0d2e0af4167830d066635b46b4856d0b26138c729804103ba21ea015c697059e16fc02182bd09ba00ac01e80b88057180c2dc80bb09ba010c2d982cf0bb605bc013811d06f202f405080a30056027c052808b11d60cc4355827506660c142248479013e02843518c85100220143cd878307c200fc0ec8ccf105902f6301804302de04741d185b309da08bc3a1403f8a4a229476d84ba807b16fc10c8697059e176c0fd90a722963cfc0ae80bd078e02fc151803f007902fe35188010e92094c025403f82d600fc36740b9a29602e205dc2cf017635a2021c4dd151e0b3c021804c8177345c2708e8c8173429c0ae80bd10f5010e3638005057a23cc0218201017237245c490a703ce057434b856d0ef222ec43d40b98b3e179c3008e1c816f38ac4228e30816b13dc5b8894b15761a245b48aff097e34b2059cd7d16b102c65ac8d7d13bd02be55d8a7d237a2daa056c13b05b902ae135826f1b89029e19383230375027626d8db28137334c0b74099955e26640548a62812f06c4351409587361372049c8c3113e024c45882010095024e45880930562012a049c86f012e026c13b87571d7a0b8409b884a812316e488a408d83924362045c0a3014a035406b8214810f087420c4085814a07fa01ac203150900c60af82d300621a6401a887281070c6c40640818c7a2b2203fc6830d3a1fec40087670fbe161416d407d9e263624407407b85221a8a037c2c700db0b6c006404f873a0e3c38383c50bf215b4027867e80d7250c881402f857200ba034cd55181e059c67840659d7a1ff46af84330d39018e611804a80bf07ec099821b02dd016e1ca82a709e2180202ac5cd1111013e2bc87be809b003456640078c82001a025c917142a25cc51081370095010e02189168097012c27b8042809725cc0e08043148e) (q (ReplayFast.packedGroup 6 0x2400180050016000441f8a61159e2a6c5618abf0d5a0292005c04b0012000c00d8ac28013002c0008013000a20fc0018abf159e2acc54d81c906fe00040028acf0d5a2a6c19a8a61009600240408d6a8007004c001400980024514004856f21b9000e000800315fa20fc53580170096228400f83388007002c00181c90026012c000883f008a003400a40038002004c41f8b5b0096007454086e90006007e1008d77208d00760008b5b107e005e045865f0cc24542004c0092289003e1038a9a800b001400b4007910a003a002c021000a19bc338801f06920c52002c01d0692001426680068043003c00584d308ee22ec1788004803f003c17b82a5003d005e18b800e80230044308814900960ac400981d7057a10c467640119266184454d801300220804170876d0e3e002c02284a702e1004600981d70292184454d884d0016003c57e883f015a1c740b6814f110a33e40068077062e00cc03780830022005c65584cf06ca419c173822a801f0004009800e8033098401a4017802e0062002cc8f0009007e75f8004803b1a3400240198016001400c801f003a0af468d401f8bb634d40108073204e34ba00ec0711a060074697804b049e0b7c5ef401d80de07745ef401b800a13fc03a4015802a276200cc03b1a85005e0008148802b0054009883e802b00540098b5a802b154457e81c71566075c0a48611174e017c53d400f8c22003a009c4f7000900465e7806f00d1003e0eb84310911003609d80ad00f1002e27c8005800a013400080410016006400682c9004a004400b802d1b06011c00780148023009400080130022005437380588023015401b4005859e0134033802b000a002c00c804b004a00bc10082e10ed61d9c3a487590efa224c76d8f5109960ccc0168197038e004401180a1043200a412885db24c215bc2b98336801f0004009813f00ce051c39786b10d5e01b403280b50166003c0b98009031a02a400f400189e60004279801b063a0072010cbdf1a8601ec69a401d89e213cc00e84ef21aa00fc249802b1a49007600e84f109e60df427784f109e6006c249803f063e075c0168da0803713cc01e802709de016400d805100ba015c0eb802d09e2008423c8ce90642013c0228c0a804300b40eb83a50682003c3578039004215fc25b8029006210a46db82a724ce0bbc02980cf021e3354021807f00920e2c03e878b18122efc60286fd098101266cb8c9f0422002a021c063001500c6033849300b6010a00dc03d09de13c486a81d7005a00c400d8321160e3682018c03d004e0e94277802d03ae435427880590926006c6d68c15010e01f404e4027807a00c486a84ef09e2075c0168048803700b40eb80590b86006c03080268093124c01f802b19e900c601e8699094a0514091914700620512021c811002d00f6279800180021294005803d002a1ab4042403d89de005c01e80b50a3e1ac4000804d0f76002a01ec4ef002e00f400084a502e60134021858900b21cac0248018810b013403387da80471ab435880370029006e01181370035020e03d91d880ff0ecc26e407d87a2137203dc3d709b901d62f684dc80e70f3c26e406f87ba1372004c41d001101b6256800880b719f402d8ba480c7018c0368caf04d232d2036c0ab04d9019e03684ef00cd01b6009852f0031019e00b852b003101962a5800880c73714651826b1b95018623d84dc80bf071c058400180022e0a013c001004d016e000809880b300044af405380022e22027c0011491010e000906880830004666403f80020ada01ec001112900be00086c6805b0004258402b800204aa014c0011cb100960008b0e80470004557401f80022d4a00dc0011395006600089f6802f00045be401580022e42009c00116c9003e0008b8c801b0004578400b80022a3a003c2cf0ce9000600680130032012c100800b00f61fec3b382e105b60b2c166865b0cca20143c187f91c9e20043a487c10eaa0a44000856f000e181434d8017002a10a4007825b02a2002441d801b13f226c409a82b11db63d4412a833b067a214c01f82770e4e14e200dc04b04021fec3b382db05960b3433282e1100a1e0c3e08007000204fc09e8b5f15fa2d9c76d8f5101460cec19e81c50a1a13940f7807e802b002c00c804b040201ec3fd876705c2005c16d86610ffa0a4433b801b0d96013c8c28015116a04fc4e4401b80020d540054017800215bc00388bf06a61a6c012400b8096006410080010ade001c34d80170016003c0168023073614fc6d787a3005d005e0038aed0036017c00b84a08037001c576804b00320804000856f0d3636bc38b89a115e61fec00b8767001e157c17040178d5a012c00c8201000e19dc00d8daf00ca214400b85e48037001c41889a115ba22ac6614019800215bc003804b0d36006445f8a891306003c0fd857d015e33ea00cc02903f6001c0258a89130615f43fd876705c204dc490400f89e2180440f4007802600042ba869b24c2003c34b8043008216d400380190a3619d48678321005500660078007058e01ec3fd876702de07ec0364007801e0004020807b0ff61d9c2ba869b0032007c1d1803d00b207ec226806f0036001c34b92610aea19d402d810300c2018c048805280c7498405391f480c315d432182311a31016e247857502c21c6413182168033) (ReplayFast.packedGroup 1 0x1c000800300222482001c00102a2000c002800f009500160008009057a012c0028d1d00d600646e640058096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32606 : (runProg 6 (evenMask 217) (s32606,get4 s32606 0) p32606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h84 h90 h93 h94 h107 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s32606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z875,(R (R Z5061 u84 84) u86 86),Z875,Z875⟩,⟨Z1860,(R Z6769 u28 28),Z1860,Z1860⟩,⟨(R (R Z2717 u84 84) u120 120),Z7616,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z163,(R Z4144 u84 84),Z163,Z163⟩,⟨(R u7 Z1132 7),(R (R (R Z5295 u56 56) u86 86) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z6900,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4743 u76 76) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,(R Z5632 u96 96),Z1379,Z1379⟩,⟨(R u108 (R Z2294 u76 76) 108),Z7088,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3380⟩,⟨⟨Z653,(R (R Z4932 u78 78) u86 86),Z653,Z653⟩,⟨Z1724,(R (R Z5857 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2576,(R Z7297 u28 28),Z2576,Z2576⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3903 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R (R (R (R Z5124 u56 56) u84 84) u96 96) u120 120),Z935,Z935⟩,⟨Z1919,Z6795,Z1919,Z1919⟩,⟨(R u62 Z2777 62),Z7732,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4244 u56 56) u86 86) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z6939,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4781 u56 56) u76 76) u86 86) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5694,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2354 62),(R Z7130 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3441⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z6051,Z1756,Z1756⟩,⟨Z2619,(R Z7448 u28 28),Z2619,Z2619⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4018 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R Z5156 u84 84),Z974,Z974⟩,⟨Z1957,Z6832,Z1957,Z1957⟩,⟨Z2863,Z7798,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4458 u56 56) u96 96) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5402 u90 90),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R Z2160 u44 44),(R Z6999 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R Z3233 u64 64)⟩,⟨⟨Z461,(R (R (R Z4856 u56 56) u76 76) u120 120),Z461,Z461⟩,⟨Z1578,Z5732,Z1578,Z1578⟩,⟨(R Z2427 u43 43),Z7164,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3501⟩,⟨⟨Z770,(R Z5005 u78 78),Z770,Z770⟩,⟨(R u107 Z1796 107),Z6717,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2651,Z7499,Z2651,Z2651⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4076 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u29 29),(R (R (R (R Z5205 u56 56) u86 86) u90 90) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1996 7),Z6883,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z331 71),Z4676,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5467,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),Z7063,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3326⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4904 u78 78) u84 84) u86 86),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1674 1),(R (R Z5783 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2498 108),Z7210,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3547⟩,⟨⟨(R u1 Z814 1),(R Z5036 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1844 u44 44),Z6745,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2670,Z7577,Z2670,Z2670⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R (R Z5071 u84 84) u86 86),Z884,Z884⟩,⟨(R u108 Z1864 108),Z6782,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2740,(R Z7633 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4168 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z5304 u56 56) u86 86) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z6907 u28 28),Z2058,Z2058⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4750 u76 76) u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1387,(R (R (R Z5640 u56 56) u96 96) u120 120),Z1387,Z1387⟩,⟨Z2313,(R Z7097 u28 28),Z2313,Z2313⟩,Z3386⟩,⟨⟨(R Z675 u30 30),(R (R Z4940 u78 78) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1736,(R (R Z5866 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2585,Z7378,Z2585,Z2585⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,(R (R (R Z5135 u56 56) u84 84) u120 120),Z942,Z942⟩,⟨Z1924,Z6804,Z1924,Z1924⟩,⟨(R u62 Z2790 62),(R Z7743 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z267,(R Z4276 u90 90),Z267,Z267⟩,⟨Z1182,(R Z5366 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6964,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u65 Z427 65),(R (R Z4793 u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1484 93),Z5701,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 Z2362 62),Z7138,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3452⟩,⟨⟨(R u71 Z736 71),(R (R Z4981 u78 78) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,(R Z6131 u28 28),Z1760,Z1760⟩,⟨Z2632,Z7454,Z2632,Z2632⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R Z5176 u84 84),Z982,Z982⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6840 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2868⟩,⟨⟨(R u71 Z318 71),Z4486,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2177 108),Z7039,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3257⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1592 93),(R (R Z5740 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u107 Z2438 107),Z7185,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3512⟩,⟨⟨Z777,(R (R (R Z5009 u56 56) u78 78) u120 120),Z777,Z777⟩,⟨Z1814,Z6724,Z1814,Z1814⟩,⟨Z2657,(R Z7512 u28 28),Z2657,Z2657⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4096 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5241 u86 86) u96 96),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6887,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z335 7),Z4704,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5496 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u107 Z2234 107),Z7069,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3337⟩,⟨⟨Z551,(R (R Z4909 u78 78) u84 84),Z551,Z551⟩,⟨(R u65 Z1694 65),(R (R Z5820 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z7243,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩,⟨⟨(R u65 Z843 65),(R Z5040 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z6749,Z1848,Z1848⟩,⟨Z2680,(R Z7588 u28 28),Z2680,Z2680⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5078 u84 84) u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1893,Z6786,Z1893,Z1893⟩,⟨Z2758,(R Z7650 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z5311 u56 56) u86 86) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z6914,Z2074,Z2074⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z386,(R (R Z4758 u76 76) u84 84),Z386,Z386⟩,⟨Z1391,(R (R (R Z5651 u56 56) u96 96) u120 120),Z1391,Z1391⟩,⟨Z2332,Z7105,Z2332,Z2332⟩,Z3422⟩,⟨⟨Z705,(R (R Z4945 u78 78) u90 90),Z705,Z705⟩,⟨Z1743,(R (R Z5872 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2596,Z7416,Z2596,Z2596⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3982 u76 76) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R Z5141 u84 84),Z961,Z961⟩,⟨Z1933,Z6811,Z1933,Z1933⟩,⟨Z2838,(R Z7752 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z271,(R (R (R Z4303 u56 56) u90 90) u120 120),Z271,Z271⟩,⟨Z1193,(R Z5376 u90 90),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6980,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z436,(R (R Z4834 u76 76) u96 96),Z436,Z436⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5706 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u62 Z2368 62),Z7149,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3469⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4988 u56 56) u78 78) u96 96) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z6331,Z1765,Z1765⟩,⟨Z2642,Z7468,Z2642,Z2642⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4046 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1981 7),(R Z6846 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2877⟩,⟨⟨(R u71 Z322 71),Z4570,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5440 u56 56) u96 96) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7045,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R Z3263 u125 125)⟩,⟨⟨Z496,(R (R (R Z4886 u56 56) u76 76) u120 120),Z496,Z496⟩,⟨Z1614,Z5749,Z1614,Z1614⟩,⟨Z2454,(R Z7192 u28 28),Z2454,Z2454⟩,Z3522⟩,⟨⟨Z783,(R Z5014 u78 78),Z783,Z783⟩,⟨Z1822,Z6735,Z1822,Z1822⟩,⟨Z2661,(R Z7526 u28 28),Z2661,Z2661⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1089,(R Z5258 u86 86),Z1089,Z1089⟩,⟨(R u71 Z2019 71),(R Z6891 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4722 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1368,(R (R Z5506 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7074,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3353⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4914 u78 78) u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R (R Z5836 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7262,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1852 108),(R Z6754 u28 28),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2687 u56 56),(R Z7592 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5092 u84 84),Z917,Z917⟩,⟨Z1900,Z6791,Z1900,Z1900⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7689 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4208 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5346 u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z6925,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4768 u76 76) u86 86) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5684 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7122,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3428⟩,⟨⟨(R u7 Z714 7),(R (R Z4950 u78 78) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,Z5977,Z1750,Z1750⟩,⟨(R Z2610 u122 122),Z7437,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3651⟩⟩,⟨⟨⟨Z35,(R Z4002 u76 76),Z35,Z35⟩,⟨(R Z968 u84 84),(R Z5147 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,Z6818,Z1937,Z1937⟩,⟨(R Z2849 u56 56),(R Z7760 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4358 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u56 56),(R Z5393 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2141,(R Z6993 u28 28),Z2141,Z2141⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z453,(R Z4845 u76 76),Z453,Z453⟩,⟨Z1560,(R (R Z5714 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2415,Z7156,Z2415,Z2415⟩,Z3475⟩,⟨⟨(R u71 Z751 71),(R Z4998 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z6713,Z1788,Z1788⟩,⟨Z2646,Z7490,Z2646,Z2646⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4056 u78 78) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,(R (R Z5193 u86 86) u90 90),Z1024,Z1024⟩,⟨(R u7 Z1990 7),Z6861,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),Z4654,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1296,Z5456,Z1296,Z1296⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7051,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3321⟩,⟨⟨(R Z518 u43 43),(R Z4896 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1659,(R (R Z5765 u56 56) u120 120),Z1659,Z1659⟩,⟨(R (R Z2480 u44 44) u64 64),Z7197,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3531⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z5018 u56 56) u78 78) u120 120),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1830,Z6740,Z1830,Z1830⟩,⟨Z2665,Z7559,Z2665,Z2665⟩,Z3776⟩⟩,⟨⟨⟨Z156,(R (R Z4128 u84 84) u90 90),Z156,Z156⟩,⟨(R Z1098 u30 30),(R Z5269 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,Z6895,Z2030,Z2030⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4734 u76 76) u78 78) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,(R Z5598 u96 96),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7080,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3372⟩,⟨⟨(R Z625 u29 29),(R (R Z4926 u78 78) u86 86),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1712,(R (R Z5847 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z7275,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩,⟨⟨Z859,(R (R (R Z5055 u56 56) u78 78) u120 120),Z859,Z859⟩,⟨Z1856,Z6759,Z1856,Z1856⟩,⟨Z2695,Z7607,Z2695,Z2695⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R (R Z5063 u84 84) u86 86),Z877,Z877⟩,⟨(R u108 Z1861 108),Z6772,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7617,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z164,(R Z4146 u84 84),Z164,Z164⟩,⟨(R u7 Z1135 7),(R Z5297 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),Z6902,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4745 u76 76) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,(R Z5634 u96 96),Z1381,Z1381⟩,⟨Z2295,Z7090,Z2295,Z2295⟩,Z3382⟩,⟨⟨Z654,(R (R (R (R Z4934 u56 56) u78 78) u86 86) u120 120),Z654,Z654⟩,⟨Z1729,(R (R Z5860 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2581,Z7300,Z2581,Z2581⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,(R Z5127 u84 84),Z938,Z938⟩,⟨Z1920,(R Z6796 u28 28),Z1920,Z1920⟩,⟨(R u62 Z2780 62),(R Z7739 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4248 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5362 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),Z6952,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4787 u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 (R u93 Z1475 93) 94),(R (R Z5695 u56 56) u120 120),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,⟨(R u62 Z2356 62),(R Z7131 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3443⟩,⟨⟨(R u7 Z723 7),(R Z4965 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z6063 u28 28),Z1757,Z1757⟩,⟨Z2620,(R Z7450 u28 28),Z2620,Z2620⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5165 u84 84),Z976,Z976⟩,⟨Z1963,Z6837,Z1963,Z1963⟩,⟨Z2864,Z7810,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4459 u56 56) u96 96) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2162 u44 44),Z7002,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z3234 u64 64)⟩,⟨⟨Z462,(R Z4860 u76 76),Z462,Z462⟩,⟨(R Z1579 u29 29),Z5734,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2428 107),Z7165,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3503⟩,⟨⟨Z771,(R Z5006 u78 78),Z771,Z771⟩,⟨Z1797,Z6719,Z1797,Z1797⟩,⟨Z2652,Z7504,Z2652,Z2652⟩,Z3750⟩⟩,⟨⟨⟨Z87,(R Z4082 u78 78),Z87,Z87⟩,⟨(R u93 Z1064 93),(R (R Z5206 u86 86) u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1997 7),Z6884,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z332 71),Z4696,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R (R Z5470 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u107 Z2230 107),Z7065,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3327⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1675 1),Z5785,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7217 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3550⟩,⟨⟨(R u1 Z817 1),(R Z5037 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,Z6746,Z1845,Z1845⟩,⟨Z2674,(R Z7578 u28 28),Z2674,Z2674⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,(R (R Z5073 u84 84) u90 90),Z885,Z885⟩,⟨Z1867,(R Z6783 u28 28),Z1867,Z1867⟩,⟨Z2741,Z7636,Z2741,Z2741⟩⟩,⟨⟨(R Z189 u76 76),(R Z4172 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R (R (R Z5307 u56 56) u86 86) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,Z6909,Z2067,Z2067⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,(R Z5646 u96 96),Z1388,Z1388⟩,⟨Z2316,Z7100,Z2316,Z2316⟩,Z3388⟩,⟨⟨(R Z676 u30 30),(R (R Z4941 u78 78) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1737,(R (R Z5867 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2586,Z7404,Z2586,Z2586⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3974 u76 76) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5136 u84 84),Z943,Z943⟩,⟨Z1925,Z6805,Z1925,Z1925⟩,⟨(R u62 Z2792 62),(R Z7746 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z268,(R Z4292 u90 90),Z268,Z268⟩,⟨Z1183,(R Z5368 u90 90),Z1183,Z1183⟩,⟨(R u121 Z2119 121),Z6965,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1485 93),(R (R Z5702 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 Z2364 62),Z7143,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3454⟩,⟨⟨(R u71 Z739 71),(R (R Z4983 u78 78) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,Z6149,Z1761,Z1761⟩,⟨Z2633,Z7461,Z2633,Z2633⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R Z5178 u84 84),Z983,Z983⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6841 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z319 71),Z4494,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R Z5414 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7040,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1594 93),(R (R Z5744 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u107 Z2439 107),Z7188,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3517⟩,⟨⟨Z779,(R Z5010 u78 78),Z779,Z779⟩,⟨Z1818,Z6731,Z1818,Z1818⟩,⟨Z2658,Z7515,Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4104 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R (R (R Z5244 u56 56) u86 86) u96 96) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z6888,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4712 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1359,(R (R Z5500 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u107 Z2235 107),Z7070,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3341⟩,⟨⟨Z557,(R (R Z4910 u78 78) u84 84),Z557,Z557⟩,⟨(R u65 Z1695 65),(R (R Z5825 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z7252 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩,⟨⟨(R u65 Z845 65),(R Z5041 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1849 108),Z6750,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2681,(R Z7589 u28 28),Z2681,Z2681⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,Z6787,Z1894,Z1894⟩,⟨Z2761,(R Z7651 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5316 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z6919,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z3057 121)⟩,⟨⟨Z387,(R (R Z4761 u76 76) u84 84),Z387,Z387⟩,⟨Z1392,Z5656,Z1392,Z1392⟩,⟨Z2336,(R Z7108 u28 28),Z2336,Z2336⟩,Z3424⟩,⟨⟨(R u7 Z707 7),(R (R Z4946 u78 78) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,Z5955,Z1744,Z1744⟩,⟨Z2602,Z7418,Z2602,Z2602⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3984 u76 76) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z5142 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,Z6813,Z1934,Z1934⟩,⟨Z2843,(R Z7753 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1196,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1196,Z1196⟩,⟨(R u121 Z2126 121),Z6984,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z3181 62)⟩,⟨⟨Z440,(R (R (R (R Z4835 u56 56) u76 76) u96 96) u120 120),Z440,Z440⟩,⟨Z1553,Z5710,Z1553,Z1553⟩,⟨Z2401,Z7152,Z2401,Z2401⟩,Z3470⟩,⟨⟨(R u71 Z746 71),(R (R Z4990 u78 78) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,(R Z6409 u28 28),Z1768,Z1768⟩,⟨Z2643,Z7469,Z2643,Z2643⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4050 u78 78) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z994 u28 28),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1984 7),(R Z6847 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2934 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4580 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R Z5451 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7046,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3317⟩,⟨⟨Z499,(R Z4888 u76 76),Z499,Z499⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5750 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z7193,Z2463,Z2463⟩,Z3524⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R Z5015 u78 78),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨Z1824,Z6737,Z1824,Z1824⟩,⟨Z2662,(R Z7529 u28 28),Z2662,Z2662⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4116 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,(R Z5261 u86 86),Z1092,Z1092⟩,⟨(R u71 Z2021 71),Z6892,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4724 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R (R Z5507 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7075,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3355⟩,⟨⟨Z599,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z599,Z599⟩,⟨(R u65 Z1703 65),(R (R Z5840 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7265,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3606⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5051 u56 56) u78 78) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1853 108),Z6756,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2689 u56 56),(R Z7594 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R (R Z5099 u56 56) u84 84) u120 120),Z922,Z922⟩,⟨Z1903,Z6792,Z1903,Z1903⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7690 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4232 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),Z6934,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3071⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4771 u76 76) u86 86) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5689,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7123,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3430⟩,⟨⟨(R u7 Z716 7),(R (R Z4951 u78 78) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z6001,Z1752,Z1752⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7444 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4006 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5149 u84 84),Z969,Z969⟩,⟨Z1945,(R Z6819 u28 28),Z1945,Z1945⟩,⟨(R Z2850 u56 56),(R Z7761 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4360 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2143,(R Z6994 u28 28),Z2143,Z2143⟩,Z3211⟩,⟨⟨Z456,(R (R (R Z4846 u56 56) u76 76) u120 120),Z456,Z456⟩,⟨Z1562,Z5725,Z1562,Z1562⟩,⟨(R Z2423 u43 43),Z7158,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3489⟩,⟨⟨Z754,(R (R (R Z4999 u56 56) u78 78) u120 120),Z754,Z754⟩,⟨(R Z1789 u43 43),Z6714,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2647,(R Z7491 u28 28),Z2647,Z2647⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4058 u78 78) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1044 u29 29),(R (R (R Z5195 u86 86) u90 90) u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),Z6864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4662 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5457,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7056,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3322⟩,⟨⟨(R Z519 u43 43),(R Z4897 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1663 1),(R (R Z5771 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2485 108),Z7199,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3534⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5029 u78 78),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1831,Z6741,Z1831,Z1831⟩,⟨Z2666,Z7566,Z2666,Z2666⟩,Z3778⟩⟩,⟨⟨⟨Z160,(R Z4131 u84 84),Z160,Z160⟩,⟨(R Z1101 u30 30),(R (R (R Z5274 u56 56) u86 86) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,Z6896,Z2041,Z2041⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R Z5609 u96 96),Z1375,Z1375⟩,⟨(R u108 Z2279 108),Z7082,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3373⟩,⟨⟨(R u93 Z641 93),(R (R Z4927 u78 78) u86 86),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1714,Z5849,Z1714,Z1714⟩,⟨(R u121 Z2550 121),Z7276,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3613⟩,⟨⟨Z864,(R (R (R Z5057 u84 84) u86 86) u90 90),Z864,Z864⟩,⟨Z1857,Z6761,Z1857,Z1857⟩,⟨(R Z2713 u120 120),Z7609,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R (R Z5069 u84 84) u86 86),Z879,Z879⟩,⟨(R u108 Z1862 108),Z6779,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2719,Z7622,Z2719,Z2719⟩⟩,⟨⟨Z165,(R Z4150 u84 84),Z165,Z165⟩,⟨(R u7 Z1137 7),(R (R (R Z5300 u56 56) u86 86) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),Z6904,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4747 u76 76) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,(R (R (R Z5635 u56 56) u96 96) u120 120),Z1384,Z1384⟩,⟨Z2304,Z7092,Z2304,Z2304⟩,Z3384⟩,⟨⟨Z657,(R (R Z4937 u78 78) u90 90),Z657,Z657⟩,⟨Z1734,(R (R Z5861 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2582,(R Z7322 u28 28),Z2582,Z2582⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R Z5128 u84 84),Z940,Z940⟩,⟨Z1922,Z6799,Z1922,Z1922⟩,⟨(R u62 Z2781 62),(R Z7741 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5363 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6957,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z422 65),(R (R Z4789 u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 (R u93 Z1476 93) 94),Z5696,(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,⟨(R u62 Z2358 62),(R Z7132 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3445⟩,⟨⟨(R u7 Z725 7),(R (R Z4979 u78 78) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z6081,Z1758,Z1758⟩,⟨Z2623,(R Z7451 u28 28),Z2623,Z2623⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4026 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,(R Z5171 u84 84),Z977,Z977⟩,⟨(R (R Z1971 u110 110) u118 118),Z6838,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2865,Z7822,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z316 7),Z4472,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R Z5406 u90 90),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120)⟩,⟨(R u108 Z2164 108),Z7017,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3254⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4862 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1590 93),(R (R Z5735 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2430,Z7170,Z2430,Z2430⟩,Z3505⟩,⟨⟨Z772,(R Z5007 u78 78),Z772,Z772⟩,⟨(R u107 Z1799 107),Z6720,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2655,Z7505,Z2655,Z2655⟩,Z3752⟩⟩,⟨⟨⟨Z88,(R Z4084 u78 78),Z88,Z88⟩,⟨(R u93 Z1067 93),(R Z5216 u86 86),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2007 71),Z6885,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z4699 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1352,Z5472,Z1352,Z1352⟩,⟨(R u107 Z2232 107),Z7066,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3328⟩,⟨⟨Z547,(R (R Z4906 u78 78) u84 84),Z547,Z547⟩,⟨(R u65 Z1689 65),(R (R Z5786 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7222,Z2507,Z2507⟩,Z3551⟩,⟨⟨(R u1 Z823 1),(R Z5038 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1846 108),Z6747,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2675,Z7581,Z2675,Z2675⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z5075 u84 84) u90 90) u96 96),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1871,Z6784,Z1871,Z1871⟩,⟨Z2744,Z7641,Z2744,Z2744⟩⟩,⟨⟨(R Z190 u84 84),(R Z4176 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5309 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,Z6911,Z2069,Z2069⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z4756 u76 76) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1389,(R (R (R Z5647 u56 56) u96 96) u120 120),Z1389,Z1389⟩,⟨Z2320,Z7102,Z2320,Z2320⟩,Z3390⟩,⟨⟨(R Z677 u30 30),(R (R Z4942 u78 78) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1738,(R (R Z5869 u56 56) u120 120),Z1738,Z1738⟩,⟨Z2589,(R Z7413 u28 28),Z2589,Z2589⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3976 u76 76) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R Z5137 u84 84),Z956,Z956⟩,⟨Z1928,Z6807,Z1928,Z1928⟩,⟨Z2825,(R Z7747 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z4294 u90 90),Z269,Z269⟩,⟨Z1184,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6972 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1487 93),Z5703,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2365 62),Z7145,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3456⟩,⟨⟨(R u71 Z740 71),(R (R Z4985 u78 78) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,Z6151,Z1762,Z1762⟩,⟨Z2634,Z7463,Z2634,Z2634⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R (R (R Z5180 u56 56) u84 84) u120 120),Z986,Z986⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6843 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2875 u120 120)⟩,⟨⟨(R u71 Z320 71),(R (R Z4502 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7042,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4883 u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1595 93),Z5746,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u107 Z2444 107),Z7189,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3519⟩,⟨⟨Z780,(R Z5011 u78 78),Z780,Z780⟩,⟨Z1819,Z6732,Z1819,Z1819⟩,⟨Z2659,Z7520,Z2659,Z2659⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5247 u86 86),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6889,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z337 7),Z4716,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1361,Z5502,Z1361,Z1361⟩,⟨(R u107 Z2241 107),Z7071,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3351⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4911 u78 78) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),(R (R Z5832 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R Z7254 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3569⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1850,Z6751,Z1850,Z1850⟩,⟨Z2682,(R Z7590 u28 28),Z2682,Z2682⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1897,Z6788,Z1897,Z1897⟩,⟨Z2764,Z7668,Z2764,Z2764⟩⟩,⟨⟨Z194,(R (R (R Z4180 u56 56) u84 84) u120 120),Z194,Z194⟩,⟨(R u71 Z1158 71),(R Z5321 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,Z6920,Z2078,Z2078⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4762 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z5657,Z1393,Z1393⟩,⟨Z2339,(R Z7118 u28 28),Z2339,Z2339⟩,Z3425⟩,⟨⟨(R u7 Z710 7),(R (R Z4947 u78 78) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5957,Z1746,Z1746⟩,⟨(R (R Z2607 u118 118) u122 122),Z7427,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3986 u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1935,Z6816,Z1935,Z1935⟩,⟨(R Z2847 u56 56),(R Z7754 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4308 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1203,(R Z5381 u90 90),Z1203,Z1203⟩,⟨(R u121 Z2128 121),Z6985,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 Z3182 62)⟩,⟨⟨Z446,(R (R Z4837 u76 76) u96 96),Z446,Z446⟩,⟨Z1558,Z5711,Z1558,Z1558⟩,⟨Z2404,Z7153,Z2404,Z2404⟩,Z3471⟩,⟨⟨(R u71 Z748 71),(R Z4991 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,(R Z6411 u28 28),Z1771,Z1771⟩,⟨Z2644,Z7472,Z2644,Z2644⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4052 u78 78) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1986 7),Z6849,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z325 71),(R (R Z4640 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5453,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7048,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3318⟩,⟨⟨Z514,(R (R (R Z4891 u56 56) u76 76) u120 120),Z514,Z514⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5751 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7194,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3528⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5016 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1825,(R Z6738 u28 28),Z1825,Z1825⟩,⟨Z2663,Z7541,Z2663,Z2663⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4124 u84 84) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,(R (R (R Z5265 u56 56) u86 86) u120 120),Z1095,Z1095⟩,⟨(R u71 Z2022 71),Z6893,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z341 7),(R (R Z4728 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,(R Z5594 u96 96),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7077,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3357⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4921 u78 78) u86 86) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1704 65),(R (R Z5844 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z7267,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3609⟩,⟨⟨(R u65 Z854 65),(R Z5053 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1854,Z6757,Z1854,Z1854⟩,⟨(R Z2691 u56 56),(R Z7595 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R (R Z5120 u84 84) u96 96),Z924,Z924⟩,⟨Z1905,Z6793,Z1905,Z1905⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7695 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4236 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5351 u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),(R Z6936 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u1 Z402 1),(R (R Z4773 u76 76) u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5690 u56 56) u120 120),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7126,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3433⟩,⟨⟨(R u7 Z719 7),(R Z4955 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z6029,Z1754,Z1754⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7445 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4010 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R (R Z5154 u56 56) u84 84) u120 120),Z971,Z971⟩,⟨Z1951,Z6822,Z1951,Z1951⟩,⟨Z2851,(R Z7768 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z309 7),Z4364,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R Z5396 u90 90),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩,⟨(R Z2157 u44 44),(R Z6995 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3231⟩,⟨⟨Z457,(R Z4847 u76 76),Z457,Z457⟩,⟨Z1563,Z5728,Z1563,Z1563⟩,⟨Z2425,Z7160,Z2425,Z2425⟩,Z3498⟩,⟨⟨Z758,(R Z5002 u78 78),Z758,Z758⟩,⟨(R Z1790 u43 43),Z6715,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2648,Z7494,Z2648,Z2648⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4060 u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5197 u86 86) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6868,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4663 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5461 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7058 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3323⟩,⟨⟨Z531,(R (R (R Z4898 u56 56) u76 76) u120 120),Z531,Z531⟩,⟨(R u1 Z1666 1),(R (R Z5776 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2487 108),Z7200,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3545⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z5032 u78 78),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z1834,Z6742,Z1834,Z1834⟩,⟨Z2668,(R Z7568 u28 28),Z2668,Z2668⟩,Z3780⟩⟩,⟨⟨⟨Z161,(R Z4142 u84 84),Z161,Z161⟩,⟨(R Z1102 u30 30),(R (R (R Z5289 u56 56) u86 86) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2048,Z6898,Z2048,Z2048⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z361 71),(R (R Z4739 u76 76) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R (R (R Z5614 u56 56) u96 96) u120 120),Z1376,Z1376⟩,⟨(R u108 Z2280 108),Z7084,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3375⟩,⟨⟨(R u93 Z644 93),(R (R Z4929 u78 78) u86 86),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1718,(R (R Z5850 u56 56) u120 120),Z1718,Z1718⟩,⟨(R u121 Z2551 121),Z7285,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3615⟩,⟨⟨Z869,(R (R Z5058 u84 84) u86 86),Z869,Z869⟩,⟨(R u108 Z1858 108),Z6762,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7612,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120),Z882,Z882⟩,⟨Z1863,Z6780,Z1863,Z1863⟩,⟨Z2735,Z7625,Z2735,Z2735⟩⟩,⟨⟨Z166,(R Z4162 u84 84),Z166,Z166⟩,⟨(R u7 Z1139 7),(R Z5301 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,Z6906,Z2057,Z2057⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R Z5637 u96 96),Z1386,Z1386⟩,⟨Z2310,Z7096,Z2310,Z2310⟩,Z3385⟩,⟨⟨Z663,(R (R (R Z4939 u78 78) u90 90) u96 96),Z663,Z663⟩,⟨Z1735,(R (R Z5863 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2584,(R Z7360 u28 28),Z2584,Z2584⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3931,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R Z5134 u84 84),Z941,Z941⟩,⟨Z1923,Z6801,Z1923,Z1923⟩,⟨(R u62 Z2789 62),(R Z7742 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z247,(R Z4274 u90 90),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5365 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R Z6961 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u65 Z424 65),(R (R Z4792 u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R (R Z5699 u56 56) u120 120),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,⟨(R u62 Z2360 62),(R Z7135 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3446⟩,⟨⟨(R u71 Z733 71),(R (R Z4980 u78 78) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,Z6111,Z1759,Z1759⟩,⟨Z2629,(R Z7452 u28 28),Z2629,Z2629⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R (R (R Z5175 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨(R Z1973 u118 118),(R Z6839 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2866,Z7825,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z317 7),Z4474,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1235,Z1235⟩,⟨(R u108 Z2166 108),Z7038,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3255⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4864 u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u93 Z1591 93),Z5737,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2433 107),Z7173,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3506⟩,⟨⟨Z774,(R Z5008 u78 78),Z774,Z774⟩,⟨(R u107 Z1805 107),(R Z6721 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2656,Z7510,Z2656,Z2656⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4094 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u86 86),(R (R (R Z5219 u56 56) u86 86) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2010 71),Z6886,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2948 57)⟩,⟨⟨Z334,(R (R Z4700 u56 56) u120 120),Z334,Z334⟩,⟨Z1355,(R (R Z5485 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u107 Z2233 107),Z7068,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3333⟩,⟨⟨Z548,(R (R (R Z4908 u78 78) u84 84) u96 96),Z548,Z548⟩,⟨(R u65 Z1692 65),(R (R Z5787 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7240,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,Z6748,Z1847,Z1847⟩,⟨Z2676,Z7586,Z2676,Z2676⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5077 u84 84) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1879,Z6785,Z1879,Z1879⟩,⟨Z2757,(R Z7645 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5310 u56 56) u86 86) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6912,Z2071,Z2071⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4757 u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R (R (R Z5650 u56 56) u96 96) u120 120),Z1390,Z1390⟩,⟨Z2321,Z7104,Z2321,Z2321⟩,Z3413⟩,⟨⟨(R Z678 u30 30),(R (R Z4944 u78 78) u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1741,(R (R Z5870 u56 56) u120 120),Z1741,Z1741⟩,⟨Z2590,Z7415,Z2590,Z2590⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3978 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5138 u84 84),Z958,Z958⟩,⟨Z1931,(R Z6808 u28 28),Z1931,Z1931⟩,⟨Z2836,(R Z7749 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z270,(R Z4296 u90 90),Z270,Z270⟩,⟨Z1187,(R Z5371 u90 90),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6975,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u65 Z431 65),(R (R Z4832 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1490 93),(R (R Z5705 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 Z2367 62),Z7147,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3458⟩,⟨⟨(R u71 Z742 71),(R (R Z4987 u78 78) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,(R Z6311 u28 28),Z1764,Z1764⟩,⟨Z2640,Z7465,Z2640,Z2640⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z5181 u84 84),Z989,Z989⟩,⟨Z1977,(R Z6845 u28 28),Z1977,Z1977⟩,(R Z2876 u120 120)⟩,⟨⟨(R u71 Z321 71),Z4506,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7043 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z493,(R Z4885 u76 76),Z493,Z493⟩,⟨(R Z1604 u96 96),(R (R Z5747 u56 56) u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2451,Z7191,Z2451,Z2451⟩,Z3521⟩,⟨⟨Z782,(R Z5013 u78 78),Z782,Z782⟩,⟨Z1821,Z6733,Z1821,Z1821⟩,⟨Z2660,Z7521,Z2660,Z2660⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R (R Z5255 u56 56) u86 86) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6890,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z338 7),Z4720,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R Z5503 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7072 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3352⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4913 u78 78) u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),(R (R Z5835 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),(R Z7255 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3570⟩,⟨⟨(R u65 Z849 65),(R Z5047 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,Z6753,Z1851,Z1851⟩,⟨Z2686,(R Z7591 u28 28),Z2686,Z2686⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5086 u84 84) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1899,Z6790,Z1899,Z1899⟩,⟨(R (R Z2766 u118 118) u125 125),Z7672,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5324 u56 56) u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),(R Z6922 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R Z5669 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7121,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3427⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,Z5959,Z1749,Z1749⟩,⟨(R (R Z2608 u118 118) u122 122),Z7436,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3988 u76 76) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z5146 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1936,Z6817,Z1936,Z1936⟩,⟨(R Z2848 u56 56),(R Z7757 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4322,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),(R Z5390 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,Z6990,Z2136,Z2136⟩,(R u62 Z3191 62)⟩,⟨⟨Z452,(R Z4842 u76 76),Z452,Z452⟩,⟨Z1559,Z5712,Z1559,Z1559⟩,⟨Z2411,Z7155,Z2411,Z2411⟩,Z3472⟩,⟨⟨(R u71 Z749 71),(R Z4995 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u43 43),(R Z6551 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2645,Z7481,Z2645,Z2645⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4054 u78 78) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),Z4644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5454,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7050,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3319⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5764,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7195,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3530⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R Z5017 u78 78),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨Z1828,Z6739,Z1828,Z1828⟩,⟨Z2664,Z7547,Z2664,Z2664⟩,Z3775⟩⟩,⟨⟨⟨Z141,(R (R Z4126 u84 84) u90 90),Z141,Z141⟩,⟨(R Z1097 u30 30),(R Z5267 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),Z6894,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4733 u76 76) u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,(R (R (R Z5595 u56 56) u96 96) u120 120),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7079,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3359⟩,⟨⟨Z621,(R (R Z4925 u78 78) u86 86),Z621,Z621⟩,⟨Z1706,Z5846,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z7273,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1855 108),Z6758,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2694,(R Z7596 u28 28),Z2694,Z2694⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3895 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R (R Z5121 u84 84) u96 96),Z932,Z932⟩,⟨Z1914,Z6794,Z1914,Z1914⟩,⟨(R Z2771 u125 125),Z7709,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4243 u56 56) u86 86) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5352 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6938,Z2083,Z2083⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4774 u76 76) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5693,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 Z2351 62),(R Z7129 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3437⟩,⟨⟨(R u7 Z720 7),(R Z4959 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z6031,Z1755,Z1755⟩,⟨Z2613,(R Z7446 u28 28),Z2613,Z2613⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5155 u84 84),Z973,Z973⟩,⟨Z1954,(R Z6829 u28 28),Z1954,Z1954⟩,⟨Z2862,Z7773,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z312 7),(R Z4422 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R Z2159 u44 44),(R Z6996 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3232 u64 64)⟩,⟨⟨Z459,(R Z4848 u76 76),Z459,Z459⟩,⟨(R Z1574 u29 29),(R (R Z5729 u56 56) u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2426 u43 43),Z7161,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3500⟩,⟨⟨Z761,(R Z5004 u78 78),Z761,Z761⟩,⟨(R Z1791 u43 43),Z6716,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2649,Z7496,Z2649,Z2649⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4072 u78 78) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1047 u29 29),(R (R Z5198 u86 86) u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1995 7),Z6876,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z330 71),Z4666,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),Z5465,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2226 107),Z7061,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3325⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1672 1),(R (R Z5780 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z7202,Z2489,Z2489⟩,Z3546⟩,⟨⟨Z811,(R (R (R Z5033 u56 56) u78 78) u120 120),Z811,Z811⟩,⟨Z1837,Z6743,Z1837,Z1837⟩,⟨Z2669,Z7571,Z2669,Z2669⟩,Z3789⟩⟩,⟨⟨⟨Z162,(R Z4143 u84 84),Z162,Z162⟩,⟨Z1129,(R Z5291 u86 86),Z1129,Z1129⟩,⟨Z2052,Z6899,Z2052,Z2052⟩,Z3018⟩,⟨⟨(R u71 Z362 71),(R (R Z4741 u76 76) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1378,(R (R (R Z5629 u56 56) u96 96) u120 120),Z1378,Z1378⟩,⟨(R u108 Z2285 108),(R Z7085 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3376⟩,⟨⟨(R Z647 u78 78),(R (R Z4930 u78 78) u86 86),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1723,(R (R Z5854 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2560,Z7295,Z2560,Z2560⟩,Z3616⟩,⟨⟨Z873,(R (R (R Z5060 u84 84) u86 86) u96 96),Z873,Z873⟩,⟨(R u108 Z1859 108),Z6764,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7613,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32606 ok32606)
