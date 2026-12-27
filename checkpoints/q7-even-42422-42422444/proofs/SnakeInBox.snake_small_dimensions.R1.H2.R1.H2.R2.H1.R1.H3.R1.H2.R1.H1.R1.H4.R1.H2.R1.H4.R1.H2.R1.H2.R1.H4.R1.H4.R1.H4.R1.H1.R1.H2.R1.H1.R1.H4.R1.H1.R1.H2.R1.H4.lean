import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s28727 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8855392002071987912728) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 131955623329876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 16040714443) (lf 7986667575)) (node (node (lf 7527046286980976582794) (lf 7822194198753371848744) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 9150593984532266614870) (lf 16040468655) (lf 16040468655)) (lf 8120967255) (lf 3424597)) (node (node (lf 6641530511650192507012) (lf 136350985551916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691323417) (lf 7674701293364533772296) (lf 3691323417) (lf 3691323417)) (lf 123710025113761) (lf 1008892087498440732)) (node (node (lf 33537051025429) (lf 9150593965840568942644) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026937276964839556) (lf 747685501624156192) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13355938164705535279146) (lf 963886877818667092))) (node (node (node (lf 872488965) (lf 8264898035527627112476) (lf 872488965) (lf 872488965)) (node (lf 96768366002312) (lf 136354475212896) (lf 96768366002312) (lf 96768366002312)) (lf 1008921229322190992) (lf 1711431637323710524)) (node (node (lf 1695919) (lf 116559507521576) (lf 1695919) (lf 1695919)) (node (lf 132503030800529) (lf 9150666047623862812768) (lf 132503030800529) (lf 132503030800529)) (lf 12765570287955625001034) (lf 3539301)) (node (node (lf 6715326495144419672198) (lf 8634103141776224976940) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104466155454634) (lf 855760899175383052) (lf 104466155454634) (lf 104466155454634)) (lf 1876069) (lf 837768496066019380)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (node (lf 860229) (lf 855780690384781348) (lf 860229) (lf 860229)) (lf 7315497005) (lf 1053965467167572064))) (node (node (node (lf 79790579942186610048679940) (lf 7822257242551085383708) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 8855446073854818779212) (lf 129205167055019) (lf 129205167055019)) (lf 14698569875) (lf 3244315)) (node (node (lf 14027202705) (lf 8412670153098246389800) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 5534689829625983565832) (lf 12282388627) (lf 12282388627)) (lf 6510321749) (lf 3473779)) (node (node (lf 88520954929301) (lf 112162266251316) (lf 88520954929301) (lf 88520954929301)) (node (lf 860289795624386718) (lf 720657306655916052) (lf 860289795624386718) (lf 860289795624386718)) (lf 16577798343) (lf 954863185621057590)) (node (node (lf 123705863954585) (lf 125356808634426) (lf 123705863954585) (lf 123705863954585)) (node (lf 129206509461699) (lf 8560081975002093977638) (lf 129206509461699) (lf 129206509461699)) (lf 16175194321) (lf 94568200896536))) (node (node (node (lf 1663115) (lf 8634031075386093895708) (lf 1663115) (lf 1663115)) (node (lf 90673421238057828838834188) (lf 8855419056655101018196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 118211661586583) (lf 3375413)) (node (node (lf 86321931657363) (lf 8043591158634331406380) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 765686706262540296) (lf 1499191) (lf 1499191)) (lf 123710025162911) (lf 3473791)) (node (node (lf 120407194837147) (lf 8634031088580233429044) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 8191210135125922136086) (lf 1613893) (lf 1613893)) (lf 7584161833) (lf 15033524320)) (node (node (lf 15235113123) (lf 9150611983537613340730) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 7674728344649111994430) (lf 114912724082829) (lf 114912724082829)) (lf 2023651) (lf 116558433779736)))) (node (node (node (node (lf 1597573) (lf 8634040080386325397528) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 125358687682646) (lf 2751782921) (lf 2751782921)) (lf 1712209) (lf 2023639)) (node (node (lf 1187975) (lf 8633850937998068514856) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 9150666042126304673878) (lf 12819226791) (lf 12819226791)) (lf 794709) (lf 3391835)) (node (node (lf 7822230220957885309060) (lf 8633995055385167888428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120606761) (lf 8560172030501967134728) (lf 8120606761) (lf 8120606761)) (lf 1859683) (lf 1116978478823964700)) (node (node (lf 88521223397525) (lf 8855491096656953032756) (lf 88521223397525) (lf 88521223397525)) (node (lf 14430101703) (lf 8191210140623480274976) (lf 14430101703) (lf 14430101703)) (lf 130857655943338) (lf 1053958870097805396))) (node (node (node (lf 10000343173) (lf 7822194192156302082076) (lf 10000343173) (lf 10000343173)) (node (lf 127555161366664) (lf 131957099724906) (lf 127555161366664) (lf 127555161366664)) (lf 1728595) (lf 210014103650366)) (node (node (lf 3288473613) (lf 125355600674856) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026295952) (lf 9150666053121420951658) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12765570287405265141786) (lf 3457387)) (node (node (lf 7896026205551422750854) (lf 9150638997438796218412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855786745484361882) (lf 936825693676011532) (lf 855786745484361882) (lf 855786745484361882)) (lf 107598678076771388835266596) (lf 963869285632622644)) (node (node (lf 12819095707) (lf 8634031089679745056822) (lf 12819095707) (lf 12819095707)) (node (lf 663561) (lf 936845484885409828) (lf 663561) (lf 663561)) (lf 132507192090831) (lf 1117015862219309152))) (node (node (node (lf 92919001391241) (lf 116558702215196) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633913991695816810634) (lf 9150611993433217990732) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 102762974726246480931749908) (lf 3522845)) (node (node (lf 10403094675) (lf 8855419032465845207080) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 5903633718300100444168) (lf 1482805) (lf 1482805)) (lf 6241820701) (lf 3219847)) (node (node (lf 720660063086346376) (lf 123157382692916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015575691422) (lf 8560036929110215540756) (lf 105015575691422) (lf 105015575691422)) (lf 1108016365787955366) (lf 1008908580441292858)) (node (node (lf 123705863905425) (lf 8855355991966666555450) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634004080183119200394) (lf 8191246172719034187814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175145137) (lf 98966247473176))) (node (node (node (lf 95117487743109) (lf 9150566931048665137180) (lf 95117487743109) (lf 95117487743109)) (node (lf 11812577450) (lf 8855446078252865290324) (lf 11812577450) (lf 11812577450)) (lf 135804116066455) (lf 3359035)) (node (node (lf 117108525670547) (lf 100067101294636) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 999873890375467016) (lf 34638307581975) (lf 34638307581975)) (lf 8265145767599913156766) (lf 810731504870522904)) (node (node (lf 120409073901723) (lf 8265105214304626065460) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 7674737329858134196246) (lf 55531042086981) (lf 55531042086981)) (lf 15638241449) (lf 15704580202)) (node (node (lf 55528357437477) (lf 117661435084876) (lf 55528357437477) (lf 55528357437477)) (node (lf 936861435992506508) (lf 8560199081786545356862) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859763) (lf 125354526933016)))) (node (node (node (node (lf 1597575) (lf 9150593950447406153752) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 123159932829786) (lf 7046766629) (lf 7046766629)) (lf 7584096337) (lf 991337)) (node (node (lf 1302667) (lf 8264952085320225423400) (lf 1302667) (lf 1302667)) (node (lf 62125695672361) (lf 9150612001129799385178) (lf 62125695672361) (lf 62125695672361)) (lf 696345) (lf 3539291)) (node (node (lf 100615582834835) (lf 8855392013067104190508) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576050203) (lf 8560226073697495678984) (lf 34638576050203) (lf 34638576050203)) (lf 15772459235) (lf 11275427880)) (node (node (lf 87971467575444) (lf 9150422830154240180278) (lf 87971467575444) (lf 87971467575444)) (node (lf 4765294601) (lf 855775192826560548) (lf 4765294601) (lf 4765294601)) (lf 7315742821) (lf 1117009265149542484))) (node (node (node (lf 13221666949) (lf 8264952078723155656732) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 8265096220299510841420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14430150867) (lf 16644964576)) (node (node (lf 10805715085) (lf 7822338313941447966760) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 891817187676307518) (lf 3959857203) (lf 3959857203)) (lf 122060489244874) (lf 3375473)) (node (node (lf 1677910025) (lf 9150404814656219037748) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 7305703363693911605260) (lf 4094074925) (lf 4094074925)) (lf 15571132642) (lf 1026919680147488820)) (node (node (lf 14966841503) (lf 9150566945342316298294) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 936853181466918948) (lf 58829979623499) (lf 58829979623499)) (lf 16040943791) (lf 1080992562489983082))) (node (node (node (lf 756688309476966532) (lf 125354795368476) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055131685) (lf 8265105231896812109908) (lf 26941055131685) (lf 26941055131685)) (lf 117112082825364) (lf 3195173)) (node (node (lf 12013723795) (lf 8855446054063609479208) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 7231799291609604079624) (lf 4094074901) (lf 4094074901)) (lf 6510338139) (lf 3441021)) (node (node (lf 87971199107208) (lf 136351522422836) (lf 87971199107208) (lf 87971199107208)) (node (lf 14161584323) (lf 8191075027137100775446) (lf 14161584323) (lf 14161584323)) (lf 1108016365385072806) (lf 14228185172)) (node (node (lf 1008894837821472912) (lf 8634031091878768312378) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1679437) (lf 8191210146121038413866) (lf 1679437) (lf 1679437)) (lf 958547) (lf 7822239225953552613400))) (node (node (node (lf 112711552868493) (lf 8634103132980131954716) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 9150611997831264501844) (lf 3288719403) (lf 3288719403)) (lf 1108003719927611542) (lf 3522875)) (node (node (lf 117108525703317) (lf 112161729380396) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 7674593206973476683784) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1004422578034032798) (lf 10201686040)) (node (node (lf 8043618172539944263818) (lf 8265123228703135580212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377247941) (lf 765696601867190298) (lf 125908377247941) (lf 125908377247941)) (lf 136905372803301) (lf 16107266160)) (node (node (lf 88253503491431971867082756) (lf 128656551526476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465227) (lf 8781695118660283990078) (lf 5436465227) (lf 5436465227)) (lf 958565) (lf 7822338305145354944536)))) (node (node (node (node (lf 1335443) (lf 6346436651858344083484) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 136354072559706) (lf 97318121824393) (lf 97318121824393)) (lf 132506252353741) (lf 958525)) (node (node (lf 1433735) (lf 9150404808059149271080) (lf 1433735) (lf 1433735)) (node (lf 132503030849705) (lf 8634103170363527299168) (lf 132503030849705) (lf 132503030849705)) (lf 1794139) (lf 3391845)) (node (node (lf 118209782161559) (lf 8265123224305089069100) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276715) (lf 6272586616372495335436) (lf 105015911276715) (lf 105015911276715)) (lf 1859779) (lf 837764098019508268)) (node (node (lf 4228128799) (lf 119858981978166) (lf 4228128799) (lf 4228128799)) (node (lf 581641) (lf 855777391849848868) (lf 581641) (lf 581641)) (lf 7584194637) (lf 1117010364392734806))) (node (node (node (lf 1237127) (lf 9150395794262824747036) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 9150548943038434689100) (lf 102815948431523) (lf 102815948431523)) (lf 14698602707) (lf 3178765)) (node (node (lf 11879456905) (lf 9150503887250951602216) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 5903588682303826657288) (lf 12148170915) (lf 12148170915)) (lf 6510321755) (lf 3482023)) (node (node (lf 204821) (lf 8412553066105004310580) (lf 204821) (lf 204821)) (node (lf 4228341815) (lf 5903633724897170210836) (lf 4228341815) (lf 4228341815)) (lf 15638225095) (lf 1116991672695062580)) (node (node (lf 10625756950164884652048) (lf 116560715481146) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 120410282221763) (lf 999913472794427428) (lf 120410282221763) (lf 120410282221763)) (lf 13577312605488510992432) (lf 8043483061248158040088))) (node (node (node (lf 352267) (lf 7822338307344378200092) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 9150548947436481200212) (lf 24741897609229) (lf 24741897609229)) (lf 6376054807) (lf 3457325)) (node (node (lf 7748434236364146507923) (lf 9150666016837537234984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482930) (lf 6125039683181291503624) (lf 1482930) (lf 1482930)) (lf 123710025195735) (lf 3359103)) (node (node (lf 85231410240267290920763402) (lf 9150503893848021368884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 6494001593950499291158) (lf 15235342531) (lf 15235342531)) (lf 62129454227497) (lf 14362001419)) (node (node (lf 11476983971) (lf 8412724206189379584058) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947084) (lf 7674701315354766327856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 811091) (lf 7822257240352062128152))) (node (node (node (lf 112711552966797) (lf 9150638988642703196188) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 8412697199984778100822) (lf 7449600047) (lf 7449600047)) (lf 712789) (lf 3457357)) (node (node (lf 99516339626117) (lf 123156845821996) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 8191147077034557440008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338081) (lf 810733704162213916)) (node (node (lf 18143888236565) (lf 9150566944242804670516) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839618) (lf 7010555466210603302938) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 61030076801099) (lf 954875280517398604)) (node (node (lf 11745435815) (lf 119860995244116) (lf 11745435815) (lf 11745435815)) (node (lf 14966989007) (lf 8560226107782356140102) (lf 14966989007) (lf 14966989007)) (lf 991351) (lf 8043735262827291246616))))) (node (node (node (node (node (lf 1138821) (lf 9150539907251877609496) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (lf 14966972615) (lf 2040055)) (node (node (lf 7527046286980775231620) (lf 8043555127638289121320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 8855464093750886432854) (lf 11745452199) (lf 11745452199)) (lf 6510272537) (lf 3490133)) (node (node (lf 7822122132367603810436) (lf 7822338316140471222316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120623145) (lf 8560145008904202862600) (lf 8120623145) (lf 8120623145)) (lf 15101321377) (lf 1008892087766876188)) (node (node (lf 18143888187405) (lf 8634103146174271488052) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 999887084515000352) (lf 1630279) (lf 1630279)) (lf 13355929156955920744490) (lf 981901276328181844))) (node (node (node (lf 1409392645) (lf 8412471988117571960860) (lf 1409392645) (lf 1409392645)) (node (lf 127555161366694) (lf 128658162139236) (lf 127555161366694) (lf 127555161366694)) (lf 1080978823360118928) (lf 210014640652382)) (node (node (lf 7600842271574581133446) (lf 117659019165736) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080961229026328744) (lf 8855491123045232099428) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12765570287955625000986) (lf 3359083)) (node (node (lf 7895918115861830975622) (lf 8855464070661142249516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104466155454618) (lf 882782497342259212) (lf 104466155454618) (lf 104466155454618)) (lf 57731139264549) (lf 12080701492)) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (node (lf 565257) (lf 882802288551657508) (lf 565257) (lf 565257)) (lf 1957999) (lf 1053965467436007520))) (node (node (node (lf 84122371432581) (lf 8264979100320919928860) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167022243) (lf 9150593979034708475980) (lf 129205167022243) (lf 129205167022243)) (lf 8043744303020015894674) (lf 3277083)) (node (node (lf 7674638256168252833928) (lf 8855392010868080934952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 5682263782215928414216) (lf 12550824099) (lf 12550824099)) (lf 6510321741) (lf 3252619)) (node (node (lf 84122774184073) (lf 116560312827956) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015844192430) (lf 7010483405318030360596) (lf 105015844192430) (lf 105015844192430)) (lf 15637995687) (lf 963870384875814966)) (node (node (lf 88521223381137) (lf 128655343566906) (lf 88521223381137) (lf 88521223381137)) (node (lf 129207314800843) (lf 7231979452087373643814) (lf 129207314800843) (lf 129207314800843)) (lf 16175194289) (lf 7822194189957278826520))) (node (node (node (lf 1155085) (lf 9150539909450900865052) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 9150566961834990714964) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 135804653068487) (lf 3424565)) (node (node (lf 99516071190675) (lf 8264952087519248678956) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228309031) (lf 792708304429416456) (lf 4228309031) (lf 4228309031)) (lf 122610245099727) (lf 3506559)) (node (node (lf 102814874558611) (lf 8855392017465150701620) (lf 102814874558611) (lf 102814874558611)) (node (lf 5704884293) (lf 8560145016600784257046) (lf 5704884293) (lf 5704884293)) (lf 8121032745) (lf 15301927012)) (node (node (lf 1017911383730471075) (lf 9150639005135377612858) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 112713566560397) (lf 8560172060188781084734) (lf 112713566560397) (lf 112713566560397)) (lf 2023635) (lf 117657945423896)))) (node (node (node (node (lf 1138823) (lf 8855401009271242670104) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 128657222615126) (lf 7046766631) (lf 7046766631)) (lf 6510223437) (lf 2023607)) (node (node (lf 1302673) (lf 8855211866882985787432) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8634085152666482901082) (lf 16040452263) (lf 16040452263)) (lf 8120967253) (lf 3440987)) (node (node (lf 1237015) (lf 8855355984270085161004) (lf 1237015) (lf 1237015)) (node (lf 8120606745) (lf 7674737322161552801800) (lf 8120606745) (lf 8120606745)) (lf 7181475939) (lf 774711504212951080)) (node (node (lf 86322065875085) (lf 9150639001836842729524) (lf 86322065875085) (lf 86322065875085)) (node (lf 963883583311200390) (lf 7674728328156437577760) (lf 963883583311200390) (lf 963883583311200390)) (lf 129207784521898) (lf 1053958870366240852))) (node (node (node (lf 13221568645) (lf 9150359765465805717532) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 136355146301546) (lf 1400875) (lf 1400875)) (lf 5839167571) (lf 2040049)) (node (node (lf 5435957261) (lf 128654135607336) (lf 5435957261) (lf 5435957261)) (node (lf 1080961228892078224) (lf 792710508083281932) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 122610245066907) (lf 3506539)) (node (node (lf 1253401) (lf 9150666019036560490540) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 7305676342096147333132) (lf 4094124085) (lf 4094124085)) (lf 107598678076773038304034852) (lf 981883684142137396)) (node (node (lf 14966579355) (lf 8855392018564662329398) (lf 14966579355) (lf 14966579355)) (node (lf 7047094281) (lf 999895880608120868) (lf 7047094281) (lf 7047094281)) (lf 132507192090799) (lf 1053967666190827620))) (node (node (node (lf 6198790635083801870468) (lf 117658213859356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 8855491109851092566092) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 117112149942421) (lf 3178785)) (node (node (lf 12013707411) (lf 9150566937645734903848) (lf 12013707411) (lf 12013707411)) (node (lf 3557187621) (lf 6124994647185017716744) (lf 3557187621) (lf 3557187621)) (lf 6241755165) (lf 3375485)) (node (node (lf 720660063086346376) (lf 125356405981236) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 860289795624386718) (lf 8191237155624174780436) (lf 860289795624386718) (lf 860289795624386718)) (lf 1071984269831225510) (lf 1053944576715079738)) (node (node (lf 725166411895472272) (lf 7896161328929044070458) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8634058124478226456714) (lf 8560289140584953397286) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16174948529) (lf 7896017195049270280216))) (node (node (node (lf 112709673787525) (lf 8412724189696705167388) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768634470540) (lf 9150593983432754987092) (lf 96768634470540) (lf 96768634470540)) (lf 1108007568553951430) (lf 3391803)) (node (node (lf 117110136283283) (lf 9150404810258172526636) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 1044909887320260616) (lf 105015642841255) (lf 105015642841255)) (lf 1008928926708973726) (lf 819738704393715736)) (node (node (lf 120409073868947) (lf 8412679166894570913844) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289283) (lf 8191246163922941165590) (lf 117111747289283) (lf 117111747289283)) (lf 16712081641) (lf 15704342539)) (node (node (lf 55528894308389) (lf 119860458373196) (lf 55528894308389) (lf 55528894308389)) (node (lf 114362968260748) (lf 8191291221909447508030) (lf 114362968260748) (lf 114362968260748)) (lf 1728691) (lf 128653061865496)))) (node (node (node (node (lf 1204363) (lf 9150611964845915668504) (lf 1204363) (lf 1204363)) (node (lf 3288670217) (lf 125358956118106) (lf 3288670217) (lf 3288670217)) (lf 123709085573325) (lf 16712130793)) (node (node (lf 1433739) (lf 8412526037910170271784) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 8855491117547673960538) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 991329) (lf 3408225)) (node (node (lf 118207768879251) (lf 9150539918246993887276) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834534455804051498) (lf 666609713080860684) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 15369789635) (lf 954855489039663144)) (node (node (lf 87971467575436) (lf 112162400469046) (lf 87971467575436) (lf 87971467575436)) (node (lf 663623) (lf 936839987327189028) (lf 663623) (lf 663623)) (lf 7315742797) (lf 1008923973335646294))) (node (node (node (lf 73735) (lf 8412526031313100505116) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 8412670172889455689804) (lf 96218878664867) (lf 96218878664867)) (lf 14698586323) (lf 3482023)) (node (node (lf 11879456909) (lf 8265060171711282511912) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 936853183950094398) (lf 3959873587) (lf 3959873587)) (lf 122060489244826) (lf 3408241)) (node (node (lf 204823) (lf 102266661453876) (lf 204823) (lf 204823)) (node (lf 4094074909) (lf 7674638245168773726220) (lf 4094074909) (lf 4094074909)) (lf 127558718603460) (lf 1026919680415924276)) (node (node (lf 8191210140627843104918) (lf 9150611981338590085174) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 113813212455107) (lf 1044939574134423588) (lf 113813212455107) (lf 113813212455107)) (lf 1080995317913600174) (lf 1117021359777448042))) (node (node (node (lf 756688309946753158) (lf 128653330300956) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 33538393350187) (lf 8412679184486756958292) (lf 33538393350187) (lf 33538393350187)) (lf 117112082825364) (lf 3162407)) (node (node (lf 14161207443) (lf 9150593959243499175976) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 8191029983444245594120) (lf 3557072917) (lf 3557072917)) (lf 6510338135) (lf 3473789)) (node (node (lf 87971199090824) (lf 7822338320538517733428) (lf 87971199090824) (lf 87971199090824)) (node (lf 15235326147) (lf 747680004066017302) (lf 15235326147) (lf 15235326147)) (lf 1908841) (lf 14228217940)) (node (node (lf 1008894837687255184) (lf 8855392020763685584954) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 44535388921869) (lf 8560145027595900534826) (lf 44535388921869) (lf 44535388921869)) (lf 974947) (lf 7896026202248525037592))) (node (node (node (lf 95118293049477) (lf 8855464061865049227292) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 8855491114249139077204) (lf 4228259887) (lf 4228259887)) (lf 1108007568553853078) (lf 3547567)) (node (node (lf 99516071190661) (lf 116559775957036) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 8191102041038283653128) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1843297) (lf 981868290979348504)) (node (node (lf 8043618171440365453450) (lf 8412697181293080428596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111747289221) (lf 792718200034066458) (lf 117111747289221) (lf 117111747289221)) (lf 132506789388457) (lf 16643981319)) (node (node (lf 10846892702916925472774) (lf 131955086458956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731147) (lf 7674737355146901635140) (lf 7449731147) (lf 7449731147)) (lf 958549) (lf 7896125281440327368728)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 125359358771296) (lf 128104984289447) (lf 128104984289447)) (lf 123709085556881) (lf 893021)) (node (node (lf 1695879) (lf 102265856147496) (lf 1695879) (lf 1695879)) (node (lf 97318390276241) (lf 8855464099248444571744) (lf 97318390276241) (lf 97318390276241)) (lf 52233044189267) (lf 3424613)) (node (node (lf 118208171532435) (lf 9150566939844758159404) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 7010456379322219577356) (lf 105015911276699) (lf 105015911276699)) (lf 1859747) (lf 11543830572)) (node (node (lf 4228112411) (lf 123157516910646) (lf 4228112411) (lf 4228112411)) (node (lf 663621) (lf 891806189405683748) (lf 663621) (lf 663621)) (lf 7584194605) (lf 1117010364661170262))) (node (node (node (lf 1368199) (lf 100066027552796) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 8265123241897275113548) (lf 129204227498147) (lf 129204227498147)) (lf 14430134467) (lf 3244301)) (node (node (lf 14026940553) (lf 7896161319033439420456) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 630578717038575624) (lf 12148170899) (lf 12148170899)) (lf 6241869909) (lf 3359091)) (node (node (lf 2214797321) (lf 8633913994989921583156) (lf 2214797321) (lf 2214797321)) (node (lf 4228341791) (lf 7010438369321756573716) (lf 4228341791) (lf 4228341791)) (lf 15638225063) (lf 1116991672963498036)) (node (node (lf 10625756950164884619280) (lf 117660227125306) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129206375243971) (lf 1071978764487606308) (lf 129206375243971) (lf 129206375243971)) (lf 13577312605488510795824) (lf 9150287705672744402968))) (node (node (node (lf 1155211) (lf 8412634117704157593628) (lf 1155211) (lf 1155211)) (node (lf 33538393350181) (lf 8265123246295321624660) (lf 33538393350181) (lf 33538393350181)) (lf 5839052823) (lf 3522861)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 12148162708) (lf 7010483398720960593928) (lf 12148162708) (lf 12148162708)) (lf 123710025195727) (lf 3383707)) (node (node (lf 85232590831888008332066826) (lf 8043735278220454035508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 8191102048734865047574) (lf 14161633475) (lf 14161633475)) (lf 8121032805) (lf 14362435670)) (node (node (lf 12013854883) (lf 8634085135074296856634) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939107644646129676) (lf 8191210149419573297200) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 811059) (lf 7896044216647034552344))) (node (node (node (lf 6346382602072256233604) (lf 9150666010240467468316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 9150566962934502342742) (lf 11879702699) (lf 11879702699)) (lf 8120885333) (lf 3490125)) (node (node (lf 117108525670533) (lf 125355869110316) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421737) (lf 8560081958509419560968) (lf 3691421737) (lf 3691421737)) (lf 6510223393) (lf 10470088732)) (node (node (lf 18143888236557) (lf 8412724202890844700724) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 7453340374375221149722) (lf 954875284410613892) (lf 954875284410613892)) (lf 61030076604459) (lf 981896878281670732)) (node (node (lf 12282306727) (lf 123159530176596) (lf 12282306727) (lf 12282306727)) (node (lf 16040730831) (lf 8191291228506517274698) (lf 16040730831) (lf 16040730831)) (lf 8121147447) (lf 8265096191712208519192))))) (node (node (node (node (node (lf 1204357) (lf 8265105198911463276568) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 119861129461846) (lf 2751782949) (lf 2751782949)) (lf 16040714439) (lf 16712130775)) (node (node (lf 81605370723245044590002182) (lf 8264916056523206393896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 9150611998930776129622) (lf 12819226795) (lf 12819226795)) (lf 991319) (lf 3424599)) (node (node (lf 7822230218758660702340) (lf 8265060173910305767468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623129) (lf 7305793433487435923464) (lf 8120623129) (lf 8120623129)) (lf 15101206689) (lf 1053928084040663068)) (node (node (lf 85837127663781805736280084) (lf 8855464075059188760628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893165251) (lf 8560036935707285307424) (lf 13893165251) (lf 13893165251)) (lf 130857656139978) (lf 1008922873824018516))) (node (node (node (lf 2483134469) (lf 8855193845887406506012) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957384) (lf 131956697071716) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1080987069898670224) (lf 210014640652350)) (node (node (lf 1140957193) (lf 119858042454056) (lf 1140957193) (lf 1140957193)) (node (lf 8855234388183685070992) (lf 9150639028225121796196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12765570287955624935450) (lf 3391851)) (node (node (lf 7896026202252887867526) (lf 9150611975841031946284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 104466155389082) (lf 891789696731217932) (lf 104466155389082) (lf 104466155389082)) (lf 107598678076773038304280644) (lf 12080734260)) (node (node (lf 14966595743) (lf 8265096208204882935862) (lf 14966595743) (lf 14966595743)) (node (lf 7046995977) (lf 891809487940616228) (lf 7046995977) (lf 7046995977)) (lf 7584211051) (lf 1080987064931844192))) (node (node (node (lf 92918464454789) (lf 8633913981795782049820) (lf 92918464454789) (lf 92918464454789)) (node (lf 6862972516324592599178) (lf 8634103159368411021388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1744981) (lf 3375389)) (node (node (lf 1812111379) (lf 9150539916047970631720) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 5903624711100845686792) (lf 12550824083) (lf 12550824083)) (lf 6510321693) (lf 3449251)) (node (node (lf 88520954929289) (lf 117659824472116) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015844192414) (lf 8191075026037589147668) (lf 105015844192414) (lf 105015844192414)) (lf 16040648871) (lf 12483387450)) (node (node (lf 123705863938201) (lf 131953878499386) (lf 123705863938201) (lf 123705863938201)) (node (lf 129207314768067) (lf 8191210143922015158310) (lf 129207314768067) (lf 129207314768067)) (lf 132507191877809) (lf 7895981166252251250712))) (node (node (node (lf 42334217805837) (lf 9150548916650155622428) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 8412724220483030745172) (lf 97318390292621) (lf 97318390292621)) (lf 122609976533143) (lf 3473717)) (node (node (lf 117108257235091) (lf 8633886968994110799916) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309015) (lf 882780298319003656) (lf 4228309015) (lf 4228309015)) (lf 122610245099679) (lf 3539327)) (node (node (lf 120407060603027) (lf 9150539922645040398388) (lf 120407060603027) (lf 120407060603027)) (node (lf 6778626117) (lf 7305793441184017317910) (lf 6778626117) (lf 6778626117)) (lf 16175145189) (lf 15301959780)) (node (node (lf 55528894275619) (lf 9150666026733141884986) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724033677) (lf 7674737351848366751806) (lf 114912724033677) (lf 114912724033677)) (lf 2023603) (lf 119856968712216)))) (node (node (node (node (lf 1204359) (lf 9150548914451132366872) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 131955757547606) (lf 3288670245) (lf 3288670245)) (lf 7583965261) (lf 16577650871)) (node (node (lf 1433745) (lf 9150359772062875484200) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 9150593986731289870426) (lf 16040583343) (lf 16040583343)) (lf 6510256153) (lf 3473755)) (node (node (lf 47832447000599) (lf 9150503889449974857772) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120508441) (lf 8191246156226359771144) (lf 8120508441) (lf 8120508441)) (lf 6778806307) (lf 810740301231980584)) (node (node (lf 88521223348365) (lf 9150666023434607001652) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436399685) (lf 765703198936973348) (lf 5436399685) (lf 5436399685)) (lf 1071985919098699946) (lf 1080980467862077524))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 136355548954736) (lf 58827831877675) (lf 58827831877675)) (lf 6107603027) (lf 2040033)) (node (node (lf 3288604689) (lf 131952670539816) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 936825696159399948) (lf 1466419) (lf 1466419)) (lf 122610245001371) (lf 3539307)) (node (node (lf 1677910037) (lf 100067638165556) (lf 1677910037) (lf 1677910037)) (node (lf 4094124077) (lf 7453250294686092181516) (lf 4094124077) (lf 4094124077)) (lf 128108474425541) (lf 1008905281637974068)) (node (node (lf 12819095703) (lf 9150539923744552026166) (lf 12819095703) (lf 12819095703)) (node (lf 860169) (lf 1044931877552914468) (lf 860169) (lf 860169)) (lf 16175194287) (lf 1080989263955099748))) (node (node (node (lf 684626317392527492) (lf 119857237147676) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 9150639015030982262860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14295908548) (lf 3277089)) (node (node (lf 14161191059) (lf 8412724196293774934056) (lf 14161191059) (lf 14161191059)) (node (lf 33538661834789) (lf 6493929528659879837704) (lf 33538661834789) (lf 33538661834789)) (lf 1826911) (lf 3391869)) (node (node (lf 87971199107220) (lf 128654940913716) (lf 87971199107220) (lf 87971199107220)) (node (lf 13356277955) (lf 7010483406417541988374) (lf 13356277955) (lf 13356277955)) (lf 1108013066850189478) (lf 13691314252)) (node (node (lf 1008894837821505688) (lf 8265096210403906191418) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8634058123378647646346) (lf 7305703380186586021930) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1085498367650955440) (lf 9150395792063801491480))) (node (node (node (lf 95118293082253) (lf 8634085118581622439964) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611226252) (lf 8634103163766457532500) (lf 11611226252) (lf 11611226252)) (lf 999917328870719638) (lf 3473723)) (node (node (lf 86321931657349) (lf 102266124582956) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 6494001586253917896712) (lf 100617327796375) (lf 100617327796375)) (lf 1008928926708908190) (lf 837753102903230488)) (node (node (lf 6862900449933387776138) (lf 8855401024664405458996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311491) (lf 720660605190799386) (lf 125907840311491) (lf 125907840311491)) (lf 16175145129) (lf 15704612970)) (node (node (lf 55528894341157) (lf 123158993305676) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713499443340) (lf 8560226103384309628990) (lf 112713499443340) (lf 112713499443340)) (lf 135255098540210) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 9150638986443679940632) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 128657491050586) (lf 7046832169) (lf 7046832169)) (lf 132505178595533) (lf 16712122600)) (node (node (lf 1695883) (lf 9150395800859894513704) (lf 1695883) (lf 1695883)) (node (lf 97318524526761) (lf 9150639022727563657306) (lf 97318524526761) (lf 97318524526761)) (lf 794649) (lf 3514795)) (node (node (lf 100615985504407) (lf 8043744281021662281772) (lf 100615985504407) (lf 100615985504407)) (node (lf 11584834534455804051482) (lf 7010429357724455305228) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15369789603) (lf 1026913083346157608)) (node (node (lf 86321998758028) (lf 116560447045686) (lf 86321998758028) (lf 86321998758028)) (node (lf 5436399625) (lf 999890383049900068) (lf 5436399625) (lf 5436399625)) (lf 7315742765) (lf 1008923973604081750))) (node (node (node (lf 319495) (lf 8633886960198017777692) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 8634031101774372962380) (lf 102816082665643) (lf 102816082665643)) (lf 14295916739) (lf 3211529)) (node (node (lf 14026940557) (lf 8412634124301227360296) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 5460866824533992112136) (lf 12282405043) (lf 12282405043)) (lf 122060489179290) (lf 3441009)) (node (node (lf 2214797333) (lf 7822257255745224917044) (lf 2214797333) (lf 2214797333)) (node (lf 4094009373) (lf 7231979437793722482700) (lf 4094009373) (lf 4094009373)) (lf 15369781444) (lf 1053941277911760948)) (node (node (lf 1318945) (lf 9150639002936354357302) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1044942872669356068) (lf 120410416455883) (lf 120410416455883)) (lf 1974385) (lf 85772107743256))) (node (node (node (lf 106507) (lf 131951865233436) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8634040113371674230868) (lf 26941055131661) (lf 26941055131661)) (lf 14295793812) (lf 3195179)) (node (node (lf 12013756563) (lf 8855464068462118993960) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 5903651732698609958920) (lf 33538661720085) (lf 33538661720085)) (lf 6376087639) (lf 3506557)) (node (node (lf 1269787) (lf 8265060178308352278580) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 765694402843934742) (lf 13624729795) (lf 13624729795)) (lf 66528037642341) (lf 14362001415)) (node (node (lf 2885984291) (lf 9150539925943575281722) (lf 2885984291) (lf 2885984291)) (node (lf 51132458639373) (lf 8781505956480817807402) (lf 51132458639373) (lf 51132458639373)) (lf 974931) (lf 9150404799263056248856))) (node (node (node (lf 112710479093893) (lf 9150611967044938924060) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 9150639019429028773972) (lf 3154468903) (lf 3154468903)) (lf 9076798001593970114710) (lf 3375437)) (node (node (lf 117108257235077) (lf 117659287601196) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 8560036922513145774088) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510338141) (lf 1008889888743620632)) (node (node (lf 8043618172539877081226) (lf 8634058110177997701172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311429) (lf 8560036932408750424090) (lf 125907840311429) (lf 125907840311429)) (lf 136904835899561) (lf 16644104312)) (node (node (lf 100616656707747) (lf 136353133035596) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027448523) (lf 8560226106682844512324) (lf 14027448523) (lf 14027448523)) (lf 958517) (lf 9150503878454858579992)))) (node (node (node (node (lf 1597603) (lf 7822176177757792567324) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 128657893703776) (lf 128104447402121) (lf 128104447402121)) (lf 132505178579089) (lf 892989)) (node (node (lf 1433759) (lf 9150422822457658785832) (lf 1433759) (lf 1433759)) (node (lf 132503030833321) (lf 9150612004428334268512) (lf 132503030833321) (lf 132503030833321)) (lf 52233044189259) (lf 3457381)) (node (node (lf 118209782145171) (lf 8412724198492798189612) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 720652908609404940) (lf 105015911211163) (lf 105015911211163)) (lf 15772442819) (lf 11543863340)) (node (node (lf 6375858207) (lf 125356540198966) (lf 6375858207) (lf 6375858207)) (node (lf 7047094341) (lf 909820588183601188) (lf 7047094341) (lf 7047094341)) (lf 7315693645) (lf 1008926172627337306))) (node (node (node (lf 1630343) (lf 8855256896282189807644) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 8855419052257054507084) (lf 129205167038635) (lf 129205167038635)) (lf 14430134419) (lf 3162383)) (node (node (lf 11879587985) (lf 8043735271623384268840) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 6272523563778688778248) (lf 12550856883) (lf 12550856883)) (lf 6241869901) (lf 3391859)) (node (node (lf 270361) (lf 8855274923874838855732) (lf 270361) (lf 270361)) (node (lf 105015911309487) (lf 693635708891643924) (lf 105015911309487) (lf 105015911309487)) (lf 16040927431) (lf 12214919222)) (node (node (lf 88521357631641) (lf 119859250413626) (lf 88521357631641) (lf 88521357631641)) (node (lf 129207314784459) (lf 7010555472807673069606) (lf 129207314784459) (lf 129207314784459)) (lf 13577312604388730732592) (lf 6346436649659320827928))) (node (node (node (lf 1269899) (lf 9150503880653881835548) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 8412697198885266473044) (lf 26941055082509) (lf 26941055082509)) (lf 103367511432038389123694614) (lf 3211569)) (node (node (lf 46732801187861) (lf 7527082324569524437036) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148162708) (lf 8191075019440519381000) (lf 12148162708) (lf 12148162708)) (lf 123710025195679) (lf 3408255)) (node (node (lf 87421711769747) (lf 8265096207105371308084) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 8560036930209727168534) (lf 15235375299) (lf 15235375299)) (lf 7047258153) (lf 14630871130)) (node (node (lf 15235080355) (lf 8855446063959214129210) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114897932) (lf 7674728336952530599984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 679987) (lf 9150422813661565763608))) (node (node (node (lf 7526974222789667537028) (lf 6715389554328785485864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 8412724221582542372950) (lf 11879702695) (lf 11879702695)) (lf 5839167513) (lf 3375445)) (node (node (lf 117110136348821) (lf 128654404042796) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421721) (lf 7231979435594699227144) (lf 3691421721) (lf 3691421721)) (lf 12986944728738600452128) (lf 10470121500)) (node (node (lf 33537319477275) (lf 8634085131775761973300) (lf 33537319477275) (lf 33537319477275)) (node (lf 1026932878448541828) (lf 8191210137324945391642) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13355938164705535475786) (lf 1008918476045942860)) (node (node (lf 11745419427) (lf 125358553464916) (lf 11745419427) (lf 11745419427)) (lf 13893198023) (lf 974935) (lf 8412670144302153367576))))) (node (node (node (node (node (lf 1335429) (lf 8412679151501408124952) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 123159664394326) (lf 3288670247) (lf 3288670247)) (lf 16040845519) (lf 16712130743)) (node (node (lf 1187979) (lf 8412490009113151242280) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 9150639020528540401750) (lf 16040452267) (lf 16040452267)) (lf 712729) (lf 3359067)) (node (node (lf 7822230220957683957892) (lf 8412634126500250615852) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557105689) (lf 7674728314962298044424) (lf 3557105689) (lf 3557105689)) (lf 123709957996704) (lf 1080949681804935196)) (node (node (lf 85837127663780156267462668) (lf 9150611980239078457396) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430036163) (lf 7674701306558673305632) (lf 14430036163) (lf 14430036163)) (lf 130857656139946) (lf 1008922874092453972))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 136354743648356) (lf 127554691580040) (lf 127554691580040)) (lf 1080987069898653840) (lf 210014640521278)) (node (node (lf 2214731789) (lf 123156577386536) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328720) (lf 9150666049822886068324) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12765561280206010400794) (lf 3441003)) (node (node (lf 7896026205551489900678) (lf 8855491092258906521644) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 102816283967642) (lf 909804095509135372) (lf 102816283967642) (lf 102816283967642)) (lf 107598678076773038304280612) (lf 954862086109429812)) (node (node (lf 10671579287) (lf 8412670160794827784246) (lf 10671579287) (lf 10671579287)) (node (lf 860241) (lf 909823886718533668) (lf 860241) (lf 860241)) (lf 16175194347) (lf 1117015861950873696))) (node (node (node (lf 92919001325701) (lf 112160655638556) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633859947400709554314) (lf 8855464088253328293964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5704818709) (lf 3490077)) (node (node (lf 10134659219) (lf 8265123222106065813544) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 7010429355525432049672) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6241820749) (lf 3187075)) (node (node (lf 88520954912905) (lf 119858847760436) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015844126878) (lf 999880487445233684) (lf 105015844126878) (lf 105015844126878)) (lf 1108016365787955398) (lf 981886982677020730)) (node (node (lf 123705863938193) (lf 136351925076026) (lf 123705863938193) (lf 123705863938193)) (node (lf 8043708269824413548682) (lf 8560145025396877279270) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175145169) (lf 9150359763266782461976))) (node (node (node (lf 81000834017446539126980612) (lf 8855419025868775440412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 8634085149367948017748) (lf 96768634470540) (lf 96768634470540)) (lf 135804653068439) (lf 3522869)) (node (node (lf 99516339626131) (lf 9150395803058917769260) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691307031) (lf 936823494652755976) (lf 3691307031) (lf 3691307031)) (lf 1008928926708973774) (lf 702645114081869848)) (node (node (lf 120409073885339) (lf 8043744285419708792884) (lf 120409073885339) (lf 120409073885339)) (node (lf 6778691653) (lf 7674728322658879438870) (lf 6778691653) (lf 6778691653)) (lf 16712016101) (lf 15704342535)) (node (node (lf 29140078370853) (lf 116561923440716) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362968260804) (lf 8191246185913173721150) (lf 114362968260804) (lf 114362968260804)) (lf 1859795) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 9150566928849641881624) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 136353804124246) (lf 2751766537) (lf 2751766537)) (lf 62128917192781) (lf 2039929)) (node (node (lf 1695889) (lf 98967321215016) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8855464095949909688410) (lf 1450033) (lf 1450033)) (lf 991317) (lf 3490139)) (node (node (lf 87421443301523) (lf 8265096202707324796972) (lf 87421443301523) (lf 87421443301523)) (node (lf 1531963) (lf 8560181037701221892104) (lf 1531963) (lf 1531963)) (lf 1876195) (lf 11275395112)) (node (node (lf 720662262378037388) (lf 102266795671606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 581701) (lf 792724797103849508) (lf 581701) (lf 581701)) (lf 7584194667) (lf 1080980468130512980))) (node (node (node (lf 13221601413) (lf 7822230220953321111580) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 8043735291414593568844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6107619411) (lf 1974497)) (node (node (lf 9731940489) (lf 136350717116456) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 936845487368699952) (lf 3691421747) (lf 3691421747)) (lf 120410684874907) (lf 3285391)) (node (node (lf 2214797335) (lf 7896026217641687826484) (lf 2214797335) (lf 2214797335)) (node (lf 4094124061) (lf 7010555458514021908492) (lf 4094124061) (lf 4094124061)) (lf 127558718603460) (lf 1008905281906409524)) (node (node (lf 14966579351) (lf 9150548930943806783542) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 882809985133166628) (lf 1663051) (lf 1663051)) (lf 16040943823) (lf 1117018061242564708))) (node (node (node (lf 756683911430455428) (lf 123155772080156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 9150666036628746534988) (lf 1417261) (lf 1417261)) (lf 14295908500) (lf 3178789)) (node (node (lf 10403111059) (lf 8634085125178692206632) (lf 10403111059) (lf 10403111059)) (node (lf 4094074917) (lf 7010438362724686807048) (lf 4094074917) (lf 4094074917)) (lf 53332690034775) (lf 3416479)) (node (node (lf 84122707067016) (lf 131953475846196) (lf 84122707067016) (lf 84122707067016)) (node (lf 13624713411) (lf 7674566193072293806102) (lf 13624713411) (lf 13624713411)) (lf 1108016365787725990) (lf 13691347020)) (node (node (lf 1008894837821505680) (lf 8412670162993851039802) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8634058124478159274122) (lf 7231979454286396899370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 958563) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 9150593952646429409308) (lf 112710479126669) (lf 112710479126669)) (node (lf 11812577420) (lf 8855464092651374805076) (lf 11812577420) (lf 11812577420)) (lf 1108007568553951382) (lf 3506491)) (node (node (lf 99516339658901) (lf 9150422824656682041388) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 7010510420318724866056) (lf 855784546461073558) (lf 855784546461073558)) (lf 1008928926440472734) (lf 10201653272)) (node (node (lf 8043492070650799079562) (lf 9150548929844295155764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 7010483408616565243930) (lf 125908377182403) (lf 125908377182403)) (lf 16712016041) (lf 16107233392)) (node (node (lf 55528894275589) (lf 125358016593996) (lf 55528894275589) (lf 55528894275589)) (node (lf 114362968211596) (lf 8781650082664010203198) (lf 114362968211596) (lf 114362968211596)) (lf 991349) (lf 136349643374616)))) (node (node (node (node (lf 1597579) (lf 9150666008041444212760) (lf 1597579) (lf 1597579)) (node (lf 7046766601) (lf 131956025983066) (lf 7046766601) (lf 7046766601)) (lf 132506252353743) (lf 958557)) (node (node (lf 1302663) (lf 100066832859176) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 9150666044325327929434) (lf 132503030849709) (lf 132503030849709)) (lf 991257) (lf 3375461)) (node (node (lf 118208171548823) (lf 9150548925446248644652) (lf 118208171548823) (lf 118208171548823)) (node (lf 11584825526706189451290) (lf 693631310845132812) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1925347) (lf 810742500255236140)) (node (node (lf 87971467526284) (lf 117659958689846) (lf 87971467526284) (lf 87971467526284)) (node (lf 860231) (lf 1044926379994693668) (lf 860231) (lf 860231)) (lf 7584194661) (lf 1053959969609433174))) (node (node (node (lf 1122439) (lf 8855247889082935050268) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 9150539935839179931724) (lf 129204361732267) (lf 129204361732267)) (lf 14295916691) (lf 3227913)) (node (node (lf 10805715081) (lf 8855355982071061905448) (lf 10805715081) (lf 10805715081)) (node (lf 12550840499) (lf 5682227753418909384712) (lf 12550840499) (lf 12550840499)) (lf 120410617757850) (lf 3457393)) (node (node (lf 1677893641) (lf 8264979113515059462196) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 7674701295563557027852) (lf 1564735) (lf 1564735)) (lf 15571132612) (lf 1080962875676033076)) (node (node (lf 10625473221738958618640) (lf 9150666024534118629430) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129206509478091) (lf 936859778536783908) (lf 129206509478091) (lf 129206509478091)) (lf 13577312605488510992464) (lf 7822122132363240767512))) (node (node (node (lf 221195) (lf 136349911810076) (lf 221195) (lf 221195)) (node (lf 33538124898341) (lf 8855401042256591503444) (lf 33538124898341) (lf 33538124898341)) (lf 6376054855) (lf 3260715)) (node (node (lf 14161240211) (lf 9150611973642008690728) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 720650709586149384) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6376087631) (lf 3539325)) (node (node (lf 50031738724379) (lf 8633995059783214399540) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 855766396733521942) (lf 14161600707) (lf 14161600707)) (lf 7584161893) (lf 14362402902)) (node (node (lf 2886000675) (lf 9150548933142830039098) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947140) (lf 7453340386469849055280) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 974899) (lf 102264782405656))) (node (node (node (lf 112711552835717) (lf 8855491083462813499420) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 9150666041026793046100) (lf 4228243499) (lf 4228243499)) (lf 6510272597) (lf 3391821)) (node (node (lf 117110136316053) (lf 119858310889516) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 6494019600652427411464) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510338129) (lf 1116976279800709144)) (node (node (lf 1286173) (lf 8855419039062914973748) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 7010528444612839030810) (lf 125908377182341) (lf 125908377182341)) (lf 1117024664621449384) (lf 16644137080)) (node (node (lf 11342766243) (lf 117661971955796) (lf 11342766243) (lf 11342766243)) (node (lf 14027448519) (lf 8191291226307494019142) (lf 14027448519) (lf 14027448519)) (lf 2023543) (lf 7896161310237346398232)))) (node (node (node (node (lf 7158066364012550996100) (lf 8043537106642709839900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 131956428636256) (lf 128104984289417) (lf 128104984289417)) (lf 1080987069898670284) (lf 761917)) (node (node (lf 1695903) (lf 112161460944936) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 8855491120846208843872) (lf 132503030833297) (lf 132503030833297)) (lf 52232909840411) (lf 3506533)) (node (node (lf 118209782210711) (lf 8855446056262632734764) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816351084699) (lf 7010483400919983849484) (lf 102816351084699) (lf 102816351084699)) (lf 15772442787) (lf 1116987274916986924)) (node (node (lf 10805829787) (lf 128655075131446) (lf 10805829787) (lf 10805829787)) (node (lf 5436383241) (lf 936842186350477348) (lf 5436383241) (lf 5436383241)) (lf 7315693613) (lf 1026943869403299936))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 9150566957436944203852) (lf 102816082649251) (lf 102816082649251)) (lf 14698569923) (lf 3227925)) (node (node (lf 14027071633) (lf 8265096200508301541416) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 6493884492663606050824) (lf 12282388643) (lf 12282388643)) (lf 6241869853) (lf 3424627)) (node (node (lf 204809) (lf 9150422829054728552500) (lf 204809) (lf 204809)) (node (lf 105015911309471) (lf 7010456383720266088468) (lf 105015911309471) (lf 105015911309471)) (lf 16040927399) (lf 12214951990)) (node (node (lf 123705863954589) (lf 123157785346106) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416439491) (lf 7305703377987562766374) (lf 120410416439491) (lf 120410416439491)) (lf 132507192074417) (lf 92369177608216))) (node (node (node (lf 1400971) (lf 8412670146501176623132) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307651620) (lf 8634058127770183745620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 122609976631447) (lf 3260721)) (node (node (lf 83418980732527781374738436) (lf 7822230229749414133804) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482900) (lf 747672307484622856) (lf 1482900) (lf 1482900)) (lf 123710025162959) (lf 3441023)) (node (node (lf 102815008792731) (lf 8412670159695316156468) (lf 102815008792731) (lf 102815008792731)) (node (lf 8338874188302428700867) (lf 7305766419586253045782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121098345) (lf 15033491552)) (node (node (lf 12013887651) (lf 8855464078357723643962) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 7305793463174249873470) (lf 114912724082885) (lf 114912724082885)) (lf 13651122103079349665842) (lf 112160387203096))) (node (node (node (lf 7527046280383705464964) (lf 94569274638376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 8634085150467459645526) (lf 12819243183) (lf 12819243183)) (lf 794711) (lf 3391829)) (node (node (lf 117110136283269) (lf 131952938975276) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623157) (lf 7305766411889671651336) (lf 8120623157) (lf 8120623157)) (lf 15101321425) (lf 981870490002604060)) (node (node (lf 15944730714125) (lf 8855446060660679245876) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 8781505947684724785178) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13355938164705535475754) (lf 963886877550231636)) (node (node (lf 12282290339) (lf 128657088397396) (lf 12282290339) (lf 12282290339)) (lf 14966972619) (lf 974903) (lf 8634031073187070640152))))))
set_option maxRecDepth 524288 in
private def p28727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac66e4ce7887213642584ce582da05c406b84b08623147c1884ce384fe0a9a1acc0bd03950d5e1ac83570bd93386218844c99ab063466a4cdf83460d1a66ec21f009d336e15a82d899b300e40d680a299af06bc0904cd58282072a669c0bd0a0a1082668c347199f0d2415e8326987306c461c41098206042406582d8999b16cc665c5170b15332605c8c948b5316a40514cc7818e04a2662c67907ad32ae263862098730a3461c4c3187f213ba5fec40307152c3e15883128db700741be46d7818e048236ac28d068d1b3e61f815a8d9b02bc02746c9869a0df2362c0b507ca01fa361c34d06fd0d461a983510bd91afe146834885ef02dc0a3802919190bbe20683d70cf61b4a02cc0c500b1019e17785e505ed015602a80668d7700a464a405984ee01621cbc553072d1ae605e8c308c772ffc5fe452980aa18ea020c3a9161d00ce019804082b717c4294405780ae056a16bc5f505ad11262f984488a5717c429545258be21492293c5f10a4d012e01c804a8d371b1435f46858d8a1a1234ac6c50d3519de36786cc8ce71b3c33b463f8d8618fa338c6730ce1199e33986668cb719cc32d46498ce61922347c6950d1d1a0e34a86828cf71a5433d46478d2a191a354c6b90d5119e635c86788d3b1ae434e46af8db61aea351c6db0d451936357864c8ca31b2432846218dae1882369c6d50c411b3636686208d971b2c31046d18da61882360c6d10c41177e36085de8d771aec2ef4c93807632aa62ec05f18b9317e02f8c5e984b00f46124c33817e30ca1e3c061078d020e02d808280ff016c03f4201807608021e4c06107910f3603083cc849b017c126424580be0912123c05f048d092602f8248982f017c60b424b80be092a090c0390241049e01c8126825300e40944053806e014a03ec05b00f901ee02d807a8103016c040412580720492091c0390245301e02e8c0682df01740b7416d80ba05b20b9c05d02e50e2e01e838a987b0d5461e465d804e02bc64a4659834200e40a08c928623147400f4273838a18c2118c6b90cb1066e288858a828b00e40d081450241056613980ad0525016602c819b062208c40ac46558cba1952026c039028a02dc0264643834a13c2118c6430461330e27684ef0caf10e425b46438cae190a660c0bf084524562698914809700a40254cb780ba06ac65b4cbf803600141bf404f806e013a65ec0c9003d306602f8c18985300ac6144cbb8806154265cc303138d32de060863987f2028a033c63900cd012e0a1804a996b017c13d80a2879701841e54cb3853e028a1e7c061079d1af601d827d014515e62bc8c1a8c97023c154463b8042019a0ddc6cf0d7a177a042c0850c9606ea31cc639010918de31b863a996312e421784cf094532be13f8346845f01641174cad8dba19ae367866a8caf1abc32b4cab84fa080264bc08b012e325a654c6dd0d131b3c344467f8d9e19fa653c1fb05e132962fe84d30c4d328e15983390629322e0588c8a994305140284c9f87f6028a64ec02900a107ce05781f28c6f1b0c31b46698db619a264dc34f07dd306e2ef862118361aea64cc63d0c4d1b662f786c7990218f63108c1b0db1075e6048696806b00d40eb46398c7a1b1c31c41f380b6009c03d41d783ae07ca625c02918951976364865c992f00a40254c8b80b606346454c95806e0132329c6c70ca5323601b804a836f06dc042864b991a192a0b8c05d02e1324e0638120991f017c6474c3b80c230ea648c6dd0d4b1b3c3524c8f850a09220bac05d019e05d2646c6c70c79322e016807a80a300dc02846b78dc216e4319c6330d6d32260158c2a868b01740ba4343868a02741a141dd83b607742f64c8782320bd2642c06f07dd320e0ab8184990317e43134c7f81de31ca63ec0bf039d31ce15a82da89fb188427e8c730d9931de2188c7698f717fc3134c7981de31d263bc0fd089d31d615b82da98e71b3c3494c71886231be078844e98db0adc07b82da8d7f1afc2ef46818d8a1a02343c6870db61912635c68f0d2a19ba634c67d18cf1b6c3434c658bbe1a2c36286be98c70c8c19282c3048d198e362866298c301bc0e3819298bf0a141224c5d8506091a62dc3bd07cd109e31185b70db21b6c358441f883e023c2134c59800a006c1bd4c5780c20ff41aa83ce98ab0504629c0c702010e5e5878b11072e2c2a628c62d0c5e15da627c08b011e13b2587c3a707262c3a626c03d0c120e2a625c037016e051c0264c498a7215042f64c47856e0b62622c0950136007a621c597188317c42958c3f8c421a6c36286d0987b00f41fe838a98770ffc1e74c39880e028a61bc6030c2930d626884fc83a7022404b81ce839b074c04581cc986714041fc842498630aa4617c09d039d30b62bb86030bd911ce05e82a688db11cc2f1846c984f182423744eb80c20d3c61344e789d6027c2734c2b806e02ec0274c29806e02ec0264c2787be0fd41e34c2587ee0e2a611c5eb05b1308625e83b10b26307e2508c1d8c421a1c60dc6db0d9530661438248982f07641224c158b260ec42c046998d9e1a62609c6210cb21ae43694c118bd6178c607c1fb05e9135e26b84a907e6188a606c4bd0762129a605c4b90945302636d86d8980f035c0b74c05886a10dc00f4c038972133c600c42f09412ffe2428493140d2ff6507847f1441) (ReplayFast.packedGroup 6 0x4d604b80890256074401c803702692c3625c8c988e872fdc01e80391bea11b46f9874307522c323a1c74307262daa6fbc6051be12f2604d8097007a00e42778bc909d937c601e8039086211c2586c03d007200dc569845b16192fde04c8097007a00ec01c80371bea11b45fb8ad315e62c34173845b1be21d0a5fbcdf50c5600f404d8089084a0e645fb4df58136025c01e803909de13b43028bc9887211c2564c133159104d659c8bc9026a04bc5604bc980722ce401b8ac9025a2b1259cc13b026e04c459c4b6b807a00ec01c8b6b05ce2f226f9c099012e00ec01c8df180ce181c17a82bd068d354e6a982d89bdf00ec6f78213041e2e3a6f7c03b006e2bb41068ade9bdb09346f5c2bd064537a6226810480a300ac0284de78012004400b801d1bcb30142284de38a2e16326f0c3e3069e0f1a0dbc199036d015e062817f00ad12ae255834483bb07741004ddf88760d742f64ddd8112021c1a78031003d376e0a081229bb300c41be4dd7876a33aa6eac3770a69374e0c9819701920d126e8c6d10d5215f26e7c6a90d193736218860d0bd937162ce8dc49b9710d41be4dc986ce371e28585249b8b0d946e1c55b0a4937060d186549b7f163c2688dbb0bb217546dec57d1922188a6ddc4d10b1e33446d64db7866a36da6dcc3bd07d936de2d080651b6b1b4433c83dc9b6718342354db1876e0faa6aec5970b4a142c6ae857c9b5f0aec07582dc9b5b12e426884a09b5701e41354da9805e020a665c06100be332a6d3c28f0b711ad634a86b49b33016c02f826c97230b945c84bef80c2016c1f54b77898217cc5bb47038b261c0a5e2c40d0b6d2e86030805d09692e665b082e717892e3626a84d30f392dfe0988b0696fb30243124b7b899a1b625bbc2b306722c525b9c0f705bd2dc62f482d88ccb1a743324b6f81b60652589cb4102f62c4a597c6210c92061a590c25904a22cba399cb2104aa2e8238ac73303ce07b438a47338e1a07a43994b5580c2016c20c83ea9637142c29347a38aa614c2174cb9916aa0ba45c647078ab2149a382c3b1094100ce030805d00651c0e285822d0dff0ec42c1434b80b6017c02e8b1716e209545b94033886612da010c02100650d0658d834b1b321d1400980910252024c1a08777012a024c048808700c2017c316862b1b3a13b40e78ccd0b121e8c5b786ff0e061c1c38284d10b4a2fba5b7c1570eb91e8e030805f00ba2ddc5bd8b7d16de2dfc27c857b0f45369636886330b6d19b6354866c9b471b4434e85249b1f1aa42bf4b4386721cfa58fc63d0c492c561968d8e8ee32c543b84b1b8e7e0ce43a24b15962a2d0c0bf8b1e8ee32c6c5b7434b8122024c1a587709b4310941f54771802602440948d9d09261d746cc87450e7e1bf40ab80950126018402f805d0ec218bc6668771067216245bf85a50ed9367e26884a29b3b018402e86569b37016c02e81c50325366602d805d1b2e19640ca4d9780b601740c94d9580b601740ca4d938d361b7a59fc6330da12c6e59f818316352c560bc817b16291d1e26887469b2300bc03f4d8f8b2a08b43658669062536360ef81e10bd9362e2f681e1064d362607982de9b0f06a418e816c9b0b02f40d180a29b0706940514afb9b062bec1048bc09b070854103821315e935f601c8d7c9b0310e468f4d7f8a16056a654cca9094535f601e846c9af702340e8465580be0a1405142938a32182c2f64271811e02342d9422f84e20a4c32a822e9af3069c067812898bf0c7462f4d778afe35c619b822b0641334634786e30d1a1aa42d2857d0637174c31142ab868e0c6c66842a3855602341514bd5845a16945ea4d6f80f2065a6b6cd6f1ada35dc19585e505b635c26bbcd6f0bca0b6c6b6832b0c0a25142f1844f1ae711dc4a14d6d9ade35b430289bb0bc6113c23b89b89adf18146b98d6f066620fc4dd80f1137211dc6b64d6f9ade24cc6b9cd6f1ae535d6014804e8d6f1adc3124d7386560cbc302882d128a03c44a184771ae318b44a44d6f8bca0b626b6c62d137d35ae07782da9ad310e42594d67819205b26b2c5a50c49358e3548d289ac30a141a44d5f886611326aec5251ab71a54353467580f209ba1c0c67507b50de61bc80090701356620885571aaf1b4431985bc9aab02d403f4d538bd214d26a8c6830da5353e219844e9a9b0ef46734d4b856e0c9a694c58f1a51352621984529a8f01e40b381949a8b168c31145818d961a8c2c04d438c1a11d26a0c2b51a5934fe30682f29a7b10c42284d3b8da234e635485829a6f10c42274d3586e21152699c1671a630ef425b4d2f86e214d2696c60d02320bca695c23d064d34a62d285809a4f0ef42584d258c8e1b4a33ac6a30ce9348e1b0844c9a43183408c846e9a3f059c2594d1d8a2a007a68dc4d10949346614283469a2f03ec2294d158a2a144c00f4d138d461b2a688c433096132ce14b8cb299eb12ec67a41c7838e06fc0514d0f81fa0b72686c0dd030d342e18b86690c89342611e85869a0f14442984d058d960ac433483169a0708f41904d018cf21a3267fc23d19fb0adc1904cfb85620c5a67cc0fd05bd33de285858299eb10b42534cf380b602c40514cf1805e01f264dc3cb19360f3a31cc1a5017e18e2677c5170b0933b6013807c99d7138c21c84b099d3069c067816c980f12ac6034cdd8172)) (q (ReplayFast.packedGroup 6 0x17cc4b24843928617cc296454f833e028a09ac155076a01841d7854f026a320c674883110d6361c4a4884314420bfc033899a9087210c31588449c9f17d46894c83876a0ee40308c830ebe358e11c816b1cee007c682c37507dd320e1da822b00c20ebc4a485f50e5a39b449e8a1d13bb1e7c3d2493d853e09ba3d2c7a51cb61b446b18a9a8f43320c3cfc333109d1cb63d0872d0f3e342c49e48458bea08ac50e89dd108a287a4eecd1313b9320e50d893d8bea396a421c32b0666210a09ac54f026921162c78d048a5b253c2c78e4e826b04d41da88310a5a109441bc5cb04dd1e9e195833310890c5e41b832f1279052e31086d10ce21aa418b41358a5a0ed40308e7700021e9c0448039006e320c0a581350ddd1ba601c8037026a052437448c191820c245384e879cce39cc72d86d11ac629ba742cd5b0a4d3a0e2c78aa69d030c2440d4e7f94560c244554e7d9cb6344c5124e798666214a3d6ce5b0da2358c3d640df891611dc06f4e779cda276e060826e8a5b14b41f784af0772276c73b85e11cf639e43184e7b84de17242984e798bc2184c298483d860620f2689c58f1a2539de6c68e75849a397e13d826e93b721041bf498992660cbc41647418aaa3572389c9e30f623412296c3ef076a0ee4030816b047214b4244871306ea397a389c22b00c20ebc4c4837f0b9e0004736826f053e39cc318860513b514b611c831d063e05ac1f784af076a0ee403085ed0a1212244c483750a5a007c01b803900761c9c17c874105f6089c3894989845601841d7837f000239b4137828f053e2624739c943066621224c4ce710bea26247338d3a931329b44c48a729ce3257c4b08e638be2396a730c3331cb535662ab8dc89313165c6ac49839b6e1b0436886950d52160c4c189890aae1492685cd0b0e4537e63988e5b0e69342e19986fa93b7276c72d847f14a5276e23f8a5493b3289c49bc2ff133921c6613863a90d70764141824c8e03288c38089c28c8319042cb88709083001c002824d013a05b2418c08d0116093400c816c8f4f032408347018b2e3412322c6d10d961aa43348317129919062c7859110e5153e0aa83b5077208ac03083af00c60f8c03b80711cc21904736854f0e0217d442085f513b6191443588430b223972322c3331a1a2cbc32285910cd233ec4ec47a58b1e164454d4701926e25ec4188e6312f919063d0872d0e021e14597858f0b221e943cf862b0a6a1e9c6fc8640908321044e68a6514ce164468249db90da276c1998d0a9cdb08d40b480a29cc31224730854f1cd939be19c8ca3195a1892736c22b075e39942fa88411cd727fc734ce5b13f9210619583331081361e1428d87035200340514e678b1e16445374e6592be20bc49a89611cc717c42c8850b065e34ea730c06102d608e472fc751003d396e2c88e5a9cbb0cac6824e5b8a1634ea72cc32b066620fa685c0dd0562342c0c34b2f8be60ccc06e8b2e9caf28ac72ac2ff133d1ec6554859715491eae3d5858f0b221eb23d5c7ab0b2e1ec2729c2870b6539464a68e4f905a24cc4a7832f1a250c5e2c185db0a160c5c49c4e4d92720cbc4194e4b929a16444a54e4992760cbc41a4e4790720cbc49f4e45931a262c689cd131a5136de6db89830b1e26126dbc5970b222622641c19f039d2c862658db68e672c8439947078b2e1c1a59cc591167103161978c82804703140114dbf8b4a36fa6e4c5911b9133462c78cd09b0b09fc6c24d1b8972346a61ac4b9186938060d58e009bb706846ed4d7f8b2235fa294c0a50a51035e0d580d68d9b009c3664c078356301a60bc283182d38d603e802f1c6938ce7198e4100fd390e1e583c9003a0d6c68f824a9c83001c0048e3f848e02841e44e3d8bb2129a71dc167096938e60b38e37896617ac1934e35801200b46a483cc9c6702340478247003a0f22718c407050e028a717c1ed04c138b60b38e0c9c570af4178470783d61c1a714cdb30cb1389e0638005003634dc1bf4e258bd21532711c5eb05e9388615b8322824f049c66381529c3f02d40404e1d86561f2270dc9b9065e212270cc32f10952ce61b48d7e94972ce452585990b2e2912525cb39154616745254b398b1e164c2c88a468ff30ccc19a88e68f6f1fe425f87b695832ce409981391581385e06080bd0a0d37ce2ab8e10872f37cc1cb4e1581720aa2020cdf300822c426f9c3991be5384e306846505e938462b0855f11ad12ae2cb852b0d6a16e206bc0d7095533b60578cec9c1f00a406381430205383621984b29c1706ac6b34c83897e320a704c5ed06a2381e28d801e9c0b261c19589e0984b0d346124c5d83b23172701c0b700a533560d080b119a938061ff84ad09d937a628e83bb0b09377e004834f1bbe0ad46f44dff9bfe27ec23d8a209bff11dc2408a029bfb06b41a44799847a09a23c9c02f00f51dfe2ce85248c8319043c284810efd1906245847b0f25037e6be87988047008c0bf80de8c7f18fc3204dfb8a1e14ba6fcc03d0072179c2f0847484eb179423a403584ea00d26fac1671bd537ce1d483ad17f12fde28585910a4d2b562878530958b179c2f08470958715dc2a7c50f0a69152e2a785e10a952ae62fc8622956f0ef42c24ab580f20fba0bdcab7158a2ad40bd8ac2956f2adc55c817f15a92ade0c18179156d2dae0f6859f0a55) (ReplayFast.packedGroup 6 0x3aa61e7835d06b6394c11c823518ae3aa475242f3867e0bca754c6130bda0af42b782010aa13a9e4a4894f1b7e251a752c6030a8d3a8e199884d1b7e215274ec5971aad39866df8d130666213243bc33310a9074e43b80dd14e505f609a81d302f9350e3478b4b885a36b25a2c949091625423d0c01f058a0e5e21e85ec83a70ecc20a809f011e026c31781d3053a315c3d08005009e1724020c397008122ae4be848b13151e8613283ef053a08e41158061075e007c1ba8031168a17d4455893d09121e825a2c22b1689074e3158239046a315c03083af0c5e074c1f78077003e2d2c29a85e70bc2350c1628323019e11d431d4e579d22250a5a5c2c500c608d45a583231a870d2431d8d39887a04746a14b4b8456055469c8b459d223a620e9c3e304dd05f609a81d302f922ae45589fe83a70f3c1a78b4a82fb04d41e7834f06ba14d40be41818bca0c8a0bec239026a0f3c31581d306b6004411a8c57045601841d7826f00e2028c317817d1b8206841918ded0bca11d40c08e571d2e1e820c0c94912a212044a2417d875e04d41e780110036002408381d30c5609bc030823500e2028c317822b168a0cfc0be8e570bea0604157899d1cc220ea0bec22b02f92d1611c823504560c8c6f682ad02fa395c0c0c5f50f42060449ece731cd506062fa8181109a215c428842d0bf2142c6328dac830317d41998e5b13b105f6422894d128e20b44a58949127a134472d817d03022d1274bc5f51d2e396c19988570902212a74bca27090228225a5c265168f172c1f748ab90a628745118a151156134406e81eb168d074e09a83cf069e0d740e98e9d16963a8c2fa8e9704560ebc3d0848913fa39cc72d4b4b9d3a0f3c1a7835d16963a8e2978ea18b8e0fba5a5ce97079e006c0048107069e2d2a74fc6630d152d2e4298a1d144627fc50a80dd09a20d9c5a54e9d879e05541a7835d04560ebc4a683ef127a3a6e2e3852e9d3339cc738493d9c9624f44a14e978832326a0e9c135079e05541a7835d04560ebc031853503a618bc69ccd391d2e187419987a1109a21443d28d1a9d2f17d472d8687943621444fe8687142534e673c8d0d90a628744ff8a150d0f346c3438d0c83a708ac3158845129a074c30e8e73127b251c4a58cf50f4b142c69c868c83a71e944a64135826a0ed403c81d31d2e058449e8e9300f209bc70b8cb49d2f06540c984b3088209bc749827b017a093465a8007037a041249ec93d03a60ed40b284af02c201e413786311d2609ec65a824d017a02e40038d8d1ade04143038605024f049c0a84e95865633ea749c00f013209326a3c4251569074e03c83b500c208d40b38d471b02064c25980cd1bb6178c2f583230346074c6c2826e927b01e41da83b900c21e34749878d00f206540c984b3019a18bc74a8007127a03b4126809d03a13a5639c8105037a2a0a749c161150639d2748c48912912a0e0078cb304dd1e3603c823502ce351c6c08193096603346ed85e30bd639dc1918dc10346074e01d8726826b04d42598d690bc6179c0e9878d15060ed4729886b07721e22734cd1314012a0e11583af1c36250c4ff8cd90bea39a2421c62f14cd1e3609a81d30966179c6b4822b075e1e344218a831cb217cc6898e8b88f2283273dce591d112a0e66c8e590be608ac1d7862f1cb63a3a421c22b075e2a0c4214d639b6e396c6b185809507262411583af1506336629a83e31cf52a0e2f987a59cb6252a3c6c1351ad23a2c31687a48f130e2c2a84739849a026400f41d3896611042f585e70bc635a41dc822b00c20ebc11c832303a617d43c4862f0c5a1ce4739878d13fd1ce61dc8061075e1e9439c801f0dd23a24199885708f6212a39cc5f51a161ce23d2ca0b08f628aa3c4c239046a0ed41158cd91ca61e241998853075e213c19b8855109632946488d288f1333642fa8337077201841d787a50f121e3653686e9003e344c3c64a6d9cb6344c537478994e61e245338a55003e134c2fe86e91932165c53647a599b20ee403083af1d161e94374801f007600f42a847a58bea1e9423b8e5b1a262a0a6c3c2ff1075336666c8e730666213c23b884a99b30ed403083b91cee33642fa83af1b0e007c3748e8d1cb627f4747ca1b08ee2822746c9ff1d17287423b8a0a9b0f00ec04b872785ea0d220e9c4b30bd60c8c19b82390882179c6b4822b075e074c393862d129a253c69485a50d521b8431285f90bfa25ba393c3b900c20ebc39a8e731ce21c9c374801e9ac716944c247378d521b8431241d3896608e422085e71ad208ac317862b129a074c7398735929211dc4a241d3908a0ee41d78e5b03a6252c374c3750a69074e0308107003e074c3744135876a08ac03083af026a18bc316873519d220c46c387370bea39646b18d13076a33a441880611b0e21ac51682ff00ce26826b1c86b1ac539462b482a89ac728ac3b4c2ff00ce267a380c5f50e0228a23a0c61d1ca11cde1d7822b1086253239ac62d0c5e0ed41dc8061075e1cd439b83331a16214c42a88571cda106c0388d6307de21441b087408e6f1cd41da862f00c20ebc39b85f504561da439ccd130edd1cd6316862f076a018439a8d0b0e6d1cd61da822b00c20ebc39a87379cda01c470b826e8e6b1cd439c87370bde344a744c5f51cf939de038893c99071a6c35348458bde))) (q (q (ReplayFast.packedGroup 6 0x20be31589508f4b00641a2417d829604d4455822b075e08d40be88c1190220bc42189c312b61e946f6c30b0fc1270e7338a01138627f2694c2ff1329210e4178c8102fa08d4455822b075e210c4ad87a519ee2624694830b0fd933de18587e490870ebc42189891a520ebc2fa8cf6908717d44218a170c3a270c5094cfb85fe2662417cc81075e20bc5008a0313f218b46df89fa905f320411a822b075e33ec4178a19131234a45164cfb990205f42fa823504560ebc4be89891a5233de73e8a250c3a33da4bec5f51086187450b8a131a521a94359855712f9320664089fe99b30c2c3f54c8182fa320411a88ab0916287418587eb0f4b01e40e2806103261e94283495b8c6220be11c823500f222ac030862d105e2ad41fa83cf003600241ad835d12b614bc18f86130bd922ae00888aa990327fc537c489143a277e3168a2a93a310ec00f48c1826a052c11c823518ae08ac1d788c113a2277c5378cd913fa01e411585910a16160c35586a90d1e1b84640862f13f532062688dad1a36300c640842902aa27dc19b8195032637b4304865908e933661d7898909162a2c547c62f143529be3158a03075e26245378a8b8b2233da537c62b091218bc54e49df93be27e4317848b1421277e3158a1893a327fc4d4c62f130b258c4b9c48b1439258e3158a2a82fb08e411a822b02fa23044a6894712860ebc4c487a79a52253a3d2c3f508361e9a0bec17d0c3a08d411583af0f4a25344d4897312ee1a944c486b312be258c4b2855512f925de2c1850b1a5226124b9c97312f225dc4e1c5551a5225f435186b093530ebc3168d43128e26242c1850b12f62a2c4c24989885a01e403083af0d4e1aac340868f19ea05540ca80db08920d8455a83f5079e004400d800912b525f62d28d5d0b6e0d842048ab492eb0c7c2f6495b832a064c08280bf104706f405147a582fa18741158823128618bc31583af128e1e9449dc48b12911e964c387a5130124d60fd854a9047208c4b0486d838604120bec239046a315c11583af02fa230454c886d126a18b44228ea4926b1904318486d9532315c1d789610be621b4316848f1c8921b6320886c918301e4317883d06da20bc455c09b079d20f603c8ab51d420fd4297835d079d20be030836d06ea0f3c00f808f013e058c0ca819301c207420bec22b075e39c42f9817d1cb6358c3158987091618bc4bd48258d1e1b8c311417d875e08ac2f9817d085a37e411a807900c2208c6db86c10d961a046338cf5169605544be81950326036c0e3844907ea0d8455a48238c5618bc45547a782be028a0bec9751cb625ca0a5c17d029619be72c89888ad71e9c724414b826a05f42e7886b18ae08ac1d7814b0bea15ac41188c1105e20cc3378d130a1e19042b4855110f62094305883c8cdf17d468989c502ae33ec337868f19ea129c214842f14ae21ce304846a905f17d472d8d1314de21cc41789de918308ac1d78e4f142d210e72d8d13151d208e09a817d0296208c429856b0bea315c11583af1386055c67d866f0d1e33d42538a73085210bc52a88351d760bfc4d448358c0a11aa411c135142915ae2fa85cf10d6315c11583af106a210c72d88230a9615b42b588c0904720d442183af045617d472d8a130b9e21ac62b89350a9615b42b58823061221d249ac3af045617d472d882f1381210e11583af142a24d44e8886102ae33ec337868f1a36210a49aca150456214c1d789c3105f055c67a8c6b19f51746341869e8b9f100414381d2829705f409a822b075e052c41a893b126a256c417896112c6055c2c78cd90b9e17442c18dcf094d33663658d3b18ce38f249dc13502fa052c41a822b075e17cc296894c906b20d405083cf12730d741a78534906b09340f08cd8906720cc12680a1079e0d741a7852e90670784298414b84560ebc7328e4b0be61b2c63388351cb6052c49c897302ae20ca41ac93b12ea20d40ab8cf483a7093400e83ce82fb074c0be8ea91ce5350e4ad8d4312c13aa62478e6998d2254243bc877129d05f60be822b075e3aa42fa8eb71cd2344c4ff4ebb9a2629d2734c5f504560ebc7348a729d6f3aa40be81d3091e17d411583af145a344c5154ea9875e08ac0be81d3108a2534752cd13129d39164c6898b0b1e3912743c44906c214d2730c0bf084931a61998856953f0d9c2244a99880216ca4d4cdb313512a2e6df89728f4b1e945a5486d931625f4245896083a705f409a8c571d52026c04f83b307ea100432081d290cf055419146418ace143c75241d38c5a08e411a8c57045601841d781d307de018c03b801f0c823a9c2fa89dd1d0e39844338a248c8325344ff8e790bea0b145148641153221b45458597085a1b2c5978c6702aa128419184d5069234e453f46419cf217d450a8b4b0d1e1b4c2cb8a2283a718b41d7836103a63a9c2fa89dd1d0e39844338873151e037463441d3929a27fc73c85f506c2074c54c886d15163adc54f41d386c239e40e98a150bea2d2c216868b0d1e1a04369844901ba1902549c2a904dd074e54981d318d32d2c2168c6908913ae62b38dfa93bb17d44ee4eb78b2e03742168d519aa2112275acc1d16953ace15683229d631a94757c6b30b6d3ab620885b69a87258c6df895c90cf17d42c8850b1cb6160c19986ab1a86219a754c13502fa3aa2755c0c10551) (ReplayFast.packedGroup 6 0x5541928327066e06b42f2847514f216447474a798be61b4c365868f18122d2c536cca51409276e4ed879e94af04d406f879714ad29a615e833f0641295e04f83cf06b6315c52b81a9035a0c9c2f284751d19295e04f83cf069e0ebc192815511820fbc0318d0c8e6b037c4ee809f079e0d6c09a8c5714ae06a40d683270bca11d439a4a578c560ebc19082ad129a25242f9894b0a1625444a385f9085a31945a549dd826a27741928327057a0d2414b826893bb18ac09a80df18ae05540b7801b058a0f3c19080a1066e0d2469c89dd1ce6250c4ff8a5714b629945358a510b22135436c4a578bea1b1e4fc89fd140613442c886c693bb17cc39a89dd0f3e28744e2ca11140e286c26a85fd138927761d781350e6a3a3434389db8666122c42b46878be609b403186870b221b4c597868f19ea21324e2c591193125de190896b835205ba06fc13500c20ed471b81690c5e1ce43af875100c20ed471b81690e7218ac06f48c187c2172c13547a78a1616443a0cc3f0a4d1ce665982688e2701dc13545cf8a1616446e841d387be0fd4226843508660f3a0bec13502fa23044e58e3d0e2634bc09a817d1396230439c8df91c7a0d1403c8195032603c40e981d10c5e34642e7886b1156315c11583af106600741e783f5156a0d84225862d1b1a1da42a5860b0aa627743a08e89065627146ae89c08e8336dc4bb87410d4e1a546e38e05090a25aa3b4ce2908d91ce6296813483a7023404781d28e2701840f0835d0e7115ae30485508a5b05f44e585cf10d6315c5368a6914ae276c0be89cb1bf221ac460822b075e113422787a7069e31541e7862d01420d1c033856b1cf61eac296456b8ad625343b485f5142a1c4c4f1815710f129a60be89cb0b9e21ac62b8a6914db178c2f3855094d3295c4ed817d139638f44608061075e1134227834f02021ce4318822b1b1a29a46b68e891d4d29a6505847f1439295e4ed862f0c5618ea4eec94d14561da6663876893b705f462b89cd886221ca4e5c17d118222ac11c88330c8926f618587e690670184602844d089e0d3c074801e8f5b058c0ca4645847201840be88ab11823014396823902fa1eb432244a189aa1282322c23900c205f445588c1180a20cc322822b075e3a9c2fa89dd1d4639f2322c23902fa1eb432249838bfa135464c47ad80c222ac4608c05089a113c3d3834f079e007c047809f01ca072a322c7ad0c8a08e4030817d11562304602844d069e0f8c1e7801f011e027c31882c5064608d41a48a930c0e25f62b786148f5b08e4030817d11562304602862f0f592306004837300ee21c61e783f507dd20ce3228239046a05f4115862b10821eb44558c5700c20ebc226844f06c20f7c1a783cf003e023c0728833192a21c42c88a8b0d4e1a546e38553008121c64a58e9714351eb60be862b04721eb2420c00906e601dc1e7841507dd20ce62b801b058a34e41e783231063027c1a447ad91560184226844f06e60d3c00f80c7184e28ac50e84811415191611c817d115601843228c0502fa22ac11c864500c21134227834f19791e9e22683df0a0d1e5e73c894c8e03134c53c4645800a002418bc16f013e0f3a0bec06108660ee41da84b302fa3a4c18b807902ca058430c873904663634541826f0146313405c80c11c2e18c430980408c330dcc68b4317862e10cc259817d0f2e11341b88e59086612cc0aa822b075e17d473e8700862f1e5c21984b302fa05541dc822b075e186418b872d1b6e1eac3224317908208ac03083af0c3a15ac72383170f4e1ce4064845306c20dc472689770aaa1a9c34a8dc68f4f0c5c2b5861d045607846978e4d12ee155435386951a46371a3a0cd631cc617bc4c34619886608ac1d7862d089a0f8c3d386190e811eae2f785f1130d1e9e21984b310820ed441883b9084a0fbc1b8860306c210cc259822b00c20ebc6c6873901aa17b428489830be2252a3cbc433096605f4674862f0c5621c20bec3b5077208ac03083af02ce0c740a5843302fa00ec01c80670e461cc63ba82ff0e7905f66fb862b0c5a1d0c0be872d86e211320becd0b0e5a1eac0be87ad0be217d4398417d89a61e5a0a5c16b047239b400f807106e6276c1f74135826a315c11583af029601e40be85cf106637e471e8345032a064c72281c5028211b43d389ff118217d44e5897d14ae26f24e5c9cb0bea27344dc8a578656344a4e6c64114ed272e2fa897314d926f64e68481139525f652b848114d125ce19589b891830ebc6a147a780f237e471e8345032a064c72281c50f4e25cc4ad85f30b9e315c11583af118225f421689bd1a2636ec19589be937b12243208aa092fb17cc50b89bd1a2523062f9897d085a39246dd88c09c93392419589c49c9317cc73e4e45820a09bc003827b049938f600c801b049a29be05083ce92e737e403c8a6f12e6374c0e28cd89bf3027404f81d2990306a41a349bd865626f24c4c32b138d1e9e11583af129a251c4c487a692ef36dc4bb498980f2397c4c449c380360024082495b8c1e18c2419c13502fa052c11583af12b6250c41985f513720cac735495b826a05f431789851086256c4e185f304560ebc24588c1943623044df4833906601e42e4826e92b718bc4c285f31086256c4e1c5651065256e11583af0c56271c51388c18656396a421c62f1276)) (q (ReplayFast.packedGroup 6 0xf661ec89a88f1b0c1c3e043d981be210c1ec8859066617cc26485910d821a543c6895383da0d9c6bf490382aa0cdc19448598c56289a1ecc0df10860ccc26483d9126e0bfc42c88e887b318bc19984c90be60af41ec84478b221b0434a844687b3286c184830b11521fa423b83d91411237e6b8862485430a8414c80a291bb317471544478ab637221ecc11903f6183417a43d587b20f542238e391bfd111e71c8df887b30f5471c84471092111c4ff8a93088e037c1d788dd120617d419983af0c2e254c369867b0c42196c4ab81ed0b9e1e9c2d1855312c201941ec82630812237a4b0c62b146d255e3158a7092a718ac48949038c56259246ec61711ba23cc2f783330da619ec310865b13ce01941ec840913fa07b42e787a704c6168c2a988df851e173246ec5ef0c2e237c4a9895f066a142c53c86c0888f0f5471c844710a62a4c06f83d51c72111c41683af11b92396315882a91bb38e446e8331108e0f6c42848dd9c72209a393c62b10710f6e1b485930be61b4c3608e5b0cf61a541ed82591671111e1ea80df088e1c9c47e8e3713e205542d08065165d1c9e2f983af12ae23942d0833500ca1b4c33d836307b5111e549844707aa037c393878d0c2e18ac71b8155165e01944fa478d8c562402393c6170f1a1c9a430c47b091629f242cc5f303da20a630887a68f1b18bc71b8155165e019424589ec8e4f18bc24588f88c2f16444e2444787aa037c30b85f311b60cd431086d30c9219ec19a83af1c6e05544a0806507b6111c0c346178b2a164c46e4581866a236a1eac0df075e08ac3c686170b0218ac393890312c20efc1ea8860877f1e347208e3318ba01841df43d58c36187c414885910be07b454586a70d5a1a5432d8d7f07aa0982481c61b02ee132c51a890312a628cc51b850b151607b435386950ab6149a393c0df0b0238cc720878d18ba01846fc83bf9c86059c6c081930142027c1df8c450966065463181df0bc6376c393458181be1e3430b858112c227fc11583af13fa398c641c33111e5258606f878d0c2e08ac1d7895312c2257c2858a8b0c561a9c4b28a798d2a3712532c2af05ad29163058e2a921329142cf859d1211291649085a11489276e0f68b38938b16542c989068b0317cc06f878d0c2e38cc62e822b13ba0ebc31589db138a27d451589510b2616024e2c9db01be18ac3c686171c8238cc62e822b13ba0ebc53c8a6511fa214c1988167138929962f98d510b03160419888f111f6320c41345819cb634ec2c088510a12168c0b38a6494f320b40b38d81032a064c53c81c50209320e1b48a8b02ce065435384b301b61a04214844894cb15442f184b293b7037c315878d0c2e08ac1d789db13ea28ac4a88a271202164c2858369151607b46ad815a93b7037c3c6861704560ebc2f989db0666299447e89f1144607b42d0806514cf304c1304a65866617cc1d78e5b1aa223ec4f780651a1a27124edc8db129a252c19a8e5a938b17cc1d78d690c5e27123c6c019003638fa39ac0650da619ec1ed46179c8224e41e48c4503c20dec29a40df81be185c71b81670c5e1cd43c2c78513f51cd626084c91ac5185e39a83b501be1e3471e86170f0b131442446179c7a185c3158dd08c2f38f439a80df1cee185c3178239046a08ac1da83b9150601841d7878512ba299c2fc80a3003e39b44ed84b3067e10a42f389a50dd20abc532850b19062a2a71ec0df0992130439a83b50f1a358a39ac73501be38a66fc8dfe9c0b218c2658a369bff279c2658848946b28d426588609bf3131c264884681bf18ac06f4dbb9a260d22694ca03059b34a44a140df81be0b344a18dbb140537463178a6a9b770c2466788a09b6f199416b4d6d83d609a414e88ae9ac718bc42740df8c5e037a6a8c5930b2227ba6a1cdb31289037e06f82cd129228846678d398612229a68bce7f1299344e04680a1052e0f24135800900f9037e1668ccf01be27742458951115e11dc50784391b660bec4d14d0d82aa2cba685c5930b22292267ac0b500f9333e14e8268998f0a742e64cbd80fa09b2632c303111d31561148ced04dd0b3654982cc95430c2444f4a938a1e15942984a83888205ac259493d87ea0f22166c2cd0872037c3cbc9dd10e50b3654185f50456037c39a83af127a2a0c2fa822b01be1cd41d78a930f2e0ccc428884b108e17f42858a8b08561a9c34d8695059a2ce2549c62b150617d411580df0e6a0ebc5498e63091e21e45268a8701ba0da42ce842b1aa12a4e3178e8e950718ac31783af01be1cd4115895112763a6253fc2bd052529e66ff894494af0d6c1e449dd86aa0ff41e449db896617ac19149c5891611ec53f8e5b14f91cd60b384b31c6e11041ad8239079218bc047809f188a01cc0ca819301da0742363c36710a109d613a81350d0f09b41f184a584d2172429b447582de333a13ac62f0c5604d406f8c57075e277404f83cf06b629a43438e73128617d44ff827508ea296c5328a6b134a294428585910bf20abc2178c1a88eb17d4252427588ea06a40d68275064d11d619083250bca069c23a44a593f227f436384d10b220cdc36983250d1e05542524687826a277406f809f079e0d6c3158c57075e17cc39a8a5713b629e43438337035206b419385e508ea271253cc62b14f11a1e4ed832502aa1a1a53cc9db0d0e) (ReplayFast.packedGroup 6 0x4d46ff817d094a272c41e8dab053a28d2252c5ef075e2a4c5098a1b11f629f426883310d961b6463383371a3636b40aa85d9094a0c920becdff01be2144720817d199e3a02726c84d0972213a41ec371107937fe6ff84b91526284a6ffca93143529be49c8a6f1bfd392e15e8dcc9c8b07fc2a84dc380320b0c70483210c160d2269dc475094b08ac69d43298c5e037c25281350a16164419985ef075e391c69d86d304561a3c1948269053a0c2445388a509a2346c36c8d6d82aa308619b832486530ccc1d785ef1c8e164433b86dd0da61a3c36086950a1634ec1158177065229b422683611b8529b61d7842908620c5c6d6833714d90ca62f78d6d11f10c5e2f58435086e0c5c19444a5826a037c25283cd069e0d6c22646458bb23082252c17701be39143178e470c8a1294725830b126e1fa4534843701ca114a725c3e304d939262f48320894b0dc42524e47897e13145084e4581be05dc3178e411c87124c50d4e4186e213ac49c83ef079e0284047809f1bfe01ec00284749c6b1b040a5c6630d2a0b5c0a5815a9ac710cc6b145c98b9228826ddc5730a6d2a3e28a85308c8f143c2b2852e8a5b08e413641359526037c716864710ae191c09a84c50a5904d606f81350c8e25445478e2d0b2226a42fa890103da1b0413a8695074235fa547ca270c8f037c2198e2d151e191c6dd82ff0616121441d87b51a42212a6ddc62f01be2a3c3238433098a0bfc185899b0fce348431d4db386161fa26c3c6090bd9191e06f8e2d0c8d2a3e09a80df14f229f45478e2d135217bc21986c10d2a11341b0855b1b8d35b62ad8274951f124c5474a7d8b2229f26b1c44d1a9e2ce61a78dd894f3124c31789488e730c14496414b86c2036c229413581be38b40a581350a5a172626288568a5b18bc5104135829604d41da80df086612cc0b48e2d00c214b43ba8738829704d41da83b901be10cc25981691c5a01842e48a79098a1bec0a54a798c5e05a43af814b82961ce2323c62f105a13144a445c9826a0ed406f8433096605a471680610a5a191c2e486fb0e7117261998a790bde01841d785cf0b4609a414f85c919661af401e854a94f301843b187388c8f0ed403087230e7104d606f862f086638b41d78a790bea191c6858d13144e215c28583331a761b0411586630d2a35b46bf813506c2268c22982af1671344e689885d098621ba689c4cb098a290a09ac4330269191e53c80df0c5e38b4323879f01be38b449b8433096605a46c383af0bea277419985cf1cc6168c1158d131b760c842f285e905863432323c62f1c5a191c3cfc79f13da132c427479f898613144234647875e38b431784331ac6191c3cf8e63045604d2323ce2d13ba10cc32384811b66212a323ce2d1ac6354415e85f5086612cc0aa83af06661b4c731864704560c8419b86d909f2353c06d81849ac7354415e85f508660ebc42883330c1629fc2f683c90a12023c69d8e351ac5350e3058e0894f3254406f8e2d13ba10cc25981691a8625044a58a791a2636ec19085e50bd20b0c68685c304d129e628583af04562a2c53c86a69a87037c31789dd086625242408d42826b29fc1e4808f1c6a09b206fc13513fe18ac06f4e3d857a181c2f64dff968a091a6fcc2351b55037e54980de89d70fd427583cf06ba3a6a06fc62f026a37e406f83af1bfe164428589f9140627ec2688e3f0b4638f271fc57d19222ae271ec13501be315c17f8309132a22842b689349c6f0184050809f0766007c1a482c5064138ae14e826e9bff04d44fe4df9826a250a6e4c42d085629ea68ec1ed03d621fa2c0c581105926a619989a89a1b151c2a8856d040104d63178134968b145429a498586d2310209ac13513092ce606d82d6826b18ac3178134948b12ec2608a10826b2a4c09a444783f6291213ac3311a1904d609a85f301be0ebc5a282750976111c4808a2106623472223c4bb1672122c47c8331088d2ce62458a1a84eb23dc50c8a1114260cc42608446826b037c5a28b391b9228842608275026a374603c826c9b93037c2458dc9097628426e4c48b04ea04d46d5829d1a712ce61d7848f1442289c50c8b4b0d161a3434a86a9151608ac4fa8d6d1671370625d84c7098228ea6b1c22b04d9356e0aa83249a3b165475a4d0d83da1e9a223c5f3088d29a615e832714d205ba53ec59511f528d618488a892af0ab4193447582de11d4192493b84562a2a472c007192521b619f865490b3131c36840df8c5e18ac06f89fb0926280a429c5370a620dd468e48298ab627f2393c2bd0d8f182c17a40df9526037a1ecc4391b65037e31780de87ab02740e540df87aa0f6406f896310b217cc1d786c71c7218ac1158a211202254426083311cb51b1e42c85910be61c9c472833103da213c26086d10d3a1b1c6bf46ad930232944b743d587b2037c43683d50c5e288c42981671b0212cc2f588fd1416287419183310b3e24ea1eac62f10da0f641ea8a83076a037c1d789571052059c6c08e39096608ac2f58323050a091c003800f108637040c980630d5a0cc44e2c47b11e91ab654586ad0cb6164473184c11c5e23e2414c957105226a61988826905317cc41381ed10522586260884e92af21440b38d81096617ac47d8a1b14120c8c19885951277130426983370db121b6317893a908701bc0c9886d0329)))) (q (q (q (ReplayFast.packedGroup 6 0xa444524f0387fe0f2a780c2910b713bfe21d85ec9dfb367c0aa83371c413bee1d7836107cd3be663384a29def12244fc4ef581f20b72774c1671dd13bce244847f13ed3bc676c8eef805e0652776c62b11fd3afe75f8ad49ac30c9c6b083229dd712e44fc4ee98bd6110451a80071d813afe2b38ebe9dcf0a444534d778d661ac43528c090c4618a42e98d769dcb16942ff86229dc71694770c6770dba188a76fc3ff07913b762668ab89b8336fc4a049578456255a517cdc1145d3b6e03181969db306440ca80b100fd3b5e2168c0c9dab001c00e837a88bf117c2f64a5b80560892517ca5b098612e45174a5b946212f452d4d9f885a367a769c36d0a693b462b485309d9f272c4a84ecd89223aa2632cc651259341603a8d049d97002403a837510e13b261488d569d8f0b0c1904ec5871215aa761c49313f53b060828e7e9d7f2a4c31849a5891e269275eceb71d77268c17d88ae9d6f0c2417f88969d6b0c243df4ea9902212244014ea7812238da752c3f9076a0f9a751c30911413a3e1ff84ee9b43016c0308087012a3682528ca510912124c7474ea19cf20c82749c00f03c608fc0514a5194a2123c7494a5194a212145354e9b8716152a74cc05d0122024c1a48e7c9d2f017400a8a349d2711e45404e8f88fe2962746c54d0a8e07e42d94e89856e343a3e5c49508fe1f2a4b3c4d309a2259a740c3b1184125b6652896c9cff39c419181a3032139f6191832500be39e273dc05d00be0c926cbc087012207446cb4beb9cf2007c5c4c1631469201624b84851009246e48d8cb1122d2e1e5c38beb09f62e225c3c4f909ee2e1a73cc2c3058a007a73bce7705fa0c1c44b4e778f9e0bec3df4e6d830239b44d144a78d96319c65884a713d20ec45054e718322065405881d09cdb0bf43f7487190e20fb2735c34f07912ae62d28ab89ccf124c24a88149ccb0b0c28a85ec9b7f0ec46df4bfb87622fea4c0c9810b2a163c4954e5f8baa0cdc2bf8c0b1ab708ac6ad4e598ace18525fdc40b17f5393e30581fb0a1e15a42a44ca789a6281260ac60b194d2dbe2d283b1182a2dbc2be822b066e176419281551819391651082ff133539062a68549080a0e2a71bc09d0362318a455c37111561132610c4b90d96319c36886a909a2346c6d681550bb217542c18c990456308271ac4d50c45370e0aa84a6894310bc2504687857a1a1a69dc3710c8d2dbe2d2857d0ba61892551c5f50d821b44331823105ae09840318b6e8adf15bc61b4a9d8c0a29e62a9861494df155c6204a6d8c06059c6c08e3907720ed42598c5d1ca6179c3c44a5f8aea1852299c5530a6518f6198863c93032aa42cd892892c70af43038686924f130425c8a5e9243007c1618e0891bb07b46204835886220d2455c5e70a6921062af855b154520ae415859b0b2e2482415caa30b3e249a355c62f026a1aaa380c33111f91aae4b184931439191e07884548c8b0c7417841358c5604d2275c33111f10f3619881ed1c690c5e268870082fb07b40f58884826b18bc09a8317079a0d3c1ae835b003a0f2c20080a102fa315c1d784eb12f22604268864714fe34344c389310bca18244b78c030d1a1a3c35486e3151635c463d44eb826a0c5c1e68009003a22ac06f883309d514b629684bd0972290a296ca8d098628fa275c135062e0f2c2fa83cd0036027c050817d075e37fc23a822b18d213ac7318d0b1432292454e8d3b09a21912275c135062e24e41e644a98cc6176c16b4329866220aa18bc17d12a20c5c194807901be04d442088ab0a5a20ca194c31701be05f409a88ab00c20ebc19484290bd610d421883cf0142027c20a8a6d180a13ac46e834918c60c840aa822b15161aac3478a191c7e12a246ec435079e100462b8cc68d0f237419044eb82fa2a4c5134329939617d41d784eb144e164428586870d821b2c6338a1914420ca40a5896b83da2402343ca1909722882275c4eb12d60b0c34349cb8662240249ac60b0a3617b2343c37114de114c1f7818b064d0c5e06f817d026a0ebc6ff86870b220c5c4e58c691bfe17d43658c67143228842688dad1a3617540aa8c2119310c5e6ff83af1352398c1158317075e37fc4d48e63045622ac0308935089a0dcc1a783cf0142027c6e18e3694d30d246314935875e37fc4d48e63045617d42e785a30b221b0434a850b18ae29a41b085251afe154c0f681eb126a2232534ca6908a51a1e09a817d1bfe037c53c89cb0d0e289a71fc4d509a22a026ffcdff151a12fc4374dff897213144344a7981be05f409a8e41144d05f60be8a78998f179c2f18e4494d30af453480c9064d29b603a837307dd28d61938323050a091a4b5c8ab06e213ac49c8a6f12d60fbc1e782bd00ea38da4b5c37109d624e453783ef079e0c9c03a81631889060617f830b0f9d05f609a817d079a0d741ad8009003a0f2c200809f014222ac62b80df1066006c00e816f14fe0d240c08d0c918320f44f684bd142120f625c84c313d50ca62ee8dac82fb05f406f8135065220f4317849306161f9c638863a907b142c2c880df0c5e0ebc41e8e4d13962304427884d09a20c2471f881b0b4615b466343178bd610dc18b896b064d20f6285859101be18bc2f783af1352393473186c10d9608ac6048c67109e21344138a6d1b5a07b4252c5dd029505f631780df0652) (ReplayFast.packedGroup 6 0x253c51488ff14020cc40f6850b12ae18843688c210af6196c34e83af04c235fc031836107d9143662380df0c563afc221831700b2285c25c85f10fda253c51488ff066207b4368869d1afe0d84670848d1401096e25c85f10cee1b2c36e8c670d46134428585a50c52397c31140599d7e18ac22183170c0a037c12d8c7918e21c6c26887431e4e134425c8c7118f217c4302862b088605dc4158915129a0cc40f686210d961b443338c670d3a367c0aa8a790a4e174c2ed850d19320b5c02c8962922b13442f8850b0b4a255c1988a7904a61ac46bb8c09057a3b94496482b8ea624ba38dc5f111ee28544a389f9066207b42608a790f4d096e75f862b08860c5c06f8d9704b61f0447b88fd09a21c6c24688f28e37169438d891484b73afc06f862b08860c5c12d8d97105612e42688743091224ba4abc4d1097219dc36586dd18ce1a8c3148d9f0afe0cdc6ad492f8c56110c497894d13fe0cc40f68ce106c229ba497c5a5125e24566708d3701f60dac73c8914925f155c78d482b942a169477b8ce106c2155c41586b51b8d096e75f862b08860c5c63b8f271d7e18ac221831718ee037c77b84d1125e096c24687ea84b73afc3158443062e31dc06f8ef709a224bc25c85f10b4a096c33b86cb0dba319c77e862884b7037c75f862b08860c5c63b8ef709a20adc2d28d7712ae094e28585b904a6096c7428f3892af3afc3158443153a0c5a497c2b713fe169448acd771057155c75648258c0a10c46708df701f63ca453644439056163c2ca859112450c5e3158ebf104a28944128ebf01be18ac2218155122a31e418b88fb1426252c4ab85f5125d245618b8a0912da284a412c44302aa18ac06f891518f220920adc36102b5249e2ab84aa904b17c4412894f141a23fc50b8331124d20966538a6111ea23dc41288fc94c3329c2f88a61098212e44fc8a151546251c32386dd03da0d8434c8d7e94c3329c31e89570d96319c6588c0b1b3e10a463789f692af0cc44a2894d104b17f465885a5104918f6551863d128d245622181550c56037c4ab891511ea23fc4b688f692af110c0aa80df0c56329c5308957098212e44fc8a1515461b7434c8e89128e07b44bec5571635255e3158a61194e17c44ab86770d961b746338aa312da302c50585d512f92a8e5028a150bfa25f62d2862292af18ac5308ca70662255c4be896d1289298650684830fd925f615b8ca712ae25b424482db01fa27da4b6c5fd19621a3c37186230b4a120c3f54957940a120c3f249278972307465844438c563afc4938f351d7e037c3158927088631e44a585f51bb624be18b8a231412289450985fd0b4a12e477049278c563afc799844301be24bc49382bd0c0e0c9c78c822b01e2191c0ca83610c2a018c2a98f311e5d249e06f84e7088624bc3158957066e0c8c19285eb055a0b0c1158247050e31bc493496383da2a8a493c5f1194e249c47488f511fe23dc47e85ff12f9249e19881ed15462eec49385a514c1255e06f8443125e18ac4ab491589a224524abc5f1194e39fc4ab8701142a267c25c85ff1931255e65385f10a16169431486dd0dbe1a9479c822b064e17ac156895711d223d447b85ff085e1a6a4abc5f1066207b433b814b09823baa497cc790c56259c49782bd0c0e258c78c83370c8e25341b086150aa6371c34b8c0912da1694314492f98f2259c3158957066e0c8c156892f0be2251c4a6892d129e25144bec50b1dca10bc6c9495798f2259c3158957129924be2fe85ff125d255e28585f1128e24b44a789450bfe31ec2d2842f0dba1a940dd89571e71110e73884430bca0af44be8e769cff329c50688ff142e17f41988b0c994f13446534e7188860adc3e54737832239c404e81a318c5110e51a832703c218ac2218e3d1ac229b411f808b054e31740038c47192a1f2c30982251ced112e39b8f388887037c1918e7f146a007400c84430bc6112c1938c5d1e760cfc7524f3b946a007406f8d610116027c21283cf07cd3ce6285857e9e5f11fc47a4f2b9ca61e22752c12305e9376e19888fa9b1707b41308f2f1635037e0b380df1af618146ce8d810872139427184b714da27741e482b7057a0b14004834f14d23b64670808d020a01fc0c9814108e135ee0b38f370bc617ac2208a35064e001c62e8ed9077e3a9c2778d61011e01fc17a8ddb0325037e0b380df0c0a36746c0843909ca133425b8743077229b415e8e7900ea29a47968d7b032529b66c58a3481bf059c75f8f2b0bd610cc21f8a35000e0dfc06f8ea71d4a13ba06fc1671e5610cc79c8c79096a037c5364f3982ce3cac760c5eb146a001c2208433188e3b021dfc167077e12d279bc1671a3e12dc7538e8e9e6b20ac2c7859512453cce2c8882a987f30fc6e34f31866207b45b582611e5f196c3504f2d81da01d40ca4ee988663ba2795c167096e347c1da8ea709dd298626084b914c13ca61b58e789e4f12244794f258d6a16f26c7c6d10a16363a791c5f511ee09d45094f2186021f222e8c4490ba2371a78fc3b107ad3c763008c1a9e3727f44a188f3121317c413a46178c2e242278cca35064e006400e84431b193c5e2f887a69e2b17442954f1388de11c420184ec9e2310341eb4f0f8322064c01681049e1b023c277440f9452103c4f84f0b813e1082784c3030f9d3c1e14888a09e0b)) (q (ReplayFast.packedGroup 6 0x27ea1dfc43302ce0fcc536860d077d185e2d1856a8bef0b6413089488a1b0dac229426189260982241c0db0905138e2d28692891b1ce43e4440f852624d45f543bf82ce0efc6c04261815212342188261097201643718c470be2138c3068a6d12a2272c369868f081e317432244e3815212346388059188e12967368950891b098425c8499015201643718c470be225444e586c10d96319c268840f045612340aa891b181607b421485d9094912362f886770dba0c8c19b89830c4e245c2eb896289070d8422a43db80b22542130c0a900b2120c24684310c1a0f6c53641bb8be21b7436f826103751236054805907e62862241c05907b602a402c8d611d4e38b450c43db82ce28621dfc4e51ac102a675f8059144e02a418dc059144109e615785ff0d3502a602c8901015201643588c470dc609e415682bd1456130450c85f11d9e1b2c6338d9f02aa10b42858c1b18420c6c2ff857b12c624c213cc0591456016435884c1188e02a41df80590d621b8c62380a91d9e17c426086cb0da21a74633827902aa367c4a9897884f301643588c470152185c74b86e3064e28d462e8278877f3b3c50c83db13e909e628585f109823b3c36586a3064e08ac2bf85a30cee1b741918337194a0784003884304f20cfc749848309a232642fb85d712c60efc35644839d8a29ea1dfc3890aa109e6193822b064617c42608ecf0c42196c6b08a19034610b4268819304f2018c71789308153016435884c1188e1b8c2f88167077e0c8c19380a9066e08ac47389291396396c33b83af0dba12dc6528439122d0efe0b385eb0bca0af41628f371a3e12dc6ce84e309ca29a404c808d0a1a1232054c059015228aa09ac60d190d02a60b38327146a07840038c5d04560c8c14283371d2e016437185f10d6213046238ecf0d821a0409a83bf1db2133475380db015229a423b85a309060da464c85d50891120e2f88959147209d430685530a9104d66238e970c2e059c1918327146a001c00781e118ba210c09a833f1d260ed425b8e3b1872120a09ace9702ce01646b08e37096a04d431846e38b3e164449446b180b2280a349c55504a5095e67d894684a7167c2f882530cee1b2c3d386b30d4616e41288f3884a7094c35986990d4a2c6c12b8f388c7b08ac2d1857e88fb37741f7425b9a020f5a02cc0591d7e096c50d431796fa1ac212dc25b00b2287212dcc47062e11f412d85f100b213ac31e86e3123224141d884bd0b9e169434946e3918233841b085910be21b2c368862b1812319c351869d1afe07b44b8895516de25fa31ec4eb0b2217c451786cb1812319c351863d123224145b786938c56247a31ec5f109d6164451786d10d3a18f434983db12a62552349c97113b628ea31eca3112ba07b41b28d7e862f016447c8c4708fa181412d8059062e31c42188ce11bee365c30c844f06d603a44904317942218ac4fd84bb062d160e2fe842f09aa32a4313447d80b211f412d862b0b05185e00c8b888b07164447c8a11140e252450f81ed0bfa13542d286230dba1a644be44eb89d6252223ec2b71a1e31e402c8a0713f611f43f343178be2287c4a4855704e901d603a819684b70c5c6c084cd0e8610e40b3860514da0b1415e82b709c613946618d9d14d202342c1873702421234412825a8b073604271843902ce18145368d9d0a1b129c4ee83c908e2002476c807f0282064a253c16707723cb473c448d83a23c3a18bc31707e710cc79b4317862e0b240b38f371af6179c2f584411dd23a5c1918327146a3cb462e828510860fcc5348e93076a38ec20384838806331a1f9c1671e6e17ac1938c5d0c5610fc2f385e3013e3caa18bc1670b22016479b85eb0c560c8c193833704560c5c63c896912fe17f42d2844a862f059c7608f3684f319dc36e85ff18f6306c19b8eb284c310a40a5425f855e180434d425b8c0a277423841b7858a28d206fc62303ae2c6a054cf39192218a202ccebf015201643158a2480b302a402c80df1d7e288c4f78dbf142502a675f805904b6311c24680a90be2185c0db850d1d0212244ff8c71092a1faa0dbc25b188e06dc1988eec8153185c05441b78c56253a054c4a71dda134425c85f102ee160c74086770c421b2c4a6876b14161d9c34986dd0cb6319c0f685fd194a188c601831704f20fcc115825f04c202a41e98483036e30d22c1c5f1066225344a2850b076217f42178c030d161a34347869b0d521b8c15685831ae23292253c4d1097217c44f888f113d2250428585fd085e0cc464c84a718360cdc0aa8eb287b70ec41ed450d8c5627ca246c0df04b618ac50b425b9d7e016406f8c4704b5103e26884b906420c9c19b8155193217546054317996235b4652425b8c2e20f4246850d062e134430285b50be2096c4f8894d081e0cc40f684fd027a1fac6388a79130a27fa286ca15128e155c791448d907a17c4653848d062e096c23f8a0a891b18f447b425b84b60cc46e0431791e236fc47e40599d7e18ac02c8a2500b23afc3158443062e037c24687650c0a288c5098763129613442d284b90bea376c33b831b0dba27f4772843119c234dc07480fb133a29fc490448d80b23afc3158443062e31e463b848c863713442f9867712ae1b7418d448d8fd212344fe40599d7e18ac221831701be016450b8c470a1a31c425c85f10c56) (ReplayFast.packedGroup 6 0xfe42104a9d8672226a53dc9c70672268a537c49311b929a62698a7a94c33b34754849514d529566d782dd0572007a46ec8dd1291294e0b081bd0321200e1ed88029477183421e82c10bd9276e60289db003d28e60cb8195037a0d12518c07907d528be08c8066945303bc16f4a178bd60bc250ac5f51cb928364f88a03091228824f8c48f1d8527be0e2850693bf203c26a880c93b703a42274937926e103a4e2c951115e0c1c3f7498b934622bc18087ee92fb26e419c899492f32bec10b821504162bb24b6ce77111d259606580cd0bd91d9e2fc876692ab023c04f81d092a70b0417848238386208a49bc48f1d4524be0e8818e8e03144438085309233302431447018a2209a42df870091e30c2c75a48dd9a722882436c4891401219e25e89828fff2abc6ab47f78072025c1a380668ed7071c051806d1ba51ce622084b28e0309b4298826900da0a047284687867224ca130c1811d7625420dfc23d1ba1060675b8c6481bf0cc446e400f80b218bc0c081bf01be003c13084851415098600787391455003e0c081bf01be110c00782610d0e121447a40df857a037a343c2bd0ab617e420781ed16361a5c60486a30d0e121450646878b4a23c46b2440f890a2512007c00f0e7228b2007c181037e0af400780df9a6e10c430680fb1be2103a007c1810b4a1a1c221800f0e72286448c8a0f0aae17f426a80de8d0f06fc0c08261857a343a0dfc1bf04c217de24789fe84c301644ef81bf830206fc22182610bee123c47945f7891e18343fb8a010aaa250c0f685f916361a5c3438c09066e3592130c2610302110c3fb800f0be201643168ecf143212ec368869d1ab228b2130c0590c5a280a0dfc4430302003c15e85f10fee06fc380873904ea17da0dfc18108861fdc00781bf04c227144794261891e27e42858943140227dc0f685f90aaa169426a852703ae188a0dfc18108861fdc00782bd0be206fc39c8ecf1432244c3b58916837f110c0c0873904c1003e15e805902ce06fc6308327146a0c8c209800f10d909863fb82bd1d9e280c3ff8a1912a212ec13047ff857a01640b381bf18c20c9c1918775082621b22fbca75152a1dac54341bf82ce0c9c51a81bf047e17da3fbc2bd05b10ece28381bb83760faa0c0c0590c5e06020ddcc9b076630ea0c0c1bb0fee3a2402c8181126e12323fbc7f703760b3624782cc8f87123c24b87c28fef0adc0dd8d6b0935127624784970ffd126e24784970fc10f6e242848f092e1fda13ac48f090a2952129c48513ed06ee22182530e722404515850b1d9e17c41ed892f12a625440f68a1913460abc2ff81bb04ea28b47728431093a126c18d427583da142c15781bb141e28b426a8ee484c317c413a8261094f155c54443db9456142c76785f100b20f6c4308a0312a2286421684bb0d8209e44d143db80b20f6c253850512d90f6e515850b1d9e17c44338a0314320f6c25d82ad055e09844d748678be225bc4bc886712ca0ab43b544a780b2059c0df8d610bd6347c4aa850300c229a404c84a6837f016475381bf0a0d094e39c89010e7228ac15b8e8912fa1ce4501805910c2286425d8d6b04a6124440b42538b4a155c12949858c1215224bec2b70e7235ac401496d80b2059c0c984ff07c238ea401c803092225b2401ca59090e200a4b6c479101925ae5b38ad1072a2d924b1c47119ae11aa4aec50b1b8906060c0893798e203c40e289371af206424abc181091925560b384b692a701640b38e2d064628d41938c61104a136c0078654926f03c40a6492f8bd6113430c836b0eea3a6473c47018e022532493c80f097a1fd248fc08d01160d22207ce97081d246e0f681eb111924664b58950922b142c2be490584fe0d2247ece55129923de317805891e335c479c48c181b63b6a24ec5a50bfe09e460d86a70dbe15f424e8ee4894f0adc16285eb02ce12dc2538f0e87b73b3c2f88a1907b612ec3b38c1a90cf17c44bc8965131625bc49883db0976142c78e486189b23602421c92b03da263241ec6991d5d20ae1b38926904b057c75347a79df21b2a3b5c4bb04c11d9e2fe85ff135d1ce631680588e6f17f426a842f1952188a32dc08f09e117de74b805902ce28d4630800f01460ed426d8e3a87b710b42178a58877f106c20980a284c3135432d40a99b9e303202ccebf0152286c02c80a91d7e288a02cc05901523afc13083bf00b202a475f83db18e21cdc1f9cdb312950efe02c80a91d7e17dc25c83f3077e284a1f9c0a91d7e0fca2fbcebf14fa0f6c1df80590bde02a475f85f70e6f343c1edc05901523afc1ed45f79296376c5048a13194e196a1f9c8610902294a1edc48b13f9098615e82b7029724dc4a540598152016475f8a268153052c0548261057a0164722414b8152098415b8948815309842f58059029602a422780f11ccd02a61ed8261057a02a40a58e5487b709840a582b712990f360f683311b6e35fa18dc5f10799052e24980a9029631c413082bd00b239b418d414b80b2240402c831b139602a4285859104c20ab42f585f103da052c36084b9143209842f58f368637098415b83da84c30fcc39b8c71063617dc13089bc8e6f2ffc18d471b8bce1ac621a8e408637098418d46ad8c1217b4349c5191c0d196e21786d313061a3c19b88670945191628d81f70a990fce0548261091e))) (q (q (ReplayFast.packedGroup 6 0xaf45d34d4b80c2017c2c54af78122018402e8cc295c3017c02e8d4a957b2af4570825d15ed056e21485d902b6114a7d0c1fb053a15b41114f9f803610fc7cec4b71e9e12c2726c26504fe0c9c0d480a290df218c260886e9abb0fbc1f58361075e3572723ce471c993e6e7ca82391d413e662198f9786d611327cac01f02d639f27c9c3b509b612c27c8c05f00c2066a7c7c23d0f323e361368c03816601f235ac5570d6925ee19a84c50ced24762a88c3d0b09238e1b48dc68c6f0a342c345298c6e14a2466cc03141d1af635e8548912322444bd81e911c505f60be891d03ce23327c5c07104dd3e261f28cf0987f164461f42f98c160be27c3c5ff06720cbc58f4f858a2e161a7c1c29b04dd3c261478f089f0310346ab42eb8aa23e0417585ec83b708040ed82d89f030a240ee4f7f85e20bd40d68bbb1b9a048a7bec433089e3dee25b8e0b09613de611c83268db7001c36d4f7785720b625b7cb6f003d3c96792852a9eeb0ef471d4e2d835638b275dc4310c1a04642384027804e3aea690c4311a413dce69b8f71806211327b7c33905660c4a382c42f0e093db608c814e9ed716942bf4f69880e193272ec5171cb93d9e1f0802d1aa93d9620c83e69ec7169c6774a178bc6285a5e0c287049908565e082150422082c5c74bc19ec608141068bc09ec72eb41038b969ec307ec1114f5f86ca1dfa7aec8d7112a07b4446473b83ce07a44c3471f8aba2a9a32fc7af0e3e07b439d464d851a16ca0dcc1b90c9a197a7adc01706f93d666c682449eaf06a418e8ce49eab12640b74f538116027c2114e6b87ea39aa7a6c0051e993d4615983149e9f06ac0b64f4d80360df27a5c01d00360b1c1a84b5385c62d4a7a4c0bb084a1b3420f83f507d9328617d8948828b05140028ca08507143c2b3853083b307641418200992f031c64b812084fb02e413e82a89b3b033c6ce4c538052314a768c50f1da13d1e06381249e8b264c17f89409e8704640a84f419e7e2abc09a4f3f8a320e1c2a6435d8bce12cc25b835d1dbd3cf62f585e508dd3cee2d2883d17ed1ad620683650b6e1ad43bf4f398a2e152279bcc0508993cd61158b0e9e131aa47844eb19d6215f2635cc6b0945363e2f88d8e8cff00e473e80cf003d0b5634c867f0cee14ac16a84489e672a94526c59d14993cbe120823500b1067e0cf816c8e17017c02d82670e150786124824503c2161278dc0b507ea0f8403e8009078d1fde78d8f0f0e46026401d803905fe1cf479787f69e63145c6844f1b8eae3c6c3ba4f2f857a0bd278dcf1b0ebd3c3e787875f0eea1d0c3028f2e9e5b3cb43774f2f89a61d5a796c30b0e453cae2c3822b1d293ca61d785849e47055c6584f1d85620cac18a4f1b89a61d0a78cc66b06252d6e17282e316b53c3e249875e9e1717a42f082f49e1326a411582689dff342411e8e48853315b414c4ddf80f20fb248ac591122926a62c88f388b0326a42c04dc78b22371a3d5c5f50f550d6e1ad8dde9dfb0a741144ef98be219da77bc4bd0d810dee018837a9ddb0aec16d4eeb9dd62aa42cc8a4c9dd7163c2c98a4e9dd3134463d4edb813a027c2d94ecd8b0e305c2a84ec580b601841f64ec380ba018425b4ec1823a2b125b7caaf16dd3a4e02e80610122330c5d0411182220bd239fc2ff0e7d16b608c8d210bd634fa14cc2990b5a17326ddc3751b7510f673c801f01c2058c21e8e929d7f182c0fd8e409d7702bc03f4e718ae6341a736ce711405391625d84c70ef512967228948891b1294736848c9d6f124c24b86f49d6b04541a34eb3885a1122757c1b1068d3ab6305854c9d5336540788d96906f20dc1f54ea78b4e16b41264ea58b960faa751c19f06893a6e0188104951b0b041a24a699c7e29a4546418f8346063a74cc01f02c639f274bc43b06bd3a4e08980d89d1f0af409a4e858c1a3bfa740c26d04de0a5c1264e7f9cfe225c18287be9cff0c347844e7188f2283a550caa11281396e0cb819301ce396a129c48f04a5399e26c8d689cbf03c46a74de786de379a72ec5a70b0d0e5e30483969cb7017400f4e55982e37025d3c05d00be0c9a5cecb9d14d6130c51b4b9d8982131c5214b27964e2e9c12a8b9c8f4b1e941224d7f80c235fa728c03105bd38de2768e011c5b06c41914e0791e6130447c4df18cae30c425a4ddd8982130c4f34dd38a26373e1b6852e9b83152c4c28c3c8e73059439c4dbf930a3a6a6dbc27b048936ce0458f0a9b3b069c0914d93834e033c0904d8183520d126bfc34f003d2c3e1958b0e9af70a141264d7781fa114c6b6c5eb05b5356e17a82f1035a048a380c5110e01269624989a49a7318bc506465b8116196a422c5f510892f265e48d7c9a1f144429a49c5938a23c647887c9061a223a680ce8f096d33ee2368a509953144c29a4c9b87720f9a648c5c707cd31e64cc84d1133531162208165188a319676f84b6988b12c425983c902ca311261cc8c50912234a61ac60b155e17b248ccafb0bd919f648c867c984316841314c1d869a2bea54eca9d112d20162498804981b2514601c30911452fae751894297770bd45c4c0d30bd92dc6046808b068d2dbe306839696cf2dc42984b658a6217a4289851505ba2c6e073801e95f70ae415d801e955f0afc5574ad1807602643fb46c5805e1b12380c7010b0d2abe160801e9547) (ReplayFast.packedGroup 6 0xc7ad40558156015267bccf7128d403e20083c6823f138408f500d868e16b27a8c22b1f0931ae11b858898b3156c4544b998b6233ba41fc4c902ae10b46358f50814b029441f43f198b22e621e9c093068d029619c883a80430294010405587a60fc402a49618862309a45bc489109d1e163c284c912c122d645a8597116d402e41687b50616215a804d0070b2e4002803c8ad129e0c1c3f650058a2215d42984d6989b235a2801cf4513e935a621c8d6919d2309a800c94b0fd20c1c4544fff88da11bc1aa83fd18993f762f285eb1f593e9e2f485e50bd636344358bc10a91067e705819f0a0d05ce06a8172899f0ce463d425b899e102c12d4f9f9a2228627c4c0e501ea007a631ce7b18c5061619981849e430bec7904f7387723e7a7b5c58f1ed51c1625e8704988b0064622400f8a42003a6cfc3311b3d35f60608d7c9b0718246c148e58172239279fc24f1f4d09f610c827c98a7050c6294c978286325a71bc6091e7d06360c68fdc834f10c47b94175834e05d2717c57516cd02d605a8f888637167c18d435b8c1a0d6a711c3ff1c6d2eee1608bba8897164422545d18b2217426c5c59f1b152cbe2648b2e988b001462242798bea09e212fc5f504bd367e2cf8e2e8ef31de43bb49358976367a31fc2bf126902c60588cf080af095c50c402380ae18fc0114d81805e0d3c1f1837c8f4b0c74045808d1b021e940648a6097e712b461d4b0b8bc6388a582cb0507320e4c1c78b06960b2c141d1839b16152c165f983a916093ff607d80e90d253fee07b8d369ff3130c3c745bd851e10242de4713863e1c4c73c4ff789a60ce464c4ff583fe078a7f9c0f102a53fc625f81570f4d199656e837c830b037426481848a4f149c3328fe69f5f253c4d082ff145935f61fd8fae982718242384263866a01942658c1304c520f62cb85a5107a371a18bc3170b6d350e21980331a6e13647338ce71ee603246be81b9184e141c32c8ce9057a350a6c3c50f1b0d3fbe05e81d09fdb11c406389629fd7181430a4fe98486078a7f3c2b106560b5a7f2c36119c13f8e7db85e71a613a561168e949faf0c442c54aeb9fae2baa413c827065a20fa60ec03d183905b60b68173035612c27f0c03113860dfa1abc35707153b96003801902050f5604683d49adb3b940ebc1d71b8d26a62d289a893a3064c0168190819b03344e8466d9ada113a2bfc57f0cda0c4a692cd150a6903161978d2501893f7e064816e99eb00b467a4fdd81623f6e016807c990f18240fd8c87145e046474785eb0bd211bc2388b71080606c41c380a3186a09fc7ecc047044128f6208840b147937862c5826d080237827ebc20b042d2bae10b8209040a2baa7eac01d048a092c1438de89fa7147c7db4fd1847a09b26c7c5911b1d3f3e07c8c7485e7045415e82f29f9b169c79845a98b5616a27e5cafb05b91dfe1b4877e9f930dcc2294fc788760e1c2384d838a320e1c2a34b51881a369256ec01b00120402569c06107fe360a546c2bd15192b265648b5102622b72564c13b025e2b4a12dc4bd0b260ec412d8704827b04f45644fc588621cb239ac3350b421cd2533c3350b4201942658a669e6b19a479a4fc386c20ebc6ef4fc1845a0acc19c832d0625369e7c282690b46369a7dfc1b109dd3ef611e858a9f7736e41b58fb9803e147c1218fb7877a162a535c0ff05b921be43784c9098a29aa7dac3e707da3c3e05a807a94d329a43114bc98bd2178417847f78fee3c3c5e4493d8f9e0ce43eb418f8352063a1f0c3e11aaa002449e4fb387c636422dfc5bf05020aa264fc0c1193d3ec625983ce998f0afc6638934993f0a0464f4faf8b8a10927d6cd8d04993eae04f808b084939ae0fc8222971303445c44b83880e16ca0d7c1af0245239610c88e5009d06e61ef8e6a82b305640cc81b894c301b40cb47fb94c2123c24b84930ff513de27d84f717053ea63ef8941061627d27d3ce1d065a24ca7d2c99d0672270279cc8e9067223b25a7cb4f09ee2d42564c13f15913a4e4be848b1cb7266c19c89be9c8b280c42b80dd12a1047e08f860d08dd3876198832b11d9365670e87d69aeb35d40a64107805a041a5ccc031020d2e5e015804e96b705a47104b2d8b4e3ce210bcb2d172e085c56f4b2d841e084457a4b1996b62e6255cc32703520c8253cc1c10a0d207626084c510391e8e2768de301451e7606a816c8f2b223c68e88a88f1f167433b478b8862361a3a2c347145d1c6607e8d948e2f1c64390832d0e2d1c763a2871c8f0f03bc6ca474f8e9e1e3a3aec75d08f6122c3ca475d8f0212043c3474f95721e2a308c61114f11d2e28787a28e8b1bf43b6875d0e9e1d2c3a247838762398a3a5c22d00c2016c02f805d00ca2cb458c83b102ae1d2a3bec3711d891dee3c1877d09721dea3c1c4bd09861e7238cc32b06621c623bcc6f106161c9200ace450f0612f43bc400b8066002c02d80170026000c00a81031cb604126f1c0951d25173e2f885ce96db018402f8de2968317942f4854692f725ec36e47af8b2e163c3d78f910f650f7603283dc967b33342c44b1d8126024402f805d174e0d241924b13855209aa55fcb1316792af658e8b6d02fe2d02251c42f09452aee55e8fa51576094455f4fa584aa09645714fa380b6017c1334a7994f21dda712c5e51c4929e63018a78974f)) (q (ReplayFast.packedGroup 6 0x8927ebc1fb0c1618442a98cf3008e089a7cdc1fb0c16154c7cd4f659eca3f2e3178bfe9f7715242a5851917f93ee62ad83f294fb0a74111497b94362824511885111f6329453e897a9f370ad462382f105ea06b465782229f2b03b45574f898362028a22ec1c51fe5042e1c1810b08b93d962ad8f3687b313641ec42638b42098a7adc0eb003d160e25f858282230b040884f5981d2007a7a0c33312953cde2af8a249e5b10ec3564f2786c220f2774c38710e50c5619783391dd213440ab83150db93c2626c901a9def01e40c94eef845a112a586c4d116193b366a68d429d33055c25f8e989d4703dc6a74ea183b237023b1c5a50ec53a66365866919453a060e2819102ea053273ec5af0b62028a6d1cd8d04951c0e2f88da28153055c21780a90e0539e621886ac9ccb2b442274e4d81ee31ca06cc0d91c933f2400f4e39852a38c614d80a2985f02346174e2f811e027c0e544f989f206522dec5bd156938467a5837c947301e451c4cc9844e33241114de5844e088c0158cc8987f179c2f58c3e810302cc040400180023792704c0011c61116e000845a9bef00048144df3800240426f7c001203d224600088909b9b00047ad4dc3800237326c2c0011f1135fe0008f269a8f00047fe471380021c4a150c001054134960008fd69a3f00047e54d1580023492569c00115a5033600080cc8d27000434946ad80021ab2643c001190d33ce0008f409233000448c45a9800216a264fc001193d33960008e4c996f00047cd4c35800230d265ac0011f2932ce0008d148f4700043d147a180021e82602c0011e6d2fa60008ea0977f000474c443d800210f2411c00110452d960008b64972b00046bf49db8002276a57dc00115f50efe00083be94ab000452a4aaf80022aba3b5c0010ed52e460008e789713000473e492180022482429c00110a520ce000883296ff00047044b61800232d232ac0010ca92d5e0008d8496a700046594b1b800233ca0e3c001038d18e6000863895c7000465b40a38002028a00fc001003d2b460008c04957f01dc13647f799ca12d23bfc5d90efd0d5e15a83568eeb01e46ef8195075e370a3b7c5171d991d8e31985971e1216e23afc07903291d5e1b5875186e61c3a120c0011a6205a469383bd1eca316c20e8abf0b5209042c4474d80d60faa3a1c23d1c923ef239ec0011f760dcc6dc47238e460c746984731880e330a391c5171f6d1c3e000837d1a6205ac7dc431180020c422a7cfcf0a9d1bbe03690228a9f000471c8d1f0472404227ccea3032d1166000805b020e007c6028f9682e30c740b84359800203e458d429f800201e41368675052e0a7c6b781950a9e105451883b707fe0ed40918e8118ea1aaa091c01904723a8a086c0bd04f60aa204dc0c7024502665c48122812f2e445a98b568113167477b403d841e08245ca403b865e20fa008c213002100e624c83c6806f11645b04001806e1dd400087230e623cb401c84850ead00e601d8e8f15a100de000862d0fed00461038af0800302645f4808900020aa4387803d00760044104821307322efa008c00101322fa404482a90e1e00dc6f78205001b081c5714001807600dc1108cdb0e7a0b6416f85eb0bca37cc3ba8e2f012e1bbc006876317d21dbc04d8089007a00e401b801100021d34211837d06ca10345bf896a812f00f401c8b730ea211e42388756801b2fa40448099054e026c04b80390dde00346fb80fd0eae18b41ac810d0ebe1d0c21284f8801b026c0448011001a00041bf81030c5a351a6f9c3050dde2dcc247875096bb0b941718b5c96c72d8c5e34be98132025c01d803917d21cf40338727068d2fa65f4803b006e0c0c387856d044d2fa6315877497a72adc2f38d26978b090c1934b1780623bba300c6011fed0a1e2c2858b050e3d624e4c40b0822272255fc415083a1e8a55ec0b7172e11524b8c599178925a65f88be90af62f4a448ce650f4105f60be88908307060c55f49678aae2792420c841154a155c554454f80ba153a0c1cabd030605e458b48d992ce25a44b8471f8e3e156c708856311a91c7e6f9871f11b140ae1298e6c9d0b196c283458382ae160a5f3c09115c20d1a22dc60d08e22b142f5845a96df17c42f98a7088b73a145b7445988b2116c5f34b4f932e283c18188a289f3133427c8b4ea05317b4808c441087e007a65cc32f131e32e444d48b7933a289c18188a8909f206c41d830310ad212618189a08dfb3aac0508e0a8df718b442786fb0dfa22dc23f88492022212a813cfbd08023422812c9410666211a405c497090a202a59dc7ed0616253a563c51f0476161a096c131025a2b1a09bcb3b026e2b3a811c23d04d538c602f8e30a0432e7c5948255175125a626a8968a03f147428f8f88a03b1aac6884b9185ce2e42100c04f011a08025b1c2e716c5406e21c846e9c0b381426484c710b9406628e83c50b193c9e1a18e791ac105ce3ce8173012e3dcc57d4e0b81821092487cf27121d2d7e06b8e0b089d115e22b845916bd405e2f285e90a911e4e1f5879307cd405680a8a490b42249280ac59f0b3a2432371c6e3124a16545525013877a33ba61fc3570aa1302e17d89948d1317c461f43158cd61a2418a85dd18154046218863f1eb710c469b8ebb1f123d261a6844c991332247a44dcd955e007c28f8dcc8157) (ReplayFast.packedGroup 6 0x311c00a87d319b60c144c7832f10751f4e3da832f0fad0f6e24b8800856b0f6c67c82b48e9f123c70d449d8bc630fa15ac015188e125c2428e190fb5005600a82b505be03cc3a78d9920d202ac16c85e50bd62dcc514849d070e27c4235847109c2137c70780a30f8b07e414a82208e9f0ad43a7856d20a51d3e768801516e60b642f4849d06f2336c6238a4b0bca17ac16f80f3145217bc71486770dba27c43e2906906823cf4266848f0e9d1f161c38e9708d61364781449da0de00566238014815701c47c14015856a0054055849c8cbb18242f487c515f5127616f82d905721274084807704fb09bc13e826c893b374433a827d852a0932055c2b504fa00563e98ed10156197416c856d1496336c2f780150d821a5424e40158bca17ac82e80151f8203e23e9c3db0cbb0ad416f80ff19f20b6405587d30cba0a6c14a8fdb1fba09b232ec2d90442197464a8267011a3f723e9c86b043609a235dc1f9052a088a00acec3002902ae05582b50d76366416f82d91f4e1f4c6e887f1801204223e9cfa7157e2bea35dc74b1da2336c0558379101102ae15a80ab04fb366416f82d901fe17ac7cb8afa81570ad43e982b51da21b6c0558ccf053a21ac7538ff281570ad476886db01560b646f2905f0bca17a47d3834d0d763a345a0827d07f601023e9cd7705be0b6407f8fa70d760a6c65e46bba0ae099a15aced10fa61aec15a860b03f60bc417a81ad188e15b41a38caf1cd51f4e35d862f13e21f4c7fd8bfe893b1d2c24e87fd091e125c2858f5f0fe120261a187fd091e125c49e87f106ca2f8a400c4850fc51f4e3e9862f0d751f4e30787fb100a10c43048eb71a6e11347b880eb20e63fb235dc6bb0fa6200235dc8010d7620245b98a01099228a442a48098d76110c2f78c4712221b2c334848f101124465b9880199b62002404c9111355200635d90588fb3287c2608a008f87123c24b88008d771f0c35d87d3856a182c0fd82f105ea06b46238c73195e050c11047d181262f9a35dc6bb0f851f161c385508d77311c15a860b03f60bc417a81ad195e2dc463986bb04411f0e3e1906f0f86311c2218485092e1f6c3e987c5100e20241598339045a1694285857e8f871f0c7fd8c47091e27fc2fc85a520a226e4479897d1ddd1f0e4ad84430bde41d4623848f092e1f0c3fe849d0fa21f6411685fb0672169422550758c1231dc2188d37034e11340758fed1a860e1c8389073010e02441a081cb192a04f437386eb0dda3a643795073983a1ab2838cae1124141be5b982528e331c6407c836b1aed417e7ad82dea05b006c1c3905e9f830e1c79f4c8385723d6c7e48afa94e7223c198887e93a7320c4a141e383ee078a0c4c1890a0d22c681688bf098622c2488ca7312223f044e9506d824a3d1c21b844ea0d710bc26a8ff090932124456506995f60b620f1c23903c5419e1978e989e8318442a985e30c8a2b42428cf4110a11afe0d486be9c5701cc715506582d2419425a85eb1c5941960b484b6a0c71aac25a506181e631d2519ca1b098227f242dc85b1466217a0dbc16b036d417e21d89629e7f17ac15d896281f30b6416f80f915f50d660d881ad08d90b6e1ac82da9c3b387479f88daa0bb416c18287b509921f8282dc83b0992265242dc4c9098e216a77ac4cb1059207682e881d117d2d965b285310bd23bd282cc9a1060a1fb282ac50f0c1210c40d38ce106de22423a5c55315aa1d2a827c2df1e6f0b6478cc36f05723d6a3a5c55b1e6e154c56a90550e9531b62188f971447361469b474b95261d2a4e0cd371fee25ee1c38fec8e9718bc4bd855b0a2a31b402c874b0ab614547d28c7120b223ec5118a1b141227046528cad1f812dde78c86dc92f718bc827897b0ab62dda636d05b133925ee3a580f71a6e14543a5855b0bde31b47d2897a90530d846fd474b8e9620a282ec4c90982208282dc3050fd1416628a899c9bb7376c4a550578cba08a2414c55b0abe28944149055a09e156c28a860f0aa622dc829cc47199e3e9c16c5051891e27f27fec2ff12952dde28a899d060a3ff2414d04f188e157c2ad8a250ab6414447d88290ab6288c2ad862f13822ddc50d50518a2a156c4ce47fd892e123c3fe504f8ab614540a5504d8d261522825c94909862502824c027032d040e4b2810291370cac44d504786de411a62ccdf30961145628a8ed118b140f61a6845a8ac72b447cd45158ac640f42af88ac8a27144c28a8f5a9187234426088c2a08f143c1bb90229bdb37b44a14a559eb62952822c431023d410e08a833f00cd410676f86aa98fb36cc63e503f8c22154c29b853106ee32ca6e7c01f1966373a429c53706da214a1f7c3ef083b107420a80a2a07b2a4c62c503b811e027c0e75039853a1e6281bc34f1b093c36786879291db36341344827904e0cbc19a88eca06b36740334a33899628ca0f0c1e10b1140ce0a68151005230aa818c4331ef540be56885eca05b130426388b29e1b022c78650299ee2007a811cad11869407e01484549eb703fc7ad50119fae113c226836b1b093f5e21a8ad11b0a0dcc22a45198a361462277c4ef035612da7dcc5e71a8e113a28cc5e70a323e6e6c2844e9ecb0fac258806b1be531667b28c589ee33dc42274c598ac631627b2cf651fae3e6c7dc4ffd8ab61fa27fbc1a706fa33827f9c5cd1852))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197410e8d828263087c2b787fa825f04c409d812f159d04c65a6813115b521e62b68efc843f0b642f582b905be03fc52a85e512f6087a3a0c5f10e8120fe2b68e5d0a2e3d8c2d38e54901f006c41f480d813a022c15347f590f208a210fc56f043d1eee2f28f3e815320543dd880d101e1f7440987f501521f1a01dc03b14e11d763ae87910f5211dc3cd483f878a3e723eac7d513be2c623dcca77136e21ec54b883f13c91ede3db84c909761ee2491c3bb0b15242e68084b2920f242c2cd85990b2e241a485c90b12461684523490b8b3a167c4854bf58b36167c5534b93992a00a416f4b8385022e0c774439b87360e421a8cce106a23fda589cce116130d347fb4b07924a155c4954a9199962c2243ac8751522278483389b295e308a42a18220890f121c4da4ae795ce083c1048b9295cf2b9c1028af0875b394460e43a18cb23bb4090439b96260dfa1cac33500ca30821c8c39b075a0e841d38b06871b0e541c68391073e2f921cacbe115fa0e545ef4b098a2e0e5c796801e952b145c3c5439b952a0e8c1cd8b10952b2c241d48bf480df01bc21249e38b4e3d8c7508e5c8edf169c3b7426383d2098a1c6caff071a2c0243cc53f0441121e552887913c6121c54a4805902e155c40942a5810e024c15244878be2419a10fc805090d086610f82191c4933ce03083bb20d12bce1028af2996f161c2c480610621319662582de971f00c40814a8780620dfa042c0a7010909d613a8a8708f229d25b4c32f20d52c4e1a680409513042416f4a618426083c1048b8e92d704c44b5839f07222da252cca8909aa2a5a408c5a5062d121e243849508fe2032243c811090e2a024f5c54f05b1269664e82de93270dc420f46b78b1e29c452c85570b4a17f435b4915899212ec434403b90ea27844d9803b152123f66a982b5856a0b7a44dc60d02323c22426cd911aaa3a12403c497090a201a0c4cd3719c2339c73384d91a8606e40c44847838e2742410c84d13d612fc42347c18d321a946e38efb12291e5e0788cb68eff10cc632834f096d1df641084bf118d0a4e149869318691d2e7dc8e4a860b226c4474015802a267c00a83050f81103e26c8ce708721e5a182c30516e6103c3078ed104c1103e1828015081e1d2c5b9905b1a6a1d2e0a5840f0efa0054182874b0c1e142c3bf88fd1a5212ec264825710761364673862f13de0ebc7d784090b4a056247ecc7119c220ec26584bf1e8a3b3412b477f802a1dfa43bc993099620ea207c40f002a1f062478994881f0c145b9814b002a0c143e0840f0e961a241b08ce10efd21ae260899a8f8331c43bfc485132d1df63be801513491df61828b731b9517de1b08db4881f24b4199883a802b00542078cf30bed19ce02f805b010e024c58944e38a4a1764224435d82ce0d7216ac77f05a9103e47e8015860a103c2718ffb0606123c00a88a08bf736642fd80f301c621ac1b690688bf70b742fd85e91da517ee6cc82dd1a3e17a437444e38ce6103c307877d0bf61f046e588770c1e0bfc7d78ffd11b620b427184c9097e250c12b89419d9a338243bcfc51a2917ee20786730bf63f14166474f838629822fdc673081e1df42fd83050e96183c3e082ff1f5e3ff439287630b4a1b84312833912663454218844f18da1d3c67247c1881e0c143078c711a291df63178dca8e9f10c4226860f1d9a362a1f0cce709b20f844f746738ce6103c18285ef0e9e1df44a08a291c5237843e086770dba354c61182d905be21dc1bd85e5069a3b7423549418efa1d3c33983050e96183c2f78d51145238a436083030d2a005445b88a111c6227a3a7c6731282383c623874e9c33213c6238cb89bc318bc6f04e0f928219cc6fdc48f1ce525061828a290ef921de2478a008efb0b34339c6731bc2103c670830518e23fec3a5860f1a8618bc3be9003109b132c25e884c8efb1f042f782ff0cee25044a786b30ef919ce6f0840f19c20d841828c711ff61d2c30e861f204a350c31788770efa1034359867307ae0ec412b4de19b96183c6798a0c9b97183c6c5c493094935de05881529a6b28a41824d2f85b217a415d82b90a6a0db41ba801e8ef700cc3bd4d1d8d9a3374137440f881e33cc129477d8b4a25c2396c77d06e21cb45a28fd69a2b123c6944cf396e60c12672c2c3047232f61938ab91fbd103e17f840e996f07140cb80731ade31bc6e5845498cb10cc6328e0c860b0c1424b87ce860b126c18289570de20f6c67081a705b2179460e8f3e8fe712143f94537958614da65ac675021a3742657ce7504d9320e1b78afa987730ec3554c739a6a34bc07d80e91965311655a8b95146129ae68e879503d2236a2dec5bd0ce927ce6cc904f14d51f062c7859313e50c2e3e0830b11b52706304843113812d966cc8b648a2734bc3be85131a6929ae6d7886b0a6a17a4535454f8bd6320a0d4cba10a9d05c60d4817094f3138453c4be9803631125b7c5ef16dd143621a850c85ab17d416a4be79bc2161a5a0c60d19e50d6e00d835a8e6b132c39a4abf80b633920acc58f1d6102b605681588e7b00cc39e4a4b9cf632d235ac59d0d6926ae2cb8f3a8cff39ec33f49118662362a435cd991a29215673d8cb6901339ec5f442b58062042200ac015056a28a46238b730e9d1f6e7ad8d36856b0ad43ed8c77093520062b48dfa8fb7) (ReplayFast.packedGroup 6 0x1824054800b0bd607c40e6800b015218242f581f103aa18b440680f90396021c5c982270a8a2db400a81b283e33b0c67384d901f20d5423541d58152002c0e681d5015218b40058c77101a03e45b680150f22124437b41d58bd61824054800b0a7a075426c846a83ab1eec0e6c0ef1d01072e2f580f9068211c20e0c0a1106106ce308806100be0d0c3d98a7b12d105ce2f28d6a827f15bc528413b8bc617841af41338f0e365a084c56f0c61040e7ea8922815315bc0058a29015102ae14082a68153002c67c87fa8017311c768800a807711e450340258dba189a005c56f001604245b98b6f02060b64012862f1b1236648348f7300760054055831714f60b7c06d82bb057217a42f28343015204cc09d902a826718bc3e2824d04d209b41478133027e0efc2828151022e0734243817306ce372423c84a70ba105ce35b8a76827f0e6c1f3821b0d861542099cc57172a3c6c1c640a996de3dcc00a80ab14f617ac2d18edb178209a414a8b83193e2a642d981cd07ce0e1424380a906c208640208dc90aa61742055caa5154e163c43a403b801604245b982df01b6040c16c80250c5e36246cc9069056a37a42d185e9124633cc7b9817301562dbc2f583431cfa07040e5831703aa1fd40a181b3099a138427f803b026604fc1b080a91b9219f422441d59b3241a42f4892319e617942f5826507da0fac36184ff08d640aa0e6c59714b204fa0e5c34305be07045b981cb028606cc2708252839707040a8811704a50096081862f004902a670d80a8806b165c2ce8a4e804b04240058b7306860de415a81cd002a04c416c82b905be362409582c903962ebc1278203052a300c1268b35179e00940ea81f10c9e19443298635006a00845e188e515f90736005810916e60b7c15a837902060b641a18d891b3241a40e582b506f20d0c14d81cd19de0d541e0821908460e320e6c29b0b5e39f42118a792055072e1378ced19ea2bc41c641a19f1a09a209fc61d0b2e1ee2099c35f07d214f42a28265044504c60d081cb14e104260e6862f1da20734316800b027e042400a8b731b122dbc53d8317026204ca18bc3171ee641a43c884c90e110c5e48a8a63097e218a098cb7316de110c41386c10d021a5400a8a7b16de110c16f82d901b60ab4098836708921764292884112ce2c54583413f9da2073431683911f4a002c5b9885b16de04fc00a8132827f002c5b98b6f1b120e44483882705b217ac2f2813f062e273c42f8a5d1d32269a18bc90716de209c42d8fa508f2123c542831713650e460058d8901062dcc41383910ade005470289070be2005436086810d2a29ec1a1837903422cd42f882df05b22ebc06d85eb055a17946d18131179e112412c85d9160e14921c8c00b16e638a41c8413f8bd60aec09f43918ade002c5b985f1120e209c6c482df05b2036c07185eb0bca04fc3608681056a0e442478367089210b46e4831713610e4615a85f1132a40ac18bc5ff19322c7c26685a308d62db41c39068856b29ec247897c848b12244fe410985be0b6407985eb0bca17a408441cd8ade040a099c9e113662a94159813283970d8c1b38a4883430d941b38a368207040c506413f9f3a01841e290688267278458a8924826304c4489410999e60a1a081cb73001502a63b38b1e808b0cd442b400b81522e4c0228a89001602a46328b930176141c04780450116021c16f82d9188e36bc2f585e5043e2bec2268f97183a25ec4b184f08153311c0548091010e072c1a0813d0de102a600580a902060b6416f88790bd6179415d862d0212200c79e84e112c6100c3e28e3115e1042647e862d021200b46c981331e8e335c733850704de1024147813f0fa61edc0d088050abe1f0a0d0cb6f0342205c74e881283431ff474e87c2827f125c2488a0282070b7c0548103056a2002081c0a90fe2002c543862d001618bc081413194ea2c544ea410381521f74081800b05b213fc79e880282070e4408181330ada322c1ea84730261040e582839101523b9400585070c5e1f7409e85390a7a1504081802d10060b6409884d9055a36dc2c387b70f8d04ce0d083a081530d0c00580a905b20b7c31785eb0bca17a415c80ff1eb6087c2268f97183a25ec7f6906d0c5a073471780b10c8609bc6698041043615442d18133127a04fc3ea4133868604cc24b8a7a839b002c054862f05be0b642f585e501fe113460e8fed20da04f43e9821f05723d6c7cb897b05762e541b085e9039a005440a8813100a249c34441cd927a16142d181cd0fde04fe2fc813e839b02d47a98c9f04dd04fe020855310161fcc4038597081a0c5a054c66d001603fc611844d039a3cdc1be897b0db60d4c1a786e707aa196412289c10b1618b400a8343015229ec099c133027e2b3a373c00b1846113407f81cd1e6e0df41a783530db625ec373906d027a18b437586ed8b162e6412246eb802a02a2373cce1138207361b589ea82630d0c1148221182e150c1c6893d1e7225ac55d400b839a04c40438ae10fa22e4c3b8800b0682025404881cd09da1b9c0978ac916861d1c3a446e78dd61bd437686e7062a1bca3b8c34100b60174560893d0ee21b9a4bdcd63206120362f28fc08fbb0b647a386d70bca3cfc4068af08f8f005449e87c70fba204c40a85f11629087e2f58f19089908763998bd08277)) (q (ReplayFast.packedGroup 6 0x14a400588a9061a1fa22aac1f5026914a60e4808506a214a4420814a8a53072404283f289af002c66d88b686a3072482880858aaa336c04240c58f6232ba042c085018a12144a283331095031604285550cde183415e81c9091e0d447394085818a021426b848513d1135e30780851f5215540e48841010a123c4f34085810a1e7c2aa8cdb010a2ffc2ce855509ae021430785291a42133436c8337145e07ec5374529810a27c226bc55519b60214197c493033b26f44a44085810a031666d8554810b0674042832f1042132c0c480c4865f16742f786c10d2a15540ce808503920cbc420848512ba282a197c59d0bde1b0434a895d0fe106762aa859d010a38a428a85ef0d821a540ce84d7065e0af440c44d78c1e2fac4718d16865f155428a80850b3a17bc71486c10d2a06740fd88190bd6207c129419d9bda238c3f840858aaa183c04288210996402c44d80c5890a212a042c60f010a2714197855503920312042c59d0aaa0cbc04288310392182c0fd844710820cdc0ce432f86ee155404282bd0aaa206424d419d901e14a2042c8270aaa183c0428821099600cc219880b2016113c0c3c63f1b09021641385550392183c04289c5018b21043fd40858b3a17bc3658c670c4219c432486c10d2a19dc36e85550a2a209c2fc84f3039220c4095839110820d942428dc5188225144dd884b0eb21d5450285d905a6055c19780c5142a3c740c384d7033a09dc042484196263aea418c5550392182c28b81fb1efe17ac332482786ee155424d8ccb190e094a40fc11f190e0f4c517481983f604d412947b98a2e30d22aac60f0aaa1ee40058e188f7300542aa85810cde11cc6fd45558f72183c0058d8b0016183c317900310320bfc43b860f00163ebc2cb85549033183c00590031dea183c0058faf0b2e400c2aac5ef0cee1b4c359867b002a145c2cb855506ca1f6a40bc94505fe265a40ac51713c50fa604e828507d1110e2cb844290270d94621480f8b461baa406c1ed00ca2c8a131c29104c5108e05d84228ccb113c7b8866508990e3e290838e901710cc4074807801626920f1c51b03c5092628d82488a3b14744914805886a3e5a06cc50d01b111660438f64805b00b422c432f865e3fc20f1c2c303c51ff655089f48f4b312c55e419f8192067a0b8c7a502e11c4e02e87128f8302cc55f465b8456367a16ac4c705a911ce11e8f8f0f8211cc00280091a920f1c2f489771a550f1e7de9027078d0b562ce869905a9039e00d80e71a3d14c611e8d09157239f216ac36905a907263c38a9303923b4430789c50ce6143c29885350f76196c6ea836f155e1fec3c8cebb0a8604d232dc7871da20dde2478bea816302c467880b51d09077e32d8e1683931e1c3dd81c904961f1c30789c50ffa0ddc2428c0d03be33821bbc50f1a1e0ddc1b79047155e1e4461a47fd8f76072412587870a1e392c3fdc48518191fce01984331abe18fc823437b806610cc61a41c98f761e1c30781c9049627120e4c7bb0392143c1bd853484e3023c1388c3e8393143c29a87870f76092c49b811907e227c40a7814d00560724027424b952615a412581fb1c9e089c05c80aa8fe333644a6437b84a627c40e2837a8fbb2e5462c437b9daa04647a1814d00560dec00b903c8fb725c478887d58b463ca23e3c72506121c423d8c02d0f611f160fa8fe88f87123c6f644f986de1132230c00501f613e20efc50f208e077c12442f98472408a125c5691ec1092615f8ff483bf182c6478c5d0496092460c8da303be028466382f908c230fa2d7c4310c1a046478945298bde17e458f445f8c1a117c69f40218a5200820cdc23b158e066c2d783c68f833e3c0178fd08f77005468387870c1e15a413047b98f0e06023dbcb97016e05323d9cf0511051ec60d08fdb011a0932139c273032d1e460ff8ff50d8e285c08a8d188f0f336c3b8c00b1cfe2dcc24787468e9330f43b7474791420c0c4ca431590ca275c18a89ae8e37016c043892e8e1308ec5f346f7910a130444046b78d6e22ba37ac53915891bce04f83c88dd7145c48e46e79cfe262a35bc6b714591b3e4fa8a2b07622862361c4111d9119f66858f328c87190c33e88d48d6f0a44480467d8b3222d2336c66d10d212f442e466d899612fc51f46538b36165c443465190321314442464f8bce1612321c59d1169108625c881e8183030421046358aa63eea30ecf231431174642b832f138d157e11e8cbc8a8b1ec42c88e82818b12fc06245419902337c0c944f18be21b3a253c23b0341121e4948689124911ce7c7802d1fa1110e54d859d14810fa62d4858682070c44081801e87ab320475784b287470e8c6a543c1803e0f1469243ab88e60882005ccdb00150e9620487c08747179c76143a1937e13044dc439f873e166c2cf8a24873f23fc2cb88fa873708ac0aa8fe28723358c7be438f9a1629321c6c4311f2e1f6a022c04512010d7e2268f710d910c5e28d81e28573145c2c38c170a910ad61908ab9069109965818be3073e2fb210dcbf51256165c4924219889e34dc2f1871a815302a448041d583aa2f7c1cc8afc83e30ddc64141d587460e3c57f41cd98623c320e5d03b1cc104de1d283ab17c104b6096813683672f3c5d78259166902a619689c68017002c51482df001603f40d980a90c5a200a0d9cc4705b2) (ReplayFast.packedGroup 6 0x18c430581fb022215b41138223008e170c826449b886a126a254c4f71771126e2f585e70bc607ec6088c15092f1e2475a41f599b607d424b88f083eb125c0fa860f00161de224bc1f5092e336c3e3449783ea125c08f85f8892f07d43b0849709161d4a24bc1f50ec2024401984810b5e1d6a185c1ed0616037a241c1fb0d8d0f6e06f894c86ef404c4a6432f83da0a32185c483051b17c425441f599b607d430789c5051a0ddc24d860d034e34dc08082c1023a303a146c1f50f860ddc14681f506160cbc28a860f034e34dc67080db01d20d841ad8cf707b63ea425e80df092e1f2206fc59f01bd0f6e14681f5061620146e184970fe2003c3e487d705620f321adcd37034e0624673835b1b850dde0fa83da865f0cbc0faccdb10ca07d4390837690e31c844f8486583ea1c8408f89f0901729144054555857e1552390c72118da1fee15f87c583fe04d2390cc71010907d61298e4d03e90ece4ff84c1143907d60fa825284e3156c00741f59f961fec146887110ca01345ff41878446089c629804919c6019a026d01103ea0afc00c88050c161ca428c81870d8e1e2408a83bf0c7e07d415f86c70c16001c3e2827119c601ec110804d07650a4e290839e830f10cc390829314fe061a149c4330e423f2415e829290e33f2c43847498c1620643a48f6290e321c43fd48758a4229aa438c28d10ca256c22ec0f1038a31bc22e8e5f202211542f380491d02065c7d9800f0486162a3e2c249050a1f141a348698ada2cb2432c25317fe0a340428863838a03c4824845c90bf31142e08de8851b336c146476b886228ec4328c348e5704646ba8f428043083c01043d3900a182c395428d87a6183c14689c50ed6217c0d387c290bf07ec664476b87b60a361e9828d0f8e1dac41883768f6f1edc0a74831834e2d040ff8dcc8ed70a343fd472b8a3239040ff90108b5b08e4763428d87a607ec53e81fb07a61cac71b8a2f1d1e04d480b828d0b5a02441a3472b92b61cac129808503f60f4c40288271d7e02440498ba7068e2f22395c52110bd17e6242875a8b5b04d4395822688c3337c0d285ac87b301cc23043d387a60f64290862f0c1e15da1ecccdb07a6183c53743d390c618bc0fd88631062002c08f8b3b07a61f0c2fc85970c1e1de43068515034e20145578a9505e21fc419b83a487a7002c307811f0ef214542908fa9081a0d94042848f107a37b43f8904519c210c40d3835f0e961b6c7a68b9510e60f645cc84df0ed5047e0fd8119145e3a3c608811f07a6321a432c1010a19218e4f888631062002c1978ce11d7634841b583730a86384c2b68da1155d218e4f880851062002c638832e906320c41ed485b80f203c414f8272906320c4290885b10bf1e5c129485d86ce0d944f3485b8c1e15b4318474f81e21d3a17ac09d022a3f7417a484f8bd63dc2425cccb1cfa1baa418c83107b52126821811500ce337c0a84841963609ba418c2530c1615b40fd8085100a209c02f80610122024c04a8ba7199a0d1c1c58bc90aa1209e40281fb0c1614643948789104e0af40f18fd70bd9209e1a38cdf022a1cba3c4c0a1051a1e22397c1fb0d8e0544395c047155d1ca60fd8c15142e0afc7cd472188663dcc31f8d851c911be601987290df21cbc3908f230e55208626389fa903f006415f81f51ab5206628b8e5d0b4e3d8c3d88f2f076e208a03ac37f150e01d23abc0791ade1d5c0c9481184763742407c3bb003d11f603c8cb51ba219d46b78193046e08ec75580c9055211f41f5480b93f212e44fd455b9a66179c2ad47b18e621e7c39f47719d8a377c1dd80f8884f168c21344a98d8212a43a043a58b4a359440883a50db9078605083b70ee207823cfc16301c206423b8c3b707f60f9a3abc0c91d351d564e18e9b10e11cfe6f485870486007a398c0ed00e9156e1de8ab71eea059c832873088f70cac33b42ff8eae2efa12bc55b04ad0b361de8f7c84af1dc43078d8b08f6095c4ab8085002a183c2f882cd05fe20b4392848f1a5220143178faf0b2e419c499873f1a6e069c3cf42cd859a1cfe2428816859b021400a89570eaa0b344028d37034e24b439f879f9bde2e443c547558f3e11ec3d8825712ae0054042860f0be219bc3608695091e34a4496873f1076263c5b4881719c21d541b08b6b11d11ec612b84bf10751e7e30785970c5e3eba3aacce11a6e31b439ecdef0e111c3e0ab893488f70214290847b002a1ec4005879f12ae00cc21985ef1a621c3c3aa816b01ea3c3c39e47b1988e06023cfc60f001634a43cf800b0c1e34a400a87b101091e7e24584a488f7021400a83bd1efa00543cf80850c1e202c005884f10921d1c65c84c90b2e11ec5a78d4d08723a4c5bd8d2690170054042860f1a52122c25287b19a9a11ec40b479f802a02143bec3bd1ec51c3e28684331a923f243874759847a1e647e8851d00b601dc5c8880903821f02389c23d0a3a3bfc68183250b861c4a0d5c3bd1bc610e46eb86571a4e06ac3ac83eb00e21e8c2d48c6a8eb31704635841c8ea31d441204757848620223aac4330eae316a391c3af12751b6603b826e8bdf0ef47de87430bce1c8a210c77d098a10822d8c23d1e6216c415a452986c234f2186c4091355021618681c9010a0d462428a08861b14a40058351010a0724307830d1c9a22da186c1c9010a))) (q (q (ReplayFast.packedGroup 6 0x130445e8f07203610445d48c33206509c62a9829304e213ac19ec9fb06ce3102138c0350aa60a4c24489d3121e28047838486822318542a98111067a01be138861b00dd0cf645384c108fe22ea088c553067a0a4c088803a867b154c19e8a7308b909c64fd880b1c0e287c1b384c7052212ac4f685a30b4a404c50e403b807627ea037c4c10986202c3c28e071402279c14881d704e210444ff833f00dd044608884830522121c24489d2890f17c42088d56890723cc23c88f488bb31041b388a088a70474225811d006a18ac1d583a508a6139c15188a7143e23e45038a11052213545d54453823a00d431583ab09ce0a8c1d28453097213d45d5845d0f662322229c11d0c0e185401a862b07560e9427382a30aa614841cf8453194e117614d8c890f4a12a2229ca73111e0c2c43f444b886218fc6e643ab8a3210cc6af8d4f18de18fc71e90371ef5047666d862b02390d6e3c688da823b00d408e832d888e0a1e24a84890fc1047601a90070a424024223835b0c0e04741968ce1086234dc30a83610062036c07485530a562dfc349874b0c7e1a8434c82ad1c3a0c5c41986670d660b5c20f8411050e16dc5db8da3129a15ec5cf432d806a111c24a83aa827312543df411d806a111c1ad86070a4204e42188615089e19947b881010ed604741964447914e252418387e68273148480385570b0240243e5813907ab0c1c1d5c47f0fc504e61d5828d061604e43de43b78f6a0c1c41643ab898a206a1d2c03510e90d6e01a8cdb10e90cfe1b08f24867b165c2cf888a82fb14840be81e9041a083c0f588e109a22be2196c53b1e150a6e5d5821315d106be5d1821315c9019e01e8ae8801b019c00641099702082456b400d94c2003456f4067841a08141078aec806b002c01a80670ade1de2033c1f500ce0424005862b1f423b3a084c067006a002c0fa856f1cd228b476782ef138e06bc515810903f61c9c22381ad067a169428585570d6a3ea403c83bf1ab906be15e8d2b035e14c414d86ee85df0cac4a842d3892a36520ebc557090d06be0b1831100e63f420c3cadd0a19042e07d8b1708a5026e04783b708261e4a033c56f03ea0cb40338a03013618bc0fa8a2d021628ac2d281f5145628b42cb85f1035e286425d81870d8106be285859719ce0ebc2be86a7030f1a546ac410b83ea002c01a8a2d0b2e17c41b385570216286425d804d09221f32085cce71a9a0ebc7d484c705dd026e01a880300cf0cb431781f500ce026c51581a71a6e07d40058035145a1694285843105a6040435a8fa9020718fc18b409b865a18bc0fa800b006a28b42cb8067065a069c69b84310be207ec16987b90a2e0d6c40283870ad6155c50c8fa90b4612f45a84067865a019c0fa8035141e17f415e860b03f6111c3938f7f066e0cfc04d85e70a2e114c5158361035e02662d286250aae075a033c10303ea283c1968067145618bc2c885fd0be228b42d285cf1dc20ebc26684d51f3d019e0fa8035141e17f40fd860b02060cb42f881870a2e02645168a190b2e1b0426a842f13061a1477083370b46019c08585508207040c19641af8c5e28b2081c62f03ea002c01a81031456142c305881f145a169435a8fa9035e286425f8317201506be01a81f5145628b42d2850b0c16207c0fd8a0f0bfa186c4e384331f2606bc19b864d1af60f546b2844b013a09fc36e822d0d4a24042be8dab075e0e9431a87f6835f254c0338d9d035e12ca081c60b103e07ec00585171efe2eec2f58099143212fc25e900b1f5218643dc810306d60dee1dd8dde813307ec30585171efe17ac04c809d09ba0f5481a84b28133145c0fd860b0132019c5b883471a3239f480c8788865b00d40fa8a21092a1fba18bc80513b60dcc07d845483bf077c50142d38582031c241403585a618b401a81f50eed0b4e01a81f50ade07ec049809105a63a3c3a242d38f3611fc3d442958a421514113c367009b17c462086c105a61a5434084e2806b07d4026862d023e283c0fa8035009a18b4110c479140507860f088e7065a24fa0f0c331065623ba0efc4c11441061e30581fb10d1051e1b38a02827f0af41608ddf00f236e41dd8f95147101be6dc81e100de316a088ce8b140102c641e84091ab902ae4b98942809b00d4643813e806b0444317804d006a40442aa8826806b07d4088804d0a42047c0fd85190f2e00d405580f5062e0dec24d844d016209ba055c44f08aa10d47ec837c806b18b400585210f2e39a428c81fb023e182c01a85f1051e0a5414d80ab01ea0c5c1bd849b0cda1b44226835f0d3a18cc1b08ead0aa2154c66e85a31b8e21242dc884b155102ae14d862d001614843cb8e690a3207ec08f844f1a9e115410c85eb093619b41b085530a621a24515404d822202ac22e90110aaa0132055c1f502220eac07a80e50d2607ec08f862d08ba002c767852106f619b405581470442314c608844d06c2061c2a98226828f148408f81fb075603d4072869308ba0dec055860b001608840a38c5318221c9c397844d069e0a1a055c60b03be338c0558a1706be15421bdc43306f629fc1c843ab9a6e11740268521089e10d42f385e308aa34dc0fd872906fa1e2402383ab02a5117622e8862890f10444d5422183f608821edcd8d03410c5e30582bd062e40ba113c6890a420f6c24341118ade) (ReplayFast.packedGroup 6 0x4fc50c84d10c4e17546d683af07621ff420e8a30827f059c19387230cad04562c885f10d2e2fdc6e381eb059e0d8436584b9022a232c0788d48823b0af400181f51812319c6528337064637d40aa8cb11431037e01a800311ba07d44c48d170a16164445789c703d63c5c29384c301b60a7c3fe4043804605647e6806f006a000c0118159015607d44c480df18e204743fe8b9d0086280a08ec11900f206ac08e8b710a820a2478583e8823b046469f82bf058204fc51c8f6301da2e5206fc0030c7501be01a800302b2008c46e81f51cd2215c26280df1f9a01ba06fc035000623740fa8857098a39a406f806f9a2e01bc78b40df83ea00d400188571cd2008c46e815900de037c08e859d0ffa05ec46681ab138e280c7228a191fce3a7c387417b88ee280a06fc1f5006a000c0558159004601bc42b8e6911ba037c2ce87fd02f606ac69b8ce10e7a37320bdc1f5006a000c42b85f1119a271c0bd877d143105ee15885fd098a055c21787371e46168c34586910d3619c42848f2a81bf13142f886d3188205ec146868f06c2233406d8d490c3a271a037c1eb115d008e00181f512a202ac0ac800300de07d4480802300b205f40ef800303ea148406f88190261008e01a80030156237403781f51202246c09581831a2e242426084b90046233463881de80472fdc34b86691812142c2cf8ca5138e08b42938e950676008c4884183800607d40be81df03ea000c480814701bd05f60ac8035000602ac46e806f03ea24047678c7102fa130c3a487fc82fb167c185406f83ea00d4001890112363b3c46e8857098a167c77c86dd1e2e345c2f8806f01be1b4c3a0811d01b60d8434785090ba617640bd8d4914d2168c2c283af1b5a28620bdc28d1882036c2944139931228b42cb85f10da61a3c09c8f17051a1d046218d1701b617641b08a0306d21ff403c87751b72286209cca2d0b2e07ac09c4159800618c209cc5f1118a2274195847b009a1acc1b083690b7a22e208ec86f1c8a0a3208ac8d309822312088c7f9065102c62bb8bac8087167402140ab806a000c4e2406f8662167c197403b8b4a36f2001ccdb0c5601bc01d80ab020602c401a862d0ce6378c00141038c5a0254049809100c201746618ba7201901be31580b10a4200d401d80ab0c5a024c04382a90ce61c2c38a806e8007024404a84e90a42000c00b837f010e013c152817d035e0a6c5c683670f0102c601a803b015618b4308809501260244043806100be17c4019862b1b3216bc6668ba71d520aa414987170b1202c472386d30d1e1be40f58f170ed902c601986110e1a1c2c210830a8157336c31680ab006a00ec0438003191a024402d801300ba02c408281d10e360edc0c1820f02f502c6055803b012a024401a85210066045431584ed0126021c030805b00be19cc80382a906b61c541a58291164e127c5d540ab807600d4388403b8c5a336c31580ab0076044401a8103016227ec263878513da01e450f855913f611f408e894d1aba0d9c204883c823b15640f5811d143902c601a881d118622c403c88bf08fa155c1b380b1119d040e09c83ab027200ec08880350a42040c7234139815600d4223411d861a3572055c62b015504560e788a4815700ec26084c30222181c01a86150aa602ac50087850822279c500847d13fe142c2d2883d1f860562055c035022200ec05584c50a421bec081cc7101e20452055c03b0982131425c84c3006a02ac09c81cf023a040c14341cf928e0c1c3f24139914a227c45081038866040a08ed04b060e1f7a055c3b7103500ee66d803a80870da4026403b8c5604e408e803b01561fec02140ab943e00d4453859713f60d9c4a486070c2a154c01a81eb067a14ac168832b0d3e26fc34182bd1d1e1124696853f0a76150c21482ea808704e44368489027200ec1068943023a10442cb86070c2a154c08881190be207ac0eb89ff0a2e28ec13880ab0da2310c6d2828d0c6621742d180db1b4e37a455b8f6d029a08dc00f8a39008611840e742718a2e3a3c29f8d08807704e4779803a841b122401a88a082730474225811d0a4218ac01a86070c2a14641d58553022217c408a80f101ea09c48088ad1204638f422680c50cde0d841a78cef0b4604e422186d30da2310433d863305a607ac10685b912fd0b4e46887db116504e63038111023a148401a81150c5618541d5851901e209c407a8ad11c7a4044062844d1a3a408c1a78cef0a7e168c20f813915ce28f44e486fb0816055c39b89e884e3181c00e82bf03fe18fc6728b0b092e0bc209cc11d0a4218ac01a86070c2a044408a80f501e214642a985f120222b443218e3d089a031418283610da61b4433d8633115a1f6c44f41158c56181c28c83ab089e11542f58437086a1edc08a8139000e07fc36d82f10f120d1c17c84750e9e0aa46d5413995a200bc015826f04da04340a9411d99b6047401a832c823b336c31580350a42402422386070272157430a82ed086233847b88361023a09c416942ed87aa1f2a138c2bd1c9629fc4908c491d8104e601a8138823b10c431f85f10d961c0c60485090ba61e2c8118387106a116c26682ed0c2e188a088ccdb023a0e94229862b00df00d43038111023218542a9827100de0a8c45886f711860cfc45f8ee7097620ac46385a30b4a404c467433f8972)) (q (ReplayFast.packedGroup 6 0x2e22073cfcf01cd0a5611c8243001d0a4e00181c0851308d4135428782d60f02131c5f104c509c62688b4b0faa3b82132c003116d09162fe85a51c69040e122810283a3002c0e8404d856e013212cc0031a51052e001814a84a7000c40b8a0e84970fe47c4424996ba2d8a122c3a907322f92113cf5d044e1cec48d88e6844f235c39d8924822304443fc8838844306c432a420f9f0a0764375420d816e2e5a0ffc62b03e90606001818083eb000c13041d180061b9a0e7c8750f2a252c0f388fa835f11c42368439189d06ae2ac85a517e1066e151809d16c209b207ec0fd01e205c6001848c82b317d419986d081630cd405841398be6216209bc1ed03d224c40058898823303c40e28196813b027408c403788ae00da08cc08b05510426132813716020e7457e410395fe0e4c58040bd8016076415a828919f90216050864a809b0ad413f8cfc806b3fbc04e80bd0551008e2038cba8007008c026803500061f446a040038046040c316877704a600d40118003009a1d946cc8f910109040e001802302061d943ae8035004636647c8804d010b31fc57080330109040e3058023006a025404980030c560d5c3b28f91035d0216289871c806b013401a80230006040c3b28085023202440fd8e4f0e4e1b545174035806a008c0018a930ec900d601180950126005c00180350eca3e44042838b035d02163e38776809b336c011804d05061de2026c02300061d92011ccdb0046000c08481ab0c5a021409c804d038a056444d81190a1e3d0c39590330d9a02e404589ef032609ac546817108bd01360ac8003021206ac3168085027201340e78565010a06ac0848159000618b409c804d0232073c0cd81f51585073e08c850f106207d4297419b9b9a0afc3c8404d8c5a01320acc1090c5a02140ac819b08f2073a0cdc003021206ac31680850272143c30580230fe63754396819d003a0afc0ff824903360be417882f51a3104e609c8a26835702144e2862d021105666068a0e8213056415f8109010a06ac0e887c5138907462b38a8e82b304243058159010a06ac72c88dd1b9a07420fac3f10f6d074624481cf97d6280a0d5c0850212182c72c81aa835f16cc32041ab91ba2ffc23f8a0e82f7343c65741318262113c226836f1b09056604289c50506042209acadd1bcd04c62f38dd515a1042604280030212286c800844b04890216042862f1da204c40018e4282633b4409a80859da2021401a800307e615546e69050810b3b44042895b0c6200d4098860d14bd04c62b78130826b18ac09840359da200d208fc2ef131224fa01ac035000618b45048485026100d6001856f006a286a042c00302b100d624981308047000c01a860f026a02140118139009a0722011c023010a047c09a4085806a008c09a817b010a094c0c1cd3b10c5021601a8183010906762b18ad109f1060e0bd80351156094a0bdc00306a200d209ac0350c1e2714001824b07e500d601a817b0306008c09a862d1d9e27144808a93113604640e28c71145a3d0c50c814d108a280c2cd8029085a12ec06d80e119661b4c3418e86826b00d401181350c5a283c0ce88630441067601181350c5a283c0bd80351a76088209ac183033a008a01ac58102f6060c011819d0c5a240442b81ab15260a8c35b8a2d006a013654981190a6e2b541ba804d026a07fc2a1845a835705ec5498183004605ec31688571202160415186b7145a06ac01ac7fd099601942cd850f081a06bc70f8aab006a2c842a98828835f2ccc3ff8da90a6506ae0c1802302f618b4507853706e208820cec62d1389060e125817a82fb27d4265885682f7000c01181598c5a289a09fcb770c4902060f980810451008e09f8023033a21c45ff8022828f15cc5478dbb1b9d04fe2498022827322a4184894a823b10741f5402380462a4c09c4023823a008c5164139804604c60018a26823b008c08ac5b50c61037e12c8bcc8047008c001862b05062892011c00300460a0c50d40b18b362cfc78040238046181c72c40238162000c01184b914260eac5194023800615bc08a8ddb0162181c06f86150aa6112c01188fb0d8622a208ac5b5073d04260018a1b01bf000c23f8a0881630a0c001856f200102ae2fa889280cf0424102820f15b100f6033803d15e501361b68375155d008e2f985f512bd000e66d800303ea1ddc011403589963e02011c1f50006254408e80230c5e008c05580df006a000c0fa8521145a15dc2cb80b10f2e280c09c87fd0262131c02682cf022904e60fa8035000602ac06f8521004602c43cb8a03145a07142f880791ade064c06d81390976286444d847d119a345c2fe842b0a161d8c6ae85df08120b2c4d54139940602c451685970272059c50c842d027e0b3c0a38f15089104fe23e829481bf00d400180230a42037c317871e823b00d42908003023a1c7a06fc0230c5e07d401a800310ae39a42908a2d0aee165c06f8a030992089a06fc0ab000600d406f81eb027e1ff42658812827f20c41e9411d8c5e008a058c91b0a420a8c35b871f0161045609883791769037e01a800303ea22ba011c023000600d40fa855d115d01be2f88ff88047000c0fa802312a1010e3728ca48047008c01a800311ba056405581f500de010c68b80df057a04546048c670d460474466860d1d1e34b41798289066e) (ReplayFast.packedGroup 6 0x81e19a820704122b3219acacb04262d62198c4311fd90cbe7738884802700640099011197d058e0b1851d0622202435f858681670cc4059432d8006302a195c62d1cb5092e12590408653000c4b640e78026039a179c4cb05e50bc625e82f08627000c5a741a58006276205fc0bf03490c3625d8eb28617000c73b430980063af2183c27d13190c163bd807480af000c02b42f9805e213217ac5991e210bce2d083dc85e3164c78f42ef902a1c7a176ccd10e090bae2c986fe85a7000c2524297914e000c650899a85130a5c14442d1980e25d20f8c2c701ee07c422842999b1a09b209bc13711d50a1e28584f0849701ac61d42419e9637620e6c1d904d1070e00a86ce8353000c80140b38b421b02035c06b016606a431781c31bc60ef4143824120ca10e40e6406b8c56311c0d4862f038602cc6f182d100d6092c3c9906507da171c2e5841d03e60a6411281f4853307e40fa424b8c5e378c05982d100d618ac0d48c47076a07d4355800917e6001c51a85e9049501ae046808b00d60fba125c62f04960a643d181b118c5092e2b685c11b8207e41258c6285a3311c05981a90c5e070c1698fb4853f03dc0e840b3988e02ca0dbcffb03a102ce0ff81a90c5e378c059836b08660dc43a881b706e62e440e1800b203a0b4c7168e79039902ce3be82d10c5e378c1759065016600bc1f58ea50b8e10740fc8a5a81670b442b682eb05a206a431781c305da0fac3c980b3053d0bb6175862f1bc60b440d481b7028e10542e0837f003a10fc3ee8d8302f50bae168800b03520ee40dc82d30d56001c5f98a35057a0bac14c8c6285d706c414c8348836f00640db42d38c5e06a416986aa85c3311c0fa42d39bc60ef41da83b917e60b4c21c84e5077a0ee45f98b9114da18346b042d39f7e2e4419142878c5e378c1de828717a6419412185c108b216a2168cc4703fd0b3e2b881f4850f0ef41d18fe31fa6162414381690b5616a420e874c826f04dc4d942c1900a40a20c3cc6d030d06a662381a9053a07fa0d4c269035218bc6f182cf00ee0b040b5906500e218ac11c8235003e10740518c9b19d60dac52842c1896e17ac7bc8df283530ed40d480610c560b0414e8b5303622d6c0fa42c185820ee403082cb84de09a403b8239003d0b060d483b9076a12b40308019000a0b145258e2d064e19545a98f8a83532e842f782cb0d5606a416042cb974238ec25a84b10bd610fc167807710aa3d5c165829700060ad2165c4b5096210fc5d082cf00ee0b2a167d06507d63a94144841c85830ed41dc82c102d22d4c36c82cb90aa0c7413442c18bde1aac15b83b915060c9c2598e0d0472178c2f3801f20c201dc16f826f171e2d1a15fc003134504ae09581d0856739f479842a980061f3a07cc22d01f22c5214fc1f304510a0631681d183a205c213ec60f04f7000c7d742618be2167c60f424d8bf6068201ac62d006908de7bb8c928467311c1a141df986a07720dec08d05021af20d2c501154505ee27784e6826700141628d2b00f504163b485068053031c01481430096002c082407580ea06940de82e1002a18ac0ef40758f0a01d412781a500b20e843ec81bd05661e1403a824f034a01641d9817b026506960d28075049e1e1411981c3101508ce40581bd034a0e840b0c3bd0c3e0ce40b085a317a61624266822b18f632b47b741bd800606f2099c22d01f3169430d861f062615fc33885d30dca359203ac1a501f201d40ef40f981f2130403a80031a52002c3a340f980ea381c3c2800303be005425287711ca204cc31880f9003a006c42f407580ea381a0e1c55b00b101d6405862b0f0a15bc0d281c30c561e140d2856f00f2048c23e8cb51ba219d4657808504f602745b0801d1d5601d464241c382ce32d477b41bd90d626520d2cddd104227b20bdc339074105d62a4854d080a394a0b0c5ff0c3e0ce431286dd0cd63dbc1cd8ca28247374454981231ade3bdc06481a500ba19d4639885302c23b2c659853506da337400f823902e9058633a827b02463bdc02e8d6f0192214c63981bd152606940b38161049a3eb45a28439095e33745188eab001605ec0018126837b048c6b78ef7019201742f185e10dd2374433a88530a6a09ec309836d037a05840e183b51c7230d46978260838728c457184b0837b2a4c6e881231dee01746b780c90bc21ba429a836d003e08e433a885319ba31cc0d28175868a05d404e800b02a205ea0d2c1a50a221ba47c88811003d06961b6837a8247048c54981a50c61048e0918f9100f214143808db1046e071a0d2c1231526401465a4123834a06f40e182a91a0a08cc03c819507d6374433a829f16c232d41da812304fa058c6224233952606940a081c300f20aa41f58ab517de03846e88d05188a08cc56981bd0cea2d841fe8371038a0afc67d42a9834a0aa416582c10ae232d2160c1a5038a0b3c54782c110a50b3e7d185cb1b410b060d2807905810b2e03c85751b322a3c42982c1995e03843d642a9834a07145498da118e62832152c36d1951069654981a5001632d20d2c1a50c5a05c20d2ca930c622a4c4aa82a50552374c0d242a5946202fc15241a59526368415f8955034a0f3a15fc853055315d465a41a58e7206947f7867482f735bc77b80c900f21d5c3aa8b4502ce05ea152c42514610a6e4028323109e)))) (q (q (q (ReplayFast.packedGroup 6 0x8246c981211c420274316893d0fce022c107820300a63eac208801117b10036068803d041e080c00180d3013a04a431680cf0096000c1018141192e043c10780710ce6051467f80d1001a019c37e8ae709f60cac1c3810280e3012c623804b021e00f4101820f0ce6051400e8d89007e000c51482df05b232bc0628c9700e2003404e85bf0cba04a20a2cd8920d1044e57782131779043e101820f0546034e02582df0406000c64b800c81a3083c318804b007a033c16c81eb06060c043f780ef10ae03cc1018003192e1ddc10782b7138e33a42e8800d013a04a432e8e670b460d6c0ab82c0819f0b7c025c20303ae012c4a484891286033c23f8944819f075c4a4820f129e104410180031a6e325c00686fd15cd02964a1862d1d2100f606780d1064607ac18081d7018e0b743e48113021e034c00282030006012c4a4890b09ce236401e8c2b028a1a1c5c3404b8c5a07d201fc1eb007e0b8c102820b041e080c10a8aeb176609fc70a403f809600fc10b404b83d6075c101800300962bd405281f51fd618b44a2894909a62f2c27381730492325c6a78d7282e707047df40a5809607ac0018211014a012c57a81eb0606080c0018c971af231d47f5834314f62f1a052c04b15ea07ac18183010406000c5ba828d028a325c5c28c7516920d0c0bc8bc7127a29ec05281730c290a3602581eb0006084611982488097085c10781d7051a08440f582030006311c10a83430172025c02582de851b15844a7420f8c56083c146829183d60c0c1808b730fdd0a363158d38841f07ac0eb8303105d07ae0f5862d041d099e10181f4841f080c0fa8787057d07ae00181d703d6083c1338495055107ae00181eb04cf000c4cd420f96e624b20f5c4891329075e148837509e60bec101800306160a6c1ad8c7909720dec4ce81eb0aba18ac4d084110b2e12240eb832d133e180c1078d3718e2036c41d83330519083e4cb8267041d0dee17d837500060dea14dc37505f6000c101830b072626740f5855d0c562684244832d086631bc226883b06c20ccc14d439380060bec1bdc5671fd611fc4cb43758592080c31682968523080c184404380862c3a0f3c1e705210d6e001899905f6251c1818a1906b61f943168a1109122dcc4fc435b80060c044cc4359855e0f3217ac25504ba2e6a0e9c1d307910b062ff8e6e85371314621426b8be632aa133c5fd084d07c64ac883900ca239a0e1c939049506f60018904808719c402141a58bce10dc219843506b60f1c1ec801e83130694307818904b2122c16941a58006095c3078a2903a10626001825719f2000c12b860f03a231c4169848104a5041602f80610126025459e40cb8202338469b81a7020a3f141b781890a22062c065839683173e44253801e831334dc00184310312062c2838659184d062e0c48003020a3f14670862f034e34dc2188f5312c2031c36b887306de3f140808003086211a47688d8707b619cc5c881f0831304140018fc519c20624317836f034e34dc0808431099a138427f8fdf0316118c2878ed107b62594339801e831700543368eeb031606945c485d114f606f433b8c990dba17fc3148375136906f655983931561062e00a805b19da35fc5c48a7b020504160808041128234dc6708431031636041ef81bd0376315c08241bd831601840208805020225040d38d3719c2000c3048517152a0e544b287a10a9e0b1a0c5c003020201044a08d370386099c2708fdf034e201402d8d7f0536137c03880a3031614640e8418b8c12069c69b843112ca24640c58e3918a206f2133c04119c20f9469b84310a0e335461341c380820fac27f804102022504670800312c2389c0e1805f0122024c23a83408387010421882c10c120a62020c101000634dc0e880f706f61eac0d4826b05a6130c0be859d0da619ec205836507ae0ebc69b81d101ee040430481f501ca03d40208431038600cc7bd906519d6195c68886931c720b4413341c39a6e074407b826b000604040e182f51f7a17a42af41c385a606a420584c30f560dec00a867d03861b4c513867b06ca0f5a17ac609000610c4120844c84d734dc0e880f703521eac001810106f603d46708ff706c22ce41a98ce70c5e015c13d84bd0b321b4c33d82f5038618247de8e10834b070448f83590caa2414135418d869a37620bec14b034a261a020c10119da07441cd8003020233b40c68cf503a203dc6708dd9069a0d4c6c0836106f605440208553139a119c1208fbd002a28ac513817d0d110e6e6bb8d3c820331c408081d08317000c21886090f1623b4163410199c231c469b8003086218147f6834d01d231dc0c5810b0c5a365c08083571b1a37441418240831731c4001843100ba364c69b80fb01d2062c1bf860519c211c41a68299003d0e5628f870886ff31c40e8437b9cd2095c42843758b4a279426789b686db0a740fa435b803a147c1ad434780be0d1a1adc23b068d0d5e00f8b911ef10d462188f488697018440743478b0e403c2c54101803e365c08043458b5a016219fc5451dd6048c4c0433d8c1240b203dc26900f501460288c9d08a9004e0098f4c85230a441ca40ab8be202aa189c00b06250cee2908647038a046463780f10f2e0f940c8800f01ae27ba19ac4fd036a065c22a80630bed008e04a8693004508263f683011341) (ReplayFast.packedGroup 6 0x46406b833b05f100a60d18b571081003e00782c902e200a43cb82588053003c04c8309059205c46cd81c500523bdc0df807902be059c0238413077e38e46fc4047837627ba014c2c9000605c400783090c5e111413d8a271b36093c0e2800d09e605dc0d48369008e27bc26680490052137c1bc8e390aae103416a80ad0dba31ec4d1404994f200a2023c62f1ea6026400783090592289c0d483690c5e09ec00181710812078c22281c50f3e366c0668049008e108c1598693003e0de41c283f50aae3a5c41e8274819b366c0e28153024e03b4066843d070e13fc4394099944e0b2407081710226026412c40e18b2e03ca04cc0031346000c53d8989138e0b242ff8a270be20d9c317827b013228ac0108b1f0d963cd408740218976131c02b81610351003e0108181059205c451382c90612272c00180e1001d03ce317827a801f07143cf8d9b032e06440a6815302be35e40248047004e003c0b183110f620a5462f8e0901e50386078825901c2015c430802881c303c412c80db0be204e2010c2c902e2366c0e28003144e17c40f0862f14f60d0c10d811304b2059406d80ed01c204ac0108057027312ec360868106ce0c32095c2c902e2044c12c802988f2094a010c2590c5e086c51384d919ce141c1d78f67081200840d48139098e0da466240218872339c26c812b144e0f441dc841b07be3ffc00f8367005218246c68b3515fa06cc0108bae82cb07141398e810322294c0a6815302ca04a40138d4d07c1044e72f81128313307c2bc8ee0830318bc10d417d84ca002c0be40ad97ba02b45c54179801a228c2b7816e82e718ac0b7c31304a5055e09b81ed0a46097c48b414b929220e449f8f2312dd03f600e8017033900563dd8015091e00d200ac14b04ae183c07e814b0312095c00a860f03a2035e6378119038a191c6cd87970bce360401786c50322162c73285070486035a0a7c1032021052e30784d7029505262a982ee8243288c0e84109801a2a7202bc0570ade0422089c0f11d0103be15b80ee821f168c7c2410d891200d202bc0570016042600688a48207147c00c82430586025c7db897681e7071439882ff08763ba2077cd6b03a1038e00588ae81a709f442140d18302089a067c6a7018b10b413c40b98b4a1a9c36f88df135102de01e8b6700a502963bf844c812f0b0c5e2408587f63302038c00d0651019e0d1890480a73b440fa40519da207fa025cdfd0cfd00fe0358e230d5500f601e8d991a5e15cc167403d839215cc2b8800d115d00d600688a1001615bc12c4011958205243f7400d83d60c0c025803f041e003414580030022080c0ec823319fa00d47c282690079012e008800d0406000c0ed403f80060034008820303b208cc67e820f03d60c04049808d051607f401f8209127a17fc16c82bb009619043f4805303aa0d847288b95013233bc3f5404b8a860eb47c28eb90fd606ac3f4403f80220b641078003001a004431680a1011a10940fe8093040608cc6c48201007e040c2a183ad021100fe001800d00222dcc10181d9046633f44be8489065500f65168a7b138e24045ea8a2a806b00440068203000608da008c20303ea00440f5830103ae1f24006800304061c94107894f006a25240ec8519050630dc4a585530a7e11fc2088587128a25347938ce0806b18b4133401183ae07ac18189510c5a0142006c00d000608cc00681eb0606075c101800312a200443168051123e2e5c80f804e8023075c0f5820f129e0c0c4a8800d000618b44a484110382247c2128ae6801b083c0f583030602075c101803d006a1f244a8800d05ee0044316805101e21ae2006c20303d6075c01a820f06021f2401e800d029e00fc04280b70d9a066a01fc1eb0606075c01a8951001a00fc10185670d9a252c04b826f10e900d601e8203041e012c03380351c060042033c00d00ce053c632803c80cf012c01e8203041e0bdc008806701de18b435c4067807a080c17b801100ce012e101803f041e15dc0f5830304060c043f7803d009608346a9404b807a003410782030022053c151810d01de03cc126403d807a07ac181804b10ae080c0fa820f145a0a4450184c90be617fc18087ef001a000c0a68151206603cc07186cd009e2834736808b0172141c13784cd09b22404022816f0b3632647108a7a8097083c0068203007e075c0258071029a054407a804f0ace022c5b9894f0aa618b44a586031292104423f894519c210c40d783610a7a3c4c0c6883d06ed01c602582030c5a014400680a513f61d4c301814d02a203cc23f804f00e227da052c04b040618b40288603001a12243b0814d02a203cc23c804f140e01c60d78387028901460eb8e56809700f40f58f21009623f40f5830100961bc4790862d0fce11fc3f186051a6e10c410f850f0bd9012e0f58301007a1ed402884c50095014601f8553007a083c10181eb06021fa403880030412165c2f88f210c5a01443f3801108220a3c62387d31aad01c60f583010fc21224025c62d0fcd00f600681eb007a012c79088070022019e0f58f21100e18b4101820f000608240f583010fce1bf42088ae68097003401e81d7029a03c407780a4807b083c0f583030602080c3f781f501de05243668272802300340f5820705ce0b94089400d81a2012c01e8203041e07ac1808003001a)) (q (ReplayFast.packedGroup 6 0x296a05fc01b06e600ac2a98161034e30947b1819d0c2238ac002800b03f202fc2f185e70a8e17143fa401b8c22058400580d903f207ec0fb8ad101d2179430489db00360d3c1b58f63033a005412382b5017f084c1a180bf18de09d46148125025d02fe549817d017e026408d812d882e071a08dc50b034a06bc071831b02c503a60b080d903ee07ec0fc86111526154c0ae810118e21b1413a8c29044a0df400f83df0832107408d80e91ec601640c78213025908962e08d8282bb058406c81f70c22154c61289db0b820d4c2a340d98aa603642f185e708621ac206cc611152605842a9829307ee0d346128c4d0d9231c420c8c29044a35f41508dbf202e413428d8d470236057406c42938aa617042a542918a16044401984f10da201ac33c82f0851f06740198286851b2c84095428b819a113a12dc3f5007106be25c84bd035d095610286ed0432026400c8f4e84a31b2c6338b4b049b0ebc7b14249819a026211cc49909d9015e2598056846712d402b4219896e015a102c3bd00ad080e1e1805682d305a402b4201878a015a0e9c3b900ad073626d80568393136402b416b82d6015a0b3c16700ad06fe21f8056837b110402b41358872015a059c5f5016502262f8808881fb03f409a418787ea074a00bc017030d068e66582b281fb002407e419f8c123f1a0c0cd4b0e7d05de1d884d505d9053e63781d0802b18bc00a40df90c6074205ec5f503e22ab205ccf6b1ae2359201dc2c903ea0a742b68c54806700cc09584cb035200cc09584cb037d00ce0e880bd033a02e40bb80df0466186c396817d0a16060402b803308663a8c6a78d5f1efa404431f83df075e1d9c0cf8e0d099a18bc01d827a817b02e40bb82cd034502e60bb80b91996053c0e840b9846618bc0bb80b900160adc00181d1017a144c07b8577043102e60bb80b9115605f205cc27b02ee155c0ce850b025612fc02b803301be186c00187671f32357c1b083730a4a2e4434a80b881bf05dc11981bd01be18240bb823319c210c40d38d370492103c0198ce7078a145c4b289210721037e0bb823319c20dc41248d6900664152036c06d01be2cac1288b3081bf0bd406f41bf801602da0dec9410347015c0c0c4bf025505de01a84c90255058600680ec82772f5c5bc849f17b504ce2cf8162824f1a240ce40e385620abc0b0406d97362c9412a8ba480d706fc0f681c88003040c030807707c6007c00080c90265018e81c82e0805300a4028c00d01c500a60148ccf03e900a6623836d047a067418e822b0c5e01ac093805102fa0934285806300ae00a410081a903fe0d946c78e630e06168c1d785530b9a41946f8402980c6015c093806b063a00a4036819280c718bc115823d033a01ac093805102fa04ec18e802900c504ee24c8205035207fc3c1406389320814028817d033a064c03181a30351049e035862f047a0c74142800b00060d240e081b11b6604ec02b812702ed04ee25a8a570965049e0ce849909a20f2c5fd80b7801a049a035c62f047a0cdc09d800b0006073448f817703a2418402780ed00be02dc0be822b047a0674035805709a208e42ae84890302189c36e86990d4a371c5458361075e32444bc41818bfe1d9c1c6818082ef00340bb413b814a01ce169848904b101b611e8051063208e418e828500be18bc1ae8be900da01cc00a906306ae37dc1bc81b10f460ffc201813a8347142c2c883b105d60d941c04029834606f4014403d807a2d9402840298c5e3e8c1018c2f207600a2101c203050a09a2101c1d11f460a4c411417386da09ba052c0531b3200540ce817d0b221eac03581ff04061b443548173014a20dc1258187803a061a052c1ff014a33820b9c0530f5606740be8591002a07fc03582030da21aa46cc84e70d5620dc03b80a507ce172c6028019003a0b2a052c06b04060d8405a86890aa61574052829d01d9029628585910b9a18f41344015802a216c0e8401582020674029817d0b221eac0018015023e06a40cd81d703b205cc2618600802b0404029817d0376075c0b9819d06ca096c02b843302ce0292007c015001d052e00a814a82af00540ab40e3802a038a13fc015062909f600a8c3883e300540f84011802a004213ac0150fdd099e00a833e826f005409b4265802a0afa08fc015023d097e00a898883c300540f04257802a280a088c0150221093600a867c849300543364045802a011211bc015071d08ce00a85c88437005410d4227802a1b8a054c0150151087e00a86b6842f00544b34215802a4052109c01514f5084600a8e44841f00543d7420d802a197a105c0151d9d082600a8e3e840f00546344205802a14b2101c0151bfd080600a8d1283ff005473441fd802a15120f5c0150ee5078e00a877683b7005454041d9802a271a0ebc0151441075600a8a2c8393005448641bf802a25620ddc01513e906ce00a8a4e835f005452141ab802a21ea0d2c01512a1067600a8a2a833700544d14181802a26b20bbc01511a5059600a892a82c700544804161802a26420a6c01511d504e600a89b68257005442b4127802a22e208cc0151119044e00a889481db005445740e1802a226206bc73900ad03362198056802b000c00a40ad886610d42f38347034900067628000813312c402b40499c1a015a023cc7101e214840e28e5f0c8e) (ReplayFast.packedGroup 6 0x1740308091068211bc3168cc280972e1c14b403f9a6e03940018a23058e024c025403d859209ea014c11f002a082a013c27b0b3206a200fc059003a00a4288803f0006009c00f8257097617cc58e80af03aa066c2cd85ff0d961b04633868104e2075c03a80ed0016069417e8275038a1e7c01e81bb06c6103418688c11b6901d6001819b05f6311c0d2403d8ad2214a014c027003e095c25d85f3002a00f402c86d10c661b2c604819d007e000c00e807503aa066c2d285ff1aca0cdc287860900520c8462e81751da2154c10f85b880530074001819b056e069417d802880eb0754122816e80b30054077820a807f2a4c00e40299da203b200fc01d002a2a4c31880df003a34ec0e8401d815e00540be802900ea025c00e802701de082c00f803f05a6167c07d85f10d821a540ad84d101f61e9c0aa8b1708a900fe07d817d0416167c2f881ed00d62524268840b0669007e00a80ef0416009c0148075012e0164057817d0b3e095c00f809f018e13c40f6803f01a1031e2cf85f100fd027e12b807502fa0da40dd407f8da61a3c04f401d802a00a402c8075004e2c7400e807f0bca0af45c886310a2e39747b185a71e5e0d54686407f815e05f42cf801501de082c2f8802900ea025c01386d30d1e016458e801d152208243188f63075e30040bc401f8052075a00ec019003a007a03ac07f0052009c0678209018e095c21680750c62005458e8059015e05f42cf85f10a2e39747b185a70302090c1d783bb058a0b6c1058c1e819f033c03fc029018e095c03f8075002a02bc0be859f1f9e0d9c10580d11882157413e40cf802a00a402c80cf1bd22c745c88517072e0602067c0290c6200542d38058818f00a43188015163a016472e8243062d02ee00680e0812f01d400a8059035e0c1404b401f8a3e007a014c0ef0051011e02381d0803f007c1218cb70b16100401c403d802a00f4113409782ce03340858167019e025c7ac8ed8815f00540b1409f8a12174c138407f80160b4c00a800b108a01d412c8163002a0164318820b152605f4013859f04a1009e0b38026807f002c0d24027963a02bc04f803f012e033c01385eb037a0c8c193801f050a211a013c0cf012e005402b82190a0608140c9819113a2009c00f80c70f3e04f413a403f802a00fc2f385e90bc229b201fc0af013e18bc03f803f043217ac19183271ed2005462e81c9093901fe057809f002a035402b88250a06064c4e880d7064e02ec5c8808d03a601fa06bce3318c2074c32a8b8881ab02bc04f80150bd606fc1938a35079208fc14a8c61038e05f40c98fb30a69027e00a809f039a015c01f85eb04060ff42008d61198e28d2057c01500b203540578203007e0864203864e81ab3cbc19383250bd218da057c01500b2033c04b80d5032606444e88bbf1722007c19380d7018e1e7c1108275015e04f206ac82303a1033e0df82010431031631781d4818309e40cd40318ece1a6c2178178802b005405f8031056e00a2018c0bf002a0b64014c00f0349005606080bf02fa00c40ce801502ce18c40148345064a37ac191822b046a17ac2f285e90432015c1d789dd099a2a2c354819b1a1a1b842ff8d44806300540b3823d064a00a431840158062045400a823d064a00a40ea4015818200c405f817d033a03140148e21002a033c1d881ba819f38840d28325045637ac2858a8b0336033c01a40c5822a0752018c63102aa00c40dd8031035e00a405f817d1f9a067428580d50d161a3435482eb045633f419081a5002a0af412b80c5033503561d88d1b09423b5c0ed810113f503060188630817f311c02940bb864e0c940d882aa810b3b44184403d84ce00f447b403f82ce08ca018c0790c5600a41448b1d0e260d1401880e71f9e3884622815f083900c631580290e260d1458e803100f20a24042803f0d56092c1628e010012311431c8ef6810b2c7403c8289024604746ef809f02be065477b88231fc100c631580290e263a24052402f8456043c7c3402b8132086406a8f4e80370dac20f40078c56072a002c005003600bc003800906e600ac01881a7184a0a0430885531f3614642f18153010a151a017c61101760dbc0178563003240fa05dc17d0aae001438f800b04f500be140801b8036001470584250176264c38f85530451006e0e8855307ee0fec2a580051326184438f841f03ee4042002c01b000600bc0028373005600c406080bf013e105c0948c7d002102fe3178161005e00ac1b98553017d03060d3802e817f0304114402f800600bc05f80e90c1205840058a931c2103a630484310c2203a41b7850f112103a62a9822506f902fe317802f1b6630c40b08c251e82006c05a8409017e0366549817c817f002c1b085211e9a1b6c5ca8f63013208dc0ce85f102e60a42017c003003600cc0b0800b06c20dc41ef8415083205f43d58f63033a1644285802f184a3d040bd809903fe13c436086d30d961a3c05f80a502f210bc0ab81a4817f1d9c0a580e30d5e10bc13f81da805f0dac0b08611005e07dc090402f8c120dac0b086110aa600bc2e0904c805f18442a980191446379200dc161003600241b980fb1c5602fc01781fb0526069c61240bf8372096c41f81671de100be0b0801b1c5600bc07d86110aa63d8c0d38c2501b207e405f8059025a065a06cc54b0b8a))) (q (q (ReplayFast.packedGroup 6 0x17fc169816303ea001412c82af022217d4019801b085a1344015819d005a167c738817c805b10b403f8c1a805716540c4401b83c6004c157802700060b2408885f5006604d400d819d0b2a1b0433182d703da05f40a381c302d6086200dc1e3059204440198205043205ac0a3817d03da04cc00d402783aa000c0b180130336008e2cd85f50592044401986c10cc6001415782fb042203b416b81ed1da205f200dc5f50d82198c16b82af0335005e2ed82ad0bae02e2009c0510349001e143819c800b10c46918007002e013c013800b005605f400985570006001409c8137029a167c011803f00360a3a011c007000a000c027817d0026155c09c8017029a167c013800b026e00ac016819d0a16008c278402d88623dc44028027002e004c3088a95172220fa002c0270016005c0278007002618240be85570c22154c00184310082067454a80051a6e20147b880db17220ae441f85a3005a085c2ff866106722df2002c0270016013c00b8007002605f42ab8553007e020400d83070366034c0b281ab101a019400283a71651006e0098553003501060208007002e058a020c00706fe001c019804f02fa142c2c88017004e002c01584f103da069201fc00318e20cf40294027800e004c001804f029206740be855d01c2005c08c84311a6e113406d836106b206dc0894017800e013c0098611002e010440281d1028a07d200bc0070026182430885530862002c0b880171a6e1134808851903ee191403086bb130a088c1c4829d0b65005e003804f0081004e02c8007009e004c7f2807b18e2005c10d81ff006605f462081a503da058a00bc007019618c2009c4311a46016401f80270026001c63881ff009e05f4019801700ba310200bc00700b200fc63881ff0066013c0be80170812009c0098f17033a33841b58bef1446001c027817d020601d2013c059000e00fc63881ff009e05f401980411b3234dc6708c6d06c201840934013800e31c40ff804f02fa00cc068801300d60d94344819d0ada006e2d38d8300a5004e027800718e205f4670836b06c2004c0998007009e10c47b8820d010601c200bc059002e001c027817d0862009c00d803303fe022403d8ce106c20f7c344819d020a145c636858b0c123632044c01b004e005c00381ff0066013c0be8ce106c20f7c3448f63033901ee0038170804f001c027804102fa006c0d48365004d006e003801a804f17c40d4828d02c5005e027802700b2001c0b88ce106c231c40198d3702fa005c6cc8c6d00c206740ff868880c3366411d8def04da0f8c2c54017804e0164027800702e2338400984311ee231c400b8bef00c201ec041cb911cf101ee027800702e231c4670836102fa01d60998071800e00cc027817d00561a240ce8c41107e0342030c027009e0164003817118e200cc670836102fa00ac344819d17de31b421885f10436310406986091b4a36340874059800e06da013c00703a233840038c7100660164027817d06c2009c0058041188e15dc30480450d120674030876e80bb013c00380410429009e1b0800718e200cc027817d086207fc02086891b520674304806108d601740e48d3716723d8c0134061809e2c2202ec21503fe00cc0be8c41042a07fc019817d0be201ac0448db50d2a07c45b5816280b3013c218803f1a6e33840c68bf907322c440a18c1280a73fdc027cd37000e074407b8052804f06a413d840d004e07fc019841f017a36d4095806502c5012e064816d0de6359a01fc00703a100b6015817d01a60c1c53281388057078400e8110804700cc00dcc7102e1001e69b800700b215bc03840078c5a18ac00380e501ea10c463782830c0a000c2b78673003621cc6098117004633840158cc3172a360414c402b8d260164302843119d20b4449080170341006e003856f0ce6039407a843118de18141c3801b08de00ac5af892119c100ae2188605003611bc14180070ade19cc1c38d85071203d46378d8d0056330c6708d8104d900ae045809d00f609ba00dc28300b2001c2b78673070e361407280f50d2610c43028003028211947f58c2d1b1a2e4413483430dfa042402540078ade01847f5862d001a016414180e501ea10c463786050006154c670862b000e0d8445681f30286013c37a819f08de021c046808b011e247c1be8d8503be248426682391b1a2a7412a8075112e073c39982e8800f154c316800d00b20a0c07a843118de18140018ce10c560d84456800708de11ac08b814106a20e2429e8539189200fc6c682c30b0e0d0c3ce8a9d1f62012409d832f170e134405a821d00e9001e02c843118de33842a9862d01ca03d43028003000e304c08b802315ee08e400d86ad01060f8c01682c30055008e05081dd0045006e2188c130282045c266800d00b231bc31588ad19c20d84316828301ca03d4302800315ee08e434986ad00ba248400d834f0186330c051831f173201d455d839900d901761b082411e960b1c01582551b1a061c02e8075910e21f46b6888880bb073c02e4007899a0a0c0068059086231bc31588ad0ca618b467080ab0b0203d4001846508060d34624815115ee2e440da8c2f000e322c66f8a9d052e104427e8bd9166e2ec412e865080c318ac151405d95760ea4810405999c2000c3028b731a6e0cc41c4833d086203ac07f907120e6) (ReplayFast.packedGroup 6 0x3e0098001000e000c00485111baa078c07e81d1026200640c54009800e0004455819d0006001c007862f00220004002817903aa06ec0bb80cd001203f400a844e80130004007862f03aa00140bc819d037605dc066814e8007014400180130375000e000800502f2006c0b180170256000c26180088007082c0b18017025616840d285f5000200140bc801f03b2000c0128008802f07542d081a5000e132c0ac82310cf2079c076840d05e60d844004013800e22ac0004009800e00040e8818305a5001e004817d000206ec2ce80070022004c0138017019a0d7a00dc47f0c5e075a009c001000e003c3cb81d0800f05f400481bb0b3a000400281790be2001c00e81d90152004c0eb84c30c020992009c01b000f058c0be8009037616742f8803302560114009800b01da098c0ea8365000d004e0b18045034a05f40f68001025600cc00481bb0b3a17c4533822b004605f400481bb0b3a17c401986cb18ce000400281790bd6033443384d5004e240c251400f801e0002004c0010012003e002863a8013003c00080050012004401080130052092461e8016805318bc0078009002205f401e8597004d0086007800900220004002802117fa005e00b81d8804f05f42f88001000a05e40958b6903b100864028000801301440008009000a20140b1802100be016c0438093012a2d54153838b00d900860be816300020744402800f008a00cc00290110006094c3b381a50042026c28f838b002e0764121858b075e081421784d504c100860f6859f0002011401985f100460674000800504a6011401980cd09aa0082007c00f00021c640d2401b8002011c0be400f801e00740ec8001000a05e412f81d7004e058c018817d056217f400d8042804f075c00e81d9000200140bc80790006084c02181d1061208ac0788273053a36aa012c60103350026009800100120744078801d0006084c002876702fa0b2412f80e3001e094c0ec82d3194a010c36e866b00de3c740d4815500361d7c0b1401b8be2167c1168b0d00760672004c00100a205f41c1801703b200240b1859f034a006c0f681ff006617c43608663004a0b5c06d828a804b05f42f8805103fe00cc0008383002e076400481630b3e000c0d286c10bb6177406040238be21b04331844f089a036c1b0802b05ad006e000800500a2094c26a842f0706005c0ec800902c607fc0018767006605f4095819b055e07b42cf85f10da21b041308ee10f4e062460d82310cc60ebc2d1819d0a120b5c2c6817f0cb5005e000800500a2094c001830f0426005c2c1812a802f000c187834304260004002805104a607fc3b3803302fa006c00b84cd009233a401b40178002000c10980050ece009400080cd03a2113c072801700a207fc00280030ece00cc0be85f100461e3c0d440238be208140ce859100433b8c079401b8002001412982d3194a1b74335806f034a06a478e8155000203342f88049043213341028c990b22067200ac0cd0029000669c81d50006008400980350002058c0cd8479004605e2000c0130006066c010812b040e17d40008033004e1884338801103b200bc7b74001833a0084019802704ae04ac2d2802d034a07fc01480311a72000400d847902f100b60ce85a5004204ac12b85f31a7200cc013800b01da00b400081630ac202c2016c5a5025600cc0ec8f8704c900a606e82c90be61b4c3418b1f0baa11241b081f5100200b40be40218006007c00982c904b2009c69c8013059200a407181d9042600e42fa82c903aa066c0b180f9033a008401f4039842634e40ec8013059200a42fa802703aa066c2ff80410376131c1358b1f0ce2168c2d28039161d0106091800f141900fe2ff86cb163e19a42d185a500723dba01dc2050a2e33bc2c585a3045604fa01ccf51033900c60018212800f07a439a824d000d009e50680c50b2e05f42c7819d041e166401381a5001602dc28886e9054a41a2013c597010a05f200ac04b0029005e0b68218802b086476f80568023311c000862f00e60026000862f0012005400881a5014a00ea008c29f18e9002603180018006005c3cc80270012070400a8017000208f402687c100ce24141628759035a041c6768010804f3f4400b4009802a005c7e8823d06420b0c1628eff0e8610041928105004e068c0b4800900ee0d2a004c07d001200e2013c23d06420b1419280310e85000611e81050b6217a4162858b004e0c947e880010063022c0348f5504022e42013c23d0b6217a42c5891f1fa2000623983bb0001005e001819d03aa169401f8005017e05f428581fd0be200540198767004e002c0d281ff0256056436586c10b9e3b843548c09075e133405c80170bd600c404c4027817e05f428585f1002a00cc02086d10d961a743548c09004e069438380ec807f00fc020c015188e07fa01fc00303aa02fc0be819d0a1607f42f880150066093c18786d10d961b04310869d0d5218cc60486630d0219242d28f6b0b9e08ac01381a502561c1c01a801701ba0b5c0f781e5005a0cdc192815504ee06145978199014e07ac11780550b7500b62f88b1f0baa2a7a013c00b056e02e42ff80ba8037007c013862f003500ae2ed84f08037000c0cd8013059200141088013055e009c16481110066058c00d81a90166198c16b81ed01b1006e01380130592)) (q (ReplayFast.packedGroup 1 0x62b780008013000c005800d114e0024002810c801305e423f800b000f003445380038c5a00060008007000627cc00180010012004c00780ad029d) (ReplayFast.packedGroup 0 0xc000817908fe001a001c00100060014004810d052d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28727 : (runProg 6 (evenMask 217) (s28727,get4 s28727 0) p28727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h63 h64 h82 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28727 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4865,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R (R Z5614 u32 32) u96 96),Z964,Z964⟩,(R u71 Z2019 71),(R u57 Z3034 57)⟩,⟨⟨Z297,Z5063,Z297,Z297⟩,⟨(R u71 Z1165 71),Z5800,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u44 Z2248 44),Z3710⟩,⟨⟨Z487,(R (R Z5245 u32 32) u96 96),Z487,Z487⟩,⟨(R u28 Z1402 28),Z6851,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2489,Z4094⟩,⟨⟨Z658,Z5401,Z658,Z658⟩,⟨(R Z1764 u100 100),(R Z7398 u82 82),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2743 u61 61),Z4556⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4914,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5636 u32 32) u96 96),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R Z2078 u100 100),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z5117 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1227,Z5850,Z1227,Z1227⟩,(R Z2316 u61 61),Z3783⟩,⟨⟨Z540,Z5299,Z540,Z540⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6950 u82 82),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2560,Z4260⟩,⟨⟨(R u71 Z736 71),(R (R Z5440 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z7513 u82 82),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R u62 Z2792 62),Z4658⟩⟩,⟨⟨⟨Z162,Z4969,Z162,Z162⟩,⟨Z1064,Z5735,Z1064,Z1064⟩,(R u121 Z2128 121),Z3445⟩,⟨⟨(R u71 Z370 71),Z5151,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),Z6731,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2360 62),Z3839⟩,⟨⟨Z573,(R (R Z5341 u32 32) u96 96),Z573,Z573⟩,⟨(R Z1600 u96 96),(R Z7068 u82 82),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u115 Z2647 115),Z4330⟩,⟨⟨Z791,(R (R Z5515 u32 32) u96 96),Z791,Z791⟩,⟨Z1909,Z7586,Z1909,Z1909⟩,(R u128 Z2912 128),(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5017,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1101,Z5765,Z1101,Z1101⟩,Z2230,Z3563⟩,⟨⟨Z467,Z5200,Z467,Z467⟩,⟨Z1341,(R Z6794 u82 82),Z1341,Z1341⟩,Z2434,Z3884⟩,⟨⟨Z629,Z5378,Z629,Z629⟩,⟨Z1712,Z7262,Z1712,Z1712⟩,(R u36 Z2685 36),(R (R Z4444 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),Z5575,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,Z7771,Z1954,Z1954⟩,(R u121 Z2955 121),(R (R Z4828 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4872,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z978 28),(R (R Z5619 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2030,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨(R u71 Z319 71),Z5069,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5814,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 (R u36 Z2253 36) 44),Z3735⟩,⟨⟨Z492,Z5264,Z492,Z492⟩,⟨(R u28 Z1409 28),Z6861,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2507,Z4116⟩,⟨⟨Z679,Z5412,Z679,Z679⟩,⟨(R u115 Z1808 115),Z7458,(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R (R Z2769 u118 118) u125 125),Z4574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4927,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z5647 u32 32) u96 96),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,Z2083,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z5121 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1233 u96 96),Z5869,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2321 u61 61),Z3806⟩,⟨⟨Z545,Z5308,Z545,Z545⟩,⟨(R Z1499 u125 125),(R Z6954 u82 82),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2585,Z4280⟩,⟨⟨(R u71 Z745 71),Z5469,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z7517 u82 82),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2854,Z4668⟩⟩,⟨⟨⟨Z184,(R (R Z4981 u32 32) u96 96),Z184,Z184⟩,⟨Z1073,Z5741,Z1073,Z1073⟩,Z2161,Z3458⟩,⟨⟨(R u65 Z418 65),Z5169,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z6749,Z1288,Z1288⟩,(R u62 Z2367 62),Z3868⟩,⟨⟨(R Z593 u92 92),(R (R Z5345 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7105,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u115 Z2661 115),Z4396⟩,⟨⟨Z802,Z5539,Z802,Z802⟩,⟨Z1920,Z7615,Z1920,Z1920⟩,(R u128 Z2922 128),(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨Z285,Z5034,Z285,Z285⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5771,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2235,Z3589⟩,⟨⟨Z473,(R (R Z5209 u32 32) u96 96),Z473,Z473⟩,⟨Z1358,(R Z6803 u82 82),Z1358,Z1358⟩,Z2449,Z3986⟩,⟨⟨Z641,Z5383,Z641,Z641⟩,⟨Z1729,Z7273,Z1729,Z1729⟩,(R u115 Z2696 115),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨Z877,(R (R Z5599 u32 32) u96 96),Z877,Z877⟩,⟨(R Z1973 u118 118),Z7785,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2962 121),(R (R Z4832 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4887,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z985 28),(R (R Z5625 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,(R u36 Z2047 36),(R u44 (R u28 Z3091 28) 44)⟩,⟨⟨(R u71 Z324 71),Z5081,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1195,Z5826,Z1195,Z1195⟩,(R u44 (R u36 Z2257 36) 44),Z3741⟩,⟨⟨Z522,Z5274,Z522,Z522⟩,⟨Z1461,Z6876,Z1461,Z1461⟩,(R u121 Z2538 121),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5429,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u36 Z1822 36),(R Z7492 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u62 Z2777 62),Z4584⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4945,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z5710,Z1049,Z1049⟩,(R u121 Z2112 121),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,⟨⟨(R u71 Z362 71),Z5138,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z6573,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2342 u110 110) u125 125),Z3826⟩,⟨⟨(R u28 Z554 28),Z5325,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1518 62),Z6985,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z4290⟩,⟨⟨(R u71 Z751 71),Z5486,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R Z7534 u82 82),Z1879,Z1879⟩,(R u115 Z2864 115),Z4710⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4985 u32 32) u96 96),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1077,Z5754,Z1077,Z1077⟩,(R (R Z2186 u108 108) u122 122),Z3489⟩,⟨⟨(R u65 Z427 65),Z5175,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1300 28),Z6756,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u63 Z2404 63),Z3876⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5350 u32 32) u96 96),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u65 Z1694 65),Z7199,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u115 Z2665 115),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R Z809 u96 96),Z5547,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1924,Z7657,Z1924,Z1924⟩,(R u57 Z2936 57),Z4803⟩⟩,⟨⟨⟨Z289,Z5043,Z289,Z289⟩,⟨(R u7 Z1132 7),Z5777,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2239 u108 108),Z3596⟩,⟨⟨Z479,(R (R Z5236 u32 32) u96 96),Z479,Z479⟩,⟨(R Z1389 u92 92),Z6813,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2453 u127 127),(R (R Z4000 u32 32) u96 96)⟩,⟨⟨Z649,Z5390,Z649,Z649⟩,⟨Z1755,(R Z7308 u82 82),Z1755,Z1755⟩,Z2703,(R (R Z4460 u32 32) u96 96)⟩,⟨⟨Z885,(R (R Z5604 u32 32) u96 96),Z885,Z885⟩,⟨(R u7 Z1981 7),Z7796,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2970 57) 62),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4904,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R (R Z5630 u32 32) u96 96),Z1002,Z1002⟩,Z2070,(R u62 Z3190 62)⟩,⟨⟨(R u71 Z328 71),Z5100,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1215,Z5839,Z1215,Z1215⟩,Z2295,Z3776⟩,⟨⟨Z529,Z5285,Z529,Z529⟩,⟨Z1484,Z6920,Z1484,Z1484⟩,(R u121 (R u115 Z2547 115) 121),Z4200⟩,⟨⟨(R u7 Z713 7),(R (R Z5435 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z7503 u82 82),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u62 Z2786 62),Z4614⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4950,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z5723,Z1054,Z1054⟩,(R u121 Z2121 121),Z3372⟩,⟨⟨(R u71 Z366 71),Z5146,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z6716,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 Z2351 62),Z3830⟩,⟨⟨(R u44 (R u28 Z562 28) 44),Z5334,(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R u63 Z1566 63),Z7038,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u115 Z2642 115),Z4306⟩,⟨⟨(R Z782 u32 32),(R (R Z5511 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1902,(R Z7558 u82 82),Z1902,Z1902⟩,(R Z2900 u64 64),Z4743⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5002,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5759,Z1082,Z1082⟩,(R u44 Z2196 44),Z3531⟩,⟨⟨Z436,Z5190,Z436,Z436⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z6780,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,Z2428,Z3880⟩,⟨⟨Z620,Z5371,Z620,Z620⟩,⟨(R u65 Z1701 65),Z7216,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2679,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),Z5566,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1948,Z7700,Z1948,Z1948⟩,(R u57 Z2945 57),Z4816⟩⟩,⟨⟨⟨Z293,Z5052,Z293,Z293⟩,⟨(R u7 Z1149 7),Z5790,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u44 (R u36 Z2244 36) 44),Z3675⟩,⟨⟨Z483,(R (R Z5240 u32 32) u96 96),Z483,Z483⟩,⟨Z1393,Z6836,Z1393,Z1393⟩,(R u44 Z2461 44),Z4060⟩,⟨⟨Z653,Z5395,Z653,Z653⟩,⟨(R Z1759 u100 100),Z7344,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2731,Z4516⟩,⟨⟨(R u115 Z950 115),(R (R Z5609 u32 32) u96 96),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u71 Z2012 71),Z7825,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3019 57) 63),Z4860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z5615 u32 32) u96 96),Z970,Z970⟩,(R u71 Z2021 71),(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨Z298,Z5065,Z298,Z298⟩,⟨(R u71 Z1167 71),Z5804,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u44 Z2249 44),Z3713⟩,⟨⟨Z488,Z5258,Z488,Z488⟩,⟨(R u28 Z1403 28),Z6854,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u128 Z2490 128),Z4096⟩,⟨⟨Z663,Z5404,Z663,Z663⟩,⟨Z1765,(R Z7408 u82 82),Z1765,Z1765⟩,(R Z2744 u61 61),Z4560⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4915,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z5639 u32 32) u96 96),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R Z2079 u100 100),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z333 71),(R (R Z5118 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u96 96),Z5857,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2318 u61 61),Z3801⟩,⟨⟨Z541,Z5300,Z541,Z541⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6951 u82 82),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2564,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z5441 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z7514 u82 82),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2825,Z4660⟩⟩,⟨⟨⟨Z178,Z4972,Z178,Z178⟩,⟨Z1067,Z5736,Z1067,Z1067⟩,Z2131,Z3446⟩,⟨⟨Z386,Z5154,Z386,Z386⟩,⟨(R u121 Z1279 121),Z6732,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2362 62),Z3854⟩,⟨⟨Z574,(R (R Z5342 u32 32) u96 96),Z574,Z574⟩,⟨(R (R Z1601 u96 96) u127 127),Z7073,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u115 Z2649 115),Z4334⟩,⟨⟨Z795,(R (R Z5517 u32 32) u96 96),Z795,Z795⟩,⟨Z1911,Z7597,Z1911,Z1911⟩,(R u128 Z2913 128),Z4774⟩⟩,⟨⟨⟨Z247,Z5019,Z247,Z247⟩,⟨Z1102,Z5766,Z1102,Z1102⟩,Z2232,Z3566⟩,⟨⟨Z469,Z5201,Z469,Z469⟩,⟨(R u28 Z1346 28),(R Z6795 u82 82),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2438,Z3885⟩,⟨⟨Z631,Z5379,Z631,Z631⟩,⟨(R u36 Z1723 36),Z7263,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u36 Z2686 36),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R Z859 u82 82),Z5582,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1957,Z7774,Z1957,Z1957⟩,(R u121 Z2956 121),(R (R Z4829 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z979 28),(R (R Z5621 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,(R u36 Z2041 36),(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u71 Z320 71),Z5070,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5819,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u44 Z2254 44),Z3737⟩,⟨⟨Z493,Z5265,Z493,Z493⟩,⟨(R u28 Z1410 28),Z6864,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u57 Z2512 57),Z4124⟩,⟨⟨Z683,Z5413,Z683,Z683⟩,⟨(R Z1813 u100 100),Z7463,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2770 u118 118) u125 125),Z4576⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4935,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5648 u32 32) u96 96),Z1023,Z1023⟩,(R u57 Z2086 57),(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u7 Z338 7),(R (R Z5123 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1234 u96 96),Z6057,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2334,Z3808⟩,⟨⟨Z546,Z5310,Z546,Z546⟩,⟨(R u62 Z1507 62),Z6975,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2586,Z4284⟩,⟨⟨(R u71 Z746 71),Z5470,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1837 36),(R Z7519 u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2855,Z4678⟩⟩,⟨⟨⟨Z188,(R (R Z4982 u32 32) u96 96),Z188,Z188⟩,⟨Z1074,Z5747,Z1074,Z1074⟩,Z2171,Z3469⟩,⟨⟨(R u65 Z421 65),Z5170,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1290 28),Z6751,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u62 Z2368 62),Z3873⟩,⟨⟨(R Z594 u108 108),(R (R Z5346 u32 32) u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1605 u127 127),Z7149,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u115 Z2662 115),Z4408⟩,⟨⟨(R Z805 u96 96),Z5542,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1921,Z7630,Z1921,Z1921⟩,(R u128 Z2924 128),Z4790⟩⟩,⟨⟨⟨Z286,Z5036,Z286,Z286⟩,⟨(R (R Z1126 u94 94) u118 118),Z5772,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R Z2236 u108 108),Z3591⟩,⟨⟨Z476,Z5220,Z476,Z476⟩,⟨Z1378,(R Z6804 u82 82),Z1378,Z1378⟩,(R Z2450 u127 127),Z3992⟩,⟨⟨Z644,Z5384,Z644,Z644⟩,⟨Z1743,Z7275,Z1743,Z1743⟩,(R u115 Z2697 115),(R (R Z4455 u32 32) u96 96)⟩,⟨⟨Z879,(R (R Z5600 u32 32) u96 96),Z879,Z879⟩,⟨(R (R Z1974 u110 110) u118 118),Z7788,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2963 121),(R (R Z4834 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4892,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z987 28),(R (R Z5626 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2058,(R u128 Z3102 128)⟩,⟨⟨(R u71 Z325 71),Z5082,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u32 32),Z5832,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u44 (R u36 Z2259 36) 44),Z3759⟩,⟨⟨Z523,Z5275,Z523,Z523⟩,⟨(R Z1469 u61 61),(R Z6887 u82 82),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u121 Z2541 121),Z4150⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5432 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z7496 u82 82),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u62 Z2780 62),Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4946,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,Z5711,Z1050,Z1050⟩,(R u121 Z2115 121),Z3335⟩,⟨⟨(R u71 Z363 71),Z5141,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z6581,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2344 u110 110) u125 125),Z3827⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R (R Z5327 u32 32) u96 96),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u62 Z1519 62),Z6987,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2610 u82 82) u122 122),Z4292⟩,⟨⟨Z754,Z5497,Z754,Z754⟩,⟨Z1898,(R Z7537 u82 82),Z1898,Z1898⟩,(R Z2875 u127 127),Z4716⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4987 u32 32) u96 96),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1078,Z5755,Z1078,Z1078⟩,(R (R Z2187 u110 110) u122 122),Z3498⟩,⟨⟨(R u65 Z428 65),Z5176,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),Z6761,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u63 Z2407 63),Z3877⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5363,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u65 Z1695 65),(R Z7202 u82 82),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2666,(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R Z810 u96 96),Z5548,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1928,Z7658,Z1928,Z1928⟩,(R u57 Z2939 57),Z4804⟩⟩,⟨⟨⟨Z290,Z5044,Z290,Z290⟩,⟨(R u7 Z1137 7),Z5783,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2240 u108 108),Z3620⟩,⟨⟨Z480,(R (R Z5237 u32 32) u96 96),Z480,Z480⟩,⟨(R Z1390 u92 92),Z6815,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2454,Z4020⟩,⟨⟨Z650,Z5391,Z650,Z650⟩,⟨Z1756,(R Z7309 u82 82),Z1756,Z1756⟩,Z2705,(R (R Z4461 u32 32) u96 96)⟩,⟨⟨(R Z940 u51 51),(R (R Z5605 u32 32) u96 96),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u7 Z1993 7),Z7798,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2971 57) 62),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4908 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,(R (R Z5632 u32 32) u96 96),Z1003,Z1003⟩,Z2071,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z329 71),(R (R Z5102 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1220,Z5840,Z1220,Z1220⟩,Z2296,Z3778⟩,⟨⟨Z532,Z5290,Z532,Z532⟩,⟨Z1485,Z6923,Z1485,Z1485⟩,(R u121 (R u115 Z2548 115) 121),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u7 Z719 7),(R (R Z5436 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z7505 u82 82),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u62 Z2787 62),Z4616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4953 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,Z5725,Z1056,Z1056⟩,(R u121 Z2123 121),Z3375⟩,⟨⟨(R u71 Z367 71),Z5148,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R Z6717 u82 82),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u62 Z2354 62),Z3833⟩,⟨⟨(R u28 Z563 28),Z5336,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u63 Z1569 63),Z7044,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u115 Z2643 115),Z4308⟩,⟨⟨(R Z783 u32 32),(R (R Z5512 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1903,(R Z7565 u82 82),Z1903,Z1903⟩,(R Z2902 u64 64),Z4749⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5006,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1087,Z5761,Z1087,Z1087⟩,(R u44 Z2198 44),Z3534⟩,⟨⟨Z440,(R (R Z5195 u32 32) u96 96),Z440,Z440⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6784,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2429,Z3881⟩,⟨⟨Z621,Z5374,Z621,Z621⟩,⟨(R u65 Z1703 65),Z7224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u36 Z2680 36),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),Z5568,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1949,Z7702,Z1949,Z1949⟩,(R u57 Z2946 57),Z4817⟩⟩,⟨⟨⟨Z294,Z5054,Z294,Z294⟩,⟨(R u71 Z1158 71),Z5794,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u44 Z2245 44),Z3677⟩,⟨⟨Z484,(R (R Z5241 u32 32) u96 96),Z484,Z484⟩,⟨(R u28 Z1396 28),Z6837,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u44 Z2472 44),(R (R Z4070 u32 32) u96 96)⟩,⟨⟨Z654,Z5397,Z654,Z654⟩,⟨(R Z1760 u100 100),Z7364,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2735,Z4524⟩,⟨⟨(R u115 Z952 115),(R (R Z5610 u32 32) u96 96),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u71 Z2013 71),Z7834,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3022 57),Z4861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4869,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z972 28),(R (R Z5617 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2022 71),(R u121 Z3047 121)⟩,⟨⟨(R u7 Z317 7),Z5066,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5805,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u44 (R u36 Z2250 36) 44),Z3719⟩,⟨⟨Z490,Z5261,Z490,Z490⟩,⟨(R u28 Z1404 28),Z6856,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u128 Z2500 128),Z4108⟩,⟨⟨Z675,Z5405,Z675,Z675⟩,⟨(R u115 Z1803 115),Z7421,(R u115 Z1803 115),(R u115 Z1803 115)⟩,(R (R Z2766 u118 118) u125 125),Z4562⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4918,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1019 u82 82),(R (R Z5640 u32 32) u96 96),(R Z1019 u82 82),(R Z1019 u82 82)⟩,(R Z2081 u100 100),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z5119 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1231,Z5858,Z1231,Z1231⟩,(R Z2319 u61 61),Z3803⟩,⟨⟨Z543,Z5301,Z543,Z543⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6952 u82 82),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2581,(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),Z5466,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1834 36),(R Z7515 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u63 Z2827 63),Z4662⟩⟩,⟨⟨⟨Z179,Z4975,Z179,Z179⟩,⟨Z1070,Z5739,Z1070,Z1070⟩,Z2136,Z3451⟩,⟨⟨(R u1 Z392 1),Z5155,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6733,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2364 62),Z3861⟩,⟨⟨Z577,(R (R Z5343 u32 32) u96 96),Z577,Z577⟩,⟨(R (R Z1602 u96 96) u127 127),Z7079,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u115 Z2658 115),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨Z797,(R (R Z5518 u32 32) u96 96),Z797,Z797⟩,⟨Z1914,Z7602,Z1914,Z1914⟩,Z2914,Z4775⟩⟩,⟨⟨⟨Z267,Z5027,Z267,Z267⟩,⟨Z1105,Z5768,Z1105,Z1105⟩,Z2233,Z3568⟩,⟨⟨Z470,Z5204,Z470,Z470⟩,⟨(R u28 Z1347 28),(R Z6798 u82 82),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2440,Z3886⟩,⟨⟨Z632,Z5380,Z632,Z632⟩,⟨(R u36 Z1724 36),Z7265,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u115 Z2693 115),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨Z873,Z5584,Z873,Z873⟩,⟨Z1963,Z7777,Z1963,Z1963⟩,(R u121 Z2957 121),(R (R Z4830 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z981 28),(R (R Z5622 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u36 Z2042 36),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z321 71),Z5071,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5821,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u44 Z2255 44),Z3738⟩,⟨⟨Z503,Z5266,Z503,Z503⟩,⟨(R u28 Z1414 28),Z6866,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u57 Z2516 57),Z4128⟩,⟨⟨Z689,Z5415,Z689,Z689⟩,⟨(R u36 Z1819 36),(R Z7489 u82 82),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2771 u125 125),Z4578⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4939 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z5650 u32 32) u96 96),Z1032,Z1032⟩,(R u57 Z2089 57),(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z5124 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z6081,Z1235,Z1235⟩,Z2336,Z3809⟩,⟨⟨(R u28 Z549 28),(R (R Z5314 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1509 62),Z6976,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2589,Z4286⟩,⟨⟨(R u71 Z748 71),Z5471,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z7520 u82 82),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u115 Z2858 115),Z4682⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4983 u32 32) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1075,Z5748,Z1075,Z1075⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3472⟩,⟨⟨(R u65 Z422 65),Z5172,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1293,Z6753,Z1293,Z1293⟩,Z2401,Z3874⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z5348 u32 32) u96 96),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u65 Z1689 65),Z7193,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u115 Z2663 115),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R Z807 u96 96),Z5544,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1922,Z7636,Z1922,Z1922⟩,(R Z2927 u118 118),Z4797⟩⟩,⟨⟨⟨Z287,Z5038,Z287,Z287⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5775,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,(R Z2237 u108 108),Z3594⟩,⟨⟨Z477,(R (R Z5222 u32 32) u96 96),Z477,Z477⟩,⟨Z1381,Z6807,Z1381,Z1381⟩,(R Z2451 u127 127),Z3996⟩,⟨⟨Z646,Z5387,Z646,Z646⟩,⟨Z1744,(R Z7293 u82 82),Z1744,Z1744⟩,(R u115 Z2699 115),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨Z882,(R (R Z5601 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1975 u110 110) u118 118),Z7789,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4835 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4899,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z988 28),(R (R Z5628 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2059,(R (R (R Z3121 u92 92) u108 108) u122 122)⟩,⟨⟨(R u71 Z326 71),Z5086,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1209,Z5833,Z1209,Z1209⟩,(R u44 (R u36 Z2260 36) 44),Z3763⟩,⟨⟨Z525,Z5277,Z525,Z525⟩,⟨(R Z1470 u61 61),Z6892,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u121 Z2542 121),Z4168⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5433 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u36 Z1825 36),(R Z7498 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u62 Z2781 62),Z4596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,Z5713,Z1051,Z1051⟩,(R u121 Z2117 121),Z3352⟩,⟨⟨(R u71 Z364 71),Z5142,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),Z6713,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2345 u110 110) u125 125),Z3828⟩,⟨⟨(R u28 Z558 28),Z5330,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1520 62),Z7001,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z4298⟩,⟨⟨Z758,Z5504,Z758,Z758⟩,⟨Z1899,(R Z7544 u82 82),Z1899,Z1899⟩,Z2878,(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4988 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5757,Z1079,Z1079⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3519⟩,⟨⟨(R u65 Z430 65),Z5180,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,Z6764,Z1305,Z1305⟩,(R u63 Z2413 63),Z3878⟩,⟨⟨Z599,Z5366,Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z7203 u82 82),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2677,(R (R Z4433 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),Z5549,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1942,Z7659,Z1942,Z1942⟩,(R u57 Z2940 57),Z4811⟩⟩,⟨⟨⟨Z291,Z5045,Z291,Z291⟩,⟨(R u7 Z1141 7),Z5784,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2241,Z3671⟩,⟨⟨Z481,(R (R Z5238 u32 32) u96 96),Z481,Z481⟩,⟨(R Z1391 u92 92),Z6816,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u44 Z2455 44),Z4024⟩,⟨⟨Z651,Z5393,Z651,Z651⟩,⟨Z1757,Z7330,Z1757,Z1757⟩,Z2707,(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z945,(R (R Z5606 u32 32) u96 96),Z945,Z945⟩,⟨(R u71 Z2007 71),Z7810,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2972 57) 62),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1006,(R (R Z5634 u32 32) u96 96),Z1006,Z1006⟩,Z2072,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z330 71),Z5113,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1221,Z5841,Z1221,Z1221⟩,Z2297,Z3780⟩,⟨⟨Z535,Z5292,Z535,Z535⟩,⟨Z1487,(R Z6932 u82 82),Z1487,Z1487⟩,(R u121 Z2550 121),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),(R (R Z5437 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1830 36),(R Z7506 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u62 Z2789 62),Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4963,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,Z5729,Z1058,Z1058⟩,(R u121 Z2125 121),Z3382⟩,⟨⟨(R u71 Z368 71),Z5149,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),Z6719,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2356 62),Z3835⟩,⟨⟨(R u44 (R u28 Z565 28) 44),Z5337,(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨Z1590,(R Z7054 u82 82),Z1590,Z1590⟩,(R u115 Z2645 115),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z785,(R (R Z5513 u32 32) u96 96),Z785,Z785⟩,⟨Z1905,Z7579,Z1905,Z1905⟩,(R Z2904 u64 64),Z4751⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5010,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5762,Z1088,Z1088⟩,Z2215,Z3546⟩,⟨⟨Z459,Z5197,Z459,Z459⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z6790,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,Z2431,Z3882⟩,⟨⟨Z626,Z5375,Z626,Z626⟩,⟨(R u65 Z1704 65),Z7225,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u36 Z2682 36),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),Z5569,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1950,Z7707,Z1950,Z1950⟩,(R u57 Z2947 57),Z4824⟩⟩,⟨⟨⟨Z295,Z5058,Z295,Z295⟩,⟨(R u71 Z1161 71),Z5796,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u44 Z2246 44),Z3707⟩,⟨⟨Z485,(R (R Z5243 u32 32) u96 96),Z485,Z485⟩,⟨(R u28 Z1397 28),Z6848,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R Z2478 u64 64),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z655,Z5399,Z655,Z655⟩,⟨(R Z1761 u100 100),Z7367,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2740 u61 61),Z4528⟩,⟨⟨(R u115 Z956 115),(R (R Z5611 u32 32) u96 96),(R u115 Z956 115),(R u115 Z956 115)⟩,(R u71 Z2016 71),(R u63 (R u57 Z3030 57) 63),Z4862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4870,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z975 28),(R (R Z5618 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u71 Z2023 71),(R u121 Z3048 121)⟩,⟨⟨(R u71 Z318 71),Z5067,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5812,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 (R u36 Z2251 36) 44),Z3733⟩,⟨⟨Z491,Z5262,Z491,Z491⟩,⟨(R u28 Z1408 28),Z6858,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R (R Z2502 u108 108) u110 110),Z4112⟩,⟨⟨Z677,Z5406,Z677,Z677⟩,⟨(R u115 Z1805 115),Z7456,(R u115 Z1805 115),(R u115 Z1805 115)⟩,(R (R Z2767 u118 118) u125 125),Z4564⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4924 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5641 u32 32) u96 96),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R Z2082 u100 100),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z5120 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u96 96),Z5860,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2320 u61 61),Z3805⟩,⟨⟨Z544,Z5307,Z544,Z544⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6953 u82 82),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2582,Z4274⟩,⟨⟨(R u71 Z742 71),Z5467,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z7516 u82 82),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u115 Z2852 115),Z4666⟩⟩,⟨⟨⟨Z181,(R (R Z4980 u32 32) u96 96),Z181,Z181⟩,⟨Z1072,Z5740,Z1072,Z1072⟩,(R u44 Z2151 44),Z3456⟩,⟨⟨(R u65 Z415 65),Z5165,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,Z6739,Z1282,Z1282⟩,(R u62 Z2365 62),Z3866⟩,⟨⟨Z583,(R (R Z5344 u32 32) u96 96),Z583,Z583⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z7092 u82 82),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u115 Z2660 115),Z4392⟩,⟨⟨Z799,(R (R Z5519 u32 32) u96 96),Z799,Z799⟩,⟨Z1919,Z7603,Z1919,Z1919⟩,(R u128 Z2921 128),Z4782⟩⟩,⟨⟨⟨Z270,Z5033,Z270,Z270⟩,⟨(R (R Z1123 u82 82) u94 94),Z5770,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2234,Z3570⟩,⟨⟨Z472,Z5206,Z472,Z472⟩,⟨(R u28 Z1349 28),(R Z6801 u82 82),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2448 u127 127),Z3976⟩,⟨⟨Z635,Z5382,Z635,Z635⟩,⟨(R u36 Z1726 36),Z7267,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u115 Z2694 115),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨Z875,(R (R Z5598 u32 32) u96 96),Z875,Z875⟩,⟨(R (R Z1971 u110 110) u118 118),Z7779,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2961 121),(R (R Z4831 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z984 28),(R (R Z5623 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2044,Z3071⟩,⟨⟨(R u71 Z322 71),(R (R Z5075 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5825,Z1182,Z1182⟩,(R u44 (R u36 Z2256 36) 44),Z3739⟩,⟨⟨Z520,Z5270,Z520,Z520⟩,⟨Z1447,Z6867,Z1447,Z1447⟩,(R u121 (R u115 Z2535 115) 121),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R Z699 u94 94),(R (R Z5418 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z7490 u82 82),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u62 Z2774 62),Z4580⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4942,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z5709,Z1044,Z1044⟩,(R u57 Z2095 57),(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u71 Z361 71),(R (R Z5125 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z6513,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2339,Z3823⟩,⟨⟨(R u28 Z552 28),Z5318,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1510 62),Z6983,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2607 u118 118) u122 122),Z4288⟩,⟨⟨(R u71 Z749 71),Z5479,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,(R Z7531 u82 82),Z1871,Z1871⟩,(R u115 Z2863 115),Z4688⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4984 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1076,Z5750,Z1076,Z1076⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3488⟩,⟨⟨(R u65 Z424 65),Z5174,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1299 28),Z6755,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2402,Z3875⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z5349 u32 32) u96 96),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u65 Z1692 65),Z7197,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u115 Z2664 115),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R Z808 u96 96),Z5545,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1923,Z7652,Z1923,Z1923⟩,(R u57 Z2935 57),(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,Z5040,Z288,Z288⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5776,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,(R Z2238 u108 108),Z3595⟩,⟨⟨Z478,Z5233,Z478,Z478⟩,⟨(R Z1388 u92 92),Z6809,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2452 u127 127),(R (R Z3998 u32 32) u96 96)⟩,⟨⟨Z647,Z5388,Z647,Z647⟩,⟨Z1746,Z7298,Z1746,Z1746⟩,(R u115 Z2701 115),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨Z884,(R (R Z5602 u32 32) u96 96),Z884,Z884⟩,⟨(R (R Z1976 u110 110) u118 118),Z7795,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4836 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4901,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z990 28),(R (R Z5629 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,Z2064,(R u62 Z3189 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z5089 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,Z5835,Z1212,Z1212⟩,(R u44 (R u36 Z2262 36) 44),Z3775⟩,⟨⟨Z526,Z5283,Z526,Z526⟩,⟨(R Z1472 u61 61),(R Z6918 u82 82),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u121 (R u115 Z2544 115) 121),Z4192⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5434 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z7499 u82 82),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u62 Z2783 62),Z4606⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4949,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,Z5715,Z1053,Z1053⟩,(R u121 Z2119 121),Z3353⟩,⟨⟨(R u71 Z365 71),Z5145,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),Z6715,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2346 u110 110) u125 125),Z3829⟩,⟨⟨(R u28 Z560 28),Z5333,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1553,Z7004,Z1553,Z1553⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z4302⟩,⟨⟨(R Z779 u32 32),Z5506,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1900,(R Z7552 u82 82),Z1900,Z1900⟩,(R Z2899 u64 64),Z4741⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4989 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1081,Z5758,Z1081,Z1081⟩,(R u44 Z2194 44),Z3522⟩,⟨⟨(R u65 Z431 65),Z5181,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,(R Z6779 u82 82),Z1313,Z1313⟩,(R u63 Z2415 63),Z3879⟩,⟨⟨Z609,Z5369,Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z7206 u82 82),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u36 Z2678 36),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),Z5557,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1945,Z7699,Z1945,Z1945⟩,(R u57 Z2941 57),(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨Z292,Z5051,Z292,Z292⟩,⟨(R u7 Z1143 7),Z5786,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u44 Z2243 44),Z3672⟩,⟨⟨Z482,(R (R Z5239 u32 32) u96 96),Z482,Z482⟩,⟨(R Z1392 u92 92),Z6818,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u44 Z2459 44),Z4044⟩,⟨⟨Z652,Z5394,Z652,Z652⟩,⟨Z1758,Z7334,Z1758,Z1758⟩,(R Z2718 u100 100),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨(R u115 Z947 115),(R (R Z5608 u32 32) u96 96),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u71 Z2010 71),Z7824,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3018,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4913,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1015,(R (R Z5635 u32 32) u96 96),Z1015,Z1015⟩,(R Z2077 u100 100),(R u62 Z3193 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z5116 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z5847,Z1224,Z1224⟩,Z2310,Z3782⟩,⟨⟨Z538,Z5295,Z538,Z538⟩,⟨Z1490,Z6937,Z1490,Z1490⟩,(R u121 Z2551 121),Z4248⟩,⟨⟨(R u71 Z733 71),(R (R Z5439 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1831 36),(R Z7507 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u62 Z2790 62),Z4650⟩⟩,⟨⟨⟨Z141,(R (R Z4966 u32 32) u96 96),Z141,Z141⟩,⟨Z1060,Z5730,Z1060,Z1060⟩,(R u121 Z2126 121),Z3415⟩,⟨⟨(R u71 Z369 71),Z5150,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),Z6720,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2358 62),Z3837⟩,⟨⟨(R u44 (R u28 Z566 28) 44),Z5338,(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨Z1591,Z7059,Z1591,Z1591⟩,(R u115 Z2646 115),(R (R Z4320 u32 32) u96 96)⟩,⟨⟨Z788,(R (R Z5514 u32 32) u96 96),Z788,Z788⟩,⟨Z1908,Z7581,Z1908,Z1908⟩,Z2911,(R (R Z4755 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5015,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1098,Z5764,Z1098,Z1098⟩,Z2228,Z3548⟩,⟨⟨Z462,Z5198,Z462,Z462⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z6793 u82 82),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,Z2432,Z3883⟩,⟨⟨Z628,Z5376,Z628,Z628⟩,⟨Z1706,Z7258,Z1706,Z1706⟩,(R u36 Z2683 36),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),Z5574,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,Z7769,Z1951,Z1951⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨Z296,(R (R Z5060 u32 32) u96 96),Z296,Z296⟩,⟨(R u71 Z1163 71),Z5798,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u44 (R u36 Z2247 36) 44),Z3708⟩,⟨⟨Z486,(R (R Z5244 u32 32) u96 96),Z486,Z486⟩,⟨(R u28 Z1398 28),Z6849,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u128 Z2488 128),Z4092⟩,⟨⟨Z657,Z5400,Z657,Z657⟩,⟨(R Z1762 u100 100),Z7369,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2741 u61 61),Z4554⟩,⟨⟨(R u115 Z958 115),(R (R Z5613 u32 32) u96 96),(R u115 Z958 115),(R u115 Z958 115)⟩,(R u71 Z2018 71),(R u63 (R u57 Z3031 57) 63),Z4864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28727 ok28727)
