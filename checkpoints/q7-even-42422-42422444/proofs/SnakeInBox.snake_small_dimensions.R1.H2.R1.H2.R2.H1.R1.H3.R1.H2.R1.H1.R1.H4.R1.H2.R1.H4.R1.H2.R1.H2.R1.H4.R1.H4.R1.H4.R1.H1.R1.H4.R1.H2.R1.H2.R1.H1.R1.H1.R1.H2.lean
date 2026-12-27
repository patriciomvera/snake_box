import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s22010 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857685848326188) (lf 90117) (lf 90117)) (node (lf 100066766635142) (lf 882787996242837526) (lf 100066766635142) (lf 100066766635142)) (lf 1062970472097464460) (lf 3375405)) (node (node (lf 112711552868493) (lf 963870381587300406) (lf 112711552868493) (lf 112711552868493)) (lf 11879686289) (lf 52232909840411) (lf 3506539)) (node (node (lf 6641530511650192507012) (lf 954875276826345536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524816023605) (lf 9003074085041039229092) (lf 1008900884732313644)) (node (node (lf 2214846491) (lf 9150548947436481200212) (lf 2214846491) (lf 2214846491)) (lf 14161633475) (lf 8121147481) (lf 7822239228152575868956))) (node (node (node (lf 1335443) (lf 7822239241346715402292) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 882798991359115306) (lf 12416589961) (lf 12416589961)) (lf 6107603027) (lf 3473723)) (node (node (lf 1187975) (lf 8412670160794827784246) (lf 1187975) (lf 1187975)) (lf 12550824083) (lf 15101305051) (lf 3539321)) (node (node (lf 819738705199775878) (lf 1008923970718318656) (lf 819738705199775878) (lf 819738705199775878)) (lf 1414164371814629402) (lf 199018786078794) (lf 1008908581313708090)) (node (node (lf 10625756967207516225552) (lf 1117010363385987158) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 117111478853765) (lf 1941693) (lf 109961632628764))) (node (node (node (lf 13221601413) (lf 98963160563764) (lf 13221601413) (lf 13221601413)) (lf 102266125508770) (lf 1531270608053633044) (lf 3490125)) (node (node (lf 11879587985) (lf 954865381221597242) (lf 11879587985) (lf 11879587985)) (lf 9002839869819446395028) (lf 14967070935) (lf 100064618348598)) (node (node (lf 50031738724379) (lf 1117018059967332416) (lf 50031738724379) (lf 50031738724379)) (lf 12685107357) (lf 811091) (lf 1117004867975446604)) (node (node (lf 15235063971) (lf 5460866824533992112136) (lf 15235063971) (lf 15235063971)) (lf 118210990497987) (lf 3227913) (lf 1116978477548748828))) (node (node (node (lf 13490004101) (lf 8043744285419708792884) (lf 13490004101) (lf 13490004101)) (lf 8707709976289488486564) (lf 135804653068487) (lf 3490139)) (node (node (lf 46732801187861) (lf 8265096210403906191418) (lf 46732801187861) (lf 46732801187861)) (lf 135802102669463) (lf 7181475939) (lf 136352864723064)) (node (node (lf 1279039888305635340) (lf 1117015866312949856) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 4362592305) (lf 2007253) (lf 6715389547731715719196)) (node (node (lf 12148121765) (lf 666609716570521612) (lf 12148121765) (lf 12148121765)) (lf 120410282221763) (lf 3195163) (lf 954857684640202796)))) (node (node (node (node (lf 155659) (lf 9150548925446248644652) (lf 155659) (lf 155659)) (node (lf 15637733541) (lf 7453313356075991760928) (lf 15637733541) (lf 15637733541)) (lf 5436465223) (lf 3260721)) (node (node (lf 774704907479523460) (lf 100062403756086) (lf 774704907479523460) (lf 774704907479523460)) (lf 1466419) (lf 1558295504352788506) (lf 3359091)) (node (node (lf 7822230220957683957892) (lf 1026932871938015296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107974297) (lf 57731273252903) (lf 109963243618356)) (node (node (lf 2080595991) (lf 1008922871877861460) (lf 2080595991) (lf 2080595991)) (lf 55531042086981) (lf 8120901689) (lf 837755296893321244))) (node (node (node (lf 1089541) (lf 8412535051706494795828) (lf 1089541) (lf 1089541)) (node (lf 1044936280432230564) (lf 1044936275599753272) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14295916739) (lf 3277119)) (node (node (lf 3288473613) (lf 8265105215404137693238) (lf 3288473613) (lf 3288473613)) (lf 1387139475112869924) (lf 15101305045) (lf 3383707)) (node (node (lf 84122774184073) (lf 1117010363385823296) (lf 84122774184073) (lf 84122774184073)) (lf 103916399648939) (lf 1941733) (lf 116558433779776)) (node (node (lf 123705863905425) (lf 1117012562409242714) (lf 123705863905425) (lf 123705863905425)) (lf 125907840311429) (lf 2023615) (lf 8412670146501176623132))) (node (node (node (lf 73735) (lf 1008916279774150708) (lf 73735) (lf 73735)) (lf 26941055131661) (lf 1098999269653364932) (lf 3342673)) (node (node (lf 1812127763) (lf 1026922976333267002) (lf 1812127763) (lf 1812127763)) (lf 34638441930791) (lf 53332689952801) (lf 116557292929088)) (node (node (lf 120407060603027) (lf 981896882375311436) (lf 120407060603027) (lf 120407060603027)) (lf 851282596235411612) (lf 2023669) (lf 1008923974476496982)) (node (node (lf 12013887651) (lf 5682263784414951669772) (lf 12013887651) (lf 12013887651)) (lf 117661100425350) (lf 3178765) (lf 810742498040643628))) (node (node (node (lf 13490135177) (lf 8412724202890844700724) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488437388) (lf 1108007568553951430) (lf 3514795)) (node (node (lf 99516339626131) (lf 9150593969139103825978) (lf 99516339626131) (lf 99516339626131)) (lf 135802505322663) (lf 125359560868002) (lf 1117009264881107028)) (node (node (lf 88521223397517) (lf 136352864600170) (lf 88521223397517) (lf 88521223397517)) (lf 4362477601) (lf 8121147479) (lf 7895981168451274506268)) (node (node (lf 15369412773) (lf 7453223273088327909388) (lf 15369412773) (lf 15369412773)) (lf 14631395522) (lf 3473693) (lf 1026915279751872556)))) (node (node (node (node (lf 548883) (lf 9150593961442522431532) (lf 548883) (lf 548883)) (node (lf 12416508041) (lf 792723700276658212) (lf 12416508041) (lf 12416508041)) (lf 6375989319) (lf 3391797)) (node (node (lf 918828892453707908) (lf 954873084379824182) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282405043) (lf 122610245066907) (lf 3506547)) (node (node (lf 10256777031044682629126) (lf 963886874261880896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416622745) (lf 16712016101) (lf 1008905282778824756)) (node (node (lf 6375596055) (lf 9150611997831264501844) (lf 6375596055) (lf 6375596055)) (lf 125907571876035) (lf 1121531563521933496) (lf 954848888547180572))) (node (node (node (lf 4630618117) (lf 109963242897460) (lf 4630618117) (lf 4630618117)) (lf 1044936280432214152) (lf 14430134419) (lf 3227973)) (node (node (lf 3288604689) (lf 9150566945342316298294) (lf 3288604689) (lf 3288604689)) (lf 101716973740181) (lf 14832803997) (lf 94567060209708)) (node (node (lf 88520954912905) (lf 119853881704512) (lf 88520954912905) (lf 88520954912905)) (lf 105015911211163) (lf 15906676909) (lf 125354526933056)) (node (node (lf 123156108083344) (lf 123152416686176) (lf 123156108083344) (lf 123156108083344)) (lf 8412634141899923931268) (lf 991329) (lf 9150548916650155622428))) (node (node (node (lf 1122439) (lf 8265060178308352278580) (lf 1122439) (lf 1122439)) (lf 1351106279510409228) (lf 1098999269653250196) (lf 3473749)) (node (node (lf 14161191059) (lf 981894682412531770) (lf 14161191059) (lf 14161191059)) (lf 34638307581975) (lf 123710025212065) (lf 123154362794048)) (node (node (lf 119857237680274) (lf 963886881912307796) (lf 119857237680274) (lf 119857237680274)) (lf 11732417495893935570974) (lf 2023635) (lf 1117012564556841050)) (node (node (lf 55528894341157) (lf 6272559594774731063308) (lf 55528894341157) (lf 55528894341157)) (lf 127556839325892) (lf 3244303) (lf 7822239236948668891180))) (node (node (node (lf 352267) (lf 9150611980239078457396) (lf 352267) (lf 352267)) (lf 3154468903) (lf 1108007568553853078) (lf 3457381)) (node (node (lf 117108525703317) (lf 116561655005248) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651925142) (lf 1603338648727339076) (lf 136348502524006)) (node (node (lf 103914654638221) (lf 8412724216084984234060) (lf 103914654638221) (lf 103914654638221)) (lf 5570617411) (lf 7986667575) (lf 9150359765465805717532)) (node (node (lf 125905692565637) (lf 8560054939110678544396) (lf 125905692565637) (lf 125905692565637)) (lf 44535388872717) (lf 3244321) (lf 918844286689706028)))) (node (node (node (node (lf 1597573) (lf 1116987273641771052) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 8191264186018032074788) (lf 11879620745) (lf 11879620745)) (lf 1513262256791076880) (lf 3522869)) (node (node (lf 385055) (lf 918834386655871030) (lf 385055) (lf 385055)) (lf 12550856883) (lf 999920078253867162) (lf 3408249)) (node (node (lf 100615582834835) (lf 116555078336576) (lf 100615582834835) (lf 100615582834835)) (lf 1116994424628740248) (lf 16712016073) (lf 109963377836086)) (node (node (lf 53330676293661) (lf 9150566962934502342742) (lf 53330676293661) (lf 53330676293661)) (lf 117111747322053) (lf 2007277) (lf 85768752594972))) (node (node (node (lf 11074084997) (lf 981883680853590068) (lf 11074084997) (lf 11074084997)) (lf 102815948431523) (lf 1744981) (lf 3293511)) (node (node (lf 10805715085) (lf 1116992771199909942) (lf 10805715085) (lf 10805715085)) (lf 101716973625493) (lf 12913153249393488019486) (lf 98965106720820)) (node (node (lf 828746454143238280) (lf 123152416636992) (lf 828746454143238280) (lf 828746454143238280)) (lf 846779546229620890) (lf 15839592624) (lf 116561655562324)) (node (node (lf 2886000675) (lf 1117018059967381604) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 3252619) (lf 1026906483793362972))) (node (node (node (lf 1122313) (lf 8043735278220454035508) (lf 1122313) (lf 1122313)) (lf 95119232770189) (lf 52232641372183) (lf 3359067)) (node (node (lf 12013756563) (lf 109963645894714) (lf 12013756563) (lf 12013756563)) (lf 105015777091751) (lf 15101313184) (lf 112163608428551)) (node (node (lf 1286173) (lf 1008923977697722454) (lf 1286173) (lf 1286173)) (lf 12819316918) (lf 1728691) (lf 1117015863091724384)) (node (node (lf 12148056227) (lf 7231790286609372577804) (lf 12148056227) (lf 12148056227)) (lf 127556839325832) (lf 3227927) (lf 9150404810258172526636))) (node (node (node (lf 81000834017446539126980612) (lf 9150422830154240180278) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11215908654132681342992) (lf 66526963769431) (lf 3359083)) (node (node (lf 99516339626117) (lf 125357748158528) (lf 99516339626117) (lf 99516339626117)) (lf 1515577) (lf 128108474425541) (lf 1008892088639291420)) (node (node (lf 8117414157133615939732) (lf 9150611993433217990732) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 15235326147) (lf 2023639) (lf 810733701947621404)) (node (node (lf 10846928735012479320070) (lf 8560199054298754662412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 112713566560397) (lf 3162407) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 155653) (lf 954857686116761644) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 8560054946807259938842) (lf 11879637157) (lf 11879637157)) (lf 8707854107422429315212) (lf 3457325)) (node (node (lf 95118293049477) (lf 981884780365217846) (lf 95118293049477) (lf 95118293049477)) (lf 1450157) (lf 50033349713947) (lf 3539307)) (node (node (lf 7822122132367603810436) (lf 963882476215304256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1405158271937331252) (lf 9003056068993060733092) (lf 1116987275789402156)) (node (node (lf 2214846487) (lf 9150566961834990714964) (lf 2214846487) (lf 2214846487)) (lf 15235375299) (lf 8121147449) (lf 8412535038512355262492))) (node (node (node (lf 1597587) (lf 7896026217641687826484) (lf 1597587) (lf 1597587)) (node (lf 15637815433) (lf 1044928579018358826) (lf 15637815433) (lf 15637815433)) (lf 6107619411) (lf 3506491)) (node (node (lf 1179782) (lf 954863183674900534) (lf 1179782) (lf 1179782)) (lf 6863008549520194945170) (lf 14832853205) (lf 3187075)) (node (node (lf 963853893275631750) (lf 1026938369496236096) (lf 963853893275631750) (lf 963853893275631750)) (lf 1414162721943142426) (lf 199018786078762) (lf 1116994972370796602)) (node (node (lf 88521223381137) (lf 8412724223781565628506) (lf 88521223381137) (lf 88521223381137)) (lf 125907571875973) (lf 1810621) (lf 1117002669220626460))) (node (node (node (lf 11074183301) (lf 1116991671687970868) (lf 11074183301) (lf 11074183301)) (lf 12483649698) (lf 1531272257522401300) (lf 3539277)) (node (node (lf 792721505079361672) (lf 963872580610555962) (lf 792721505079361672) (lf 792721505079361672)) (lf 9002857884217955877012) (lf 123160269373654) (lf 100064618659894)) (node (node (lf 85231410240267290920763402) (lf 7114375232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12685058221) (lf 811059) (lf 963886878691082324)) (node (node (lf 11476983971) (lf 8559919828922833928200) (lf 11476983971) (lf 11476983971)) (lf 963880284776317062) (lf 3260681) (lf 1116978477548781596))) (node (node (node (lf 10268844169) (lf 9150548929844295155764) (lf 10268844169) (lf 10268844169)) (lf 8707655931444491223180) (lf 122609976533143) (lf 3539291)) (node (node (lf 86321931657363) (lf 9150539925943575281722) (lf 86321931657363) (lf 86321931657363)) (lf 105015642841255) (lf 7181492323) (lf 954875280248963148)) (node (node (lf 1279038238836817932) (lf 1117018065336205412) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 4362592289) (lf 2007221) (lf 774704902110019612)) (node (node (lf 11611185285) (lf 8191020978444014092300) (lf 11611185285) (lf 11611185285)) (lf 119860459299010) (lf 3277083) (lf 963864884029161516)))) (node (node (node (node (lf 286731) (lf 981879283881033772) (lf 286731) (lf 286731)) (node (lf 12416589991) (lf 8560172043696106668064) (lf 12416589991) (lf 12416589991)) (lf 6376005711) (lf 3309873)) (node (node (lf 918820095555379332) (lf 100062672191542) (lf 918820095555379332) (lf 918820095555379332)) (lf 3691421747) (lf 122610379350171) (lf 3391859)) (node (node (lf 7822230220957885309060) (lf 112157031759936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12416639129) (lf 13208400238713586335814) (lf 918833290231250996)) (node (node (lf 4228112411) (lf 9150593983432754987092) (lf 4228112411) (lf 4228112411)) (lf 11953940561512599404548) (lf 66527500640313) (lf 7527109337371195686940))) (node (node (node (lf 2483101701) (lf 819754095073476660) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881714614408) (lf 1044946171204403274) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14295916691) (lf 3309887)) (node (node (lf 2214731785) (lf 963870382661222454) (lf 2214731785) (lf 2214731785)) (lf 1387139475112869908) (lf 15101305037) (lf 13422878731)) (node (node (lf 101715094462613) (lf 1008926169741606976) (lf 101715094462613) (lf 101715094462613)) (lf 103916399583387) (lf 1941709) (lf 117657945423936)) (node (node (lf 88521156264080) (lf 1026943867188707424) (lf 88521156264080) (lf 88521156264080)) (lf 125908377182341) (lf 16577716415) (lf 954848889755303964))) (node (node (node (lf 188423) (lf 1026930678283665460) (lf 188423) (lf 188423)) (lf 24741897609229) (lf 1098999269653364884) (lf 3375445)) (node (node (lf 10134659219) (lf 102261695447098) (lf 10134659219) (lf 10134659219)) (lf 34638441930775) (lf 6510288977) (lf 117656804573248)) (node (node (lf 120409073885339) (lf 1008918480139583564) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 2007251) (lf 1026938372986011734)) (node (node (lf 15235113123) (lf 5903624713299868942348) (lf 15235113123) (lf 15235113123)) (lf 128106595147973) (lf 3244301) (lf 9150395803058917769260))) (node (node (node (lf 7379382255801213173892) (lf 1008905279691817012) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719403) (lf 999917328870719638) (lf 3375461)) (node (node (lf 117110136283283) (lf 9150611983537613340730) (lf 117110136283283) (lf 117110136283283)) (lf 135801968320663) (lf 1876069) (lf 1117010364392734806)) (node (node (lf 86322065875085) (lf 954875278302806092) (lf 86322065875085) (lf 86322065875085)) (lf 1597507) (lf 8121147447) (lf 8264916049926136627228)) (node (node (lf 15369281669) (lf 738667310608580620) (lf 15369281669) (lf 15369281669)) (lf 1679437) (lf 3490077) (lf 94564845617196)))) (node (node (node (node (lf 548899) (lf 1026915279886385196) (lf 548899) (lf 548899)) (node (lf 15637880999) (lf 8560118002699601379364) (lf 15637880999) (lf 15637880999)) (lf 12396644407632502292496) (lf 3424565)) (node (node (lf 647185) (lf 1026930678417883190) (lf 647185) (lf 647185)) (lf 12550840499) (lf 122610245001371) (lf 3539315)) (node (node (lf 10256777044238822162438) (lf 981901273039798336) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 16711622837) (lf 15638241481) (lf 1026919681288339508)) (node (node (lf 6375858207) (lf 116555346919508) (lf 6375858207) (lf 6375858207)) (lf 117111747289283) (lf 136905708437688) (lf 963856087936139292))) (node (node (node (lf 4630814725) (lf 918833285130879028) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 14698569923) (lf 3162439)) (node (node (lf 5436088337) (lf 1008906379203444790) (lf 5436088337) (lf 5436088337)) (lf 103915996995733) (lf 14832738461) (lf 981879285827190828)) (node (node (lf 101715094446217) (lf 1117012562409111616) (lf 101715094446217) (lf 101715094446217)) (lf 855787295844221098) (lf 15906480301) (lf 10201382976)) (node (node (lf 1335331) (lf 1117015860944093280) (lf 1335331) (lf 1335331)) (lf 8412670170696942895236) (lf 991297) (lf 9150566931048665137180))) (node (node (node (lf 1237127) (lf 918833287144243252) (lf 1237127) (lf 1237127)) (lf 97318390292645) (lf 1761367) (lf 3490133)) (node (node (lf 10403111059) (lf 1008916280176803898) (lf 10403111059) (lf 10403111059)) (lf 65425170161703) (lf 15101313244) (lf 125353386082368)) (node (node (lf 119859250954395) (lf 981901280421822548) (lf 119859250954395) (lf 119859250954395)) (lf 11732417495893935505438) (lf 2023603) (lf 1026943870544150624)) (node (node (lf 10773348923200854310916) (lf 6493920523659648335884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 110514207752328) (lf 3260687) (lf 7896026213243641315372))) (node (node (node (lf 614411) (lf 98963160875060) (lf 614411) (lf 614411)) (lf 4228243499) (lf 9076798001593970114710) (lf 3506533)) (node (node (lf 99516071190661) (lf 117661166649408) (lf 99516071190661) (lf 99516071190661)) (lf 9076626847213796245654) (lf 1603338648727339044) (lf 136348502524010)) (node (node (lf 121506572181645) (lf 1008918473831350348) (lf 121506572181645) (lf 121506572181645)) (lf 13356277955) (lf 2040055) (lf 810733699129049116)) (node (node (lf 125906229436549) (lf 792710506137124876) (lf 125906229436549) (lf 125906229436549)) (lf 1495239061920104516) (lf 3277089) (lf 1008916279237279788)))) (node (node (node (node (lf 1204359) (lf 1116987273641803820) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 1044925280483475492) (lf 12416491657) (lf 12416491657)) (lf 1513262256791060496) (lf 3277113)) (node (node (lf 647199) (lf 9150503894947532996662) (lf 647199) (lf 647199)) (lf 12282388643) (lf 999920078253801626) (lf 3449251)) (node (node (lf 118207768879251) (lf 116555346772032) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 2040041) (lf 1116992773347541046)) (node (node (lf 10625612834976808796176) (lf 8412724221582542372950) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 125907840344261) (lf 2007261) (lf 85769021030428))) (node (node (node (lf 13221568645) (lf 1008905279020466228) (lf 13221568645) (lf 13221568645)) (lf 102266125508770) (lf 48933972369477) (lf 3375437)) (node (node (lf 11879456909) (lf 1116992771199942710) (lf 11879456909) (lf 11879456909)) (lf 103915996881045) (lf 123710025195735) (lf 954862086109429812)) (node (node (lf 828750302635278472) (lf 1117015860944044096) (lf 828750302635278472) (lf 828750302635278472)) (lf 855786745484361882) (lf 974947) (lf 117661167190102)) (node (node (lf 11208532131) (lf 136347495776358) (lf 11208532131) (lf 11208532131)) (lf 12027664488512300269574) (lf 3318163) (lf 1026906484061798428))) (node (node (node (lf 1188959098322862084) (lf 8265096207105371308084) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 103915460059277) (lf 122609976631495) (lf 3391835)) (node (node (lf 14161240211) (lf 1117002671233892410) (lf 14161240211) (lf 14161240211)) (lf 105015777091735) (lf 15101296800) (lf 112163608911948)) (node (node (lf 18143888236565) (lf 1117010368754810966) (lf 18143888236565) (lf 18143888236565)) (lf 35738356228145) (lf 1108019663920054450) (lf 1117018062114979940)) (node (node (lf 15369281699) (lf 7305577262904345001996) (lf 15369281699) (lf 15369281699)) (lf 127556839309448) (lf 3277079) (lf 837764092986343468))) (node (node (node (lf 112709673787525) (lf 109963377115190) (lf 112709673787525) (lf 112709673787525)) (lf 1369121227842879504) (lf 66526963769429) (lf 3391851)) (node (node (lf 117108525670533) (lf 13422608448) (lf 117108525670533) (lf 117108525670533)) (lf 35737953558581) (lf 125909316706469) (lf 1116978479696379932)) (node (node (lf 8117414157133615939724) (lf 112157300408396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13624729795) (lf 2023607) (lf 9150395794262824747036)) (node (node (lf 10847144907794593103878) (lf 1044912086343942156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1062970472097464516) (lf 3227943) (lf 7896161321232462676012))))) (node (node (node (node (node (lf 286725) (lf 9150539918246993887276) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 7231952423892539605018) (lf 12416508069) (lf 12416508069)) (lf 1062970472097415308) (lf 3522861)) (node (node (lf 112711552835717) (lf 1008906378532094006) (lf 112711552835717) (lf 112711552835717)) (lf 11879686289) (lf 1558297154224275530) (lf 3285391)) (node (node (lf 7822230220957885309074) (lf 981896874993221696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1405189058732695606) (lf 9003074083391570215076) (lf 819754098428919860)) (node (node (lf 4228128799) (lf 8412724220483030745172) (lf 4228128799) (lf 4228128799)) (lf 8338874188302428700867) (lf 8121032793) (lf 819740901202378780))) (node (node (node (lf 1597603) (lf 8043600170231632674868) (lf 1597603) (lf 1597603)) (node (lf 15637880969) (lf 1044931877553242160) (lf 15637880969) (lf 15637880969)) (lf 14430150867) (lf 3522875)) (node (node (lf 1187857) (lf 9150539923744552026166) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 14832853197) (lf 3219847)) (node (node (lf 963870386017198214) (lf 117654589980736) (lf 963870386017198214) (lf 963870386017198214)) (lf 105016045559987) (lf 199018785882154) (lf 13423018048)) (node (node (lf 123705863938201) (lf 9150593986731289870426) (lf 123705863938201) (lf 123705863938201)) (lf 125908377247941) (lf 134156258083004) (lf 918820093004709916))) (node (node (node (lf 13221666949) (lf 918844287226576948) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 117112149942421) (lf 3178833)) (node (node (lf 1204243) (lf 981886979388473402) (lf 1204243) (lf 1204243)) (lf 9002857885867424645268) (lf 53332690018385) (lf 1116992772206690358)) (node (node (lf 85232590957989897410068490) (lf 136347495743552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12685058205) (lf 679987) (lf 1008922874964869204)) (node (node (lf 12013854883) (lf 1044909887320686600) (lf 12013854883) (lf 12013854883)) (lf 109964519030918) (lf 3293449) (lf 810742495222071340))) (node (node (node (lf 110511187435657) (lf 981883681927544884) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 135804653068439) (lf 3162463)) (node (node (lf 99516071190675) (lf 8265105217603160948794) (lf 99516071190675) (lf 99516071190675)) (lf 100617327796375) (lf 15369789635) (lf 1117004866834595916)) (node (node (lf 1279039888305586188) (lf 13422641254) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 35737953509409) (lf 2023543) (lf 7527046286976412385308)) (node (node (lf 15369347237) (lf 8559955859918876213260) (lf 15369347237) (lf 15369347237)) (lf 13691871426) (lf 3375389) (lf 981879282807078956)))) (node (node (node (node (lf 548875) (lf 9150566939844758159404) (lf 548875) (lf 548875)) (node (lf 11879637129) (lf 1044923081460219936) (lf 11879637129) (lf 11879637129)) (lf 5302214727) (lf 3326257)) (node (node (lf 918828891648401540) (lf 1116992771199598646) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 121510733439179) (lf 3424627)) (node (node (lf 1237015) (lf 112157300195392) (lf 1237015) (lf 1237015)) (lf 16711622839) (lf 1908841) (lf 954862087250280500)) (node (node (lf 6375596059) (lf 1026937270118940756) (lf 6375596059) (lf 6375596059)) (lf 112713432342723) (lf 13872496543862660726840) (lf 109961632284700))) (node (node (node (lf 4630585349) (lf 9150404814656219037748) (lf 4630585349) (lf 4630585349)) (lf 1044936279761125512) (lf 14698602707) (lf 3350935)) (node (node (lf 3288473609) (lf 9150548930943806783542) (lf 3288473609) (lf 3288473609)) (lf 1387137825643986964) (lf 15101304989) (lf 810733703893778460)) (node (node (lf 101715631349911) (lf 1026940568519524416) (lf 101715631349911) (lf 101715631349911)) (lf 105015911276715) (lf 1941677) (lf 119856968712256)) (node (node (lf 123156108116120) (lf 1026943867457142880) (lf 123156108116120) (lf 123156108116120)) (lf 8412670172896167502018) (lf 1827007) (lf 954848890023739420))) (node (node (node (lf 319495) (lf 1117002670831239220) (lf 319495) (lf 319495)) (lf 26941055082509) (lf 1098995421161226388) (lf 3391829)) (node (node (lf 10403094675) (lf 1116994970222854202) (lf 10403094675) (lf 10403094675)) (lf 31339772698647) (lf 53332287299617) (lf 119855827861568)) (node (node (lf 120409073868947) (lf 112163608674380) (lf 120409073868947) (lf 120409073868947)) (lf 35738356244535) (lf 2007219) (lf 117657945587798)) (node (node (lf 8338730055520019054755) (lf 6051198665889813790732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 110514274869385) (lf 3162383) (lf 819749694476828716))) (node (node (node (lf 106507) (lf 9150593965840568942644) (lf 106507) (lf 106507)) (lf 3288719399) (lf 1108007568553951382) (lf 3391845)) (node (node (lf 86321931657349) (lf 1116994970223198266) (lf 86321931657349) (lf 86321931657349)) (lf 7010591510958326464662) (lf 57731139264581) (lf 119855827992666)) (node (node (lf 121506572230805) (lf 9150548943038434689100) (lf 121506572230805) (lf 121506572230805)) (lf 4765294659) (lf 7986798679) (lf 774704904660156444)) (node (node (lf 99517413499013) (lf 8560027917512914272268) (lf 99517413499013) (lf 99517413499013)) (lf 44535388921925) (lf 3522845) (lf 94565114052652)))) (node (node (node (node (lf 1204357) (lf 9150611975841031946284) (lf 1204357) (lf 1204357)) (node (lf 15637733513) (lf 909817290051633188) (lf 15637733513) (lf 15637733513)) (lf 1513254010252525584) (lf 3473717)) (node (node (lf 253963) (lf 1117002670965456950) (lf 253963) (lf 253963)) (lf 12148170915) (lf 120410684874907) (lf 3252619)) (node (node (lf 10256777044239291965446) (lf 1008922871206674496) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 136901614280857) (lf 1908965) (lf 1116991673835913268)) (node (node (lf 1318945) (lf 1117009263874326612) (lf 1318945) (lf 1318945)) (lf 125907840311491) (lf 1121531563521933496) (lf 1008892084880932892))) (node (node (node (lf 9463472261) (lf 954862082686713908) (lf 9463472261) (lf 9463472261)) (lf 58827831877675) (lf 14698569875) (lf 3227975)) (node (node (lf 5436219409) (lf 9150593966940080570422) (lf 5436219409) (lf 5436219409)) (lf 99517816152213) (lf 1826911) (lf 1008900883591462956)) (node (node (lf 6789122479188201341064) (lf 1026943867054456896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221082) (lf 1941681) (lf 10201415744)) (node (node (lf 2617548835) (lf 1117015860944126048) (lf 2617548835) (lf 2617548835)) (lf 8412670172895966150788) (lf 794689) (lf 8412724189696705167388))) (node (node (node (lf 1368199) (lf 9150503893848021368884) (lf 1368199) (lf 1368199)) (lf 103915728511147) (lf 52232775721031) (lf 3539285)) (node (node (lf 12013723795) (lf 1026930678686318650) (lf 12013723795) (lf 12013723795)) (lf 101717107957927) (lf 123709958095008) (lf 9060565056)) (node (node (lf 981886983818403986) (lf 1008922878186094676) (lf 981886983818403986) (lf 981886983818403986)) (lf 11732412989545260630046) (lf 1859795) (lf 123155503693920)) (node (node (lf 10773348927598900822020) (lf 6789068428839538032652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1044945627757707400) (lf 3293455) (lf 8412535047308448284716))) (node (node (node (lf 1155085) (lf 1116991671688282164) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 53332287348821) (lf 3539301)) (node (node (lf 117108257235077) (lf 119860189937728) (lf 117108257235077) (lf 117108257235077)) (lf 9076653869361651826838) (lf 1603336999258325028) (lf 85772108038172)) (node (node (lf 6936696433977169445004) (lf 9150593979034708475980) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 13624713411) (lf 16712130775) (lf 7822230220953321111580)) (node (node (lf 8412526040113556504708) (lf 8560117989505461846028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1495237412451287052) (lf 3227941) (lf 1117002670294368300)))) (node (node (node (node (lf 1335431) (lf 819754092523339828) (lf 1335431) (lf 1335431)) (node (lf 15637880997) (lf 882796792335859750) (lf 15637880997) (lf 15637880997)) (lf 1728595) (lf 3359035)) (node (node (lf 647215) (lf 7896161326730020814902) (lf 647215) (lf 647215)) (lf 12282388627) (lf 990912328639266970) (lf 3473785)) (node (node (lf 118209782161559) (lf 1117009263874179136) (lf 118209782161559) (lf 118209782161559)) (lf 34638576050203) (lf 1908937) (lf 102264782454842)) (node (node (lf 10625756950164884652048) (lf 1008923971389489238) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 112713432342661) (lf 2007229) (lf 1116978477548437532))) (node (node (node (lf 10000375941) (lf 1026919677798383668) (lf 10000375941) (lf 10000375941)) (lf 11544125602) (lf 1531272257522516036) (lf 3440973)) (node (node (lf 10805715081) (lf 109963645550650) (lf 10805715081) (lf 10805715081)) (lf 9002857885867424759972) (lf 15101321435) (lf 1008905281637974068)) (node (node (lf 828750302635262088) (lf 125351171489856) (lf 828750302635262088) (lf 828750302635262088)) (lf 12685107381) (lf 974931) (lf 123158725328992)) (node (node (lf 11476967587) (lf 1103463281961631756) (lf 11476967587) (lf 11476967587)) (lf 12027736546106338197510) (lf 3383707) (lf 9150611967044938924060))) (node (node (node (lf 1188959098322862084) (lf 954862084163272756) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 97318390243469) (lf 122609976631447) (lf 3440987)) (node (node (lf 7748434236364146507923) (lf 7822338323837052616762) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107859607) (lf 1859683) (lf 116561655423060)) (node (node (lf 15944730714125) (lf 1008926176720978010) (lf 15944730714125) (lf 15944730714125)) (lf 35738356228129) (lf 2040053) (lf 136349643374694)) (node (node (lf 125905692565667) (lf 7453151215494289850380) (lf 125905692565667) (lf 125905692565667)) (lf 1663051) (lf 3293463) (lf 109962706026540))) (node (node (node (lf 95118293082253) (lf 918834384642506806) (lf 95118293082253) (lf 95118293082253)) (lf 11215908654132681342992) (lf 1549291054346977364) (lf 3441003)) (node (node (lf 117110136348821) (lf 13422641216) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136309) (lf 128108474179749) (lf 94568201060396)) (node (node (lf 8117414155484147122316) (lf 1117004865827815500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14161600707) (lf 16577650871) (lf 819740898383806492)) (node (node (lf 10847144912192639614982) (lf 8560172037099036901396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 990904631520952460) (lf 3309863) (lf 8265096202707324796972))))) (node (node (node (node (node (lf 548869) (lf 8043744281021662281772) (lf 548869) (lf 548869)) (node (lf 11208532105) (lf 8560172040397571784730) (lf 11208532105) (lf 11208532105)) (lf 5436465227) (lf 3244337)) (node (node (lf 112711552966797) (lf 1026920777310011446) (lf 112711552966797) (lf 112711552966797)) (lf 1450129) (lf 1558297154224275482) (lf 3482023)) (node (node (lf 7822230218758660702340) (lf 1008918473160097856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12416639157) (lf 9003074085041038983332) (lf 98966247571508)) (node (node (lf 6375612447) (lf 1008922871609426004) (lf 6375612447) (lf 6375612447)) (lf 1613893) (lf 8121032761) (lf 9150404801462079504412))) (node (node (node (lf 873787397950718084) (lf 8264961099116549947444) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099600830600) (lf 882806687940509752) (lf 828759099600830600) (lf 828759099600830600)) (lf 14698586323) (lf 3162431)) (node (node (lf 2214731789) (lf 8043744286519220420662) (lf 2214731789) (lf 2214731789)) (lf 31339638579221) (lf 14832853149) (lf 3416479)) (node (node (lf 963870385950048390) (lf 117654858416192) (lf 963870385950048390) (lf 963870385950048390)) (lf 105016045559963) (lf 1630361895557480490) (lf 112160387203136)) (node (node (lf 123705863938193) (lf 1117012562409209946) (lf 123705863938193) (lf 123705863938193)) (lf 117111747289221) (lf 2023647) (lf 9150503880653881835548))) (node (node (node (lf 13221798021) (lf 954873084245606452) (lf 13221798021) (lf 13221798021)) (lf 26941055131685) (lf 121510330671253) (lf 3244369)) (node (node (lf 1543675923) (lf 1008908577555349562) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 6510338137) (lf 13422878784)) (node (node (lf 102814874558611) (lf 136347495776320) (lf 102814874558611) (lf 102814874558611)) (lf 12684992669) (lf 1666396739890462770) (lf 1117009266021957716)) (node (node (lf 15235080355) (lf 5534689831825006821388) (lf 15235080355) (lf 15235080355)) (lf 117661167575174) (lf 3326217) (lf 8264952087519248678956))) (node (node (node (lf 13490069641) (lf 9150566944242804670516) (lf 13490069641) (lf 13490069641)) (lf 8707709974640019669132) (lf 135804116066455) (lf 3318163)) (node (node (lf 117108257235091) (lf 1008908578226700346) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 15369789603) (lf 116557293109332)) (node (node (lf 88521223397525) (lf 136352864600166) (lf 88521223397525) (lf 88521223397525)) (lf 4362543137) (lf 8121147495) (lf 7822194192156302082076)) (node (node (lf 12148056197) (lf 7453178237092054122508) (lf 12148056197) (lf 12148056197)) (lf 14631403723) (lf 3440925) (lf 1008900880973955116)))) (node (node (node (node (lf 286739) (lf 1008900881645305900) (lf 286739) (lf 286739)) (node (lf 15637815463) (lf 765702102512386084) (lf 15637815463) (lf 15637815463)) (lf 6375989323) (lf 3375413)) (node (node (lf 918828892453732493) (lf 918844287360794678) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959873587) (lf 122610245066955) (lf 3473779)) (node (node (lf 10256632915856606773254) (lf 1117004865827602496) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 136901614297241) (lf 66527500755045) (lf 963869286505037876)) (node (node (lf 4228112407) (lf 1026937270387376212) (lf 4228112407) (lf 4228112407)) (lf 117111478853827) (lf 136905708437736) (lf 918820090991345692))) (node (node (node (lf 2483134469) (lf 837768491032854580) (lf 2483134469) (lf 2483134469)) (lf 1044936280432230536) (lf 14430134467) (lf 3547567)) (node (node (lf 5435957257) (lf 981884781439172662) (lf 5435957257) (lf 5435957257)) (lf 1387139475112755220) (lf 14832804045) (lf 85770967187484)) (node (node (lf 101715094462601) (lf 119853613269056) (lf 101715094462601) (lf 101715094462601)) (lf 105015911276699) (lf 15906676941) (lf 123155503644736)) (node (node (lf 123156108116112) (lf 9150612004428334268512) (lf 123156108116112) (lf 123156108116112)) (lf 7822338331541218279556) (lf 16510599358) (lf 8265105201110486532124))) (node (node (node (lf 581639) (lf 8043699249423435006004) (lf 581639) (lf 581639)) (lf 1351104630041640972) (lf 9003002017000365523092) (lf 3424597)) (node (node (lf 12013707411) (lf 954873084648259642) (lf 12013707411) (lf 12013707411)) (lf 34638307680295) (lf 6510288929) (lf 123151745286151)) (node (node (lf 102265051635858) (lf 1117004871196672076) (lf 102265051635858) (lf 102265051635858)) (lf 96111964126363120197550110) (lf 2023651) (lf 1117010365533585494)) (node (node (lf 1351717) (lf 6124985642184786214924) (lf 1351717) (lf 1351717)) (lf 128106595147913) (lf 3211535) (lf 900819992575393836))) (node (node (node (lf 221195) (lf 1026919678201331764) (lf 221195) (lf 221195)) (lf 4228259887) (lf 1108003719927611542) (lf 3424613)) (node (node (lf 99516339658901) (lf 112163608428608) (lf 99516339658901) (lf 99516339658901)) (lf 9076653869361651925158) (lf 57731139018789) (lf 1117015861950873696)) (node (node (lf 88521223348365) (lf 9150566957436944203852) (lf 88521223348365) (lf 88521223348365)) (lf 5033746499) (lf 7986798647) (lf 774704904928591900)) (node (node (lf 125906229502117) (lf 765688908372852748) (lf 125906229502117) (lf 125906229502117)) (lf 42336231399437) (lf 3178785) (lf 1116987273641459756)))) (node (node (node (node (lf 1335429) (lf 94565114363948) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 909817290588504100) (lf 12416589989) (lf 12416589989)) (lf 12396644407632502292496) (lf 3506485)) (node (node (lf 647179) (lf 8412634131997808754742) (lf 647179) (lf 647179)) (lf 12148170899) (lf 999920078253867210) (lf 3375481)) (node (node (lf 84023517546408279781031942) (lf 1026937269984591936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711622809) (lf 15638241481) (lf 100065759199286)) (node (node (lf 35736342749213) (lf 1117009263874359380) (lf 35736342749213) (lf 35736342749213)) (lf 125908377182403) (lf 136905574121656) (lf 1026906483658850332))) (node (node (node (lf 10000343173) (lf 963869282075672628) (lf 10000343173) (lf 10000343173)) (lf 90067113590792198824411146) (lf 8043744303020015894674) (lf 3260743)) (node (node (lf 9731940489) (lf 9150611981338590085174) (lf 9731940489) (lf 9731940489)) (lf 103916265447573) (lf 53332690034775) (lf 1116987274648551468)) (node (node (lf 720660063086346376) (lf 123152148201536) (lf 720660063086346376) (lf 720660063086346376)) (lf 855787295844155546) (lf 1908913) (lf 136349643374656)) (node (node (lf 2885984291) (lf 1117018059967348836) (lf 2885984291) (lf 2885984291)) (lf 8412670172896167501956) (lf 3187075) (lf 9150593952646429409308))) (node (node (node (lf 1630343) (lf 7896161325630509187124) (lf 1630343) (lf 1630343)) (lf 103915460059301) (lf 48934106488855) (lf 3277145)) (node (node (lf 14161207443) (lf 109963645861946) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 123709958095008) (lf 136348502523968)) (node (node (lf 119859250946194) (lf 1117009269243183188) (lf 119859250946194) (lf 119859250946194)) (lf 12819325111) (lf 1859763) (lf 123155503726688)) (node (node (lf 11611185315) (lf 7010429357724455305228) (lf 11611185315) (lf 11611185315)) (lf 1044945627757707400) (lf 3162391) (lf 819749697295401004))) (node (node (node (lf 42334217805837) (lf 1116991671688314932) (lf 42334217805837) (lf 42334217805837)) (lf 1450033) (lf 66526426882133) (lf 3359079)) (node (node (lf 117110136316053) (lf 123158724870208) (lf 117110136316053) (lf 117110136316053)) (lf 9076653868811560468630) (lf 1603338648727093284) (lf 963856092365504540)) (node (node (lf 8117288054694580748428) (lf 1026932872072429644) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14161584323) (lf 16712130743) (lf 8264952078723155656732)) (node (node (lf 1368103) (lf 909804096448970764) (lf 1368103) (lf 1368103)) (lf 1495239061920055308) (lf 3309861) (lf 8265060173910305767468)))) (node (node (node (node (lf 1597575) (lf 900819993112264756) (lf 1597575) (lf 1597575)) (node (lf 15637717129) (lf 792726998811541546) (lf 15637717129) (lf 15637717129)) (lf 5839167571) (lf 3440955)) (node (node (lf 81605370723245044590002182) (lf 8265096208204882935862) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12550824099) (lf 999919527894007962) (lf 3506553)) (node (node (lf 118209782145171) (lf 981902372551442496) (lf 118209782145171) (lf 118209782145171)) (lf 1414164371814629418) (lf 16712016073) (lf 963872585039921210)) (node (node (lf 87046201075363972919820304) (lf 9150593984532266614870) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 125908377215173) (lf 1941725) (lf 1008916278163537948))) (node (node (node (lf 11074117765) (lf 98962892128308) (lf 11074117765) (lf 11074117765)) (lf 12483657899) (lf 1531272257522515988) (lf 3457357)) (node (node (lf 11879456905) (lf 918836583665762362) (lf 11879456905) (lf 11879456905)) (lf 9002857885867424759956) (lf 15101321431) (lf 1116991672695062580)) (node (node (lf 1269787) (lf 125351439925312) (lf 1269787) (lf 1269787)) (lf 12685107373) (lf 974899) (lf 136352864862328)) (node (node (lf 12013838499) (lf 134700912476192) (lf 12013838499) (lf 12013838499)) (lf 12027736550504854511622) (lf 3178761) (lf 85769021341724))) (node (node (node (lf 145136608681990) (lf 9150539922645040398388) (lf 145136608681990) (lf 145136608681990)) (lf 6936768500368374268044) (lf 118211661586583) (lf 3473755)) (node (node (lf 1220629) (lf 9150503897146556252218) (lf 1220629) (lf 1220629)) (lf 135802102669479) (lf 6913040483) (lf 13422878826)) (node (node (lf 1279039888305635348) (lf 1117012567778066522) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 35738356162593) (lf 2007269) (lf 136349643374698)) (node (node (lf 125906229436579) (lf 666609716033650700) (lf 125906229436579) (lf 125906229436579)) (lf 58829979623499) (lf 3326231) (lf 918828887084367916))) (node (node (node (lf 112710479126669) (lf 954863182198341686) (lf 112710479126669) (lf 112710479126669)) (lf 1369129474381430800) (lf 1794139) (lf 3457387)) (node (node (lf 117110136283269) (lf 136352864600128) (lf 117110136283269) (lf 117110136283269)) (lf 66524816023607) (lf 9003074085041039229124) (lf 963864888458526764)) (node (node (lf 8117414157133615890572) (lf 1117004865827848268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 15235342531) (lf 2039929) (lf 7527091322972686172188)) (node (node (lf 12282290339) (lf 909808493958610964) (lf 12282290339) (lf 12282290339)) (lf 1062962225558880396) (lf 3162411) (lf 8412670155297269645356))))))
set_option maxRecDepth 524288 in
private def p22010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d45518a9d00f12be614882bc95ef0f2c1e24af58af212fc2d74af382560402578c05301452bbe26f84f495db040c08580cf05792bae2128a8e95d30db41dd4ae78196049a572c37707651a9616686a4956707ec00983bc878f118c1e3419d95660672571c28d063d2b86257844a95bf107c1314add8c5e1a8a56dc55d0b492b66312854695af0b1c1ac4ad586e60f22566c46307912b0625785a4954b294c0fa4aa186e60f12131c6770c1d097e13185a104bd05c60b88088952f14ac2d246a986360d62353caa7155d1a8e2df8aae8d372a7c565437786f20ddc2ad42f595962a7c352417789ca009a0b7c16f02ed0bb6176855305e91a562c583048d272a9c565405f8092017a346c04d0d4d16de02785b68d13060c55245fd881617f2343c26f15411a1651688fe83f3060c5604079809a07e2036c06d00f105160378144877b013c1de43bb809e0eea1dfc04f077d07f602681fc822f012c08b411180960442089c04b022504560258114821f012c087467f8aba2b322e9c12d0ba519be34d868c8cd31a6c33745f58d2a17d2317c6a3152d189631786248c3318bc30c46058c5e18122f6c62f0bd9198633486608ca719a432946418cd219022f5c6690bd519e6343867e8c7f1a1c31f46718d0e19c233bc6a90d11199e35486788c931aa433b462d8c5a19222fbc6670bed195e34286568c371a1430d45f38d0a17ca2a3c6930a8d1a4634885468d1f1a3c2a346898d12151a02dc0ab0092016a540c31d031609cc1a741b9809a06e2352c0c900961a922c9c5750b25297e19e8a8094ab010c52f45018abe1402160c56305810b0e2b182c284030154100458f8aba163a225c561089504960298124824f014c093406b80a201aa091c053024513fe2af84fe8a0f157c28345038abe140a282c55f0a0911462b08450889b158422644498ac21122227c561089d0afe2b182be858b158c16242bd8ac60af22cac55d0b290f1e02b83c69467158c52a43c386f60f0a0cdc05514650486029812d0241016e0cd805a80bf133402f4ad381962b4602981208b83170434a86078c0e09fa301c6870c0505de05c81aa82eb05dc2d181748c1317cc342860904fd2b3e2d08538959b15d42c7427d84de02c41af827c9597012402d43c980ae0f22315c6670c55174e02a82dd024107ee02681fa813f174c04f4aab8a3a14e231ac5e10b7d06e613881b88ba30a1405145cd813e2aac088405d813e17342e886a30d2a16fc31a805d07752b2602a80a280bf017c55981a0958f012402ec00700b92b16168800e95872b0c1f443618b821a54303836104fd2b0e00f80a2958301240884471899211c254bc5cd013d1a9e54b81fa8d171a9c3458546954701245514abf954e181a557c04900bd2a8e015805a95430d7c13f45fd89921062007c0491546199c2fe81f9001e00145504aa3809217142ee8aae8c531a143144631813e2a8c0d045cf8d2a18c20a1c31d013e173c0a14471813e106423885cc83372acc0cd44b7884612dc243423780e208da55ec79b0b661f0a32dc6a70cb517562ea809e8c9b1a9c3264abb851a0aaa55cc28d06412ade14682a8952302e454845bb816e16ea55ac05305b604822ffc6a30bfd17ee34a85fa956717c4553c6950b812a6e025809f1556045a30ec6a90c3917e62a38a9b0cd516ee01a80888b6f17e42fe85b70b7616fc31c8aa69563174404f4aa7954e01722ecc6950c6916e602580ad013e17342e885b70b7216fc2ec8aaf80b6000c0874aa99552027a556c6950bb12aae2ec86950ba12aa62e985db021d182e2dd860a954f001c1de4a9182de2a422ebc6a30bad2a96025802b01562a4e02d809f152616fa2f1c6850bc52a7654e85f88d4b062408746338d4617e22f0c6a30c65173e2f086a50b9d2a8e54985ee9543043c02d8a9f8bae2a7635185be95371aa43444a998b7617f233dc6a70cf52a5e2fe809f0b7617520dcc1b903f12a56069815695271a8c2e64a91807a0222547c561073212bc2244a83950618722c9c5610b2507160e281c70ab52a3608e82f2951701fc2024a898282057a308c6a70c212a1e2b18291057d0c561a080ef0aba0a4c18a82be950b158421284b101e2112a541c6a90c1d2a062b0829301ee0afa53fc421087d29d62ae857314e91a3634685468cb3179c327c69b0c9d16462ae851b0b2116f62de8659090929f633086690c4529ee3258a798d52196253bc55d14eb146c2c74a738aba14642c74a718a8e197434d868c94df0cd419b829f047929b62f386138d36184a535c021004613a2534c4b300fe069c0bd4a67839608f2532c41f0879298e00a8023075d06fe0df81bd0671298619c81bd0479297e15a80cf020129761bd83e294b70dec1f44a59867e0ce252bc4630985189e3518626878b015c1e245db8d0a176a52ac33d05260af2529c1bf0382156a1e1c057078529460688436949f12ac2004417880e105a332c6a30cc92936255840494971fbc19f88cc8b2f15742cb4a498aba15cc2c944718d461912235c4710aa211aa523c56303d2141a0efc1f303be009a522c5330a9612cc1a385a4948712cc2d24a41838608ea336c6a70cd928fe2a58533147b12ac2d24a3b87be122251cc0db02a128de214842b004d28d6147834d063d28ce0e18200946312dc517c423090928b6479847911ed) (ReplayFast.packedGroup 6 0x129419f8331193716942a485ae982312b460841438316050a02fc0af00bd2b1e0578ac6993310b45a84baf809a2eba5d5c40b17550d5613983549647155c5914c4f805e313a240c18d090130162b08c04962b063c58a4c978a5614e22fec0b30bf91a1e05886869913129c6444c69894631a25c1c345170530f62598c3c9747129c5d14c0181de300264ac52d0a5631f41f383e5190e00640484c938a3a0f12648c51d13f1323e1f383e5084e0dd42274c8d80ce32025a7c3e707ca00941c08b4f0481322e19884989913052c24d4c878b42167c642c14b190712642ac8338990314741ea4c7f8b3e134a63ec23d004a0f9263dc0510145093e0e8824e98d3052c6344c7985320bba591c33506760cfc5334171817205c2573c293067a0cd2092c12515ce04f213ec24704f916de59185b698ef15e421684c108d131d6260810a98e70e245d04c718952112a637c0c109b11c2639283010e1131b6266841898d706d413a8078963702dc58d4129806e032c094810298d3109c24c4c67838608f21c5c57908d100ce01984ef071530a61a18c2880b7061402d4b1381960b5c5894c6598ca245423b893a98cb11d423c891c98c706ec10045f5808202222e5c4b302fd074e2e585f503a53186257844e98bf05a40454c5d884210f262dc49302a131661638b8e98af15542254c5581562b2a629c4a50801311662286d098a315542274c4f849a01b2626c1b500f128d611a8a3498970d040a84c4983a20abc623cbd909ed163e2b9858e985715ec615419d833a2a8a622c5b30ddd310e2aa854f08dd290e2b18a42958b09d45624c41895e2d8261fc5d7021d2f862af8be0987b14cc04384049863007c6184bb583122ed261dc5b10b6a1b5a61cc1d109ed30c629583e4861b0c346184b23802600145914c378a62169261ac263055130ce5b98b86986315dc2ca4c2f867a1692521c345148530b625385a498570154029835705320bda614c53103de2dc415e4ac78b8618dc56383ba964306145904c278afa2c122dbc5b703f53096121823d0532308e19f83348d271a4c3234c21806a02dc0354c1f8032007c0128a37089930761ad827e98370d0452144818902051208bc1890192045a60cc42f182f0e0c2ad4c1589262972609cc0f0ab530461a3817b163a03340ab4c0f87060f9226acb4509a9303633c8520981719e432f4c09964a293a603c6670c1d1a861ee852089db183c30c86770d4213b42c6497789c2138c4bb4c05884a15f42ad4c038aee0c342c84bcb89c213c229ec53d0a7e2f2a600c30917212ffe320867296db184c3348b6d05552ff62708b7796ee14825fdc29701d60b0a5fcc4e117ef19ac5fac6670a412fce1a38533010e09925f8c3910746009a32cc1650cb211025f7c04101212fb62708beb89e62dce5b9867497d301a41184be787122f963488be38ca610f25f0c5290b492f7e1ef8a3097bb12cc2004bdb89e62f66338861497af0a2c1554bd589c213ca5e9c3df0a412f4627082350a452f3e1ef8484979b138411a83df0a4d2f2e21f82ab1793186432a4bc7884628ea5e2c4b50b5d2f0e25a8486862f0c5c5de46218cf218825e0c67109e1280e11a814114052efe25f84d8977b15d42c84bbb8392072c2ad4bb98ab6072c19c4bb786e62bda5dac0c90b992ece1f283e9094a042a5d8c073081e18ba5d7c27503262ac25d6c0f305890df622f837d07912eae26284b897530cc40a74ba78182028a129c253047706f411d41b1835606c45d2c4ad0b5a134a5d1c42d169d2e8627084f4973f246c2d98996973b193c33e46358c6a0eea5cdc0b913bd279e1ef89e69733015c05140c7818e03244e445cd809617325cbc047004d2e5604082649727034c0934b9185220d1415f4b8f86620d625c6c33104752e2e05d808c971312a426d4b8789be13ca5c2c41f08ea10fa26ac4ad09a92e0e07782be970312a42d24b7f89521122085c42d09310416085801502092df62138a8e96f7109c2244b7986f60f125bbc4f116eb19a433e4b538a5214e21dbcb5307e90eb61d68019076d2dce30c82a896e3155c2824b6f8946109c2254b6d8a8613c25b5c64d0cda13c42a0843c96d3109c2274b6783de0b0a5b2c51309fd2d8e212844c96c310942254b5f85220b02300c6670c012d761d2850496b72a0c55d4b598afa04741784b57894e2d3a5aac06907b52d4e333863a96a315f408e846c969f052c24c4b4d89ce009a0bbc4e702ed2d2e213849696930cfc2d24b4789ae2d160d380a2968703040d541618bda05845a0c19509ad2cfe07e82c2967b03c42254b3b965a135a59cc0e102c52cde19385a4966b18fc32f4b33851a0c8a598c4e10a4d2cbe21084888c73013431c85d915322ac400581fa965b02e40514b2b8b42168c1fd4b29894a1272593c04101150d5618e8354964b0f9c1f4837514992c8e31a83bc964309bc1af834e963f02b45654b1d895a05fa31ac63515952c6e01a808a963310b424b4b1781a6053a201c533080512462488a38962b0b2c0874b1382562b42588c55b14a6009c27281f4961f0c2c0934b0d885a128425d849681b7053c0a980db092d2c2e01183c8961313a42ad4b0789621692582c37f06fa156a0a1c07104e6050a581c34505792c0625583fa95ff2b6418f4afd897e134a57dc4250891016e1ae805a953b)) (q (ReplayFast.packedGroup 6 0x214c27088690712343403b87eb0f9a143c65e8bd9179521a6485887d0fbe143c65e81d117b5214e07088870fd2242449e828b0ad632f403b84e310a3183c30b86770bd6342a3e3c3dd0f8e1f2642987c910de21cc1c4807709be0fd431e866909e21434287858f10ed1f1e1ee8d1710d2138442883890f8e01dc1fa8bf50c751f1e3e587c5194e16d41f28d190f8d214642a8833194e16d41f288511a330e042508499064e2b6a434c83d10e216d42ae8573194e21a41f284a107020e0c56d83250ab5345e2d98833107a1f1441f80770712143c1fa8bff1795345601f80909a2707441458d1185fa2dcc6394d0f85160bf41544c85894e0d046424c178702305a686c0e107ea18f4321864f0bda1104685cb39083a04fc24c4d09916e0bec4a04d07892a0f92671c4990a96169242dc4a110b52cee13b85388d23074414582ac876f1f2c438885500ee0e241db8b30892b0e0c1ba851509fd123601f808a84af125424683e5003e174412b448d867e12542468691195e2cec65b4691867e12542468691167632d2348c33f0d220f746608b3b19a6338c682ccef19db16c42d9879499c7038467d8c9b1a0222341458ced19c62502676cced18e6340e5ec82ac9a0303842da89b3116a138c67fc2fb19fb33cc5eb4cfb81c216c42d98cf9910a24dc67bccbd19eb138c679cc0d0c2933c633986750c32194c645cc8b055933b60e7828304c132ce1808cb2967712841f2801f0ba22cec1324ce3850607941304c8b8a8a11025b6c6530885123624a833f16da12346458cd696db125419f848d16d933661c184e896db2db42af8ce3196a2db42af8ce30d220f741198cd31982066c66c8cef01c233c42da89b3116a138c14582fb19da149a678c945111a138c14585270cfa184c5eb82ad05f2073c1418515045133662d885b3126e1e5444284e301c232f4603852696db08cc24a869107ba33046458b6d196b33642d88cb496db334c5b68c9b19d60384677c7b70b6a1e72675cceb127622d44d7828b05f62cc4676cc07055533ae2da894116620e2433e86810c9e19042218ce989960fca64dc90f0b6a25d2645c33f0942338c64d854b19152db62d985b119a624d43ca8885126e241c598838901c20bf42878b6d0cf9339e58d826899c712845a44c13886a053424c448d8aba15cc6538adb065a12346094cc186ae2e562bd85ae8da70e2453246af86f60f92348c4a70296330224ac33f094a042c6428473821611cc665833f172911ce08584a51692157c19f854d066615246418495027e2b6c1ab8b9500a6015c61d8ce508e601d467186910b66134c37746918da61b5c35786d50d821b2436584e116720a2c2b5841f0bd61a42671c6b90b661afa0eec5d119c607741304ce585060992671c5d1004e02141324b958ba22e540514ce18af2156a66dc02307d132761ba844894fb19f43348bca8a4b053411c84af0146009c04083a70809042e08585251939159653e83228a4b159419f852519b6152451e8cd7995e32da2b2c56519ad337e25584d299bb15d453b4565867e08cc1ee852519b615242b285790af628f466e85b10b6622144908939126e0a2c20f84e304b5337666c8ae30b6a26944d988b50842138c145825a95c724cc4a2893b125222342108ae299b7332c2d783e9065a0e041c183750ab6028c2cd8081080933664a385b51369335e665852519a612ac26b8b2d1649334e6698cd58b6216cc41d4cd390da16d44214cd190ee16cc4204ccf979210f2666c30105fa221a665c01f07d133262178026998f068c0834cc587060fa2661c6530ce53276121802507d12e761c384fe970b0bc457fc0d302a12b8e518828b09c629c253dc6990c2219341558545087d29165ce843e936330641f4499d83ca141a292c55d07d20e041c18524930f11e44a848e594a2156a470c027054210c42ad48cb88422cbc53d843c90d7038437a45258ae6156c19685ae84af146c29c410b84ae042a092c1250275095e12b8087068e090c00e81bd0ba209a212bc4a50296291424c410b993a042c25284990aa2330c25283dd046616bc1a584d304ae149443546258b6a261a292c5250d06189457188e10b6a2302435c8350b6a216a12bc9890b6a246a085cc9d0216095a12dc66f0cfa149a12ac1bd0a09042e661825b07ba129408584990a96154411985a50b5e09541a584d30a4a19f4341864f0c4a2b8c43588cb0b6616d4474851911a5232e463878901c22e12435c8c30b6a239212dc3dd094a042c24c841d0a96169412a825b09a608cc292886b0b6616d443688490a33146464b486b8cfa193c41d883708ea10f41c3840484af327466184a50932042c43585550aa2152c20e84a509a6095a2c8c2f90b21095e25282330b4a16bc12b834b11961414280839b0a2223f4473c5b50b6626d2465c8cb0b6a267447389b115fe26b2465c8cb124e24fc4a18aff851a15b426f8afe90d7129426988410b6a21aa661c4a5198312642a58b48997f0bec5eb4cbd85fa2f5a0f8c3a903e2141265dc51307360f52654c66f0cf9327664e8ca8997300740514cb7931616cc48a4cb58b6624e2659c2fd111532c60cc815e995f16d42d8891c995b14542834cab8386090a654c2430042053a653c5730b5d329623d847512b5328e28a85008e8711e43a14ca18766327e28e8c96993b) (q (ReplayFast.packedGroup 6 0x1e162d989948ed71b741ee84e30a4219f4309876d039e14543fe46bd803e129428c810904ae0f7435e891712361dbc3f046bd803e14640848cc104ae1dac40186e7131e264c45180a303a2137c3b686150ce213cc28686bc8ed7129466083dd0ed6329c56d8327093210743c2828b0f721dbc4c684e30f311ee63ff880109c21e662b788928f0b0f743e8876f11411dae1ee876b0ede16cc4c8476f89c207442908b750efd1dae2d988048d7716cc4524519821220d435d85b3113e217a084c01f094a304c12b81090f5614643bb88fd0b6625a228cc4a50abe169428c878119820f743b7876b0f721e4c3cc87850ef91ee62af85a50a32330407087770f4223ec3d4c28b01c2138c2b785210cfa184c3378cbd083e24a23d0c88d11122204271841f08ee26123c1c0e10fde1fac3e687e3197a15ac271828b15bd1dae252855f0b4a14643c08cc107ba1e0c3b585b30f821e1c3d8878589c615bc145841f11251e0e2528cc107ba1ddc2d984d31a011dde288858e8edf12942af85a5101e1dae2888ca70b2e0c9c24c85550a021ab610b85388a3315e463a83270b5d042600f84a50f02330412b851902121de43b787bb0f361efc3c281d109be1db430a86710c0613cc27a850f070e1e843d487c2821312943c083dd0d5a042427085210cfa19a43b5896b0ec51dae2da896b09a61daa084c78119821ee43c1879709c615bc14585b30a421ef433e8ca715b6042433746ad8d5a1dcc2d985b50ef61ddc28d84d70d232e9c29c4519803e1294660825707ba146407086910fae1f3c3f689431116074426f856f05160ab430a860f0ce219dc5c3841f0a1a143c493867f128d1f3e0708cc1094a16d440b8573194e2b6c1938499083a1f3c0e88887197e1854338858f14e614345c38964910f134c459481789a632d23ebc93f0b6a134c4d647cf902e1f5c3b4c4df0ade0a2c1318cbe8d2303842528cc10d2215cc6538adb064e126420e87cf110e1384290867d0c261da40e88a730fb9221e49e888709c615bc1458893995214823e7c5730afe038466085b511261384290867d0c261da465f81d114e61f3a449c0e1112632fc30a86790a42138c26989aa930b2914290497b89c6216e145856f0ced1a46070885b12f61384290867d0c2619a44c287ef0d2222324c2c0e1197a25ac3e6497b928224f467b888690b703842d9885b09c2148433e86130cd232fc3ec896b83a21dfa42dc9b71a1222dc2718cfc8a33129442d84d30a321ae444fc0a3112f146c35ec2870a7114662da86bd01462124143851890b71294407c4d319a51ff6283850107522d323eac28b05511f1e28a85388f5712941cd85130f5613fc283834102961eb62ab8a608f570e6c289840509fe16ec2ab8cbb00ae157c1cd8513080a13fc28385550a9e00fc58847a98a32101413b807504a11e9645a838310211e061a0814b19c51dfe2708ba109e60e1c28684050a7201d413b85210c0209420bdc07f02f6331c0be477598ce31e23b4c591055d161e2c384f28ecf0a1c051432584962cc200fc25707ba33043e38d07003e0c943b387ad0f561e043c887a90eea1d860e884e3112d0c9612b8d07003e33043b08325100625ac4c988a3131e246c0e8807709be1db430a86710c0613cc128850d16750c9666083dd064a245c3f0887f03a20a2c5fa861505520be417e8a4912390c9666083dd0b660c942da876903a22fd430a876d114a1f5444f476d85160bec1544769900a1f543fe438385160bec0e882a8864b26442ae8573194e0f941c083830ab60c9456d84a10b6a26123b0cd07003e20d42d9885f0aba15cc65383e507020e0c2ad83250b6a216c56d401f84ae1f1c660801f101e1d843d2876f0f7e1e143dd879b0712074426f828b05f61d965b984f48ec31f1c1ee87610f2e1d8c3c784e10ed11d861ee8cc10f8e25ec35785b50efe13843b28bf50ec21da60e88bf718e51d863b687610ade0a2c3478c77083e1da23bfc7c70f7a1f543da476589c21d943bf81d1112d25ee2d987970ec625ce3c78d130ef9203e3e387730b6616d43bd87d50eed1f1e2538b4f1909007e12b83dd0f8e007c407890d0fda24fc4a1838903a201dc26f889987ea2ffc27a480f87ba33043e980e10b6a31f444c8389101e01dc68683f5094218f44598613197d203e40d87d5101d2266660889912f625fc4b9828b197e15bc26f8ca7094218642a38adb021310740844c7d93721f544d647d38afe1f4c2d98cb5121a1fb4250886f871201dc68647d38b6624fa00fc2570f8e038466086af07ba21bc00f87d30fee0e245fa86150ca211042a2841f18ee0ab40e887e28fef138443e87df0516074467982ac8fa7330435783dd0fee0e245fa86150ca211042a2841f18ee0aac15682fb03a21f4a5fac4e118191fde2da84e119820f743fb81d1121615742b983e507020e0c2ad8521051219f44bbc6130559242e44d889785160bec67982a88fef1fe43fb87d5994e12841f28adb070204261938498803f0f7466082570f8e038443987d500ee056463e83e5004a007c0118019014607d40488109139a27441238851850e274a409c0e11a1226dc45b8d0109c615bc1458bd7094221423eac81319ea1f52439c97719e621ca449c8b711261fa62b98a728fab1f5465f87e890e7225c65f890890df03842d98cfb0942) (ReplayFast.packedGroup 6 0x221e18082fb0e3521ce17e83010e2d21be45a82fb127521a62b4856b1151217614c83570af61edc17b48538666299c2ad48178abe0a7c273855a864f12c41934813827e28ea3d6c4ff0f5a141a407c2fd06022212400c55f0a5e306a3e9c57705320d04199833518ce051c3e947ff85320d5c19a47a18466189614c835706650f562dd83d483bb07741f381dd0f42007a193c0f108a1077600f84a309a6007c251856103ba18940ee801f0946109c24c852b15b60c9c65341dd83ba32d23fec52d16911fde5ec8b8683bb007c0ee83e70f4312bc1f48381193907760ee801f0ac2109c25184990ae6189429587a08faf128c5bd47d385ee31e41878122876f0e9422441dd803e153c0ee83b707cd1e963ac85b50e6d1dbe4068933070622c23b5c7a512750ede1db8cd2892b10a41f443b783ba0edc00f852b0ac212bc2d28b49092a0f74660878706361dac2da876f14951dae295893b102222d40e8876a8fa326942da89328f9f00f405d8088876f007c1db854f19a51ede63383328eff08f419c477b8b661b762d8872e8bd301a46404525853230121dbc1dd07ce007c1db801f095e14ac29284e10ac233045a485b30b6224dc3f388850a1e074414582fd17d514960ee852507cd153e25484d28a4b007c1db84950f090ede25784d286cf184c33482ad0dba13d20eec3b70f5614941db8529003e109c2518499027e304c63483dd07c20e9422780df06ce1afc421877b10ea0774271877f10da32c460685e886cf007c2518525076e14a42b08b49074a109c251844f0a5231a41ee877f0a9e0d9c341c5b50f6d153e2518529074a109c22780df093215844a284e30f4233042a7888d0a422d74145867d039e25da1b3c4a30a520e94213844f0efe037c24c813f07ba16d435d87cf0cfa1a0c30985ed055e0d9c0af47cf9366138c29046bb8a52073c656468189ce076c2804525876e14a400f84a3084e0f7435d83e1074a113c06f85b30a4a1a043bf85b1198233e2340c5290d0114961d284270946113c24c852918261ae40ee877f19a50776294833f0a4a07723d0cb370b5d1dfe26b8a9114991aee3d583b7803e1aec25183b7101e1dfc3d084a30fa21f3c3f747d18946134c2da88110f9f14ac1ee876e8f43007c63484a3076e134c677801f084e128c3bf84e10d760edc40783dd0f9e243c3d087ee8f9f007c21384a309a61dfc27086bb076e203c1ee85b5102225d43d0c1d100ee22643ccc38708911dfe00f84a3076e134c3c343b7803e128c26986bb0efe16cc3c285b119821f9c49b83b711091dfe00f84a3101d1b761c380df089d1aee2968681803e128c2b08b4888e7037c5b741618946109c085c0470086113a00fc7990a561a04085801f0d76157460d84731236058436e46bb8d02042c5cf438b8b66246a085c7990216007c66587a084ab095411e410b8d02007c1c586bb123a12543408cc1003e0f9c08586bc8d77007c24a838b19821a0400f83dd07ce14ac08586bb0b6616d44c8880513160744255876b8ed61dfa3e5c28304d10e2e1c58681803e332c34087a107cd1a063cc8cdf0d011f261458c348d0332d43408cdf0f311efe5e58be30ce51eee2d184ad02a20ce23dcc3890a211ece210841f13311ec62d184d28d03007c34084958a5212523d5c5291a0d1a0600f8ccb0f321a043d0c7a101451ea617c850d0b2d1e8629588968d03007c52d86810af20fa41c084688f0f26bc2da89408d03334c00f87991982332c1ee83e906ea1eac3c384e10a421a0433087b90f421ec43db8a310f651e860708d010f421ea44a247b999f633b23c3c7850f0e26dc2b788b68f5714ac3d3c0a309662a2a085c52b003e332c2e8810a8f33007c1f347878f0a26bc2da8ae28f0b16c42d98934864b18fc33c8c73064a0fd23c1c3891299095627382548ef3011c1d9477187122daa085c47302162fca3b0c06907b105860b083e6892b12541f441618956135c2558adb07d22c9400c8170803f0f7400f85990b3e14b4294852b02c23304312876110ba1af44cb476187161af44ca88a5100a26443b0891c8d7b16cc3f08917123221fc1dbc1d10a1e0a2c17e8c328717217c2d9883482c3007c29585290a5a167c2cc83dd0c4a190c0b0838b157a1f4c4bf89b910de206a1c5c7c90ef1058600f852d0a56190c2cf85990c4a33042948161076e0e2c35e87bd0f4e1e1c3ce81d118e61dae5ec876c8d7b16cc4b987968c87167c5a78c86871733042958529192a30c429685a10b3e0f7432187f90ee2321c0a5817d071608cc06f8cea8c8714b42d985b10ec60e2c3f343b78b3e166429586251862334c1c5877b0b661dca1c5c59f168d058600f859f0b3214ac3128cc10d5e14a429683dd02c203841c583b70c8613840e8886f12161fda321c0e110e6250403b8812876f03842d9885309c221bc434438b81c20e2c40a87d90fde138467f438b8b661e0c216838a82c314ac294852d0b42167c35e8d1719a6215443883b700ee0e2411983f51906190c09f81608d7b345c3e546258ae6329c1f28c0f07021264197855a8a3308cc598451181c233c45d0425796da19ca084c5750b21007e12b801f07c2129460981090a321af43d586250dce246c05185b3132e144429c80c109ae1b762da89888c4b23c466088910dba028c3b587850a2214e406084d70c49)))) (q (q (ReplayFast.packedGroup 6 0x133e2d987e689970fcc192817b131a0e8c149856314ea0d0465a85b309c22f8c49587d316da10841c48585101613c406f866b058629e44098a6087e70e8c53a8cb6864b05ec4c683a30af229d44c589a512ee0c9453a89b509c20d041f9886d0b5e12d4537813f090e197432f86130cf21dac3d0852287e7158c573813f17c622bc3e94325874629d44da84e102f626344bb8357116a0c94436876b0516183c33b856f13650c961d18a75136a13844c5817b131a269440883410ac62f8c3e983df07120fcc09f8b2f0cba197c334832487e70a4c4bb89b50672298411982c30a4e037c33e864f12e50e8e2d883a302f62ffc2da83f3084229d44c6857903b60d044a385af096a29bc09f84871826197c2a68679066608cc4d643f394ea26343e843a394ea303453a817b131a2ffc1f987d10b6a10841ab8843128e22340e8828b09c21cdc2658bd50cd60e8c33b44cb86ae223436b84210a1a306c26384cf099626fc48783df0b7a31ca4dfcbe3192e2e9c4df4c1b89c2108460d4c31871231cc6618c5c983714344a2856f17ca23fc1c38b5487e716c41f94c1389c224cc5f188af121d30362da87ee87e70a4c2b1898d14ea0d0465a85b50fa22f8c210890f0a320f7c1c484c709960fcc2424beb97c625ba53eca7d166d28c617f82f917061ca2277c28b05fa19dc5f284ed0d2e0aa4277858c90d30a2c17e8c348ddf2dac32e417b94ea1bbc0bd8cb5196e334c2708a3112ca2fac2d988690fce248444281d1083e1f225f5c99f083e12da518c3410ffe052c5fa44b7916a2dcc3b5417b8dde29d45ff8c3b196a16c42da8cd309c224a4632841f17d624cc5fa888d05162dac518865d07be12dc64d813f02f52fae20f834102962fac3ff890f111a0e2414588a98ae22f920bdcbe30a9a22a425983410efe005c0bd80a297ff29d46574bf5898633025f5cbe30a9a052c253834111521dfc00b817b19711bbe53a83410ac60a4c3778beb17c632dc5fa85b30eb22fde1888b8297eb24e44908c6516d91d2623b8748969f19b43268bd5169e10fa5f5c6ef0526158c53a8341195e16c42da8be3126624a44a3890f18ca14625f1c52b18351bbe1a0814b15ce129c2b185a50a5616b437747998c2a19c43cc8ba097732f24220485d90ba2e825d1c63b0c1d2e7e1ef8a3096f7194c62e47a997b22e82347c1d10a8f0a2c270841f0ae2151c34786190ce20aa43d48bd4966b330c5d043f3966a0fca518c571084628c22dec5bd0cd522be1ef88ae8f6f0a643db8c7891530d0401088a896eb19ac5ea4b738ae2098e145826296db24ac28c890696d70a2c2b8866e94e304fc0bc4a3194e228c25b2c4df0d152d3e06f81cf05852d362588afa96770e1c27a4adb8a562b6a59bc4e10a452c465dc877e8edb1db45ec8bd4951707445f649ad8a461384271893c8a3f147c2cb499387320c9a4a6cc1707d122be597888f98161482405c44119862f2a3b2c8af10160bec0e88764908b14342c747f18fe2223c1c1884491970c4c524451987be0e2462e88cb0ca204fc33c85190671250e28f867e90031dfc19c80211001217653c866a901f2c141e44801804a10dc5dd47778712317466184f684ab0e243df41db86821ddc0ed82931002250c5f0825502da25323e9cc9b0f5b16cc48346ef894e052c321849a84ab14a412a851313251b462178ce08d7707a4281463b94f2121a0f9c0f903e60b0a2c0ca4b008205f21c8c34105320d5c42e862519821f4c533845d19c1076e0ed84a706822f8212ac2550671076e0ed8cd2855714a45b241db83b61f442d885b31255076e400898503b626b41c885b512860d046578c9b196a30ec44684210a260aac1ef828b027e28ec32f863f0b020e1c67488ca8b0314a458883a38ade25121c8c9ad116a0a2c3778943068221bc2948513055604fc0a38a8b0cba184c15481cf0d7614042738bf08557144c29489930f5a0a7c1508bf083b70aac2c48581130a16c465a89ad10022cdc21085b30682221436887e7120e14a4289828b07be2c441c383a3072218ec45981db09ba1402155c985196a26b44008b37084216cc2d88341110a203c48385290a260a2c2b583df16220e1c1554b378b6616c44a1891496231eb427f813f09ba29c451d4ae3823a217256fcbc5090d2af62948506930b26142da85b111fd26164c289608c7719dc337860f0c7619f415483f50496149a4c2c5b311ed0aae1a08c5d1196194432a8653027e18fc30c869f130a0fd415582a90b1a01d406f81cf0a1a05f42cf8500951725d44bb89a5147626d2525c17902fa02e40464a45884228ea12ac255047a005c01283ae935b0d042af89ab90ba18942bd82991982299c261845d0ab5264e4c28a610a01263e28a81eb83d6141a4c6c4c1174526261ca8504930f0c0443f482790760bfc41349858aae139c3bf4977934a10844c549738882262a4b5c7090e7d1c1643987050e0e0bfc38a482190be20d417f882092cb203c437495592aa32944c3895692b3225c199495592aa258423b895890e721cc4438736803f007c1fd494d83d20b0a4a1c34109622f82387c71108f21c3a4a0c897066924ee23c873a9217109467048b38682225c01388a9828e1dfa450c341113f1ffc0a38341024621723bac3570af62174199812d0ee9225e14f82a1004d224e2b585691101) (q (ReplayFast.packedGroup 6 0x21fc2b58a310d621a642c6850f12311ac61ef83410cb619ec598823307460ce4488813f178d1a3e034813c8cbb133c15e46438842107c48f438382f60d5c57a8642803f007c32e83828c4b0e244a743838a9a2f8c14c8293051215640bd84ad0aba1a3c359838315fa18921c1c81b12fe26a445d894707120e0a312c4e10d62108435b88090ff218943ec46b7884213840e885470712226c487826312d91ace42a8877105a219c1c484e108422f942b788748d1f05ec374885f0a921a3a358c999083e1b52347c981100a265c452891d1306108c3cc465d8aa629da312c38911510e0e1c18bc918b9157625e8b568a9312b425f8b46803f10f400f4547966a31720d8c1a5036110f60bd83a3897e0c5625684d284ab05ec1a0814b04aa00743bf42558682052c1d1401f8682007c2b9857b04aa0c5432f843d0cba26044028997123a1e64452443d8ae6095418a8341087a15742a38bf70ebd151e1a0851917ee15cc3a0443d8ae6151a18ac57b0ae6161449989a9130620344cc88b109c2107c1318314872312d45a042558a922f8a00fc17b095a0d0400f82550722197c21e86250ede197632e881b128e25fc45d8389199e0e0a32ec4e10a32243c3fc896d04c6226a312c17b068212b44c08805132e247427082630ede229221ec01f04aa0e4432f858502f60d042a3855d0ac6200409f8625068214641c486f3087a1354347864a8c4b12b437286b48abb215428c8cd08a8f217c5fb8746872316144d48983101a26644b784e1083e0e2421e86510ce213d40e8831590ce2fdc3a842558b0a05ec1a0855d0722200409f8a7304aa0c542a386250842108c4a84625862a0a940bd834114e616142ae8801027e0e4431286b70682146435884b5090e197430987f08c4b189440187810dce183c26a868f94f22f0a312c68f0cba184c31287fb07062272347ca3b090e1b8c3a5462589c22dac44845478a8e12b4312868f0d691896480891b10fe244451d84e10ddd0c5618a86250842108c46588568c4b05ec1a08a730b0a1574400813f0c4a1acc35bc783087a192c53c8487096a1b7c26a46b382f60d0453985850aba200409f83910a321ac425a84870cba184c46587f08d631b6c26a462594e6232c42345478842108c48843158a8e189442083150e6918961a085190dad151e53988f084ab05ec53985850aba0e4412a854712a61ac435985410a8a107c3b288a7100e0bec0e886248d6710f432886710d6e1bb435981d117411ade25686b48a8f24c448987e503a2151a12ac5851196213c432886110b2107c42282548d630e244a4401f8b0a05ec35887750cbe2f8c2b185990d7e007c365817b0ae21bcc35b86c50dd61e6627082628ae3028c03fc07f1811098e2b882630705007e0bd87750cbe2f8c2b185990d7e12b448e894712521384365888d0ae20a2c5b58be50cba0e1c00f46cb82f60d04256876e8d7f217c35f86cb027e135425a84870cba193c62e83870f4d1dd61f5858502f612b41a089a913062664270841f17d6158c43386d50edf22843ba84da8dab22c45b9876e8d970d041d146b182f60d042568ada8d1f1ac436a86c10d1e1b2a2a3c8830a8e247a3c0c8a30706246a3a5c4b509a91b5e46588328d6b2d1426d465f8842108c4c04643980222822d5c16709b516160bd8341095a052c25e877f19121e0400e8643074729a405141db8962112a0bdc17b03b60e8c53a8785135d12de6058a3a87f311e43a543a38b620e8c0bdca75196a0fe425b82a1053e0a242ac817b0962112c22480df01f60e1c2d585850d6a009c1c787f28c4b1ea415443f987f229d465a458583a2340c5d043f98b6205ec1fc8a85096e0a64144855914ea16ac43989730b090fe60bd84e1096e0a642a6828914ea16ac2da89290fde22345f18c9b07f22e7c3e843f9896e1564258828903a20a6453a8341029612741fc80f110e616121fcc4b1089e05f41fc8c8e8b0b12c42c245ab896e0a4c42145858f320aa225bca75196a05ec2d5865f0dae12c42b08a7509c212dc2d987e712562f8c0e887d307be1614212862512ca26b22c2c5b312562fd449084230b0912de270817b0b56197c36b84b10ac229d440881d1134a2f8c4ba83df096e1094312886f135912de4d284e1133e2fd421184b68ed714ac1cc83fa89df15ac277465f82f629d466984b10dae29d41a080fd0586311432f46d78b621daa312cc2b180a109454284b10ac215f41a086250dae072c07d844906ee22ca3b5c17b0f4211fc2b08341135605ec4578425150a1e84258856114ea1dac6698873196a16d42708be30fde326c0e883df135b263433e8520931b19a430982af0552037c2a18b3b089d22be3d0847f17ea29d43b587a1115e32d24b9c1d1181922be421817b0ac229d427085b517c624a44468c9b05162e7a421ca7519a5204e1ab857b0f6d1f2649982fb11611e860bd8a750fa216ae0a58341066a15842138c690b562c423b5c17b14ea0d0407e82c3096230ec32f46d789622d84450465f83ce076451b844a899f07640f38026899729840b382be803f14ac00f83fb096a0f7424243f38a5610120bdc17b03b61e140bd83a383b629d43c343258bf22e1a0bdc3250746133c1d184cb07e60c940bd898d14ea0d0465a85b319a6138449581d108421614571872e8b0b22144b2856b0f91) (ReplayFast.packedGroup 6 0x2d462048c6c968f011c1da495187da25425a0c69308312cf647c8b3b8b66258a1d9c3750765036606c814e966f138c5e94b35895a1ac2587c13d161e04da58bc07701c20592583c41f08ee10fa57cc39f15f5223e1ef888f09092bce2d0828315552b9e25783a518a21f32571c0230866053c5944959867e2b8c11c895895c7009c0a6894095b7099c05d808a958f0d0c0f08260910b16c44424ac387122f2a55fcb1708d92aa617e8301110129de53b899e83fb06d40fe4a8d8b6620da53bc5b5125129ce2a182a88b33166455548218a3a0a0c64b459b8b362bf22fcc5f909e11ace3598821114a0bec48e4a6f81c21e8a534c71503a21d6a4d9c5b51365209e185882694c706a426d4a59851a08d41914a3180fa09a2247c561068e2c1a1c0c381091e0fa250fc4e107be2dda508c23914b1283e01e8090876f12bc1db49f3845208ac03483188f3310b43cc4987815a261a13cc279154527be212857d023a11ba457c56109461692046c4b1115d00d601a808c935710945b08449008a26aa2dec42109c20e2427883df0b7927ae0228448937f108c5e749af8b6a1062297c52f0a0d26b6258844e877b0c1c57c424d8ac6156a0e9c509077902a62578450805f00bc12681d3015109e655f82789357032c57949a980ee1c0a4c7c015131d0c861478320933313ec4a4498f80460ec2151c02500460a8c1bb498784d609fa346c0d3024518e61bd83c8877b18e41de800d00261a324b9c37507c925be25084bd093125b60708bd692a7047409d4951880e10524a4c04703e92416188890492771bac01380e5057d247e19e82c2920b14a40f48681148e14041608379008a039401348b981fa2e42459c555181e1272457ca37089122a62d1844a914f10c4237423389c219c433c823309e5228e02387a68d93130436448a19172251417d8874913b012454948918812115c574436f881a0dbc1dd488b81a6316a441c2f9149121f602b805107b121de1a58bc490e71ff40bd486f873e0aaa434c28d0ced217653a885c84672cdc0e7823304c121962048ac686ab062c1aa46cb810e1b2a36bc3450dad218625584da8a33129c28c485f89622cf242ecc3b18891dae257876a83e70d140f941f18a6607c23e6c52f16b902a60548c4e8293129c0a44635867a1f321ffc4a915f906760258aa8815702ac0ce43fd87fe167c1fe41f9859231aa008cac70bb607e400880030c691f4e3e9817a90b30a0c0f08230905b12844164857808a298c08148558686078415e44ff89fe1a045f8484f81c22aea423c3430b4921160d480a2908314a4651482d897a135a413c069023a04e2412c11f078a11ba40fc81f10720bf4441481f86020bfc41243a98aa2154c06e40b78a520ea44c7408d816e0232406c4e5072e13fa404c2ff103d201e4b288269007141c28084e5075d1ace3598820900314a41d5898e839b07fc0e647fb884211023f9c24304cd1fc6478847711e51fb660385228fa70d0435b46bf81e22dba125c3970852113a124c249143e27cc1258a1084930924123824d13dd09264f58249141d05260a486be8f9b0a4c15f47a981a62b423d3c375004d1e8608880090c5d1e661c083e28f07048c179478188b22ed23bac11b026d1dbe1b986ea8e7b24ec39e476585e61d2e06b855a8de714042ab82bc8ddf14042ab84e509ce0b0c376c0e9004d1bae14a8297004d1ba614d86e88d9310b436446e9853a009a373cbfb05860a5401346e581fa0b122d5c5ab0e6d1b8e2be8431053a156a0bec15702f911ae08e8b5108d610bc1e246df8afa2a3236dc08717b91b5e07782c48dab23fc478847b11ed033e06780d10ab51b360d180a28d9712cc20146c9894e125a360cb45014601f460846bf886a126235cc1e50a091ade25685a489970d0426582bc8b571ca423b872a84ab10cc1f2416982f612b426d817b17c6153412a81a70a560d0456185ab02d2293a359c9870afe0bf441045ab99721dfa2c2c3c107b115c662382a88abb2b4423745498b661c1a1e8c51d07a105e65c981788a4f15fc382433784660cda28cc14b093913be42e8a3a89db0f9424e433787ba149a00fc81903a221d200ec01f02f612b41a084ed003a156414f844b047a16ac19b401d89da0d04199817b095a08f400e86b489db2e940bd43838d32163200fc01f02f60e0c2ac8293053213bc2d9891b0aba13b2277c38305320a4c2a68289003e138428c85b317c615242b88585084213bc3e6887d03a230c22c2c7e5110624140e88d108ae320e440e8833084215ac5f3454982f615642ae451989c20e0c1498559003e05ec2d9855d0a910e0e00f858507061afc35b85190b6613b642089310fda222c0e88cb3051610842b582a90c2e13b45bd4519870616cc35f85850a321f143f287cd084213ba28cc6bf0b0a05ec1a086b30842146435c84ef0d8215c443e44ef89c213ba35cc8330d7215c2359c83911061acc17e86c585162a2a35bc01f0d6e0e2a35fc17b095a30ac35a46b7803e16141c184e10b6615222b8c52b0ae115260bd84ad106a244c3f086c903a215244888569084621a443f88a10d63069426d43838b6605ec1c185850d621adc5fb87348d6f05ec1a085630b0a1adc28c856317c62fdc39346b797c61b3448283890d661efc2a486428d67143c49746b18ac62f8c489891b1202))) (q (ReplayFast.packedGroup 6 0x271c00d80d70222026c0c1818f0312272c4eb89c9174e274c5c7811313a1045e01680af0d2610544ee83eb1829044e4e080af155e17142e3860b0c5a26bc4c3411180460f2404f80d7138202bc22989c7018a2a7c08840d780460f244f083c508a6027c4e380c517ba0f344e589d90306133408885df0c5a101c1e3400580460f1408985db0b8606344e08005139e035c4e98093816a2aba002c18d1382044c2ed85c30bba2a641408143000a274c0498116831b044c2ef862d17ba0f344e589df13b227842668417078d051632b89d2800b0a040028aca82872c7c002c00500f1044e585809f138e03142298112822f027c4e38281018a006c0518657014a03044e089cb0306043c0ce85db0002170c56540d7850e2b22069c20107920b1c2298116813f006c05180a50286275c1a789cf009a034c4e4806f01ae0a040628023004216b44f1818d09322774207809f0baa178c54c84810636090c4e88ad70371050e2e785e301a627240c5834b01aa03140118021028627742d483e913a211fc54a4143804619142cb80d313920a040c5834f139e013406a80d70c56173c31485e30696031401089bd0b5227442d3831d02860d542ad814506a60b4c16784dd090619bc2f3836302c9191606989c90046035406b85cf0bc60d2c062802113c612644ee8481063a16a44e8449987d20f9425284988c5718ac4f18411081e276c4ee8bb3079118ae5668607978a276a2e7c59701a627240c5834f139e013403782810f5e027a2d4c243184608f21a7c5970b9e276c02780d3139216a417389d703160b744ea82c700de0a044ef84090baa18ac1a7835b13a6080c10689cd138200ac44e434f83160a040108a81069e274418d82428b9f16a408f8b0a8b5300841004597815e277a23ec69b021d0d4619889c88503006c01080a30502090c4e8826b10a10a0600d80a305020084100828706ae2fac4e943039846319c19d4281803600844e7826d04e2274c4e885d10479043631985bf1545004601589d5015e2b2c56485bf01820a043138665139604344e3818300222744520847d033504364ea89cb021a275c0c2835d00be2782086c9bd05ce16b44f185a90816061c26484b908a61d2c0e382008193272c4ea810d03062c54087813513ae0b1c1ac86350b2e1c1202dc18f154e012c0578c1113a216fc0048003019218bc13a826f139e274c10689c10336082c4ea82c71592016c06089ca80b7170c30d85bf0c4e063c1ae805b06a20c0a20dc02b15d1105e057840716a2276a209c5fd13c5101e26680af08360fac35743c7815e27744a88416848f019c05140b18bf6181a019c3c50066279411189d318162f744e580b106f62774039837313b2277c1fe8951080e278426684130db219143178183078e271a019c3c506f627741b989d906d6277c1fe8951080e277c057850d17ba272c4f084cd1296104c32385cf0066273410c80b384f2136a057c0af0166091a5e7c22513a92a7e54f8aae97872eec12142798b3e14e2123c9cb17ba2702056c0ad06b609bc13c834f048a091c4e8831b14812ebe10489cc966711641df4b0f84162752578c26b0022274a574c20313992ab60608af086a3058c2f2861d16660d4205ac0b513bd2a5618e81449117271c17389d684f709ac13d474b85ce049c06a874a8f5f277c2038409081627744ed89e308c618e2008c0bf138200ac06089cb13be02940c187af139e0044203840910ca27744ed82010c720b1c2298acb153e0452008c0a5017e27044ef80c113961ebc4e78183005601c44de801113b6222c10082c715961a242df82730bae275c08a82e305d2114c40740118182272c05f89c1030601244ef80a50022116455189e3154e30445da488b814a02fc4e089df0182272c3d789cf004a060c4de83c908a6116c4f08aa313c613342df8665097121964de84070812102c4ee89db13c6116c31c47af80e2060c1388689158a102c5e146a98b5a278a11bc26b048e1aa411b47a18bae066c16382e7022a271a238c40b08e119663238645155a1e8232bc051017e028a23ec2c706360d5c4eb835d06a111564458493163a0d0454a4371823a046402c8b0e85b7278c5e789e30bc22ffc05283bb06e2003400389d515960b7416d8aa7139e2ebc4eb4371823a2ffc2f08c1b032a2e6c0d181a913c2131422a87af10ca2ba41dd865706e2196423e4c1b80b20be409e4c1393920c6c0a74c1180e209cc5584bff93be0474204840713b618e44ee4b9786ee2e5a014c055137a2a8c56589cd005206ec016802706ee27620fcc0b303f2191c5a889e083f317641b78bff03f2087c4e641f98bf6089410a89d5139e07e45da4c0b84da302a606c22313a5302e10a89ce980f115c4f04bff979e278a5fbc0af15952fae13789d697bb02f463d4bd3816a106213dc24704f52f3e22a89e09793203c4ed4bc58812277a2e5c195030606044e389c901a6124c44581570682172a5e1c9e3176b16b44eb4b5b96b62ae25cfc34700fa05fa3dbc57b06ae0cf43db4b7b80c20f6a5bbc2bd150e010c0814ac78a5a0a0c5634b738f0a1e1a5b6c93508f6245a230cc0d1021116e22d846103892dae631823096bb1f843f3847b0fdd2d5e26f888e93ff12cc1fd470b8e821c2c180872692a325444ff83ef13bd25461f883ed13b91a4e057869312a1) (q (ReplayFast.packedGroup 6 0x27c32389df0816131420c400793c2014c22980590b7e17844e9804b139e09b400689c100660294319800513be030c20483bb000e004c03c82c70242275416489d70b5a01cc4f14059801a270408980328097012c4ed800d138200cc04989e500b22782049c50d13c200344e080d70065012e00689c113a600140258ad105ba275417389d705ca014c2be82c70066029423189e113c6024c01485bf00b2189c4f280ad175d012e02989bd023a012c4ed845f08ce0172025c033014a00344e086a300660034002804b0ba6030a025c053023a034c4f1800d13a617fc02589d716d608240cd8201031a2732025c4110066029400689c10326012a069c053137a1174232805d838a0802029c033014a00344e08005024e014c4e9805d139e0b9c16e82eb05ca275c4ea826f06b61704014405d80a6274c02e89db000a049c0918bff058e00cc052800d138201240fb826d0186068c0968aaf013e16fc31982db00f2002c2d6857b1562275c63c818b01a501764ef8005024e048c019800d137a01744e980c1027a0b8416b880e80bb00344e089e1000a049c0918bff058e00cc0528277018606a409689d5155e170c2e3861b0c5a017426289e314ae2dbc2d689d706b60c1405ac47908f62442029c00d138200140918127006603041b8404f8306272a019c04f13be00cc56489cf04da00344e080b5081216dc28489e50146014c4e38115016214743554115831e275c088c1910d51043624581508163012456e40338066274a057cbf713bd00ce01980978a6e2792039c4c5168101362fb85c4806700344e08033009a1424027cb9913b5013600689c10146014c02a8057138e165c4e789db009a1b0c16882cd13ae275410b89cd036a00ac56585bf0bc218cc0fd809d02210136051800d138201544e785970a1a0b1c18686f1009a273410b89d50b162782026c10d03f900ce00889ce801b05144ef8051001a018c051400d801a273c1088bdd139627541b280510146019c392400d801a27945ee89cb000a09b401989c7022e01344ed804f0c1a18b45e985fd13c6118c0938bff0245013e05a8bdd1396001413f868706ca275c4ea812f1569013613684090a122f4c32385d90bf62aca019c26d016a00344f28bdd1396060c01989db0812074a019c117009e2f744e5818304da013405a805108e2278c1238032809f2f744e5818304da013405a8073012e27741bd8bd30cb2114c1e4400d97ba272c00689c713be02bc1118215043e08944e989cf139a27546058365059a02c4626400d93be013c5ee89cb000a26f40068187030a06044f189d71392118c23289db03f227742e5849307c6055c1978c18809f2f744e5804f13b6277c0fc89dd001a272c0c3818113c6272422a84930985013e5ee89cb079e00cc4f1818713be0036606811718162f744e580af001a276c1e7822513aa0d9401981a113c613642f7840b009e0f0c4ee86cf1761013e5ee89cb044a27541b281a10bde19941e7803313c6114c25c400d979e2f744e583650812013c08b8c0b015e04540068630822f2f744e584cd13c104565ee89cb06ca07e44ee8005022a2764028803b0f4e06cc2048c0b022e17642fd83bb08a6049c163821500f2273a08bc0af0be2068208ac36d17ba272c2048c0b015e2784266811513aa0d9430481a0822b013c5ee89cb000a04bc0918ad1156a114c16389d707760d7c31b85d90be618a4558819f164201bc0ac8c1281a7053c4e440938322064c445402d8022278402a89bd13a600b41e4845308c6116c4e380930b7e171c2eb862d0402034c16389c9022a026c051805913ca045c5db89d8805b0dcc4ec802d06f61a4c4ee401193be082c10180111399016608989d300b2275410289cd0b8a182c2df85ff000a09cc4eb8281138e0b742e9827d030a272a140c5bf0bfe09cc4eb8205139a171430585d7137a063c13e82c705be0b5408a845308ae2f2213ec0a5009608040cd886513a22e6c13e89ca84e708144e682d90402066c0c6c1b3046e274202cc9d30226170c30d850d00b2028400289bd05f2162c5b582c70d2a0d6c4eb82e705d20b8c09c85950e7e08c40ff8b9707b5044e0528aae81af279410489cd022616fc2f089e50412273408985c50c1601640528005031a115c06280d7138e275c4e980c30ba609bc60e89d4831b279410489cd0226171c31689df08120dbc1dd89dd06d6029420a83eb07c9044e01580a51595035e02a800508a6115c4e3812702462e9c16e813c818b00142298457138e0b9c093409f816a1a9a02ec0b50831012e024819b18c627444e6807104e600ac549401b958a273a002c023000a276c00d89c90096104420689e313ba124c1f4404b8226165c0c6809f138e0a04062804b1396060c2e6404b800a276c06b89e317ba270404f89c70502012c0c68597022601740c78bb4831b00144ed809f180e271a0a6c9d1066232aa06bc59701ad044e00d89c90046008408940d780362724011802101ae044e038807313a22774121814d07d1035e04f89c70502064400289db08b203142e6401b81ae273c04f89c7031201bc00289db050203142cb89df08121e040ce801b13c5035e2cb806f013e271c0c48281022600144ed80c50042080416380d682270014303411196661aa206bcc071535006e1688bb4800b277c00282c7013e) (ReplayFast.packedGroup 6 0x436066816d021906d626f850f08ee06d2112c0f716c1088e26084a318ee1abc5a5412b8256164a10bc4a710e50856296848e842314a42898538836b06d4532406580ca01f4061420f87b62b541ec420b81ea0e8422641fd85121a2a054c517015107ee1c7844883f30a641ab81f785de0bc457f830283db15ec3ff829906ae2e120f5c42114fe121c06f8a7083a7145c4ce41c58a662d220e1c561170106ee25584d6837329d466841b5978219420d9c0811811057e070815e832713cc5ec8192834715ec3c141a18e7211dc39d419f895e11220cec46f019615720c9c28d055906463fb82ae831f14a4280418d87be12dc290412b884a2d8422480450762008c1bc837308de04ac5688b131809062e147868a8313130464c418783a219b4308818594e613ca0c1c30f177905e623a86d282bb14d42d2414d851a15c20a2c39b0a5d050e02b876e826b005c0108102825f02e4047412d80822b92090c405094a045e1f483fc822b0d642d741138712202a088c0d11991043e2918621063d03a629688ae81af05dc0f7800e81a703340a840c983de012e2cf85a300962dc416140c7900e259443640c591fe225417d884c81630c4436b407180e21632057c52b147902b629681e30f9502ae07c8002815313fc340817717e207aa052c3430dd60b0a050c5030a0e155c2d082c2813f0e24278409d874e318204dc291061203cc160409985220c245ac4039808600e409c409786862d9a04ac34303c20ef2049c40508020dd41f4407983521362039cc4b066501c62b385b3125d01be01180190201016e02d87590e8e11d43a7405b80b61d243a2405b88f61d0a02cc55f186d015653180a2802701540094053851a074452c8235049e0574156404f8a2a2412025c3970756111c373404986860a5c0748b6680671294016c563108d00a61cc80a880370e7c22680118aaa0aaa007c5310a090036188885880170d1459f400982f204d2003c1ed01fe0b0a002c5330db5000600389c70002003c4e7801b000a275c13782cb161e274a002c00f139e001c4e3800d1382002c0008033014a00140048203139a00ac5788acb13a216fc0e185d70022082c10780c701910026006800b0011006e006800b0066030c00789cf0002001c4e38033003627445788ae88037006c4eb800f139e001c4e3800d1382002c01980a5000a070c00889c908360bd200dc03313be003c4e78007138e00344e08001013a0264052841b159616fc02d8c3e80230cc45d48b8d02ae129c5cf400f801a270400589cb00020264002826d04ea09c44e989df13ae274400789c906622ea41298159139a02ac26486a8801f001c4e3800f13aa00cc00689c1014a2a7c352400f800209d44eb803313be00344e0800b1396029400789cd1546171c31685ad0825003e000826d042e274a005c001006603044e9826f13ae09ac4e8826d139e026400589db00b216fc3d080c513c1002e000826f13ae09ac4e8826d139e026401980a5001a270400289bd03360b8c174880f08a600a43d085be8013030c01940018002026c00389c70066029400689c113be102c00489e3139e16b456289d680132f144ed800d1382102c01689e280070a4c48f4001800e271c001804f000601642e2860b0b7e178400389c703122724005800f139e000400d89d300120b8c174801113b601244e6814d0066029413d404980662e6c00389c7014200144de801313b222444f0401180662e6c00389c70322278c006802d1381002600180590b7e17fc00389c703122724005800f139e000400d89d3171e274402981b7046d000e005800f139e000400389c70066029400689c100922a4c001802b033a27341638c628003001c4e38033014a00344e0807100de0254000800913a2272456583310b7e175c56b810e801f002c00389c7001e04440088032801f001c4e38033014a00344e0807100de02544e889c918b2003a00dc007138e00cc06089cb03060046052800d01622702005c007138e00cc052800d1382275c0c7801b000e271c00689c10066002c4e980c11396275c0528203139a00ac3448acb001216fc2eb8b15161d002e01980a5001a27040248007138e275c0c78011156217ec31785bf0016273c16881428017002c00689c1009600ac029cc631399012e00389c713ae063c00689c1009200cc05280110c5e16fc02540118066275c00689c1000202941b08aca8017275c0058011139d012e00680af13810046008800900020b1c00389c7031e00cc052800d08fa2702008c007138e063c00689c1058e00442dc89d2802706ec5cb400b800e271c4eb818f006602940068ac51381001e0258073139e024c003827506ae275a003c073139e004c319804b058e06e44e88033000e024c029857d0f5e03044e580a5001a27040248a9d00f2273400582170c5e31e40c08350812701cc4e780130c66012c16381b913a2199401980070182272c4ef805308a6029400689c104a6273454e8c6b0f5e02644eb85ad13c6132425c4073800e004600680111381012e039804b139d01ce00986650066001c06089cb13be014c229807313b6118c4f089e3030e2eaa039c0130bc2001c4ef805308a610241df8509012d012e0028ad10066003400380c1041604f2009c5bf00b1001e029800713b6118c4f189e1001a27044e98033014a))))) (q (q (q (ReplayFast.packedGroup 6 0x186465e887b198212f447a8417055a1f720ddc05106da14ac25f81bb165a0774527436d8ac60db20b4c8ff02d2102e47783890e4a115c47981b511f50fbe0c68b3b08b2117420585b30f4621341f7845712b6107c220845f096a12f44af84170fea074423183870a2225a2231c4ab04fa0f1c1ee8075090a198c2f684db032a059222fccc112ce1da444a4441831a253c204841f0882192c32a8a790c3232fc44a8cc1096a12f44b489bf12bd102e22c8b3b031a158c19e8457015e16cc204895b083e102c22080df062218d2205c6510ce225a45d081cf0815117659a845888370d5c57a416988b6106c0b4445b80a212f426a44598b661cfa22bc051097e01e405142f18d1a0bc222ac29306222152227c0510d69095625e896f04aa126a0c6ca75031910ce1478be4831b2614203818c883304fc63a40db81b6126a1c1c7710705105e028852b0366028a0c6ca750319104e20c861f06450ab60e880e114fe194432a86710c320ab415785430b0d063620a818d13090dc6141837117e606f412143918b66093e2d888f6831b104c0c6839108662cf421a824f082d10d6255852b09b6302405c840d832e1034044424f8956093c26d8afd034a0682127c52b086a16cc41888fd049e1f7221ac84d0fea25a4127c1d1046a151c1c38a4d13fe01d41ee824f0c022cc2219c52b0ac6290c0b8c0af095614ac26d8c09017205c40cb840d80320fa21c8c18d0956104c016841b081a0e4420b440d80a212ac26d8afd108a06821c8c421086610340a080e114fe192c32a8a790bda121c1c88a88881b10343d14433909a16cc418441b8a56021c59280048827104c46d42678a66021c133418d94ea063447785b3129d1066147856b0cdd06360c6841792be10462d988f4831b104459e84150712063447f88fd11f6143c50f418d8b6625a402884e10842223c0c684b5028216d43d184d512c110564ab85b311e1104646a88cf11a2236c46c88d70a1e1042209c5b3117910461ef838917f9103e2b684df15b110362d9878c88170c44519440992ae18944b1440789420c82201c4a306410fbe537895687c703941e7c0510cb905d61c488f0824b06bc0924147828e05d21e3c52b14990f0e02880f90dd90efe39f82ff0e310eee404884c876f14ac1a6400b81fa002c2ac844a84a301dc128437989462da21b9c559089d01461b9858f06e6014443e86e086e71474028851b0dc10dc61a380870a6609a202bc0fd068a26b42ac82be80a316cc028402d8a5a00b2028c6c700a2147402b436f8a3a1d821b6c33d015d014e33586750c3a181430c805286d7109c51c4365896211420adca0b140e056c4fe436386e60f341e243618a5a14e21afca37089d0d76163844c81bb054c06e435b8846244a1aac55b06a710d4219802686a3018c0d480c2865f07fc113407380e60cea137c26f09ad036619780d8869f143c3df434d8ac22b0213dc1dd04f505d60718174866310b423642cf859e1c4a190c4bd09a50c761a181e105890c6e39e873e860b12ac170c53905bf100405d819685bb0c1c5c842d38ab210a421584cf0015071e1c48257013d065e20085f507f5060e21181410319057e2bd84bd0b5d04265bf845116aa10ac08040a7876e15543e6406d83fe08b2018c34705be0c1416980310d060b7c1828347014e00c416982e106860cfc2d1859d021223a44d2814102be25943ac857d00da262c4bb80e10306187c311864f0bd619842208b39165e0e1c1f7807507ba100c4ba418382822ae41a5835d0b5e2a2425a863b0bc9057e2d1815f0306037c18d4183934a050455d860f0c2e18742f58ab906c62a220afc9a5028210e4070884f05ba183c30b88b514f218742f5857d063904262da82d280db0c2c0e3830e80630b4c2da80a705be0d1c19f834305a60b84122803112862572018c59d0b46060c018894311a500c601889430f3d00c601883170e8900c60a0845308420384084815f109e065c307861714f217ac3298b2f090e2ce4220840f07de00c403684b90cca1722169ccdd060a2bcc47f41838cfe0c840c18575084a2bec16982a315ed0c862128b6115f60b4c0378af6863f20e43b98141105d0b86170894305be0d0c42485b51061024e2d185a101250b7665f8a8305b90c7655c8cb1069626944bb8ade86372d844c5430f884a1124186caa113dd0c162d88304838f21740e3430980d2254a182c2df0b662bcc47b42f58b6624da177c5b3118d0bae2128b6113de0b1c1b9844885c30b7c1a18cd2838f10945b08afb04160e3c17082c70dd2071c36f42e98f2a11ec3c842e785060a02170c6e3180a040417086e885c70f1462142e186e627ba0afc141109e29b40af42df897e1ec202bc05707b21b1a0f1c35915e9075e0eb81e3004d029e19f834705b501b6053806c85bb0d3419042db8b460b5a16cc4bb19bd0b5e21684c118ea15e455f42d38aea164c4d5846e85a3303c24b42cf86021cc2165c5530a9a15645e142c9829e1272163c0e701ea009a140c5290f8d09fe1f08ae2806714cc01940078686001a13ec52b160107060e0899884f7128c5a542778952114213ac3450ddd09ce14e8764836314b43f941a7834e06c2138c293099509be25087ba84db333468441a183421cfa135c0b9164d094e40f87c910cd091e05c8c5e846f040408280450fad) (q (ReplayFast.packedGroup 6 0x10141d28695001618145f7898503860cf412087dd11de1e3445e8077046a27c234ac17f098a15fc28a83191451101620285b30b1a1a4c28a8529148e1a5234dc51515791a5634c86110a2a2af40e78d0f10611a4e28b8504898b05fc266877b0d2613142e3c51d0b8d1a4e2bf83190d231474514468d96fe2cac1c0854e8d130a0c28e86308a0b0e7c1ed8505043628a21eac51d07a91a1e42088010a2a139c341c20100d519fe3e682e515cd001e1a18bfb01ae003c2ab80068153145c05443e385260f8a284c3070a1103662a980d88cdf14741b0457580563152196c32d059504ae2ba812a8ccb0a445bb42fd85fa228219bc0bf066e1b2a330c04515d9197629681c28b170f942c540d98ab203644b7465986ee195e02283b48cab1564215842908be0b021fcc3f916fd193e1a286e485a703f4169447589b6016a1adc35b12210fe61d0838f05ee063463843cf87f21d4a0a1c31100d22d543b08585028611d401083ce8c8f01a45aa8585076902a60f4864706220b0415e80e50151106625384188c8f155c14a829708821aea12ec25d171519163eb8b7d0bfe0e3c1f243e386220cf41f1863483a70e7c0e940cb827a032c09d463b8afe16cc2d546378742010c2284633831a07ec0808027071e01420fdc44b03f60b1a318c9f303360982041c347010602b22f0c2830a5a0d0c563819b03c217822e3c3ff171216e42e3462f81a62c42316cb6b045d18ae03b814113cd18a6271862787be096a312c5b30e6118062438c9684f309e405144058ace18021eac52b15d612bc1cc876b080a18e41ea42fd8c4a0bf417f883e8c4b2224180882a80af03f41a280570c370afc1d0838f08cd183630d81e703b21832311c0230c4310bc2ae461f8ab20a5c2ae461b868a2c0c16280f908cd18361a283c308ce0afa305c5b30169105614a84148c1316cc4424607807207d212dc28f04b5063e0f48275031e155c0f94605868614b456381e10506066c134822b04520c4461046018ad215ac45545c985ce1332246c11b0b910b4625082d08377123413040b981720992005c4b101fa092c005844b085606ea2ffc58b16dd17f6299834c81b312f406c45fb97de0f7c4fb40d981b216ba2fbc1e9016117d61638b608be70bfc39845f18b6224d22f7c157097a04522f2c4a10591178e666882905fe20f22e3c5c703550b462aa84bd05a11786673822a8bbb15a42b385b31249165e2d985b10fcd05fe2ee8596819f033c081403f807e010c0bf421181460a1c10845df8862172a2eec50d090e2d4a2edc4c1163117660c684488baf0e7c5aa41d38a62074a054c5a10151175626e8b9c8b9f07a41de4507831a173a282c5030a0e155428242e589ca139c17b42d585aa0b9409c45d38e1a0c0439445d1868a1ada2e7c2c718e1136606580cd09b117361cf8326816b02d449084771229172e2be8824891b123413245c989ca0b8a2cbc50d0b2e133405185c780ce083a2e2c93d122e248c49f8909125a107c2e1c4e3111d170653580ce860b14ac35083048b2f165c28680a3097e09e22dfcbef006a0f6a2dcc76115aa2d522dbc20707ad165e2cb87848b53121c29c45978a1e0bd62d882f48b2b29ac371452396de148c3eb4593998613d22c5c4270946161e16480cd093915c62b0855a8acb1584213855a8a6f0e841ed80370899019623880a30816019217bc0ff05ed0e9e25783a7089611241c982c6874f12bc214818d058e0e9c22842f1853231e41788302825b0fec09684008a6b14ac64b80bb181114be4f5844a84f331bc13c84d2877f1434295848b10c10d86141836082c3109c0b0433b877e2aea17bc0eb004d048e14c835705ee1a34091833b00423092291c38f058d05862b08161154909ce13987828a1307fc0ec822c8137079c04d45058b3e1122280c0cd02050b4e169844a89ff10845dc8aba89e314ac5214489851e08d424444d986060bda26bcaff05ed13564c78050899b29d40b4425b846a096a25bc141084612da244c3df084605042b2848882d326140b484cd09961cfa266c5b30e4a13344c244cf842a05ea266c169099712a402a44b7896e2f32264c579098216ba262c0fd05a631c21dfc1411745099e1df8724818b099c06244b9851a2a2a24dc0fd05b90eee15183b084cf099c43d82fd1061099e18083ba843f23e4180884a824f049c09c40bf868e099a035c22d00d608a201dc22d045200ec035c0bf00d5002610f8008892f07fc013444f89621ac220ac135058505a653a816886bf12b4227408f8176023a0b4c41514ea05a44c2405180a20d7a1aac05106a90d4e028835286bb01441ae42eb80a20baa169c05105a5075e02881d6858f0144163448b80a21a42243c0510ecd032602880c8814b014405240d780a2035a027c051009d0446028811080970144025405580a20152242c051172d120e02888a2890301444ac417780a205da23ec05111c10236028808c88eb014449d40a980a202a2238c0510d9909d6028827488db01443d3446780a21baa232c0510dd1118e02886c088bf0144267445d80a2225a22cc051128111060288bf0882f01445d3440b80a217421f7c0511659077e0288b44837701440ef40a380a2028a013c051004d06360288a3682d329d40c683ef11f223fc0b4878d08160db441880e1037623cc3f88b070caa) (ReplayFast.packedGroup 6 0x5fc2d884530b82141a007c5b3013e001c0bd800b00922a140bf857f16ba16c448a8907118e08d4007828b0bee2db2145c38914f9003e003817b02fe002c04f8049150a16c44638907122a15fc5ae856b0a0e1eac36489371256138c2108626800f16cc0078049013e002c003857f001b003436a4007801603dc0038b6f16c60e1c0bf85b1120e0c8c49a400f8b66027c2c4800f0b620b9c49a400f801e0124018817f0afe334c296828b17da073c141826104d2066c58d822b010714744c2400f8b66002c04180ef00922a1404f817f0afe1b540078b6d0b62335c483802d0712129c191ca1f1255020e2d9809f0016012454280310afe334c041828b0a5a15fc36a8323009200c40bf8b6d17da073c34443238afe031c23d86b2813f16cc04f40838a62079404182830a2a18c204fc00b013e013c191809f009205fc2bf85b119a6241c06383370f56088c49583df0a2a28aa191c09f001617dc0058049150a027c2b5817f0afe16c46698cd7018e163449b87ab0d2e138c42d86c9084224aa058c40b1462028a041c1e50105027e024800b07fa12543c2856b02fe15fc27080b10b6233b43f3890700ee0c8c66b809f038e0e0c33580df05f2199c31a8bd1118d0c8e483842501ee088c226892b07ce17ea058c17f0afe05ec54280b117aa16c466b866b0fce241c46387770c3a0a3c11a892b08320c8a058c1cf016112561fe800b02fe15fc2d88785120e13842938cd7038e037c24a452781ee12521fec17f07fa141e2bf85b10f0a334c3f380c70d8913b62bf85b1018d0ff602480310ad605fc2bf85b10f0a031c2c685270d3901262d9804886cb218454883c6826312ac43084d3152204c425e853f07f9001e07b8006849f069443040838a521454041880281b303c419f824f058d032606c855a809313b4005804f09da002c2bf8049018b16ac06240b58a52141a024c4ed0092002c0bf80c90ad616ac3f8858d0d3218441b285150a5223c4418828b016916ae28a85b8819313b429480c90016141e28a88010d022034283436592220d9441b454f8c720f4a29fca5b07a50d6e321835a89db002c220c43309990e46266804f809e07a4125c557108103262208390812f0e1c06b4007819207bc003809704960eac233449586220c72220c00b086701a41f7400d80d2147400643ef8a3a083a1b2c96d0f250cde0bf856b0b1a1a64308857f19da25b466b43258a26175a155cb7d151e12543b5429f839e2fb2127c29f0472062e0698338822f14745aa40b58c9a107c53285d50d1501260058b350ad6045c02485b105f2002c0bf857f122a2484063841f01de0d1415f82c50bee0a240e78937126a138c1924049849e0cdc08b80b50b622454490841f02fe15ac2c686990c9a1a5c5328b07070e037c155893709ba216c0c5883b118e05ec007c1ef0092025c2ab82950882003a19bc1170b6205fc2b580b50b1a1a6433d866d122a248449a8383083e13845e58bd5120e062c1c381cf118e0cdc00e4117801605fc0788117145a217c1b285cd083a0e1c2b585b10f0a133c27088c7051e17e20b7c42709d9045e0bf856b0016093c2bf81170d3216342d882f900ae031a08bc327070e1afc336865b1796264c2e68909126a248c5ef892c8017002c0e14011895200a45be8a8f073210a426d816f022d002e29f85b30022002c2d58690802316cc1f7800b08661cac23c872500221cba1f7c5b30e620fbc2c4800a87df1c943bd862f0dfa15840bf86c50e0e0b4c37a8b890a9e12f40b883ef07ce1cb439383df00ee3242008c39f00222dfa2e0c17f0fce23dc49085c115d612c425189070f2a24ac03b83df0a2621bc2df8cc513f11a46394847b0e5d1a1e37c84790ded18be2d9866f0e4916ae2bf87250bb616aa169c4b105a517064908af911ed14fe2d9871688db0aa429f858c850b21ac3944005987a11b4002418f8a5a0a141658260801717040c7800b0b66176c43d46058a2a18022e0c18f0c1113165358ce0831f16cc0c7800b0afe32d42ed88fc84cf1704081418f8b66063c133860503d21a6c42082e70ad6131428a800b02fe1dec1c3862f0d32163417c8a3303c518be26e864d0cf60c1429082d10c3e3174396461f92020f7c489418f8c0a14a428a818f04cd1816005877b0be713342edc4bf04f3147413c45d18cde13322e3cc7716f2176a293c2830a5a08ca282c5790ac60a4c31744c5801610ce1ff877a87bb154c30f83c108cd0db633788f084fb15fc66b42678b66149c2bf83190e4a05fc348425b8b66249a005c00b038716cc39a400b8b66002a0a2c51703d20512005c1c310f6070c2bf8267038623cc0bf88930b1a1a6432681c30016096c4788a65070e133413ac1e90d35096e449858d04ea1a5a0e1c7171126002c0e182f90a4e1474394877b0e661cac20f866f09c61bf412d85f303d21314519838708661c7212dc4e3083e06d41c483870e4e0db413e871d07ba096a0e1c72b02fe224c2c68697001609d439486990c9a29941c3851d098a1dec33781c2898b14a452342758e521ccc383841f12f507ce0f98274880b158c2e841c38cf61ca439987310ee2138c393852b14860c12005c5b30e6a002c29382f90ef6070c26681e90d0d070e02b85c6801716cc0bf84c500161454282887a801713140bf85b30afe1a4c29485150d02))) (q (ReplayFast.packedGroup 6 0x6940d4809b086602241d9415b80b610cc4aa4155899a053c0aa8001052211542b183b904e505560a780010522158c04d8155086612ac295857b0b4a2b9459580a3182e06a441683e882ab1334000851d00d214240a782910ac615ec40785e9070e0e34274855b083a15fc2d885b319ae32d45b9834f126d053e22a800102b6055445c82d70ac616540a783e707fe15fc1458d15038d0a2e22a800102b605542b185951172053c16b83e707fe15fc5af8a0f038f16c42d98ced196a241c46387e70c5624aa0aac0010ac6115414881c704e607fc2bd823f02b622e40bf82f303ce0824174818d0ab629ac0aa832305161332191c5b30b6215fc6768cb5118e1f9c501892a85e700042b184550522071c13981ff0af6056c5af83bd0b460bca0e3c00108aa056c14880f716be15ec0ec8a870b46026c028415b800205fc191815b18020b7406f81c7080a12fc63f41c7890a15fc2d885b3196a335c5b9890709c2071a0adc15b099911ee25f846a86ff0dfc234415b88ca00040bf847b0ac60c8c2ca814f0af6079c0ec829108aa191c08186650b462bf40ad44858b661a420adc57f035a16c467685b316e61214003815a864700042bd847b052211542b184650646300416e82730cb2203c10383d686471334232800108f611542bd81e70522158c191826704e62a1c101c203159d06d62bf85b10b66335c5b98921000e06d449b42738af6068c535827288f700041de84718b4211942d443d787ae1332232c51d09990fde27488e48773147464f820d041d0dee4548a8685e703ac07f8563004e0ddc1dc412985e604a4113424d84ba009a028c65500a2093453583f685d3128c213856505d233642c342e98aca0de4535848484bb0e4c60b8b2a80130d145c186d706f60d1407786d7034a0024174825c88ab0c1c00042d789460b5a0d5c4a90355114e0c581cb0887034c3bf443b873a2dea0ccc1990df510660d7868e876729341d9819688271454401440d83d221042ab82c087fb0b0414a82e687ef158c24282c087eb1454340868281af035c55543e580ce06ae0d584da877303fc2ec437386e60b021cdc8eb046a20521b8c37111bd0dee0f381e1095a15642a98297056a0dec0ab8a4a84bb2c7412e80350c59002625680ef0dae0694004437b961a12ec306837b08d10e0e03382870c590dc6487889b0ff228d44bf4147932e051c471406380c606a409d433795b60982191c51d0c8e16e2174c1e717590b9e100822c85b3126424f428b831a0fe20ccc75903321cda140c00104fb1d7c37d874f0ea21c8c3ad8741096e1c0a12ac02307821882127c219041d08ce1c783c107ad0896582846e83fb008c2ef41f182ee156a0f7ca5b19b61572050c5030142139c27283c283ab05dc42041bd876e0ec20c7c045019d06060118019020505be57682c4809b01340ea415f97f22f520a3c235100904c661481ef0cc20b1206dc4870501035e5a184da816b05dc2328c0480bf02d448b40118732017c5478011005228fc09840c58956015205ac47712450296250808b097a025e06d83e504aa008c0a7408b86ae057a02fc3990d190126213816f06ea1272005c5670ad22492003c90707122452000c00b000e115c000400d831e022c0d8400180160034027805f001a001c000800b02fe15fc59a80c50b66207443f804911261df42c680e10d32193443f8b071101017e003800b016a0032024c87f08ee2202006c0070016115c22040078c1200062d98001001615fc65a8007086623f2002c477070500062d980010016013c002400180920004043805f001a002c0248001000a027c2b180970be2035c16d80a481af14ac06b40a58afe13842d88ced19ae1f9c463892b051e08d405240d784fa16c467687850fce231c270828f046a1694252892b014b10840a08412812f001402f800d00160124000852b067a158c2d284a5067a0c441f18635085e141202fc00509e20002006c00b00920004002809f02fe00c400681ef014a03cc07280d7072a119c15e82f90736017c2b5857f0daa163434c864d012e09f2052c1ef0a660b0c05285571311025e06f80f301ca025c22140a583de0b0c052855703e10036024800100be002c0248001000a003417c845502672154019cac7052a090a006c09f006215ac0bf857f0b62335c3c2803312561084006858d0d3213840fe8b4e813f12bc112408789562bf202fc5330062166c51e404b884a067a002c0010c0a0014000852b0092002c0bf804b0a0e12ac43082d903521034604404b800a0004005817f049e141a002c2e70092002c22b804b02fe002c0248001000a00c4295857f09da33b466b8cd30f0a03845eb828304661852025c0490002003e01883b6800b021c25980310a560dc414180b108e22fcc01f8147037a0012003c45700150006005804908ae16cc0bf800b0092027c003800f0ad615fc02582e916ba1b542d88915120e01dc000805f009e2db202fc4e115860e2433586730c9219041fa83df125631dc1dc850b126d00062c4890700ee20ec28380e112da144c30a860f0c2e24dc2df863f0bd6138c42d800113ea2c5c59c843b026606041fb805f1385012e003800f02fe002c02485b10f2a1f9c4838077044624ac1f383df051603dc1128b63070e2fbc1fa89f90c7a19a45e5878509fa012a145c049000e) (q (ReplayFast.packedGroup 6 0x40c1c18418820714742bc85630206079c1ee803508be2c14311410385820ff403083dc81af0034061c0db0be500ce00680db07fe00cc07b8a0f035a121c05184cd00ce030a05ec5a10b5100ce00680db005a13342128b61089a168c30d400d8066003407b80f3086611040f48529082502b62438351014502860cd8097831619cc66b865314ca29da04ac39b137100ce016840d088200360168a4900561e9404b802d149202b4006857b0522158c0198135030229442ad84e90b9e168428a85a8806700ac0068095015a15ec01682910ac603ac07f81a303fe203c17b818d182e0ddc1c284e504f90036019802d001a2924015805b029200b401580a1009a053a006c0ad005a292407f802d005602f413e81e10686215414a800c817b03fc07581e903a902b60168a49005a0c74015840d04f900ce019802d149100ce05e8033005a158c05682910af609cc0ff80d703020fda06bc563015a0a44016803304e62d7c5438209040502b601580bd006600b406b827d03c20d0c0b7803d0159035e019802d063a0a0205ec033017902ae1f78067035500ce01681e90066145420685290d361bcc42b85a301ad02861a18130806707a4016840d05ca2102016c563060e0c440168579014207841a180330526000c56981030156056c1e181110449056e11c833902d6102c12f410382b60286183802d0af20c442b18033067a0a4c05084c1085a2c443d48330814300cc149833d005a0c442b180a1087a114c48580a9826a110a050c03305260cf40168563000607a453080350142054422f8af5097e069c3688a6704dd02860bd8a61006a0542028c42f044900d621884c4806700cc18880a080670c1c0f1802d82060d1401982b9005a0144081817b006901461af8102806b040c01982b9068a00d4016c283005900d6081803301fa0c1c1888313005602a402d8035094e01440a4c78702e61c6a028c34517c100d61898103006603f418880a900b600ac06f8307006a040c01982b10572014429481f28153040c0198307029220b425e8167015204520a4c30702060d14256803301fa037c188831300562f8401a81df02f900d60a480350f6610fc328864b0cf218741b8818f10f222dc3ec88b1179a22ea0c7c75b02e71c8c1478172806b22944c18981132a264447180350cbe0a3c207417d895a11d20a4c7ef111a251448788cd06b624cc4a3856f0c5100d64528997100a28d4471403382060d1401a81e1000600cc1614035862200d4050c31300561e9201ac10308b600d2017c4bd029215642a9802e806b0c440be802b062607a40e780350f0e028402d818f0337326c1c48cd6831f1f4466b85471969062e27a8ba109be26ea0bec313005600d40818345060e0c4416182890aae0b4c02d88410f0e05ce38d87410eba1d3c3a3856f09be107c5f3403582060d1401a82930006076411e8ba5066502861698102806b040c1a284ad00a200d40ec81e903ce086c5258157004605cc1da819a806b040c1a284ad00a20b0c14b815702fa160401a80a10335040e081815b80a20c1c2f0410380a20c44081818f05720adc158815b031610540c086570efe140401b819b87b613320c5c18b00560c4c18884030f49062e0ad818f05620adc15c831103161054221418b862201440c782b9056e0ac40ad83070316066c0db802b06262e243d241b7882e2f7411540bd8952136c0db80bd035506de1f784cc831f040c189802b0622056c19e82930006063c0db84070f4906de530813f039e1d043a787470eb61d443af841f071213ba0c7c33d0526000c53081d903ce0c44189802b16de05443d28173831a12a41fc84d482b700ac1898103060e0c4414087a5012f12f42508096829f1fbc3ce888d121e24a446689330912251a081c31103d21a6c08182b717c2111c108885682070c1c0f488410622155c26e83130056000c16185a302061c0c38d87370eba1d3c3a3875f0e4615bc20f828f15b228d2081cc571081033e4d98944805b00b4296817304d102a62a8896e80a31454232404d8b6a1d62017c5ef12dd00ae0158095000100ae028827500a207a4000830716be15fc0bf804d14660a4411f802b01ca0e540228177039a009a015c39503d20c1c5af8045052215ec33f81451606158c0c7810309f201ac05481e90cfe05141f584eb0342286c51181b7005608346108a25005e27ea015c1e9143613ac1528231138a2d0c0158a0c809b01440268274815315542e5404d800215ec02881e9060e2d7c1488563008a0ddc02680f701520eba026c001052201442e785630af60ddc0f4830716be0114519823f1606168c0bf804d075e033c28085171166053c1f28322829f121c118404d8ac60114075844503e100ae2ba802b00990146000805108aa1eda028c00108aa053c028815b049b12bc45c857d0a560a442b182d70b2a0edc4d880a3090e100459585bb00f60e4c013845f065d056e0a7852b148601440a7800108aa056c0e3c57d0a560a442b185950cca168c16d89b1025a069629582df193d056e000814f00a2115426681558612105c64f4051829e000422a815500a214ac14885630af609cc1a681ff01362d7c1bd81e70319026e2b180ff01d60932028c155029e03dc000845516be0764257809b052215ec0284155829e14ac000857f02aa056c25588610c76) (ReplayFast.packedGroup 6 0x19d430c8abb01be04ec2b484cb0e5504ee434841d089504d61ff8387099a09dc5bf80df083a2aec30788690ad219bc3f1413389961c7207fc57f196a132c39a40078b66035c000817f01b615fc07f828d026a2a2c00380a502a604cc09d8bcb0cea18644278abb0fc2244c142866f02820c2c1d68a0482770e240ba866f0fc104ce2bf87630cde05a2003c5b10afe33b40038cd702662f2a09accb512361e6c052838901c213fc49840ff8ba203fa099cbd9109d035e2d981b909c200042bf8773105e15ec06b883519a60ffc0648837030620e206bc1b902fe2b0c2d8866b107629e405280d68193158421382d1019103fe4608389105e1f6c07f878882632aa441b82ff104504a62b08579084a2f0a093c51d17d104960e8807713d9048e18583088093128c024410989520422090c41b024504560018aa4812b0a8426c4033884e19140198094821b1d5c23c874c81ff038462440fd83720c0439a40f986021c42016c347005903de2ee858c811300f404440f38b621eb2077c2d7098209ea075c42506b9035e419831f148a20e205bc42310d102c61d58397016902a62ff8b6f0fae0dd42c54095812a0de2050c42516c214bc03785cb0201027e070853d14f6163204dc0e1177225b204cc775004d025e2988268812b01bc2c5408984860cda035c4d7184501761bb802e80af129454b400d801a1c0a027c75107be1d02026c3f107da27a201dcb1b048e04da01bcc23021a16ba017ca53161100b629680b080571c8423c871e801b1c0423c86fe801301043f940039196002400188210b91000e004800d067a158c29585a5094a0edc5f182930006110c054802507c5000e295863500060874356400d801213c4006813300120034015802d005e00ec01b81c7013205542d6846a807700241db82bb0cfe0932017c02d001a00ac148857b001214ac2b1802f0076129413f85a5057600dc02680e501e6121c01381ff025101362bd852b04ce011401e812080770034015857b005a00bc1488563006e00ec407836f099900ee0c0813507ed00de3028008805f0a4400480f7076e03ac3c181ff013500b6006802b052215ec004856316be10340ec81e700ba00ac0068a870b4610342bd82910012158c266894d034900ae004800d005615e40f1802d009e133464f851d00d20a1c1ec8585035e0454566813a805b00340158563001214ac017803b005a15e40358465006d00ee006840d001200ac0f1803b099a327c1438418807700340158009009a327c28e82870876022404983dd057d00b60158579001200342b1809f076e0f54212802d01d60aec159803b04ba324c2ae402d80563104004402b805610cc016404d801a1034266402d872200ae004852b001a00ac2b1809508c200b402d8097094a169402b81350576013412084870491015e04b800d0012028464f851d049e015a050c00d00d6133204bc02d001a01ac00484cd193e1474143820f0876022410c809302dd00b6006806b005a002204ac00909560c842b18171001101ae004852b03d2051405b83f480c329e4517405d84fe13a41aa403b8ac600ec07f805d00d500ee00484af06e60b0401d82950401015e004827f094a0b042ac829708ce0b24030839d0a9d01362dd87cf0402089a017c4a505b61692006c31100561cdc0158307062200340f1804c801b003400484cd193e1474110820e805b0f54266400d801200ac18881450e7d00260168009052621545198635001a0d141388a6102f605b426d4009805a04cc0168a49001a0d14016856300120a442bd85cf18020b7424d83bd0cb200bc28e80570c1a028c1e08c8c80af15ec139880f0b6d00be00683450012173c2664009805a00bc0ec81e90402133428e800900d2121c1174009805a00bc0f48009001a13342bc82550c19002601781e9039e0024006802d00ae2e0c0778297012a01a40934095805e07a40e780090056035c01781e9001a00b400481cf00ae2e0c2ac80ef03b5015e015800d005a1e1c04a805700b6028204ac00d00560c6c1698409012d00be004800d068a00b416282bd0dae03e404a802f07ba133204ac02b005a003432786d700b60524017c00d005a0d1412582bc801300341a2802d0ac612b400482910af6173c60082dd09360ef432c8afd0af609cc407820704120f5a004c563001a00b40158009024a07a40f3802f01fa0ad41d180df0476073c256809509a6169c32c880f07a102561d681a1081228840a3809504ae062a017c4ad068a0afc5258297005e055a092c02d001a12b41a28563057a0a541008be1099a14740ae8228801b00b40068a3303ce0764098835303d20a4c2b1812519c215e4260837f09d104960168a49029e04c4016800d0526215451981e703d207640e78635067a00ac4098a6104022e4c280840702b6147403483830249056e1d6840912aa28745138a01012e0b3445b414f919600b40068a5f00561e9420181308287081c1764131801a0a4c0168a3303b2215431a833d0885035e2048955012e2dca019c973131e1792006c02d0266158c006802d01b600cc06b85950146121c081851d00ce08c456781e702861992081c0db0999035e06b8033001a036c2bc802d099a147401b80f30c8d00de2b18267026a079c01b82e681af036c01680d708e22a1a06bc0d7001a036c01684cd0a3a)))) (q (q (ReplayFast.packedGroup 6 0x2040a440d187c2129419f852b0146102c040826907e600542528be1193e03420a4c33f0a56099413483f30472120a093c003024d02be2b080ae80e70d5c14c8072828b152438a40778f3201da09ec025003207d2068c1bd0ef1033e53a8cd6812f00c404b40c98006040203bca5d08d101d6082810101a2112200fc1450292000c43a80cf003e0324265875c803f000c00f8945000601d44ca8875103205243e0813d055e185430b86710c0617ac03b897d019e12a400188751032053c1b2845080ef01dc128836902c9053e1c383a5077e30e44db4075928a033c0018875103205243e0813d029e0abc30a860300ea06541b4825110c225f203ac1490f8204f415786170ca617ac58b816512fa01d41e383870ff6337c25e89a6829f000c00fc01f01b626da0a4c35f019d051e2d6813a828b19bc4b3413d8026000c17e413b84f2040a09cc0130d65037607080dc8267004c2f14131802604c443188ad05f624a2004c0470011049e009870482330744577411194d21c0a07fc021002a07d2009c003002503f60378c1e817302e40dd40f994a602da045c9ef07820b1a031c32d04c9004e07e8013023a03e417c8062802703f421980db0116004c10f40fd8116004c06d82ce8117036c07c80fd05f22ef4009808b0eb503f600982f901fa147c219875a81fb004c601896281f303f410880f881fb220c4c240f99106004c5b940e3867e1ffa06eccf109ed035e3e180e1132d03264ca80e10f8100ce20d80ec8027004c2bb85908027004c00180330192176c4b540c98006004c051896b00cf019c1f740338066004c3d2408995c20ec4226405383a2014a009c0130112176c2194013800613ac17c80890a3a004c08e813f0246105c09386070a5a122a009c0890a3a0d8400980890a3a035c3008c03000600cc0cd8cd3019e326c26f80c9133e204420f856d03a213d433586730cea19dc3298619054e322a064c5b50fde24a40e880c881af004c6018cd68193164c0bc406d8af603e2009c4cb05f2004c03680e701120a0c09381d7071e045a05bcbbb066d01b600982f9011201a409c813d02322ab405b838f0742075c06b40138026000c27582f90af6022428e80e301ea039c03680c9069203742dc406d8006148c0b0806c81c701a4413820e81bb04fc06e40c98af6000c1ab81ed18f2168c0ff8632816f11341be83d28027085417c80b70af6143407884b10192217c215808900d2004c099822e81931434044806910be0c9c116842b08520e8424b40b7816e264c04440b780660be4524846100660be452486bf00061f4464d8cd3196a07441ef815e8073010c0fa4033800600e42d880c90066176c3844033807216c406480fd09c203fc2d986fd0b0605fc17c80e301da0d240198707050a07440c9871c806703f4270857f09d6158405780050e1600cc0e780b716e903b62bd835705e1038e01c85b106be032203fc52b00fd00e600182f90276022c2c485b10b660be427580ff027600e42bf8cd719a6165c0718795055a062449540e3827e13ac266811d0afa209c07180ed004e04441e0846e827f0a6c0ff86de807304942128a850ac204742be80050072045209dc433011104ce078813d155a04e2036c0690a3a01b2009c56108a20b54009412595d612bc18740dd85d6128c4f781ed01ba0f0426640dd804e063406e40ff850614b407f853881bb0a7408c80e701b903fe28e808881f30d5c63c40c981f21cba055c021053607fc3c140a5831a07ea047c4b90e1d022627584cc80a7014c5ea400581b6001404485b312110226001800501b61e142d98089000a036c3cb8923107a000404782f9059e24fc2bd80a5125a108c05581f9119102ae0a08a3b0996198c05689170bda01d459c408f82fe022406d80050f2e023c2658730811f245c02f809e811316cc06d80050b6224d422b8730800f02243f940058006001c079808f0afe001c00280c90e15023e00380050002176c2bf847b0e15001e00180ab000e001417c817f0afe334c6768103024e1474141808f024a165a06bc32f004d02ae2d986dd000f001c2658007000a15fc00183ff015625aa05bca7901ae1cb439580b70e39035e41b8839063e2f1a003c007000a0be4000808b0193036c220408b823a018e03180a2800f16cc00280030002174c1c4817f01b6162400380fd014a0d6c3df40078afe176c0b44005800a03cc00380050b66132c3934007800a05fc2d980f30f1e24040018833013e028c23b89030e4e12fc03c40058006000406d857f000e0a642bd8357000a15842d985b11982022c6698ced0192130c292803502a22c8a064c5610946109c2b287fd11661f9c09f807703a226342f3847302c5022e000857b06ae158414c80c9011631c42ad80d31645022e25483570af60a641b5830300aa048201bc3570af60a6457d808b006e2d8a045c56106ae15ec14c842515f6168c4294005800e00040bf80db0afe035c2d985b1198212d40028cd7196a06d42de84c1125500160bf841b01160d6c00580ff000a246448d8b571225001607080050226249a07fc791000a1e4a06bc007000205fc2bf85b319a620d420d883700160012003c5b3000e035c0bf85b101fe04cc463828d1516165c09ac52d0506036c55584cc826703fc270817f01b612a41ff8133051a2a2c09a8bcb0cd6) (q (ReplayFast.packedGroup 6 0x465428aeb0022006c212820b006215842bc8bbb0a5a0cda008c38f0bea006c008838f084a082c5428aeb0062167c2238337008a090c08d8031084a082c5428aeb08b200ec3e5401b80220e3c1cf842504162a140188561004211742408035003500861c78425041615840108a53004e0b1c052811b0b3e229c01583cb091604da010ca850c8a008408d80e702a60ea2010c38f03ad00465428aeb04460e3c1cf8425041600242b083590af200440a8802708ba284200dc01b004d0026017802100b61094258810b0ac215f40048a5300ba0232017c0370042016c004857d084a1584017805d000603f201bc009009227bc2b08c27078900860108037007a0126024813f011500de01b8021150a0474004857d006210942b08b63089203d42cf833700a22eec163403d861a008201bc1250043085401e8049084a00dc224852f004100de01e804915d615f401884250ac2167c2238037000d0126575805b001215f401884250ac22d840248c0503b6167c029404596c60e84013403d8062002401e82c300b615f421285610a5a0a0c1308595042a03bc5e1815101c500f6296803d001230141718009007a15f42b08050807b016c004857d084a158408f803d008a0ddc1d88027177602fc010c0030041001e0258006807b2d3401887d701a6017c00b803d01c61fca02fc11f0191016e0e988010012301427281fd01690086010810080a713a4017804b802e02da004c00900b60a6c14c8031084a017c030811d150a012c1858953089205b42cf800700a60864031406180c2017c07d829b00120232030c05f05220a7414d82990062040452a803d0361017e5b1800980120a6c14e8027071e02c4266400985360a640048031084a14cc042809d00861fca004c01900621094297859f096200240758b6314aa001a02dc52d006217f414c848f0596105c05c40538436050a024c38f16c500ae1e688a6804300ac0108003020a0e7c2b08594805700840018105088e0282010c1fd005600842af84fb0dc5008608f8021005615f445383cb00460b1c0728949168e048c299848a80570c2c08f857d114e2edc1b180cb01460304118402990862adc0a2401b82a206fa00ac01b16c62a8400a401b805600a200ac4250aba11bc06a84310046005400d8b62805701bc1e24029822a041200dc57109f20222008c021002a29ac23e400d80360044265800c8037006c23b838b0052004400d8477001a05fc01585b3080e2cd4489861f000a028c0e7807917aa12d4030866a80570044062800c8053036c014401b8006036c008800d02fe096c00d80298b66017a00dca8d080e16cc488835b018a2cd4481879301c2044a008c60b000216cc51682ab0afe32d400185b102ae004c00880df001a03c400281cf055e183c53c86150ce205fc5ea802900360c944cd4029801a16c400181570026004406f80f1000a073c15786150ce205fc5ea80290152051419287b5029e268a014c32512e1006e00285b30b6215fc014801b02cd00a62b084270a4615ec529401b998212d44df892a802315fc5b780110b6216cc1ab8cb5145a24844958b950052108c25a89370b86059a008c0110b6205140018157051a000c2d881570b66004c0bf857f196a28b400d802916e60a7c002401180260854001817f0afe16c42d98cb519a6165c0a28a2d00360a345458b72801b003406d8624801b070c31d8049042a0124008857f024e05fc0bd800d0056000c0474049802215fc000804902fe1a1c001870f00b600340298bf50055016e001870f0e7a15fc0938bf500560a345f681cf10420012008c1030c7612a4008835f00b6000c09d405b800215ec275863b0ac2000c2bf8127009205fc00281cf0c6e2fb403a8289051a0e3c407802f1472016c071816880b715ec00181f50156086c10e83d88093016c2bf81710fae0e7c0248407079d01263eb8b6f02e60124066838701be04340bf857f1796049c33a8619080e000c11b870f02962aec015410d880e04320b9c57f00b62df40b8c4070635016e2bf840700b50456212819c808f011c08a416f837205fc5ea416d874e2c6a0b5c003063105a653a87230b661c7203ac07508a1059e0798c9a82cb004c136413f861604fa0b1c013110d0576009825282b701a41f2410980060422090c57b02410506070842102820cec43b8b5a82af335453a886c818f004c063415586ae0a6442984910ffd053e1ef814115761854307867914f228ec2a085208293074427082350fda2ada0a2c2ef14ea23a209dca750289034625581c4809f013c3af40bd85f622ea035c29900d502ee3a089a90df5020e268813a8103036c05d80810a56129404180bd08ca14ac17040bd829602f43e94083894a14ac05d814f03ba124c04180bd8b3a153419c4083894a14ac0a781dd0b4a02f425e851b010502ee29584a501760524068414f8ac630ba0a4c32b092616942b181dc81a314ac04080bb047a072c0e483e1094a03441c085ad0b4e0cd4096c59d0ab5034616c81dd0a9630ba05dc52b18a6028c29580d1094a16941958b29084e154419480bb159e147409640d18a56314c2a5851901021294295819707f602ec03d8561047a009465040818a560cfc14180d1010209a2068c0d10a56052412c8c5282930a0c19f852b04ca020604080a281a3129406882830146) (ReplayFast.packedGroup 6 0x5fc0098005039e2f542798543055206e201ec019001a01141a0803d07fe227c000404589d6009a01ec04509d600542d984cb0079015e0c2816e808b10e400640238046028a004c02516e601744bc8009080e008459a87bd09962644022805b084223ac02f88b706ae015c4dc405f966a1ef40018871080e008400484cb00ba2644210809b070e045c204405d818a2dca02dc00310e2264402cc0450281015e2d7801f096a170a01fca75020624a401f80538d32003c000403f92521cac0298057064e0e1c01f892302fe19b45e5892680af003449440539252014c02ac2ab0019014e494803f1246000400786990c2219b4001883702fe04c400281cf030900fe494872b064a0032016c03f0059014601f8056809f00fc54b404b807e30b2024c03f042d010601f87fc806b0a640fb402b807e0342013c03f000600340008357172a0a642bd8027000a00ac02084c3006a14940038a6700e5010601f84a30ffa0582015c4cb0836048410280ec804f00fc2bd8357172a028c14c852b01020d34049894d00f62cac1c980270986132c0154027807e0a6401a852500e6072c01340098006002201fc103090e1662016ccc10af6055200ec013017900362bf800d196a003400e804109d6000400786990cda05fc2bf8ac3130a005441080f2803b003400bc0db0f0900562cb80170f09003600a8001001e1a6401685b3007a1a7c329869714f21a7433c817f01b612b420383a3062a077c051800d096a008c00e85c50ee222fc3ef8bd11219007600e834103d624b2016c045095a101c0018347005a0c540ef80a308c616b401f8b9f00fa025405681068047101c03f40158082036c000800f0d3205fc02380150006008c2d987970ec6061c3b940238046021c011817f008e12ac001800d013e015409d40238046011e0098000804700040118003000a036c00786990cda073c2d980468047001400a84070046000420d80db0532011400180ff027a01cc0a8843714ce04b43ff4023800a073c00a8d150002003c34c8611015a2adc0b440158a5a000402280db001e1a64308866d02fe004c20380030816028c01180050a72073c10481470b5e2bd403584b5001a16cc01e80470b8a2adc3b88014808f05bc41e40458ae615ec00080db0af21104012404389be138c4dc40418b6600f61b680db007a000c48b89190a1e15fc3f088350272061c35e8699001d00f653a891c8037165c230401591ba027c3c5400f82fe004c2d985b10082006c01e800302ae010c06d8935001e1f9c00380cf008a005404f81cf005a33b2022c5b10b66036c49a800f0fce001c067800302ae15ec2bf80130daa1a440c480651256050467640438b6200f40bf80130b6624842b4800d0b1900f60bf8013018600f2020ccc10b6216cc0bf857f002600f425f80db0f0a24dc00b85670fce1634003866f0da900f600680f6803705a42d881450b6605fc009803d014606a45df88c30ad2006a01ec4cb118100e62b08a53008e00e42264033966a0092010c03301b613343f487d10bb610cc01089328077028c1438aaa806700cc208803b0b66036c496403b8afe000c0ae817f0b6620e4462828d0cde1f945458930806f121c64f4033826a036c00080330b6624b2019c003006616cc41c403382fe15fc001815d0b661f9400b818708361a640068070805f16d40a240258e6e008609a8020804714b40d94021804216d43ac80db0eb6000c09d81630e060444012875f005e1c6c0158022805f13843b687d50a1a185433c83048057101c01981210146084c29a4025804202ec3a080030b6a1d6406d81110df61d6c203813b0ebe013c27087b911321d1c1c384a9171209dc1f3812f00ea010c4f44023829205a2010c5b506be1d6200dc4770b1900662cb80178b62003e001857f018e003c2d98ced0006055c122817b127205240a2400f800216c4001815703a2004c0bf81870d3200540078017055e18543388b8705e9005e2d8800302ae037c07080cf16c60032007c00f0b62000c0ab81d1000205fc009824509d60e1c4a4814d03fe0514036830b0ef5003e0ac80010b62000c0ab81d1002605fc0c38699002a16cc2bf8005001e0e1c06e8c49019e037c1cc8c410d0900560bf80130b1a11b429d8bda801f0564002800302ae00040bf801309d6003c06784cd002a03840c8401580261d54185851d1425003e0cf842500190026099816510e1001e0088009000e003c258858f0af2000c18b8014801f00c42fe801100b204aa003c2150816001c00884cd03ca025a003c00f000e005c00c85790022158400d80210046123423e40218a62005c00c802702ee0e5c35c401980320104075401b8022133200bc5790022109400b8025102e022406c84a30b8d001e0078579006210942b0801b000e005c2fe80f8800f00240948021003615e40088031084a15841d3802b16c6001c0f284cc80570e9c0b6857900061584151804104d60b1c04c4021803600c4672401b8a6615e40018011001210942b0859f0a6214bc1dd8448801f0ffc2bc800900621094007852d115e006a008c0310cba085457589430042004400484250af2006e0f7801a804300c4074401b82d6049c0d68001009e0664504401180d2004428e82328023004457d8aeb084a2a14018859f16c6039c105856101d6075c19b85791775))) (q (ReplayFast.packedGroup 4 0x342888cd680030004004400f8002007a006c0010335002e00088cc800b00044a388e7000606e4006800b001e0d5c2bd8005080e00d4009804100d6102c04182130165004e00181b9001a002c0078005005a168401d8102801f000400181b9001a002c00287c31176003c4cb80d712da185c32985b5136a101c01087fb0002101c00280db00120e244bf802b0869003e65a8001000606e445d800d0016101c1ff84a90042268421180db0082002440d82630086007a006c0010039002e00088ed0b6a26d400584cb0049002e00084070042000c0dc80050f8601644cb4005996a00cc000c00d001e000400280a700161e140078001000a000c0068135002602ba000c0010205004e01383488003004c0008003026a036c09e800d0952003c28e8637021207d40e0815b05360f6460283c88027002c00b400f81b6002c2bf835f16e5002e023800d0026003c00282150015003e0e7800302fe000400786990cda184402b401380aa040a005c01909d6002c01180148017000c000817f0026014c27580150b66002c3ef81871065002e01e857f0cf6000c006844f080e0ffc0938021007e002c2118045105e1f145e681b8808b00f402287db0fd60a345b2404582fe061a00cc019008a12ac01e80030692013a022c0030002003c34c86110cda) (q (ReplayFast.packedGroup 3 0x400180a300ce040a001c103002a176c0018cd3001e137c006802109821324002834b0012002c146810f046a006c29680070062335c028804b02ce1ee46824009800a000c6698049010209ec0048d04801b00dc2ed8011001e137c00a8167001a13d43358667166e0012008c47f001e176c0018cd30af200542758011084a0aac01c801b02ce005c03b800507be004c59b8a171432143433e84c70c2619a406380290a6e285408c84cf0122013200bc5db096a0aac0b384250006003c26f8cd3002a0014243888f166e2aac2a2867d0b3e0d9a00ac5db0006334c0e8866f0035002e017800a8027057c1ef81668013) (ReplayFast.packedGroup 0 0xa7501b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22010 : (runProg 6 (evenMask 217) (s22010,get4 s22010 0) p22010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h12 h36 h64 h69 h79 h84 h96 h104 h108 h119 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2859 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2860 119) 120) 127)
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
  have good : Claims4 f s22010 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5272 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z969 u87 87) u115 115),(R Z7268 u108 108),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,(R Z1974 u104 104),Z3527⟩,⟨⟨Z289,(R Z5434 u96 96),Z289,Z289⟩,(R u84 Z1220 84),Z2310,Z3808⟩,⟨⟨Z487,(R Z5598 u96 96),Z487,Z487⟩,Z1407,Z2608,(R Z4777 u12 12)⟩,⟨⟨(R u7 Z707 7),Z5759,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1703 65),(R u64 Z3077 64),Z4956⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),(R Z7663 u108 108),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u57 Z2089 57),Z3594⟩,⟨⟨(R u71 Z319 71),Z5467,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1280 121),(R u126 Z2377 126),Z3864⟩,⟨⟨(R Z540 u79 79),(R Z5618 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,(R (R Z1470 u30 30) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z4819 u12 12)⟩,⟨⟨(R Z783 u12 12),(R Z5812 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1753,(R u126 Z3208 126),(R (R Z4998 u36 36) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5348 u96 96) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1074 u69 69) u117 117),(R (R Z2161 u46 46) u58 58),Z3677⟩,⟨⟨(R u71 Z368 71),(R Z5511 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1338,(R u127 Z2439 127),(R Z4318 u96 96)⟩,⟨⟨Z609,(R Z5641 u96 96),Z609,Z609⟩,(R u126 Z1536 126),(R u57 Z2945 57),(R Z4857 u12 12)⟩,⟨⟨(R u65 Z847 65),Z6713,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1793,Z3353,(R Z5049 u115 115)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5382,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1124,Z2232,Z3739⟩,⟨⟨Z459,Z5544,Z459,Z459⟩,Z1377,(R u57 Z2512 57),(R Z4506 u36 36)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5691 u36 36),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u64 Z1615 64),(R u126 (R u121 Z2997 121) 126),Z4922⟩,⟨⟨(R u84 Z901 84),(R Z6897 u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1902,Z3443,(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5283,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1000 84),Z7447,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u7 Z1984 7),Z3548⟩,⟨⟨(R Z294 u69 69),(R (R Z5438 u96 96) u115 115),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1235,(R (R Z2320 u46 46) u61 61),Z3833⟩,⟨⟨Z491,(R Z5602 u96 96),Z491,Z491⟩,Z1423,Z2623,(R (R Z4787 u12 12) u36 36)⟩,⟨⟨(R u7 Z716 7),(R Z5770 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1729,(R u64 Z3090 64),(R Z4966 u96 96)⟩⟩,⟨⟨⟨Z35,Z5321,Z35,Z35⟩,⟨(R u84 Z1018 84),(R Z7764 u108 108),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u121 Z2117 121),Z3610⟩,⟨⟨(R u7 Z337 7),Z5474,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1310 u30 30) u58 58),(R u126 Z2386 126),Z3881⟩,⟨⟨Z574,(R Z5623 u96 96),Z574,Z574⟩,Z1478,(R u126 (R u120 Z2809 120) 126),(R (R Z4828 u12 12) u96 96)⟩,⟨⟨Z802,(R Z5833 u117 117),Z802,Z802⟩,Z1757,(R u127 (R u119 Z3255 119) 127),Z5015⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5356 u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1079,(R Z2183 u108 108),Z3696⟩,⟨⟨(R u1 Z398 1),(R Z5515 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1346,Z2463,(R Z4430 u96 96)⟩,⟨⟨Z632,(R Z5655 u36 36),Z632,Z632⟩,(R Z1547 u96 96),(R u121 Z2949 121),(R Z4869 u12 12)⟩,⟨⟨(R u65 Z854 65),Z6885,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1817 u103 103) u115 115),Z3372,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5397,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1128,(R Z2236 u108 108),Z3763⟩,⟨⟨Z472,Z5570,Z472,Z472⟩,Z1385,(R (R Z2556 u115 115) u117 117),Z4582⟩,⟨⟨Z680,(R (R Z5703 u36 36) u117 117),Z680,Z680⟩,(R u64 Z1626 64),(R u57 Z3021 57),Z4928⟩,⟨⟨(R u84 Z905 84),Z6953,(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3455,(R Z5241 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5296,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1004 84),(R Z7518 u108 108),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1995 7),Z3564⟩,⟨⟨(R Z298 u69 69),(R Z5444 u36 36),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1265 121),Z2334,Z3840⟩,⟨⟨(R Z515 u12 12),(R Z5608 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u84 Z1434 84),(R u120 Z2703 120),(R Z4792 u12 12)⟩,⟨⟨(R u7 Z723 7),Z5777,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1741,(R Z3119 u128 128),(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5340 u36 36) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1022 84),(R u121 Z2125 121),Z3635⟩,⟨⟨(R u7 Z342 7),Z5486,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1317,(R u126 Z2393 126),(R Z4202 u96 96)⟩,⟨⟨Z583,(R (R Z5628 u96 96) u117 117),Z583,Z583⟩,Z1487,(R u126 Z2816 126),(R (R Z4832 u12 12) u96 96)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5843 u115 115) u117 117),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z1761,(R u64 (R u62 Z3276 62) 64),Z5027⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5366,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1102 u30 30) u54 54),(R Z2188 u108 108),Z3712⟩,⟨⟨(R u65 Z422 65),(R Z5524 u36 36),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1358,Z2484,(R Z4442 u96 96)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5663 u36 36),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R Z1576 u63 63),(R u121 Z2956 121),(R Z4881 u12 12)⟩,⟨⟨Z882,Z6889,Z882,Z882⟩,(R (R Z1865 u104 104) u108 108),Z3385,Z5212⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5406,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1141 7),(R Z2240 u108 108),Z3780⟩,⟨⟨Z479,(R (R Z5588 u36 36) u96 96),Z479,Z479⟩,Z1390,(R (R Z2581 u54 54) u58 58),(R Z4702 u115 115)⟩,⟨⟨Z692,Z5732,Z692,Z692⟩,(R u1 Z1674 1),(R u57 Z3034 57),Z4935⟩,⟨⟨Z909,Z6980,Z909,Z909⟩,Z1937,Z3471,(R Z5247 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5305 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),Z7554,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2055 u36 36) u56 56),Z3570⟩,⟨⟨(R u7 Z314 7),(R Z5460 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 Z1274 121),(R Z2344 u125 125),Z3859⟩,⟨⟨Z522,(R (R Z5612 u96 96) u115 115),Z522,Z522⟩,(R Z1443 u96 96),(R u120 Z2709 120),(R (R Z4801 u12 12) u36 36)⟩,⟨⟨Z774,Z5794,Z774,Z774⟩,Z1749,(R u126 Z3204 126),(R (R Z4986 u96 96) u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5344 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1054,Z2136,Z3649⟩,⟨⟨(R u71 Z362 71),(R Z5501 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1328,(R Z2426 u63 63),(R Z4262 u96 96)⟩,⟨⟨(R Z596 u108 108),(R (R Z5634 u96 96) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,(R Z1498 u125 125),(R (R u120 (R Z2930 u104 104) 120) u128 128),(R (R Z4839 u12 12) u36 36)⟩,⟨⟨(R u1 Z823 1),(R Z5858 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1765,Z3322,(R Z5042 u115 115)⟩⟩,⟨⟨⟨Z141,Z5374,Z141,Z141⟩,Z1108,Z2207,Z3733⟩,⟨⟨(R u65 Z430 65),(R (R Z5528 u36 36) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1372,(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z4469 u36 36)⟩,⟨⟨Z652,(R Z5673 u36 36),Z652,Z652⟩,(R (R (R Z1600 u79 79) u87 87) u96 96),(R u121 Z2963 121),(R Z4887 u12 12)⟩,⟨⟨(R u84 Z892 84),Z6893,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1869 u104 104) u108 108),Z3425,Z5220⟩⟩,⟨⟨⟨Z270,Z5429,Z270,Z270⟩,(R Z1203 u20 20),Z2248,Z3801⟩,⟨⟨Z483,(R (R Z5592 u36 36) u96 96),Z483,Z483⟩,Z1394,Z2589,(R Z4744 u12 12)⟩,⟨⟨Z701,Z5741,Z701,Z701⟩,(R u65 Z1695 65),(R u127 (R u121 Z3056 121) 127),(R Z4948 u117 117)⟩,⟨⟨(R Z938 u20 20),Z7025,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1957,Z3498,Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5273 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z997 84),Z7341,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1975,Z3531⟩,⟨⟨Z290,(R Z5435 u96 96),Z290,Z290⟩,(R u120 (R u84 Z1221 84) 120),Z2313,Z3809⟩,⟨⟨Z488,(R Z5599 u96 96),Z488,Z488⟩,(R (R Z1415 u12 12) u20 20),Z2610,(R Z4782 u12 12)⟩,⟨⟨(R u7 Z710 7),Z5766,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1704 65),(R u64 Z3078 64),Z4960⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1015 84),(R Z7683 u108 108),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u57 Z2095 57),Z3595⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103),(R Z5469 u117 117),(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103),(R (R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87) u103 103)⟩,Z1282,(R u126 Z2380 126),Z3866⟩,⟨⟨(R Z541 u79 79),(R Z5619 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,(R (R Z1472 u30 30) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4824 u12 12)⟩,⟨⟨Z795,Z5817,Z795,Z795⟩,Z1754,(R u126 Z3209 126),(R Z5000 u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5350 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z2162 u46 46) u58 58),Z3679⟩,⟨⟨(R Z386 u104 104),(R Z5512 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,Z1339,(R (R Z2449 u79 79) u103 103),(R Z4350 u115 115)⟩,⟨⟨Z620,(R (R (R Z5643 u96 96) u115 115) u117 117),Z620,Z620⟩,(R u126 Z1544 126),(R u57 Z2946 57),(R Z4859 u12 12)⟩,⟨⟨(R u65 Z849 65),Z6729,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1813 u103 103),Z3355,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5388,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1125,Z2233,Z3741⟩,⟨⟨Z467,Z5549,Z467,Z467⟩,Z1378,(R u57 Z2518 57),Z4514⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5696 u36 36),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u64 Z1616 64),(R u126 (R u121 Z2998 121) 126),(R Z4924 u96 96)⟩,⟨⟨(R u84 Z902 84),Z6898,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1919 u69 69) u103 103),Z3446,(R Z5238 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5288 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1001 84),Z7466,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1986 7),Z3550⟩,⟨⟨(R Z295 u69 69),(R (R Z5439 u96 96) u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1239 57),Z2325,Z3835⟩,⟨⟨Z492,(R (R Z5603 u96 96) u115 115),Z492,Z492⟩,(R u84 Z1428 84),(R Z2634 u55 55),(R Z4788 u12 12)⟩,⟨⟨(R u7 Z719 7),Z5772,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1735 u36 36),Z3091,Z4968⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5322 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),(R Z7838 u108 108),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u121 Z2119 121),Z3611⟩,⟨⟨(R u7 Z339 7),(R Z5476 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1311 u30 30) u58 58),(R u126 Z2388 126),(R Z3927 u36 36)⟩,⟨⟨Z575,(R Z5625 u96 96),Z575,Z575⟩,Z1481,(R u126 (R u120 Z2812 120) 126),(R (R Z4829 u12 12) u96 96)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5838 u115 115),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,Z1758,(R u127 Z3256 127),(R Z5016 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5357 u36 36),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1082,(R Z2185 u108 108),Z3707⟩,⟨⟨(R u65 Z415 65),(R (R Z5517 u96 96) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1347,(R u64 Z2471 64),(R Z4434 u96 96)⟩,⟨⟨Z635,(R Z5656 u36 36),Z635,Z635⟩,Z1553,(R u121 Z2952 121),(R Z4870 u12 12)⟩,⟨⟨(R u65 Z856 65),Z6886,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1847,Z3375,Z5206⟩⟩,⟨⟨⟨Z189,(R Z5399 u117 117),Z189,Z189⟩,(R u7 Z1132 7),(R Z2237 u108 108),Z3775⟩,⟨⟨Z476,Z5575,Z476,Z476⟩,Z1387,Z2560,Z4614⟩,⟨⟨Z683,(R Z5713 u117 117),Z683,Z683⟩,Z1659,(R u57 Z3022 57),Z4930⟩,⟨⟨(R u84 Z906 84),(R Z6955 u108 108),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1924,Z3456,(R (R Z5242 u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5298 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1005 84),Z7529,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R Z2052 u36 36),Z3566⟩,⟨⟨(R u7 Z306 7),(R Z5448 u36 36),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1268 121),Z2336,Z3841⟩,⟨⟨(R Z517 u12 12),(R Z5609 u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,(R u84 Z1435 84),(R u120 Z2704 120),(R Z4793 u12 12)⟩,⟨⟨(R u7 Z725 7),(R (R Z5779 u115 115) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1743,(R (R Z3120 u108 108) u128 128),(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5341 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u121 Z2126 121),Z3642⟩,⟨⟨(R u7 Z343 7),(R Z5490 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1320,(R u126 Z2394 126),Z4222⟩,⟨⟨Z586,(R Z5630 u96 96),Z586,Z586⟩,(R Z1495 u125 125),(R u126 Z2818 126),(R (R (R Z4833 u12 12) u96 96) u115 115)⟩,⟨⟨Z811,(R Z5845 u115 115),Z811,Z811⟩,Z1762,(R u64 (R u62 Z3277 62) 64),Z5034⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5369 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1103,Z2189,Z3713⟩,⟨⟨(R u65 Z424 65),(R Z5525 u36 36),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1359,(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z4446 u96 96)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5664 u36 36),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R Z1577 u63 63),(R u121 Z2957 121),(R Z4883 u12 12)⟩,⟨⟨(R Z887 u20 20),Z6890,(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z1866 u104 104) u108 108),Z3386,Z5213⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5408 u115 115) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1143 7),Z2241,Z3782⟩,⟨⟨Z480,(R (R Z5589 u36 36) u96 96),Z480,Z480⟩,Z1391,(R (R Z2582 u54 54) u58 58),(R Z4714 u117 117)⟩,⟨⟨Z696,(R Z5734 u117 117),Z696,Z696⟩,(R u65 Z1689 65),(R u127 (R u121 Z3045 121) 127),(R Z4939 u96 96)⟩,⟨⟨Z910,(R Z6988 u108 108),Z910,Z910⟩,(R (R Z1945 u46 46) u54 54),Z3472,(R Z5251 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5308 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),(R Z7562 u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R Z2056 u36 36) u56 56),Z3585⟩,⟨⟨(R u7 Z315 7),Z5462,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1276 121),(R Z2345 u125 125),Z3861⟩,⟨⟨Z523,(R (R Z5613 u96 96) u117 117),Z523,Z523⟩,Z1447,(R u120 (R u84 Z2710 84) 120),(R Z4811 u12 12)⟩,⟨⟨(R Z779 u12 12),Z5796,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1750,(R u126 Z3205 126),(R (R Z4987 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5345 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1070 u69 69) u87 87),Z2138,Z3671⟩,⟨⟨(R u71 Z363 71),(R Z5504 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1331,Z2428,Z4274⟩,⟨⟨(R Z597 u108 108),(R Z5636 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,(R Z1499 u125 125),(R u57 Z2939 57),(R (R Z4840 u12 12) u36 36)⟩,⟨⟨(R u65 Z840 65),(R (R Z5864 u115 115) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1787 u36 36),Z3326,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5375,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1110,Z2226,Z3735⟩,⟨⟨(R u65 Z431 65),(R Z5530 u36 36),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1373,(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z4470 u36 36)⟩,⟨⟨Z653,(R Z5678 u36 36),Z653,Z653⟩,Z1611,(R (R u121 Z2964 121) u125 125),(R Z4892 u12 12)⟩,⟨⟨(R u84 Z894 84),Z6894,(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z1870 u104 104) u108 108),Z3427,(R Z5222 u96 96)⟩⟩,⟨⟨⟨Z286,(R (R Z5431 u36 36) u96 96),Z286,Z286⟩,(R (R Z1205 u20 20) u56 56),Z2254,Z3803⟩,⟨⟨Z484,(R (R (R Z5593 u36 36) u96 96) u115 115),Z484,Z484⟩,Z1395,Z2596,(R Z4749 u12 12)⟩,⟨⟨Z702,(R (R Z5743 u115 115) u117 117),Z702,Z702⟩,(R u65 Z1698 65),(R u127 (R u121 Z3057 121) 127),Z4950⟩,⟨⟨(R Z940 u20 20),(R Z7032 u108 108),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z1971 u104 104),Z3501,Z5268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),Z7354,(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z1976 u104 104),Z3534⟩,⟨⟨Z292,(R Z5436 u96 96),Z292,Z292⟩,(R u120 Z1224 120),(R (R Z2316 u46 46) u61 61),Z3823⟩,⟨⟨Z489,(R Z5600 u96 96),Z489,Z489⟩,(R (R Z1419 u12 12) u20 20),Z2611,(R Z4784 u12 12)⟩,⟨⟨(R u7 Z713 7),Z5768,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1706,(R u64 Z3088 64),(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1016 84),(R Z7728 u108 108),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u121 Z2112 121),Z3596⟩,⟨⟨Z334,Z5471,Z334,Z334⟩,Z1288,(R u126 Z2382 126),Z3868⟩,⟨⟨(R Z544 u79 79),(R (R Z5620 u96 96) u115 115),(R Z544 u79 79),(R Z544 u79 79)⟩,Z1474,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z4826 u12 12) u36 36) u96 96)⟩,⟨⟨Z797,Z5821,Z797,Z797⟩,Z1755,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5352 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,Z2171,Z3689⟩,⟨⟨Z387,(R Z5513 u96 96),Z387,Z387⟩,Z1340,Z2459,Z4362⟩,⟨⟨Z625,(R (R Z5645 u96 96) u115 115),Z625,Z625⟩,(R u126 Z1545 126),(R u57 Z2947 57),(R Z4861 u12 12)⟩,⟨⟨(R u65 Z851 65),(R Z6879 u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1814 u103 103) u115 115),Z3357,(R Z5195 u96 96)⟩⟩,⟨⟨⟨Z185,(R Z5393 u117 117),Z185,Z185⟩,Z1126,Z2234,Z3750⟩,⟨⟨Z469,Z5552,Z469,Z469⟩,Z1381,(R u121 Z2541 121),Z4546⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5698 u36 36) u115 115) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1623,Z3018,Z4926⟩,⟨⟨(R u84 Z903 84),Z6899,(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3451,(R Z5239 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5290,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1002 84),(R Z7484 u108 108),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1990 7),Z3551⟩,⟨⟨(R Z296 u69 69),(R Z5441 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),Z2326,Z3837⟩,⟨⟨Z493,(R (R Z5604 u96 96) u117 117),Z493,Z493⟩,(R u84 Z1429 84),Z2666,(R Z4789 u12 12)⟩,⟨⟨(R u7 Z720 7),(R Z5774 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1739,(R Z3095 u58 58),(R (R Z4979 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5325,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1020 84),(R u121 Z2121 121),Z3613⟩,⟨⟨(R u7 Z340 7),Z5479,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1313 u30 30) u58 58),(R u126 Z2390 126),Z4058⟩,⟨⟨Z578,(R Z5626 u96 96),Z578,Z578⟩,Z1484,(R u126 (R u120 Z2813 120) 126),(R (R Z4830 u12 12) u96 96)⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5839 u117 117),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,Z1759,(R u127 (R u119 Z3257 119) 127),(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5361 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1088,(R Z2186 u108 108),Z3708⟩,⟨⟨(R u65 Z418 65),(R Z5519 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1349,Z2472,(R Z4438 u96 96)⟩,⟨⟨Z644,(R (R Z5659 u36 36) u117 117),Z644,Z644⟩,Z1554,(R u121 Z2953 121),(R (R Z4872 u12 12) u117 117)⟩,⟨⟨Z859,Z6887,Z859,Z859⟩,Z1848,Z3382,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5401,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1135 7),(R Z2238 u108 108),Z3776⟩,⟨⟨Z477,(R Z5582 u117 117),Z477,Z477⟩,Z1388,Z2563,(R Z4634 u117 117)⟩,⟨⟨Z685,Z5723,Z685,Z685⟩,(R u1 Z1663 1),(R u57 Z3032 57),(R Z4932 u115 115)⟩,⟨⟨Z907,Z6957,Z907,Z907⟩,Z1925,Z3458,(R (R Z5243 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5301,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1006 84),(R Z7552 u104 104),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R (R Z2053 u36 36) u56 56),Z3568⟩,⟨⟨(R u7 Z308 7),(R Z5452 u36 36),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u121 Z1270 121),Z2339,Z3854⟩,⟨⟨(R Z518 u12 12),(R Z5610 u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1436,(R u120 (R u84 Z2705 84) 120),(R Z4797 u12 12)⟩,⟨⟨Z758,(R Z5781 u115 115),Z758,Z758⟩,Z1744,(R Z3121 u108 108),(R Z4984 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5342 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1032,(R u121 Z2128 121),Z3645⟩,⟨⟨(R u7 Z344 7),Z5492,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1322,Z2401,Z4226⟩,⟨⟨Z593,(R Z5632 u96 96),Z593,Z593⟩,(R Z1496 u125 125),(R u120 (R u119 Z2908 119) 120),(R (R (R Z4834 u12 12) u96 96) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5848 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1763,(R u64 (R u62 Z3280 62) 64),Z5036⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5371,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1104,Z2194,Z3715⟩,⟨⟨(R u65 Z427 65),(R Z5526 u36 36),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1369,(R (R Z2503 u108 108) u128 128),(R (R Z4454 u96 96) u117 117)⟩,⟨⟨(R Z650 u69 69),(R Z5665 u36 36),(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1579 u63 63),(R u121 Z2961 121),(R (R Z4884 u12 12) u115 115)⟩,⟨⟨(R Z888 u20 20),Z6891,(R Z888 u20 20),(R Z888 u20 20)⟩,(R Z1867 u104 104),Z3388,Z5216⟩⟩,⟨⟨⟨Z247,(R Z5410 u115 115),Z247,Z247⟩,(R u7 Z1146 7),Z2243,Z3783⟩,⟨⟨Z481,(R (R Z5590 u36 36) u96 96),Z481,Z481⟩,Z1392,(R (R Z2585 u54 54) u58 58),(R (R Z4738 u12 12) u96 96)⟩,⟨⟨Z699,Z5736,Z699,Z699⟩,(R u65 Z1692 65),(R u121 Z3047 121),Z4942⟩,⟨⟨Z915,Z6999,Z915,Z915⟩,(R (R Z1949 u46 46) u54 54),Z3491,(R Z5256 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5314 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1011 84),(R Z7608 u108 108),(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z2083,Z3589⟩,⟨⟨(R u7 Z316 7),Z5464,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1277 121),(R Z2346 u125 125),Z3862⟩,⟨⟨Z529,(R Z5615 u96 96),Z529,Z529⟩,Z1461,(R u120 (R u84 Z2711 84) 120),(R (R Z4813 u12 12) u96 96)⟩,⟨⟨(R Z780 u12 12),(R Z5798 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1751,(R u126 Z3206 126),(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5346 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z2157 u46 46) u58 58),Z3674⟩,⟨⟨(R u71 Z365 71),(R (R Z5509 u36 36) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1336,(R u127 Z2430 127),Z4286⟩,⟨⟨(R Z598 u108 108),(R (R Z5638 u96 96) u115 115),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u126 Z1533 126),(R u57 Z2940 57),(R (R Z4842 u12 12) u36 36)⟩,⟨⟨(R u65 Z843 65),Z6030,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1788 u36 36),Z3341,Z5045⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5378 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1114,Z2228,Z3737⟩,⟨⟨Z436,Z5532,Z436,Z436⟩,Z1375,Z2507,(R Z4474 u36 36)⟩,⟨⟨Z657,(R Z5680 u36 36),Z657,Z657⟩,Z1612,(R u126 (R u121 Z2992 121) 126),(R (R Z4896 u12 12) u115 115)⟩,⟨⟨Z897,Z6895,Z897,Z897⟩,Z1871,Z3428,(R (R Z5235 u36 36) u96 96)⟩⟩,⟨⟨⟨Z287,(R Z5432 u96 96),Z287,Z287⟩,(R Z1206 u56 56),(R (R Z2264 u12 12) u36 36),Z3805⟩,⟨⟨Z485,(R (R (R Z5594 u36 36) u96 96) u117 117),Z485,Z485⟩,Z1398,Z2602,(R (R Z4771 u12 12) u96 96)⟩,⟨⟨Z703,(R Z5745 u115 115),Z703,Z703⟩,(R u65 Z1700 65),(R u121 Z3060 121),(R Z4953 u96 96)⟩,⟨⟨(R Z941 u20 20),Z7150,(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z1972 u104 104),Z3505,Z5270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5277,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z999 84),Z7375,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1981 7),Z3547⟩,⟨⟨Z293,(R Z5437 u96 96),Z293,Z293⟩,(R u120 (R u84 Z1227 84) 120),(R (R Z2318 u46 46) u61 61),Z3830⟩,⟨⟨Z490,(R Z5601 u96 96),Z490,Z490⟩,(R u84 Z1422 84),Z2612,(R (R Z4786 u12 12) u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z5769 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1712,(R u64 Z3089 64),Z4964⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1017 84),(R Z7744 u108 108),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 Z2115 121),Z3606⟩,⟨⟨(R u7 Z336 7),Z5473,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1291,(R u126 Z2384 126),Z3875⟩,⟨⟨(R Z545 u79 79),(R (R Z5621 u96 96) u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,Z1476,(R (R Z2744 u54 54) u61 61),(R (R Z4827 u12 12) u96 96)⟩,⟨⟨Z799,(R Z5830 u115 115),Z799,Z799⟩,Z1756,(R u127 (R u119 Z3254 119) 127),Z5010⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5353 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1077,Z2180,Z3691⟩,⟨⟨(R u1 Z389 1),(R Z5514 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1341,(R u64 Z2460 64),(R (R Z4422 u36 36) u96 96)⟩,⟨⟨Z631,(R (R Z5648 u96 96) u117 117),Z631,Z631⟩,(R u126 Z1546 126),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4866 u12 12)⟩,⟨⟨(R u65 Z853 65),Z6884,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1816 u103 103) u115 115),Z3359,Z5201⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5395,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1127,Z2235,Z3756⟩,⟨⟨Z470,(R Z5568 u117 117),Z470,Z470⟩,Z1384,(R u121 Z2542 121),(R Z4574 u117 117)⟩,⟨⟨Z679,(R (R Z5700 u36 36) u115 115),Z679,Z679⟩,(R u64 Z1625 64),(R u57 Z3020 57),Z4927⟩,⟨⟨(R u84 Z904 84),Z6926,(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3454,(R Z5240 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5294 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1003 84),(R Z7508 u108 108),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u7 Z1992 7),Z3563⟩,⟨⟨(R Z297 u69 69),(R Z5443 u36 36),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1248 57),Z2332,Z3839⟩,⟨⟨(R Z514 u12 12),(R Z5606 u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1430,Z2668,(R Z4790 u12 12)⟩,⟨⟨(R u7 Z722 7),(R Z5775 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1740,(R (R Z3118 u108 108) u128 128),(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5327 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1021 84),(R u121 Z2123 121),Z3620⟩,⟨⟨(R u7 Z341 7),(R Z5484 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1314 u30 30) u58 58),(R u126 Z2391 126),(R Z4070 u96 96)⟩,⟨⟨Z580,(R (R Z5627 u96 96) u115 115),Z580,Z580⟩,Z1485,(R u126 Z2815 126),(R (R Z4831 u12 12) u96 96)⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5841,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,Z1760,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5022⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5365,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1101 u30 30) u54 54),Z2187,Z3710⟩,⟨⟨(R u65 Z421 65),(R Z5522 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1352,(R u64 Z2473 64),(R Z4441 u96 96)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5661 u36 36),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,Z1574,(R u121 Z2955 121),(R Z4874 u12 12)⟩,⟨⟨Z864,Z6888,Z864,Z864⟩,Z1854,Z3384,(R Z5210 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5404 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1137 7),(R Z2239 u108 108),Z3778⟩,⟨⟨Z478,(R (R Z5587 u36 36) u96 96),Z478,Z478⟩,Z1389,Z2576,Z4666⟩,⟨⟨Z689,Z5730,Z689,Z689⟩,(R u1 Z1672 1),(R u57 Z3033 57),(R Z4933 u117 117)⟩,⟨⟨Z908,(R Z6978 u108 108),Z908,Z908⟩,Z1931,Z3469,(R Z5245 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5303 u115 115) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R Z7553 u108 108),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z2054 u56 56),Z3569⟩,⟨⟨(R u7 Z310 7),Z5458,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u121 Z1271 121),(R Z2342 u125 125),Z3858⟩,⟨⟨Z519,(R Z5611 u96 96),Z519,Z519⟩,(R u84 Z1440 84),(R u84 Z2708 84),(R (R Z4800 u12 12) u96 96)⟩,⟨⟨Z761,(R Z5784 u117 117),Z761,Z761⟩,Z1746,(R (R Z3123 u108 108) u128 128),(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5343 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1044,Z2131,Z3647⟩,⟨⟨(R u71 Z361 71),Z5497,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1326,Z2402,Z4246⟩,⟨⟨(R Z594 u108 108),(R (R Z5633 u96 96) u115 115),(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1497 u125 125),(R u120 (R u119 Z2911 119) 120),(R (R Z4836 u12 12) u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z5855 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1764,Z3318,Z5040⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1107,Z2198,Z3729⟩,⟨⟨(R u65 Z428 65),(R (R Z5527 u36 36) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1370,(R (R Z2504 u104 104) u128 128),(R Z4462 u96 96)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5670 u36 36),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u127 Z1592 127),(R u121 Z2962 121),(R (R Z4885 u12 12) u117 117)⟩,⟨⟨(R u84 Z891 84),Z6892,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1868 u108 108),Z3422,(R Z5218 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5413 u117 117),Z267,Z267⟩,Z1182,Z2245,Z3784⟩,⟨⟨Z482,(R (R Z5591 u36 36) u96 96),Z482,Z482⟩,Z1393,(R (R Z2586 u54 54) u58 58),(R Z4742 u12 12)⟩,⟨⟨Z700,(R Z5738 u115 115),Z700,Z700⟩,(R u65 Z1694 65),(R u121 Z3048 121),Z4945⟩,⟨⟨Z917,(R Z7023 u108 108),Z917,Z917⟩,(R (R Z1950 u46 46) u54 54),Z3495,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5315 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1012 84),(R Z7639 u108 108),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u57 Z2086 57),Z3593⟩,⟨⟨(R u7 Z317 7),Z5466,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1279 121),(R Z2347 u125 125),Z3863⟩,⟨⟨Z535,(R Z5617 u96 96),Z535,Z535⟩,(R (R Z1469 u30 30) u61 61),(R u84 Z2712 84),(R Z4817 u12 12)⟩,⟨⟨Z782,Z5800,Z782,Z782⟩,Z1752,(R u126 Z3207 126),(R Z4995 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5347 u96 96) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z2159 u46 46) u58 58),Z3675⟩,⟨⟨(R u71 Z366 71),(R Z5510 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1337,(R u127 Z2433 127),Z4306⟩,⟨⟨Z599,(R (R Z5639 u96 96) u117 117),Z599,Z599⟩,(R u126 Z1535 126),(R u57 Z2941 57),(R (R Z4847 u12 12) u36 36)⟩,⟨⟨(R u65 Z845 65),(R Z6330 u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1790 u36 36),Z3351,(R (R Z5047 u115 115) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5380,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,Z1123,Z2230,Z3738⟩,⟨⟨Z440,Z5540,Z440,Z440⟩,Z1376,(R u57 Z2509 57),(R (R Z4498 u36 36) u117 117)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5685 u36 36),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1614,(R u126 (R u121 Z2996 121) 126),(R (R Z4899 u12 12) u117 117)⟩,⟨⟨Z899,(R Z6896 u104 104),Z899,Z899⟩,Z1879,Z3430,(R Z5236 u96 96)⟩⟩,⟨⟨⟨Z288,(R Z5433 u96 96),Z288,Z288⟩,(R (R Z1207 u20 20) u56 56),Z2295,Z3806⟩,⟨⟨Z486,(R (R Z5596 u36 36) u96 96),Z486,Z486⟩,Z1401,Z2607,(R Z4775 u12 12)⟩,⟨⟨Z704,(R Z5748 u117 117),Z704,Z704⟩,(R u65 Z1701 65),Z3071,Z4955⟩,⟨⟨(R u84 Z945 84),(R Z7158 u104 104),(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z1973 u104 104),Z3517,Z5271⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22010 ok22010)
