import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s20585 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035911484024356888) (lf 155653) (lf 155653)) (node (lf 102266259726474) (lf 123152013983820) (lf 102266259726474) (lf 102266259726474)) (node (lf 1531274456545771588) (lf 7674737340853250474026) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3211543)) (node (node (lf 1663115) (lf 109956263641128) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925158) (lf 828743704423596040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321435) (lf 3359067)) (node (node (lf 1237015) (lf 981901273039798316) (lf 1237015) (lf 1237015)) (node (lf 106115624272048) (lf 7231979435594699227144) (lf 106115624272048) (lf 106115624272048)) (lf 66527500755017) (lf 864774700399067160)) (node (node (lf 12819095703) (lf 1008908577824047162) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 7674737328758622568468) (lf 1663051) (lf 1663051)) (lf 17114783975) (lf 1035930177937129530))) (node (node (node (lf 1597575) (lf 7822320290746845429784) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 9371927890719907987540) (lf 11879702699) (lf 11879702699)) (node (lf 14967005335) (lf 1071964475802632260) (lf 14967005335) (lf 14967005335)) (lf 3326247)) (node (node (lf 1302663) (lf 7114358824) (lf 1302663) (lf 1302663)) (node (lf 32439015923739) (lf 7674521149379438624776) (lf 32439015923739) (lf 32439015923739)) (lf 9371954918371161129118) (lf 3506533)) (node (node (lf 18143619751945) (lf 1144037459110920236) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 7674755336560062316552) (lf 1613893) (lf 1613893)) (lf 69826438324327) (lf 109960223064104)) (node (node (lf 12953329809) (lf 8043735284817523802176) (lf 12953329809) (lf 12953329809)) (node (lf 12249052440094493458444) (lf 936849887629803542) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1007707) (lf 1008916277022687304))) (node (node (node (lf 9463472261) (lf 102258474057768) (lf 9463472261) (lf 9463472261)) (node (lf 12953460881) (lf 1117012562409193562) (lf 12953460881) (lf 12953460881)) (node (lf 16711852233) (lf 8560289157077627813956) (lf 16711852233) (lf 16711852233)) (lf 3440955)) (node (node (lf 5436088337) (lf 1144014369366392876) (lf 5436088337) (lf 5436088337)) (node (lf 34638576148527) (lf 7674566185375712411656) (lf 34638576148527) (lf 34638576148527)) (lf 6778806339) (lf 3408249)) (node (node (lf 85232590957989897410068490) (lf 8043681236124437119030) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 116561655931012) (lf 7231799298206673846292) (lf 116561655931012) (lf 116561655931012)) (lf 16040730801) (lf 109960491499564)) (node (node (lf 827427) (lf 109958276939848) (lf 827427) (lf 827427)) (node (lf 13893198023) (lf 7305703374689027883040) (lf 13893198023) (lf 13893198023)) (lf 140203706269886) (lf 1008922874092453972))) (node (node (node (lf 40134926082057) (lf 1008906378532012072) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512784544503578662) (lf 891787501265010696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122060489244826) (lf 3195211)) (node (node (lf 1812127763) (lf 109956263641132) (lf 1812127763) (lf 1812127763)) (node (lf 7084410014100092207262) (lf 7674611221371986198536) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407143526599) (lf 3383707)) (node (node (lf 10738630796) (lf 1035927976699265078) (lf 10738630796) (lf 10738630796)) (node (lf 44535120453641) (lf 8781397857995132813332) (lf 44535120453641) (lf 44535120453641)) (lf 2023603) (lf 900819990092513334)) (node (node (lf 3288670247) (lf 109958277136456) (lf 3288670247) (lf 3288670247)) (node (lf 14027399313) (lf 855785095410728998) (lf 14027399313) (lf 14027399313)) (lf 3227913) (lf 1117015861950873696)))) (node (node (node (node (lf 548875) (lf 900803493190008856) (lf 548875) (lf 548875)) (node (lf 3020251149) (lf 126450683117644) (lf 3020251149) (lf 3020251149)) (node (lf 14295916741) (lf 7674728336952530599984) (lf 14295916741) (lf 14295916741)) (lf 3326231)) (node (node (lf 79174300680324) (lf 1144024264971190312) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653868811560468630) (lf 7674512142180183867400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321423) (lf 3490139)) (node (node (lf 10256524826167014998022) (lf 116555346772012) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115221553312) (lf 8191210127429340741640) (lf 106115221553312) (lf 106115221553312)) (lf 57731139051561) (lf 981868290710913048)) (node (node (lf 53328528744465) (lf 1035930175990972474) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291179273090748661770) (lf 8560226080294565445652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577781943) (lf 900825487650652224))) (node (node (node (lf 1335443) (lf 9150485864056349065240) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 116555346903124) (lf 11745452199) (lf 11745452199)) (node (lf 1745097) (lf 1071965575314260038) (lf 1745097) (lf 1745097)) (lf 3326251)) (node (node (lf 1695903) (lf 1144040757645852712) (lf 1695903) (lf 1695903)) (node (lf 105015911211163) (lf 6272586614173472079880) (lf 105015911211163) (lf 105015911211163)) (lf 53332555735073) (lf 3457387)) (node (node (lf 12416393367) (lf 139646433263660) (lf 12416393367) (lf 12416393367)) (node (lf 46734412161093) (lf 8781587002582412951560) (lf 46734412161093) (lf 46734412161093)) (lf 13503584176538181550126) (lf 9060515880)) (node (node (lf 123708011454617) (lf 9371900858127027437632) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436465223) (lf 7305793441184017317910) (lf 5436465223) (lf 5436465223)) (lf 2089087) (lf 1117002668079775816))) (node (node (node (lf 13221601413) (lf 116553870049320) (lf 13221601413) (lf 13221601413)) (node (lf 483379) (lf 1035951066443448416) (lf 483379) (lf 483379)) (node (lf 1117015867118911640) (lf 8781587036667273412678) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3408193)) (node (node (lf 11879456909) (lf 954865381221548076) (lf 11879456909) (lf 11879456909)) (node (lf 106115691405487) (lf 828753600028393480) (lf 106115691405487) (lf 106115691405487)) (lf 15504007363) (lf 3506553)) (node (node (lf 14698111123) (lf 954863182198439990) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106405347334) (lf 828750302298767380) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15638077617) (lf 9328951340)) (node (node (lf 827437) (lf 954873078876897352) (lf 827437) (lf 827437)) (node (lf 16040845519) (lf 999900283084193824) (lf 16040845519) (lf 16040845519)) (lf 3195139) (lf 1117009264881107028))) (node (node (node (lf 110510650499205) (lf 864793387331960872) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015777091763) (lf 5682227753418909384712) (lf 105015777091763) (lf 105015777091763)) (lf 6510321755) (lf 3375437)) (node (node (lf 10403094675) (lf 109957874253868) (lf 10403094675) (lf 10403094675)) (node (lf 9371810785588483047582) (lf 7231916385199915925512) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 131407143297191) (lf 83571943604235)) (node (node (lf 2080595991) (lf 1144014369366818870) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 855785094202769428) (lf 57729259970569) (lf 57729259970569)) (lf 135255098540210) (lf 981884783653765174)) (node (node (lf 57727112241161) (lf 981901273039798348) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 7305793449980110340134) (lf 6107603027) (lf 6107603027)) (lf 3244301) (lf 126453166162020)))) (node (node (node (node (lf 1106053) (lf 83569594957848) (lf 1106053) (lf 1106053)) (node (lf 3288719399) (lf 136347495776332) (lf 3288719399) (lf 3288719399)) (node (lf 1827027) (lf 882809992917844030) (lf 1827027) (lf 1827027)) (lf 3277083)) (node (node (lf 1187979) (lf 139646433067048) (lf 1187979) (lf 1187979)) (node (lf 136902151184537) (lf 5682272789415183171592) (lf 136902151184537) (lf 136902151184537)) (lf 140202833862815) (lf 3342687)) (node (node (lf 12282175639) (lf 119853479051308) (lf 12282175639) (lf 12282175639)) (node (lf 5033746499) (lf 8191237149027105013768) (lf 5033746499) (lf 5033746499)) (lf 136355080093896) (lf 1116976279532273688)) (node (node (lf 10805829785) (lf 900825485301841984) (lf 10805829785) (lf 10805829785)) (node (lf 119860392116362) (lf 828750302432985110) (lf 119860392116362) (lf 119860392116362)) (lf 206716307161192) (lf 1144019867529101376))) (node (node (node (lf 1089541) (lf 981868288362102808) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 1117009263874359380) (lf 16040583343) (lf 16040583343)) (node (lf 2040033) (lf 7305793463174249873470) (lf 2040033) (lf 2040033)) (lf 3375413)) (node (node (lf 1140957193) (lf 100060658843692) (lf 1140957193) (lf 1140957193)) (node (lf 102816283967642) (lf 7305604282303086018568) (lf 102816283967642) (lf 102816283967642)) (lf 1585320401323032608) (lf 3342703)) (node (node (lf 101715631349897) (lf 136347495776300) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042086981) (lf 8560054939110678544396) (lf 55531042086981) (lf 55531042086981)) (lf 17114718415) (lf 126453166161960)) (node (node (lf 352291) (lf 105560230625344) (lf 352291) (lf 352291)) (node (lf 7449731147) (lf 8560181045397803286550) (lf 7449731147) (lf 7449731147)) (lf 14093884496544902398014) (lf 119855827861580))) (node (node (node (lf 188423) (lf 126450682658856) (lf 188423) (lf 188423)) (node (lf 12282388627) (lf 126450951569508) (lf 12282388627) (lf 12282388627)) (lf 51133398278171) (lf 3178821)) (node (node (lf 14026940553) (lf 105558217064492) (lf 14026940553) (lf 14026940553)) (node (lf 140200686117047) (lf 7674593206973476683784) (lf 140200686117047) (lf 140200686117047)) (lf 1892455) (lf 3375485)) (node (node (lf 10805797013) (lf 100062672289846) (lf 10805797013) (lf 10805797013)) (node (lf 15503777987) (lf 8560009907512451268628) (lf 15503777987) (lf 15503777987)) (lf 974899) (lf 7113900043)) (node (node (lf 56628540153895) (lf 9371900862525073948744) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750412361) (lf 7674728328156437577760) (lf 53331750412361) (lf 53331750412361)) (lf 3318163) (lf 1035947770123173978))) (node (node (node (lf 1138699) (lf 1035930175722176552) (lf 1138699) (lf 1138699)) (node (lf 135802505339063) (lf 7231754255613330292744) (lf 135802505339063) (lf 135802505339063)) (lf 6510321741) (lf 3342673)) (node (node (lf 46730922074117) (lf 116553870311468) (lf 46730922074117) (lf 46730922074117)) (node (lf 175926223028272) (lf 855785093397463048) (lf 175926223028272) (lf 175926223028272)) (lf 8781695141208057757862) (lf 9060319243)) (node (node (lf 6375596055) (lf 8043681238323460374586) (lf 6375596055) (lf 6375596055)) (node (lf 13490512069) (lf 1071957876316946452) (lf 13490512069) (lf 13490512069)) (lf 8121147447) (lf 1116992772206690358)) (node (node (lf 10920940892388331929608) (lf 116555346772044) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14698586323) (lf 8560181054193896308774) (lf 14698586323) (lf 14698586323)) (lf 3244303) (lf 1117019160485757030)))) (node (node (node (node (lf 1597573) (lf 819738701776470040) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 981901273710936148) (lf 7449468971) (lf 7449468971)) (node (lf 2023647) (lf 891820490707484740) (lf 2023647) (lf 2023647)) (lf 3162407)) (node (node (lf 1695889) (lf 123152013983784) (lf 1695889) (lf 1695889)) (node (lf 136351858475160) (lf 7010438362724686807048) (lf 136351858475160) (lf 136351858475160)) (lf 140202699612367) (lf 3490145)) (node (node (lf 1253401) (lf 123152013983788) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 7674737322161552801800) (lf 13624729795) (lf 13624729795)) (lf 13355992209000575549514) (lf 100064618266664)) (node (node (lf 123708011454623) (lf 981890277923455040) (lf 123708011454623) (lf 123708011454623)) (node (lf 51132727140421) (lf 7305658333195195957270) (lf 51132727140421) (lf 51132727140421)) (lf 16712016057) (lf 954873081494143048))) (node (node (node (lf 1409392645) (lf 1116976278525476888) (lf 1409392645) (lf 1409392645)) (node (lf 26941055115281) (lf 1008926170412744794) (lf 26941055115281) (lf 26941055115281)) (node (lf 2039961) (lf 8560181070686570725444) (lf 2039961) (lf 2039961)) (lf 3359031)) (node (node (lf 2214731785) (lf 100062269456428) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956091) (lf 6125039683181291503624) (lf 69823350956091) (lf 69823350956091)) (lf 123709957996704) (lf 3424627)) (node (node (lf 1269787) (lf 8043645207327418089526) (lf 1269787) (lf 1269787)) (node (lf 954873085387358340) (lf 7305793435686459179020) (lf 954873085387358340) (lf 954873085387358340)) (lf 1958097) (lf 100064618266668)) (node (node (lf 15235080355) (lf 981894675969966152) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 828753601639006240) (lf 14027448523) (lf 14027448523)) (lf 140203773386943) (lf 136348502523980))) (node (node (node (lf 1237127) (lf 837769590141796392) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 139646433312868) (lf 1499191) (lf 1499191)) (lf 104576584825608357357895706) (lf 3260743)) (node (node (lf 1543675923) (lf 1035933474257109036) (lf 1543675923) (lf 1543675923)) (node (lf 140200551866543) (lf 7010528434717234380808) (lf 140200551866543) (lf 140200551866543)) (lf 61029808136231) (lf 3473789)) (node (node (lf 87971266199692) (lf 954863183674900534) (lf 87971266199692) (lf 87971266199692)) (node (lf 44535120453701) (lf 7231871355800711905300) (lf 44535120453701) (lf 44535120453701)) (lf 679987) (lf 136348770959404)) (node (node (lf 127005875298467) (lf 9371927884122838220872) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502292496) (lf 8560181050895361425440) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3547567) (lf 123154362826848))) (node (node (node (lf 614411) (lf 105559827677224) (lf 614411) (lf 614411)) (node (lf 100617327796375) (lf 5534689829625983565832) (lf 100617327796375) (lf 100617327796375)) (lf 69825498701915) (lf 3424597)) (node (node (lf 10268876933) (lf 126450682921004) (lf 10268876933) (lf 10268876933)) (node (lf 106115691389105) (lf 936849886690279432) (lf 106115691389105) (lf 106115691389105)) (lf 1908841) (lf 83571943735320)) (node (node (lf 12819112095) (lf 954865382295502906) (lf 12819112095) (lf 12819112095)) (node (lf 13490495625) (lf 7305793440084505690132) (lf 13490495625) (lf 13490495625)) (lf 17114800375) (lf 954865384644313146)) (node (node (lf 90067113590792198824411146) (lf 119853479051340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 7453340383171314171946) (lf 14698569875) (lf 14698569875)) (lf 3195157) (lf 1144050653854679160))))) (node (node (node (node (node (lf 286725) (lf 83569997578264) (lf 286725) (lf 286725)) (node (lf 102266058326154) (lf 123152416637004) (lf 102266058326154) (lf 102266058326154)) (node (lf 1531274456545771540) (lf 882806693846089776) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3227927)) (node (node (lf 1155085) (lf 954873077803057192) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 7010429355525432049672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123710025195727) (lf 3391835)) (node (node (lf 30238247673875) (lf 1008922871206674476) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115624272032) (lf 7305766411889671651336) (lf 106115624272032) (lf 106115624272032)) (lf 66527500754985) (lf 900803497418096664)) (node (node (lf 14966841503) (lf 1035930175722520634) (lf 14966841503) (lf 14966841503)) (node (lf 58829174317131) (lf 8191246162823429537812) (lf 58829174317131) (lf 58829174317131)) (lf 2089207) (lf 1116994971229945914))) (node (node (node (lf 1204363) (lf 8043681219631762702360) (lf 1204363) (lf 1204363)) (node (lf 11879702695) (lf 1008922871475208276) (lf 11879702695) (lf 11879702695)) (node (lf 14966907031) (lf 936857586492899398) (lf 14966907031) (lf 14966907031)) (lf 3457321)) (node (node (lf 1433735) (lf 136347495727144) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957909034) (lf 8191029983444245594120) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1843297) (lf 3359083)) (node (node (lf 1261025489527668744) (lf 126450683117612) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 42336097181763) (lf 8191264170624869285896) (lf 42336097181763) (lf 42336097181763)) (lf 69826438324303) (lf 109960491499560)) (node (node (lf 15100813457) (lf 8265096213702441074752) (lf 15100813457) (lf 15100813457)) (node (lf 12249052438445024641036) (lf 7305766419586253045782) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1007675) (lf 109960223293512))) (node (node (node (lf 10000343173) (lf 105557411594280) (lf 10000343173) (lf 10000343173)) (node (lf 105564995960976) (lf 1144034160576069722) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711852185) (lf 7674755370644922777670) (lf 16711852185) (lf 16711852185)) (lf 3473723)) (node (node (lf 5436219409) (lf 864793387331960876) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705591) (lf 8191075019440519381000) (lf 69823216705591) (lf 69823216705591)) (lf 6778806307) (lf 3424633)) (node (node (lf 12550660251) (lf 8265042165009354391606) (lf 12550660251) (lf 12550660251)) (node (lf 56630151028807) (lf 7305586274501646270484) (lf 56630151028807) (lf 56630151028807)) (lf 1908945) (lf 116557292929068)) (node (node (lf 368681) (lf 1117002666804346952) (lf 368681) (lf 368681)) (node (lf 14966972619) (lf 855785095008075808) (lf 14966972619) (lf 14966972619)) (lf 1148553160883421374) (lf 116554944118791))) (node (node (node (lf 79790579942186610048679940) (lf 100062269456424) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11437512784544503578646) (lf 936823497538797576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122060489179290) (lf 3244363)) (node (node (lf 3422740499) (lf 954873077803057196) (lf 3422740499) (lf 3422740499)) (node (lf 9371810785588751548590) (lf 8191120055436793167880) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 131407143526567) (lf 3408255)) (node (node (lf 2214846487) (lf 100062672486454) (lf 2214846487) (lf 2214846487)) (node (lf 57729259986953) (lf 7231916391796985692180) (lf 57729259986953) (lf 57729259986953)) (lf 1859795) (lf 954863185621057590)) (node (node (lf 2751782921) (lf 1117002666804543560) (lf 2751782921) (lf 2751782921)) (node (lf 15101206673) (lf 882806693175001126) (lf 15101206673) (lf 15101206673)) (lf 3260681) (lf 1117015862219309152)))) (node (node (node (node (lf 286739) (lf 83567984345112) (lf 286739) (lf 286739)) (node (lf 3288702989) (lf 7114358860) (lf 3288702989) (lf 3288702989)) (node (lf 14295916693) (lf 8191237171017337569328) (lf 14295916693) (lf 14295916693)) (lf 3424537)) (node (node (lf 647179) (lf 116553870311464) (lf 647179) (lf 647179)) (node (lf 106115288719513) (lf 8191020976244990836744) (lf 106115288719513) (lf 106115288719513)) (lf 17114603743) (lf 3211615)) (node (node (lf 10256632915856673923078) (lf 1117009263874179116) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4765294659) (lf 7305793433487435923464) (lf 4765294659) (lf 4765294659)) (lf 66527500509225) (lf 1008889888475185176)) (node (node (lf 53330676293657) (lf 1144016568390074426) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291233317385788735498) (lf 8781587009179482718228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023607) (lf 105562176782400))) (node (node (node (lf 1597587) (lf 9371846792941266337816) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 1117009263874310228) (lf 12819226795) (lf 12819226795)) (node (lf 2040021) (lf 999913478834339920) (lf 2040021) (lf 2040021)) (lf 3391789)) (node (node (lf 1695919) (lf 139646433312808) (lf 1695919) (lf 1695919)) (node (lf 104466155454634) (lf 6493947543058389352456) (lf 104466155454634) (lf 104466155454634)) (lf 1585320401457348688) (lf 3211631)) (node (node (lf 10805780629) (lf 126450951569452) (lf 10805780629) (lf 10805780629)) (node (lf 55530505183301) (lf 8560289124092278980616) (lf 55530505183301) (lf 55530505183301)) (lf 17114718439) (lf 9328951336)) (node (node (lf 123708011454609) (lf 981890278594658368) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 7674728322658879438870) (lf 6376005711) (lf 6376005711)) (lf 69826438225983) (lf 1144024265575612488))) (node (node (node (lf 13221666949) (lf 119852807585832) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 123152416669792) (lf 3959873587) (lf 3959873587)) (lf 1794139) (lf 3440961)) (node (node (lf 14026940557) (lf 102261695397932) (lf 14026940557) (lf 14026940557)) (node (lf 140200686117051) (lf 7010510420318724866056) (lf 140200686117051) (lf 140200686117051)) (lf 15504007331) (lf 3539321)) (node (node (lf 14698373275) (lf 981884780365316150) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 7231844334202947633172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130857454665904) (lf 126450682658827)) (node (node (lf 827397) (lf 8486457146985404858440) (lf 827397) (lf 827397)) (node (lf 8781650092566125297862) (lf 1044936279357980704) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3252619) (lf 1144030862645379156))) (node (node (node (lf 684626317392527492) (lf 900822184887795752) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101717107957927) (lf 6272523563778688778248) (lf 101717107957927) (lf 101717107957927)) (lf 6241869909) (lf 3391821)) (node (node (lf 1220629) (lf 109958276907052) (lf 1220629) (lf 1220629)) (node (lf 9371806279240076607646) (lf 7305703361494888349704) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 135805189808295) (lf 9060024331)) (node (node (lf 4228112411) (lf 864793389747929146) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874249) (lf 891813891221798932) (lf 57729796874249) (lf 57729796874249)) (lf 2023543) (lf 1008906381418037302)) (node (node (lf 3288670217) (lf 1008922871206674508) (lf 3288670217) (lf 3288670217)) (node (lf 6107586579) (lf 7674728331454972461094) (lf 6107586579) (lf 6107586579)) (lf 3293453) (lf 136348502524004)))) (node (node (node (node (lf 1138821) (lf 83569997611032) (lf 1138821) (lf 1138821)) (node (lf 7449485359) (lf 139646433312844) (lf 7449485359) (lf 7449485359)) (node (lf 1728711) (lf 891817192172601406) (lf 1728711) (lf 1728711)) (lf 3178785)) (node (node (lf 1187975) (lf 116554944118824) (lf 1187975) (lf 1187975)) (node (lf 105565532897432) (lf 5903633718300100444168) (lf 105565532897432) (lf 105565532897432)) (lf 14967070927) (lf 3375457)) (node (node (lf 12282159251) (lf 119853881704492) (lf 12282159251) (lf 12282159251)) (node (lf 5570617411) (lf 8560172030501967134728) (lf 5570617411) (lf 5570617411)) (lf 61030076801099) (lf 1143997877296545816)) (node (node (lf 12953329823) (lf 8486403099391829803072) (lf 12953329823) (lf 12953329823)) (node (lf 981897982089117834) (lf 7305631311597431685142) (lf 981897982089117834) (lf 981897982089117834)) (lf 25233924214) (lf 109960223096904))) (node (node (node (lf 872488965) (lf 981868288764755992) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 1144030862041235540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843353) (lf 7674737351848366751806) (lf 1843353) (lf 1843353)) (lf 3391797)) (node (node (lf 2214731789) (lf 954863182198259756) (lf 2214731789) (lf 2214731789)) (node (lf 855786745484361882) (lf 7453178234893030866952) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101321425) (lf 3482023)) (node (node (lf 10805780617) (lf 139646433312812) (lf 10805780617) (lf 10805780617)) (node (lf 55531042021381) (lf 8560081960708442816524) (lf 55531042021381) (lf 55531042021381)) (lf 17114718383) (lf 136348502523944)) (node (node (lf 2886000675) (lf 1116998268758032448) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 891813891624452122) (lf 6375989319) (lf 6375989319)) (lf 14093884496544365527102) (lf 119856096297036))) (node (node (node (lf 319495) (lf 7113900072) (lf 319495) (lf 319495)) (node (lf 12550824099) (lf 1117019159478976612) (lf 12550824099) (lf 12550824099)) (lf 52232909840411) (lf 3162439)) (node (node (lf 11879587985) (lf 954868679756480556) (lf 11879587985) (lf 11879587985)) (node (lf 140200686117039) (lf 8191102041038283653128) (lf 140200686117039) (lf 140200686117039)) (lf 61029942616103) (lf 3391869)) (node (node (lf 10805797005) (lf 8265096208204882935862) (lf 10805797005) (lf 10805797005)) (node (lf 15503843527) (lf 6494001592850987663380) (lf 15503843527) (lf 15503843527)) (lf 1007699) (lf 136347495268359)) (node (node (lf 88858040197222780681601030) (lf 981894676641169480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395977) (lf 8191237162221244547104) (lf 53331750395977) (lf 53331750395977)) (lf 3350935) (lf 1117012563415990362))) (node (node (node (lf 106507) (lf 102261695397928) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 7305541231908302716936) (lf 101717107859607) (lf 101717107859607)) (lf 6241820749) (lf 3277139)) (node (node (lf 5704458261) (lf 119852807847980) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028256) (lf 882806691161735176) (lf 175926223028256) (lf 175926223028256)) (lf 9076843046387410583718) (lf 123154362793995)) (node (node (lf 6375858207) (lf 900822186766958650) (lf 6375858207) (lf 6375858207)) (node (lf 14027399367) (lf 7305766418486741418004) (lf 14027399367) (lf 14027399367)) (lf 8523800679) (lf 1144014369970962486)) (node (node (lf 1400875) (lf 1117009263874179148) (lf 1400875) (lf 1400875)) (node (lf 1794259) (lf 8560226090190170095654) (lf 1794259) (lf 1794259)) (lf 3260687) (lf 1117019160754192486)))) (node (node (node (node (lf 1138823) (lf 837753100285984792) (lf 1138823) (lf 1138823)) (node (lf 4228243495) (lf 8486484175180238897236) (lf 4228243495) (lf 4228243495)) (node (lf 1826967) (lf 936856486981271620) (lf 1826967) (lf 1826967)) (lf 3211559)) (node (node (lf 1302667) (lf 1035951066443415592) (lf 1302667) (lf 1302667)) (node (lf 136352328261784) (lf 7231799291609604079624) (lf 136352328261784) (lf 136352328261784)) (lf 140202699612319) (lf 3514795)) (node (node (lf 18143619768341) (lf 1035951066443415596) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 8191246156226359771144) (lf 14161633475) (lf 14161633475)) (lf 13355992209000575549482) (lf 102263909990440)) (node (node (lf 10805780625) (lf 1008911876090331200) (lf 10805780625) (lf 10805780625)) (node (lf 44535388872717) (lf 7305703369191469744150) (lf 44535388872717) (lf 44535388872717)) (lf 136905708339384) (lf 981894678989979720))) (node (node (node (lf 106501) (lf 1143997876692353048) (lf 106501) (lf 106501)) (node (lf 91880723694654925561987088) (lf 9371954915616207143002) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101239497) (lf 8781541999571487998020) (lf 15101239497) (lf 15101239497)) (lf 3522871)) (node (node (lf 3288473609) (lf 1035927976698888236) (lf 3288473609) (lf 3288473609)) (node (lf 35738356211759) (lf 828750301493461000) (lf 35738356211759) (lf 35738356211759)) (lf 1859683) (lf 3506547)) (node (node (lf 10404224882845061103626) (lf 864791190724673590) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 109964384813188) (lf 7674728317161321299980) (lf 109964384813188) (lf 109964384813188)) (lf 1958065) (lf 100064886702124)) (node (node (lf 15235113123) (lf 1008916274136842312) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 7231871362397781671968) (lf 14027448519) (lf 14027448519)) (lf 140204243271902) (lf 136348770959436))) (node (node (node (lf 1368199) (lf 864791188308672552) (lf 1368199) (lf 1368199)) (node (lf 30239992635415) (lf 1144050653250650212) (lf 30239992635415) (lf 30239992635415)) (lf 104576584816600607743361050) (lf 3293511)) (node (node (lf 1812111379) (lf 105560230330412) (lf 1812111379) (lf 1812111379)) (node (lf 140200551866527) (lf 7231889363602151653384) (lf 140200551866527) (lf 140200551866527)) (lf 65427854647335) (lf 3506557)) (node (node (lf 10738679956) (lf 981884781036519478) (lf 10738679956) (lf 10738679956)) (node (lf 57729259987013) (lf 7305658332095684329492) (lf 57729259987013) (lf 57729259987013)) (lf 13651140118577370775602) (lf 139647037456428)) (node (node (lf 127005875364007) (lf 1008916274405441608) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448521) (lf 828759099599880230) (lf 14027448521) (lf 14027448521)) (lf 3383707) (lf 123152013983755))) (node (node (node (lf 1155211) (lf 1035933474257109032) (lf 1155211) (lf 1155211)) (node (lf 105015642742935) (lf 5903624711100845686792) (lf 105015642742935) (lf 105015642742935)) (lf 53332690034719) (lf 3473749)) (node (node (lf 14295441557) (lf 7114162220) (lf 14295441557) (lf 14295441557)) (node (lf 106115691389089) (lf 999900281473581064) (lf 106115691389089) (lf 106115691389089)) (lf 66527500755045) (lf 83571943768088)) (node (node (lf 14966595743) (lf 8265123232001670463546) (lf 14966595743) (lf 14966595743)) (node (lf 15638077641) (lf 7674728321559367811092) (lf 15638077641) (lf 15638077641)) (lf 16712130791) (lf 981886982408585274)) (node (node (lf 90068884478223274941366282) (lf 119853881704524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 7674701312056231444522) (lf 1744981) (lf 1744981)) (lf 3227925) (lf 1144050654123114616))))) (node (node (node (node (node (lf 548869) (lf 1143997876691861528) (lf 548869) (lf 548869)) (node (lf 3288703019) (lf 1117015860944044108) (lf 3288703019) (lf 3288703019)) (node (lf 12544200348022960848916) (lf 936849889374634032) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3277079)) (node (node (lf 9887652990688889487364) (lf 109957874253864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076626847213796245654) (lf 7231790284410349322248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 140202833862875) (lf 3440987)) (node (node (lf 30238650343447) (lf 116554944118828) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115624206496) (lf 7453340364479616499720) (lf 106115624206496) (lf 106115624206496)) (lf 66527500738633) (lf 83571944030232)) (node (node (lf 1318945) (lf 102261695742010) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 8560181044298291658772) (lf 58829979623499) (lf 58829979623499)) (lf 17114783927) (lf 1116994971498381370))) (node (node (node (lf 1335435) (lf 900803495069286424) (lf 1335435) (lf 1335435)) (node (lf 12819243183) (lf 9150593983432754987092) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568218308758) (lf 999907981276201030) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195179)) (node (node (lf 1695879) (lf 139646433263656) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957909018) (lf 8559964864919107715080) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 53332690051105) (lf 3391851)) (node (node (lf 88520954929301) (lf 7114358828) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734143692867) (lf 8191291192222633558024) (lf 46734143692867) (lf 46734143692867)) (lf 69826438324271) (lf 116557292929064)) (node (node (lf 15101075617) (lf 954868680830386240) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 8191210135125922136086) (lf 1695823) (lf 1695823)) (lf 1007709) (lf 1035937874518523976))) (node (node (node (lf 13221568645) (lf 109955994976296) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 1117012562409242714) (lf 1466419) (lf 1466419)) (node (lf 16711950537) (lf 8191291226307494019142) (lf 16711950537) (lf 16711950537)) (lf 3277119)) (node (node (lf 9731940489) (lf 900822184887795756) (lf 9731940489) (lf 9731940489)) (node (lf 96114251527134608856825886) (lf 8560009900915381501960) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 7181492323) (lf 3449251)) (node (node (lf 14698143899) (lf 900819987743703094) (lf 14698143899) (lf 14698143899)) (node (lf 12027628456416746422278) (lf 7674521155976508391444) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1908913) (lf 119855827861548)) (node (node (lf 6778363945) (lf 8043735289215570313288) (lf 6778363945) (lf 6778363945)) (node (lf 16040714443) (lf 882806692772347936) (lf 16040714443) (lf 16040714443)) (lf 3162371) (lf 116557293060180))) (node (node (node (lf 79791760533807327459983364) (lf 100062672109608) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11437512780695877238806) (lf 936856482887630916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 120410617757850) (lf 3260747)) (node (node (lf 5570224147) (lf 981894675969933356) (lf 5570224147) (lf 5570224147)) (node (lf 9371810785588751548574) (lf 828759097586614280) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 127008828350631) (lf 3441023)) (node (node (lf 4228128799) (lf 1116992771199893558) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874309) (lf 7305703368091958116372) (lf 57729796874309) (lf 57729796874309)) (lf 1859763) (lf 954863185889493046)) (node (node (lf 7046766631) (lf 1144024264971419720) (lf 7046766631) (lf 7046766631)) (node (lf 1008921229322158224) (lf 891813892429758502) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293449) (lf 126452897726564)))) (node (node (node (node (lf 548883) (lf 981868287690637336) (lf 548883) (lf 548883)) (node (lf 1351106279510458380) (lf 136347495727180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295802005) (lf 7674737344151785357360) (lf 14295802005) (lf 14295802005)) (lf 3195163)) (node (node (lf 385055) (lf 6711509032) (lf 385055) (lf 385055)) (node (lf 136902151184567) (lf 8559955857719852957704) (lf 136902151184567) (lf 136902151184567)) (lf 15101321375) (lf 3277151)) (node (node (lf 10256632915856606773254) (lf 1144030862041055276) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570601027) (lf 7453367386077380771848) (lf 5570601027) (lf 5570601027)) (lf 16712016103) (lf 83571944226840)) (node (node (lf 10625612834976808763408) (lf 900825483691229248) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 113263322349706) (lf 7010456384819777716246) (lf 113263322349706) (lf 113263322349706)) (lf 2039929) (lf 105562445217856))) (node (node (node (lf 1597603) (lf 981868287690899480) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 1144030862041186388) (lf 16040452267) (lf 16040452267)) (node (lf 1745049) (lf 1044949475108126800) (lf 1745049) (lf 1745049)) (lf 3178801)) (node (node (lf 7600842271574581133446) (lf 864791188308672556) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 104466155454618) (lf 7010456377123196321800) (lf 104466155454618) (lf 104466155454618)) (lf 1585320401457348640) (lf 3285391)) (node (node (lf 101715094446217) (lf 1117019159478976556) (lf 101715094446217) (lf 101715094446217)) (node (lf 42336097181701) (lf 7231790286609372577804) (lf 42336097181701) (lf 42336097181701)) (lf 16040911055) (lf 126450682626055)) (node (node (lf 8265006124671624741008) (lf 981890278997311552) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5302214727) (lf 8560172038198548529174) (lf 5302214727) (lf 5302214727)) (lf 14093884496544902529118) (lf 116557292929100))) (node (node (node (lf 1105927) (lf 123151745122344) (lf 1105927) (lf 1105927)) (node (lf 12550856883) (lf 1117015860944076896) (lf 12550856883) (lf 12550856883)) (lf 52233044189211) (lf 3522881)) (node (node (lf 10805715081) (lf 1144016568389681196) (lf 10805715081) (lf 10805715081)) (node (lf 106115691372719) (lf 7231871349203642138632) (lf 106115691372719) (lf 106115691372719)) (lf 7047258181) (lf 3187075)) (node (node (lf 120409073901723) (lf 1008906378532192310) (lf 120409073901723) (lf 120409073901723)) (node (lf 127007486189767) (lf 7305631310497920057364) (lf 127007486189767) (lf 127007486189767)) (lf 974947) (lf 126453166161964)) (node (node (lf 1368103) (lf 954873079279550536) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1071957877122252832) (lf 1712209) (lf 1712209)) (lf 3260675) (lf 1008926172627337306))) (node (node (node (lf 900799099506311300) (lf 1008908577555300392) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015777091751) (lf 828739306377019400) (lf 105015777091751) (lf 105015777091751)) (lf 6241869901) (lf 3457357)) (node (node (lf 46730922074131) (lf 1117002666804314156) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581121) (lf 7674638242969750470664) (lf 1581121) (lf 1581121)) (lf 9076870068535266394310) (lf 100064618266635)) (node (node (lf 6375596059) (lf 900822185156345914) (lf 6375596059) (lf 6375596059)) (node (lf 12101532530700077023300) (lf 936849887495585812) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 8523817079) (lf 100064618643510)) (node (node (lf 7046832169) (lf 116554944118860) (lf 7046832169) (lf 7046832169)) (node (lf 12470404363979179180050) (lf 8191237165519779430438) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3162383) (lf 136348770959460)))) (node (node (node (node (lf 1204357) (lf 1116976278525018136) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 1144050653250650188) (lf 3154468903) (lf 3154468903)) (node (lf 1728663) (lf 936853188446388286) (lf 1728663) (lf 1728663)) (lf 3244321)) (node (node (lf 1302673) (lf 1144030862041055272) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 6272568599774962565128) (lf 136352328261814) (lf 136352328261814)) (lf 17114587355) (lf 3408225)) (node (node (lf 12282224791) (lf 1117012562409111596) (lf 12282224791) (lf 12282224791)) (node (lf 6644359235) (lf 8781532959386884407304) (lf 6644359235) (lf 6644359235)) (lf 61030076604459) (lf 9060057128)) (node (node (lf 15100813471) (lf 900825485704495168) (lf 15100813471) (lf 15100813471)) (node (lf 44535388921869) (lf 828753600967917590) (lf 44535388921869) (lf 44535388921869)) (lf 25233924200) (lf 109960491532360))) (node (node (node (lf 1409359877) (lf 1035911484024848408) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 9372062998708729348180) (lf 1450033) (lf 1450033)) (node (lf 2040009) (lf 7453376426261984362564) (lf 2040009) (lf 2040009)) (lf 3424565)) (node (node (lf 3288473613) (lf 981884780365135916) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 7674539163777948139528) (lf 1564735) (lf 1564735)) (lf 15101321377) (lf 3359091)) (node (node (lf 12416458905) (lf 1144050653250650156) (lf 12416458905) (lf 12416458905)) (node (lf 97926681079912863791333380) (lf 882806691430170636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1144045712428351662) (lf 136348770959400)) (node (node (lf 11476983971) (lf 1144019866924908608) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 8191210137324945391642) (lf 7449731143) (lf 7449731143)) (lf 140204310388927) (lf 123154631229516))) (node (node (node (lf 581639) (lf 136347495268392) (lf 581639) (lf 581639)) (node (lf 12550824083) (lf 1144040757645852772) (lf 12550824083) (lf 12550824083)) (lf 104576584825608357357961290) (lf 3211591)) (node (node (lf 14027071633) (lf 981890277923356716) (lf 14027071633) (lf 14027071633)) (node (lf 140200686117023) (lf 8560036922513145774088) (lf 140200686117023) (lf 140200686117023)) (lf 57731273252903) (lf 3416479)) (node (node (lf 10403094669) (lf 954863183272247350) (lf 10403094669) (lf 10403094669)) (node (lf 8486430125394151096454) (lf 828753600833699860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1007667) (lf 136348502523948)) (node (node (lf 88859811084653856798556166) (lf 981894677043822664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395921) (lf 8560172043696106668064) (lf 53331750395921) (lf 53331750395921)) (lf 3449251) (lf 1117012563684425818))) (node (node (node (lf 221195) (lf 1144016568389681192) (lf 221195) (lf 221195)) (node (lf 105015642841255) (lf 7674476113383164837896) (lf 105015642841255) (lf 105015642841255)) (lf 1826911) (lf 3375445)) (node (node (lf 10182981044251920580612) (lf 123151745384492) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441187619047604256) (lf 891813890416492552) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 9076870068535266164902) (lf 126452897726475)) (node (node (lf 10805829787) (lf 900822187169611834) (lf 10805829787) (lf 10805829787)) (node (lf 128106595147913) (lf 7674701299961603538964) (lf 128106595147913) (lf 128106595147913)) (lf 8523800631) (lf 900822189115768890)) (node (node (lf 58827831877675) (lf 1144030862041055308) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728707) (lf 8560081977201117233194) (lf 1728707) (lf 1728707)) (lf 3293455) (lf 1144040758250029158)))) (node (node (node (node (lf 1204359) (lf 8043645190834743672856) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 981901274113589332) (lf 7449468967) (lf 7449468967)) (node (lf 2023623) (lf 999906881764573252) (lf 2023623) (lf 2023623)) (lf 3260711)) (node (node (lf 1433739) (lf 1144037459110920232) (lf 1433739) (lf 1433739)) (node (lf 1531963) (lf 7305586267904576503816) (lf 1531963) (lf 1531963)) (lf 17114587343) (lf 3391845)) (node (node (lf 13745439023113) (lf 123152416636972) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 8560181037701221892104) (lf 15235375299) (lf 15235375299)) (lf 13355992207350703931434) (lf 105562176487464)) (node (node (lf 12953329817) (lf 105559827775552) (lf 12953329817) (lf 12953329817)) (node (lf 51132727140365) (lf 882806692101259286) (lf 51132727140365) (lf 51132727140365)) (lf 1040507) (lf 981894679258415176))) (node (node (node (lf 4630683653) (lf 1143997876692402200) (lf 4630683653) (lf 4630683653)) (node (lf 11215841098488869093392) (lf 1035947767908565082) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950549) (lf 8191291225207982391364) (lf 16711950549) (lf 16711950549)) (lf 3359035)) (node (node (lf 5435957257) (lf 100062672109612) (lf 5435957257) (lf 5435957257)) (node (lf 35738356211743) (lf 7231844327605877866504) (lf 35738356211743) (lf 35738356211743)) (lf 6913040483) (lf 3252619)) (node (node (lf 10404368998033136959498) (lf 900819986133090358) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 954873085387358340) (lf 7674737324360576057356) (lf 954873085387358340) (lf 954873085387358340)) (lf 16040927441) (lf 102263909990444)) (node (node (lf 1017911383730471075) (lf 109957874286664) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 14966989007) (lf 7305658338692754096160) (lf 14966989007) (lf 14966989007)) (lf 140204243271870) (lf 981901276059746388))) (node (node (node (lf 1630343) (lf 900819985864507432) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 1144050653250650218) (lf 34638307581975) (lf 34638307581975)) (lf 122610245001371) (lf 3342663)) (node (node (lf 3422724115) (lf 1116998268757737516) (lf 3422724115) (lf 3422724115)) (node (lf 140200551833775) (lf 7305676339897124077576) (lf 140200551833775) (lf 140200551833775)) (lf 131407277777123) (lf 3539325)) (node (node (lf 10738679948) (lf 1008906378800791606) (lf 10738679948) (lf 10738679948)) (node (lf 40136939708425) (lf 7674593213570546450452) (lf 40136939708425) (lf 40136939708425)) (lf 2023651) (lf 837769595577647158)) (node (node (lf 819750800901554310) (lf 9371954905720602493000) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101206735) (lf 7674638259462424887334) (lf 15101206735) (lf 15101206735)) (lf 3178761) (lf 123154631262304))) (node (node (node (lf 1269899) (lf 105560230330408) (lf 1269899) (lf 1269899)) (node (lf 135802505322647) (lf 6124985639985762959368) (lf 135802505322647) (lf 135802505322647)) (lf 12913153249393756454942) (lf 3490133)) (node (node (lf 14295408773) (lf 136347495530540) (lf 14295408773) (lf 14295408773)) (node (lf 106115691323553) (lf 1044936277747367944) (lf 106115691323553) (lf 106115691323553)) (lf 57731273498697) (lf 819738704125280280)) (node (node (lf 12819095707) (lf 981886980059775034) (lf 12819095707) (lf 12819095707)) (node (lf 14027399305) (lf 8191237155624174780436) (lf 14027399305) (lf 14027399305)) (lf 2040055) (lf 981886982677020730)) (node (node (lf 837765199679471754) (lf 1117012562409111628) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995625029) (lf 8781505956480817807402) (lf 51132995625029) (lf 51132995625029)) (lf 3277077) (lf 83565836828696))))) (node (node (node (node (node (lf 155659) (lf 819738698689380376) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 1144037459110920268) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531274456545656852) (lf 7305793455477668479024) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3293463)) (node (node (lf 9887797105876965343236) (lf 1035937872303685672) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651826838) (lf 7305577260705321746440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123710025195679) (lf 3473755)) (node (node (lf 84022336846697872777953286) (lf 1035944469373550636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 869299194036617376) (lf 7674701293364533772296) (lf 869299194036617376) (lf 869299194036617376)) (lf 66527500738601) (lf 954846692946640920)) (node (node (lf 53330676293663) (lf 1144016568390025274) (lf 53330676293663) (lf 53330676293663)) (node (lf 99739700883462732043010058) (lf 8191291198819703324692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023655) (lf 1144016568994218042))) (node (node (node (lf 1597579) (lf 8486403077401597247512) (lf 1597579) (lf 1597579)) (node (lf 16040468655) (lf 9371954912317672259668) (lf 16040468655) (lf 16040468655)) (node (lf 1843413) (lf 1044943977549987910) (lf 1843413) (lf 1843413)) (lf 3309867)) (node (node (lf 1433759) (lf 126450951569448) (lf 1433759) (lf 1433759)) (node (lf 11585104749883086422042) (lf 6125012661583527231496) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 53332689952801) (lf 3441003)) (node (node (lf 88520954929289) (lf 136347495727148) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042021443) (lf 8560226073697495678984) (lf 55531042021443) (lf 55531042021443)) (lf 13503516619794991923246) (lf 123154362794024)) (node (node (lf 106113677861009) (lf 8486457142587358347328) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436465227) (lf 8781505945485701529622) (lf 5436465227) (lf 5436465227)) (lf 25502367836) (lf 1117002667811340360))) (node (node (node (lf 10000375941) (lf 5100634152) (lf 10000375941) (lf 10000375941)) (node (lf 450611) (lf 1144034160576118874) (lf 450611) (lf 450611)) (node (lf 16711753881) (lf 8560226107782356140102) (lf 16711753881) (lf 16711753881)) (lf 3350935)) (node (node (lf 10805715085) (lf 102259682132012) (lf 10805715085) (lf 10805715085)) (node (lf 106115691405495) (lf 6494001586253917896712) (lf 106115691405495) (lf 106115691405495)) (lf 6913024035) (lf 3473785)) (node (node (lf 12550627475) (lf 9371846809433940754486) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 6125039689778361270292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1712305) (lf 123151745122315)) (node (node (lf 827433) (lf 8265096218100487585864) (lf 827433) (lf 827433)) (node (lf 16040714439) (lf 891813892027105312) (lf 16040714439) (lf 16040714439)) (lf 3187075) (lf 1035944471588290644))) (node (node (node (lf 79791760605864921497911300) (lf 1144014369366392872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93696104730988573316399126) (lf 5534653800828964536328) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 999919527894007962) (lf 3293515)) (node (node (lf 10134659219) (lf 1008916274136809516) (lf 10134659219) (lf 10134659219)) (node (lf 9371810785588751483038) (lf 7010555456314998652936) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 135805726941351) (lf 3506559)) (node (node (lf 6375612447) (lf 1144014369366769718) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 7674638249566820237332) (lf 44535120437257) (lf 44535120437257)) (lf 1728691) (lf 981884783385329718)) (node (node (lf 26940786663433) (lf 1144024264971468872) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 936849888703545382) (lf 1728595) (lf 1728595)) (lf 3195149) (lf 126450683117579)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857513496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 139646433263692) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 8560181059691454447664) (lf 117112082825364) (lf 117112082825364)) (lf 3244315)) (node (node (lf 81605370723245044590002182) (lf 126450682921000) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136901614297241) (lf 8781316786604770230280) (lf 136901614297241) (lf 136901614297241)) (lf 140202833862863) (lf 3318163)) (node (node (lf 10268893331) (lf 1008926169741606956) (lf 10268893331) (lf 10268893331)) (node (lf 6644342851) (lf 7674728314962298044424) (lf 6644342851) (lf 6644342851)) (lf 15638257865) (lf 1035911486239457304)) (node (node (lf 10625756950164884619280) (lf 7822320312737077985344) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 119860593516682) (lf 8191048005539336503318) (lf 119860593516682) (lf 119860593516682)) (lf 206716307161192) (lf 1116998270033264704))) (node (node (node (lf 7158066364012550996100) (lf 83569595219992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226791) (lf 9150621005030519259220) (lf 12819226791) (lf 12819226791)) (node (lf 1843401) (lf 1071971072872398928) (lf 1843401) (lf 1843401)) (lf 3211569)) (node (node (lf 1187857) (lf 900819985864507436) (lf 1187857) (lf 1187857)) (node (lf 104466155389082) (lf 7231817306008113594376) (lf 104466155389082) (lf 104466155389082)) (lf 1585320401457250336) (lf 3309935)) (node (node (lf 12416393365) (lf 1144040757645852716) (lf 12416393365) (lf 12416393365)) (node (lf 55531042054213) (lf 7305631306099873546252) (lf 55531042054213) (lf 55531042054213)) (lf 16040911023) (lf 126450682626059)) (node (node (lf 319523) (lf 1035933474257403968) (lf 319523) (lf 319523)) (node (lf 6375989323) (lf 7674737329858134196246) (lf 6375989323) (lf 6375989323)) (lf 14093884496544902529086) (lf 116557561364556))) (node (node (node (lf 73735) (lf 6711246888) (lf 73735) (lf 73735)) (node (lf 12282388643) (lf 1144037459110953056) (lf 12282388643) (lf 12282388643)) (lf 51133398278219) (lf 3547567)) (node (node (lf 11879456905) (lf 900825483422728236) (lf 11879456905) (lf 11879456905)) (node (lf 106115691372703) (lf 7305658325498614562824) (lf 106115691372703) (lf 106115691372703)) (lf 1603338648727339076) (lf 3219847)) (node (node (lf 8043618172539877081226) (lf 100062269636662) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15503794375) (lf 7674566191972782178324) (lf 15503794375) (lf 15503794375)) (lf 974931) (lf 7113900039)) (node (node (lf 30239724216359) (lf 9150539933640156676168) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412365) (lf 7305793446681575456800) (lf 53331750412365) (lf 53331750412365)) (lf 3293443) (lf 119855827943514))) (node (node (node (lf 900803497552822404) (lf 102261292744744) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015777091735) (lf 7010393326728413020168) (lf 105015777091735) (lf 105015777091735)) (lf 6510321749) (lf 3490125)) (node (node (lf 5704425491) (lf 1144024264971190316) (lf 5704425491) (lf 5704425491)) (node (lf 35738356162593) (lf 8560081958509419560968) (lf 35738356162593) (lf 35738356162593)) (lf 9076870068535266394278) (lf 109960223064075)) (node (node (lf 4228112407) (lf 7822320309438543102010) (lf 4228112407) (lf 4228112407)) (node (lf 12101532530700077006856) (lf 999900282278887444) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 8121147495) (lf 1035927978913873974)) (node (node (lf 7046766601) (lf 1035944469373550668) (lf 7046766601) (lf 7046766601)) (node (lf 1745107) (lf 7674737338654227218470) (lf 1745107) (lf 1745107)) (lf 3211535) (lf 139647305891940)))) (node (node (node (node (lf 1335429) (lf 819738700165857304) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 8265123246295321624660) (lf 4228243499) (lf 4228243499)) (node (lf 1827015) (lf 1044939579503476798) (lf 1827015) (lf 1827015)) (lf 3277089)) (node (node (lf 1433745) (lf 119853479051304) (lf 1433745) (lf 1433745)) (node (lf 1116998273120780440) (lf 828744803935240200) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 14967070879) (lf 3440993)) (node (node (lf 6715326495144419672198) (lf 1144034160575987756) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13624713411) (lf 7453376393276635529224) (lf 13624713411) (lf 13624713411)) (lf 58830516477995) (lf 9328492584)) (node (node (lf 106113677910169) (lf 954868679756578880) (lf 106113677910169) (lf 106113677910169)) (node (lf 42336231399437) (lf 7010510428015306260502) (lf 42336231399437) (lf 42336231399437)) (lf 16712130793) (lf 954873081225707592))) (node (node (node (lf 73733) (lf 83569998069784) (lf 73733) (lf 73733)) (node (lf 35737416605737) (lf 1008926170010091610) (lf 35737416605737) (lf 35737416605737)) (node (lf 1646745) (lf 7674737355146901635140) (lf 1646745) (lf 1646745)) (lf 3522869)) (node (node (lf 5435957261) (lf 1008906378532012076) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244535) (lf 8191047997842755108872) (lf 35738356244535) (lf 35738356244535)) (lf 15101206689) (lf 3391859)) (node (node (lf 6789122479188201341064) (lf 837769592960401462) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 116561655931074) (lf 891813890684928012) (lf 116561655931074) (lf 116561655931074)) (lf 1958121) (lf 139647305891880)) (node (node (lf 12013854883) (lf 954873077803089992) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 7305793443383040573466) (lf 7449862223) (lf 7449862223)) (lf 140204310257855) (lf 9060515916))) (node (node (node (lf 1122439) (lf 139646432804904) (lf 1122439) (lf 1122439)) (node (lf 20669939732) (lf 136347495776356) (lf 20669939732) (lf 20669939732)) (lf 104576584825608357357961242) (lf 3227975)) (node (node (lf 7674638256168252833928) (lf 105559827677228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 140200551866551) (lf 828755799051681800) (lf 140200551866551) (lf 140200551866551)) (lf 56631493189671) (lf 3441021)) (node (node (lf 10805747853) (lf 8486457137089800208438) (lf 10805747853) (lf 10805747853)) (node (lf 1646665) (lf 7010510426915794632724) (lf 1646665) (lf 1646665)) (lf 811091) (lf 136347495268363)) (node (node (lf 88859811120685952352403462) (lf 9150566955237920948296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750363153) (lf 7674737335355692335136) (lf 53331750363153) (lf 53331750363153)) (lf 3514795) (lf 1144034161180262490))) (node (node (node (lf 352267) (lf 900825483422728232) (lf 352267) (lf 352267)) (node (lf 105015642841239) (lf 8559919828922833928200) (lf 105015642841239) (lf 105015642841239)) (lf 53332690034767) (lf 3391829)) (node (node (lf 14295408787) (lf 6711509036) (lf 14295408787) (lf 14295408787)) (node (lf 175926222913568) (lf 909828288926007304) (lf 175926222913568) (lf 175926222913568)) (lf 9076870067985174806694) (lf 139647037456395)) (node (node (lf 10805829783) (lf 102261292892218) (lf 10805829783) (lf 10805829783)) (node (lf 14027399365) (lf 8560145015501272629268) (lf 14027399365) (lf 14027399365)) (lf 7986798647) (lf 900822189384204346)) (node (node (lf 58827831894059) (lf 1008926169741606988) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728659) (lf 882806693443436586) (lf 1728659) (lf 1728659)) (lf 3326223) (lf 136348770959466)))) (node (node (node (node (lf 1335431) (lf 900803493458673688) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 9150566961834990714964) (lf 7449600047) (lf 7449600047)) (node (lf 1630359) (lf 1044942878038360132) (lf 1630359) (lf 1630359)) (lf 3309863)) (node (node (lf 1695883) (lf 126450683117608) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 7453160220494521352200) (lf 34638576050203) (lf 34638576050203)) (lf 17114587295) (lf 3457381)) (node (node (lf 18143619768329) (lf 1117015860944044076) (lf 18143619768329) (lf 18143619768329)) (node (lf 8338874188302428700867) (lf 8781541966586139164680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1957999) (lf 105562444922920)) (node (node (lf 15100813465) (lf 1035933474257207360) (lf 15100813465) (lf 15100813465)) (node (lf 12249052440094493458500) (lf 891813891356016662) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1007723) (lf 1008916276754251848))) (node (node (node (lf 565253) (lf 100059182366760) (lf 565253) (lf 565253)) (node (lf 12953460911) (lf 119853881786458) (lf 12953460911) (lf 12953460911)) (node (lf 15101239449) (lf 8560226106682844512324) (lf 15101239449) (lf 15101239449)) (lf 3391803)) (node (node (lf 3288604689) (lf 1116992771199516716) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956087) (lf 7305631303900850290696) (lf 69823350956087) (lf 69823350956087)) (lf 7181475939) (lf 3375481)) (node (node (lf 10404369013426501148682) (lf 7822320307239519846454) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 116561454579844) (lf 828744804740546580) (lf 116561454579844) (lf 116561454579844)) (lf 16040927409) (lf 109960223064108)) (node (node (lf 368675) (lf 1035937872303718472) (lf 368675) (lf 368675)) (node (lf 16040730831) (lf 7231916398394055458848) (lf 16040730831) (lf 16040730831)) (lf 140204243140798) (lf 981901276328181844))) (node (node (node (lf 22541666230281) (lf 100060658843688) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633159703) (lf 666607519896076296) (lf 65424633159703) (lf 65424633159703)) (lf 122060489244874) (lf 3457353)) (node (node (lf 5570207763) (lf 1144019866924613676) (lf 5570207763) (lf 5570207763)) (node (lf 140200551833759) (lf 7453250292487068925960) (lf 140200551833759) (lf 140200551833759)) (lf 128108608413863) (lf 3359103)) (node (node (lf 10335977612) (lf 1008906379203444790) (lf 10335977612) (lf 10335977612)) (node (lf 57729796874311) (lf 8191102047635353419796) (lf 57729796874311) (lf 57729796874311)) (lf 2023635) (lf 900819985864507399)) (node (node (lf 1035923583015338118) (lf 1035937872303915080) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206729) (lf 8560081975002093977638) (lf 15101206729) (lf 15101206729)) (lf 3211529) (lf 1035951068658057312))) (node (node (node (lf 1400971) (lf 1144019866924613672) (lf 1400971) (lf 1400971)) (node (lf 7010591510958326464662) (lf 6493920521460625080328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12913288357382577569822) (lf 3539285)) (node (node (lf 954846693886673028) (lf 139646433067052) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288670369) (lf 1071957875511640072) (lf 106115288670369) (lf 106115288670369)) (lf 57731273498665) (lf 837753102634795032)) (node (node (lf 14966579355) (lf 981886980462428218) (lf 14966579355) (lf 14966579355)) (node (lf 8560226109437932765320) (lf 8560172037099036901396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16712130743) (lf 102263910334522)) (node (node (lf 95668988559498) (lf 1144034160575987788) (lf 95668988559498) (lf 95668988559498)) (node (lf 51132995510293) (lf 7305793452179133595690) (lf 51132995510293) (lf 51132995510293)) (lf 3162391) (lf 83569594925080))))))
set_option maxRecDepth 524288 in
private def p20585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82c11d46bb81aa0f92143c39f0cde1b4a13fc27f0ac20a1a086c0e1021908ee039823a8d73014c64c45b18b3a16c2359c16318a907e603b81f88d63086c67043af875e32ca084c163021117960b185e48d5f168c36f42e58b3a0b92033c59d1921013e027806680c7013c0314065809e019228ec59f0a39146e2cf851a8a33167c28c44598b42116222ac5a108a904ee03a813a83a7014c0e941fb80ee07ea09ec0750279050603a8140810b01cc042438980f20e221a2c05506890d2e02a834a869301541a441d780a6075a0eac05303a90436028810c82170144085438780f20e1a043c073010d0e2e03c838a8b5b16742d642a38b460a8a22dc5a108b5115e2d084568d5b168462c42a78b460a9a152c5a3054916be2ce85ae8b6716742d9469b8d8a1ae2305c6c50c1519ae36a86ba8c9f1b54335462b8daa18aa2fdc6bd0bf517b636685ec8b8b1b342e2464d8c9e193231bc64f0c6d1a6634d86988d131a6c344467d8d3619f2337c69b0cdd1aa635986a88cdb1acc336465f8d66197a34fc6b30d3d173e37085ce8d471b8435146478c8e1ac2348c6470d2119c632386708d1f1a3c35743ed8d5a0fb2346c6ad0d19185e35686168b931b3c2e445a78dba169a369c6db0b4d1aee36985a68d6b1b642d346738dae169a2adc6bb0ab5173e35a855a87db19cc1f6400f8b9e003a2e6c5cd001d17262e4800e8b8b171400741258172013c0924c79818a01046534c6180b63332035c05700d50e4603f8c78845301fc11441dd80b607721c6c08107190d56040839083bf016c0ef41fd80fe07f20ffc07f03fd080603f8200840701fc101417780ba0d5208bc059022d01b602b806c824b318403140e782ee016409280e699e3011c044463d817618f2677c0c7011301ec0444ced894233ae1f98464993f014464f4ce980560cfa673c17701590d1e1af834698bf01fc62f45f38aea176a047c5f3011d17f635685fc8ca7194c2ee4ce58c1a195209fc075027d198636786608bff01fc11080ac871f02041c745d389b2174a2e3c5c70bfd338e0648ce2872702041c94ce380b6088c0564ce182d601d4670400384ba000a670c0e104ba172a66fc5130bb5337626c85f5811e17d434786af0a5117de2fb808e8213013c08f81088ba7174c1a445ed8bda023a64ccc9903a9336e2cc82968d6f1b5435b855a99630ae442c4c9d881a0ce230fc04f03c600dc03145e5823e02e40f382110007013c2f2868f0c3e074c00580031939179602785e50c0e32c2322c6ad0c893366301860e8c27003c04786130b91189e34786268cbb191c32e45ef8bde023a652c08f194a04ea630cc610319041e08f810683f30a7c0fc4cd780ee07e266ac2b905e118fe36a863e820f013c05c8163031a041c669c6030c2933462cc829a806700cc0fd80850bd7189c34785ea999f1b0c3254ccd844607722c8c5911997169c36086d50da5327e0c68c9f0c29188e3598622995f02540508cae999306741814c9787d211ac64b4c7798ee12b2663c56d0b211a0e36a86828d871b143614cc58bea023a33bc6d50ced330e1248256998313ec4c24cbf834a0c1236fc24b05860a92093c6e10dbe3252035c0cd024e01aa65ec3bf015932ee1e484a098c318542f0c6bd0bc118f602981e718c118be02881088b9701442e546258dc218f211ec6250c5e08f2630c03500c5179e36785e68c5b18b411e45db8ab6169c63086b48b63176c2d84cb98c361b3c3124cb7834a0c2265ac0531969174e32e808f0ba617da2f8c5f1011d0d1e04783470be2195e35e8656996b06cc0ea4cb386220d2a658c0630002041a11dc0850476179c317c6cf0c5d32be021806a995b32b404746038d7a180a656c6030d7a17c22e5c08f0be2172c301810c99571b342ff4ca380a2328a62ac051006e02e408f8063011e31542ee4ca980b609b40ee46118d5a184230cc6cd0c31329e02b806a8c1b1b3c30646538d9a194a652c60d0c271b3c2f745c78b8e184c0c74ca381c2328604785f1193f172c301810881cf039c08b4c9d820e018c2ff86cd0bb917e636785f88ba3174430f4c9b8dc61a9636a86a49933187c04785d10be918b6047862d18ab1b342f6406f80ae01ba368cc530b1d176e36f85db0c771b442d3414f80fa053a172c56d18a90b8e17280a705c5176629585bc8373176431d41b7836e06e42b44c978806175e33e85930bae1b2264ac56d1915320e641863c99271b04319c6d50c65175636185d50c960bc2648c5750b61323e0c582f28c731b8431c4c8d895619dc36a8694991716742d846358c6a0bcc2ea864a98db095c2d38c6d0c691ae635c855a8cf31b1433c4c898af216f2643c48f18f5321633a86818dc21a02641c6e10d7d3206069824298ff0ab4157825303fd31f6362863498f7090411f80ac98f306ec11681fe845308a40ff4c778d861b1434b4c758aea0afc1304c7381020f0418c839298e3222c4f9850713d91816356860498df027c052802e98db1b1436b4c6b8b3204d42244c69879202b2633c5a705e21b4c36a864898cb11b42d0838508aa318e2d3868118c31b843684c5f845a080262ec6c10d3b1b5434e4c5b8b4211b41c2845a98b311a422b4c578ada167427984f709f2147c62ac5910b5e314e35f8c518dc21b7a627c50b0b2931362b885929897168c12582b70545) (ReplayFast.packedGroup 6 0x24c05283e4968f016c02b8b51168e07a453d4da180b6016416b824d051135e66bc805b00ae07940f78ad09af3016c02b8b2703c62fca1a2c05d00ae078c57a406580b60164168827e800b178c32c8361068a001403246b984221ae21bcc04506f11b8663781768ccf026404b86e08c8f16142de4527859612540a741b7836e07721c4c3890a4e1a3c333414188a60502314c07700ea2b841548ab4821b05a4086462187ea0c742b441d7842a075a2f5c04b081a0cfa162c5a90b722c1c17782c4847305a4070811b0bd50316062806c83f7015426c807980f214540d981fb03aa191c31041fb847207ec31486478c8e149a11cc2391af2149a6cfcd0b0b2936761e2831d0719366e35a86a90a313666360869d099d365e29585810b7536562b7858e9b270fbc2c5856899e30cbc674c4bf099d1f362a785511af91f062c282d10b7d0d061f9845f068210923dac32b0a0a133a3d0c15d19e2056a3bfc46908f2115239ec01519d11c6e6108aff06ba30a21cac395038b1cf43bf81c50e350e563b483948f3b15dc26285da8f330ad42ecc5810bb11cee237824b0586358a1cac73b072a1d9639a8759038a1fb21cac75d013e024403d80270026364c2158d69086a0f9419c87650f821e843e687b508d60fa41948401166a19d43408455072a306a3b2c75d086a364c215802700260ce404f809107ca35a42d187990f3a1d946ca87b28f3b1e746cac3e91b291e663cc87bf0f5e0f4c234823a9b2b11bc03d807d0fba1b4c0c2867d02b203ac2014d938eba15f42cd84750eba027404d85370a8a16ec17583009b2315ec2cd4d8f813a00940ee47dd9a9612b23b2c3d30652306a39dc73b0eca1f722adc55b1b0f19f420047dd8ed207243ee47659b0e1d926c6c4691aa51d9625187648e771cec6c3c07b00fa057c0758c4d0d8218cc6614d8384ae18de31b86cb0b251dae12382568ed301ec03e8d868ecb168c3b58d831986345c31b87690ec935e63478cc48ebb1d746bc4d8b838607243954d89810201f424284629b0f06940ae4d1788de1b4c339867d1a2d1d761488d67034a1d741488d67034a01ec03e8d851b02057c075824704ae18dc63e8d870b42169c23684690f69361e3be87cd0b4619cc23887b29b0b01ec011801300fa36126bfc3e908051d7603d8023002601f43ae876b0492360c12b86371afe361607f815e9aff168c3b4cd811afe1da26c1c07b00fa03ac0af4d81810201f46bd4d7f88d2169a6bec4030cff095c31b867e9af70fc42324d7980f601f40ae8d77833a0a6226ec4dd0ad1190e35486429aeb1aa428d4d73810201f41f9849508cd35c62d1866a9ac7168c6b14d6d8ae235b26b7c1b904c535b61318593037306e43654d6b88f2115a6b4c08100fa33aa073cd6501ce359e03d807d02b9359603d807d02bd1b9634d86e4911734f420048839126222c19588829ac707d431d8625054535862b481bb0561357e34186950959357602981af0b89356e1d883111ab313641a54d578ae616ba6aac0d302f602b2093c1270d7d317662e858e8f6f35543c9832f0f6d355619883290f45354e6658c4c99f333e41a24d51886206b2027c3a906c2013c1a44b618422084c5b04d4f826a0a4a6a6c16901c204ea6a5c6990da5328602480888d9f0144650460f82d21b3c307813a836306c41048cd69a9313242c48568995b02ac04c81df002e01b21a0c3c10681042e0b18cad0215351e28d82b503e60aaa6a2c54d0b59350e213842f06713506163824d055534fe1618c4d18a6322a3f3c22b05d11d2e241838c8e5f1d2c39787e686830c640bb4337866e00641a04d3d8cfa1b4a69dc4791a7311a42564d378cee1a742678557080134d61f8840e9a67193c34a4d31822234be2c584249a5b162c1414d2b8d6a1aa428e4d2988ea3252693c47508c134960d283029a470ad41564d218296118268fc47908b134762b685929a371b042c94d198d2a1a5c33b8d178d86100c68ac54f0b25344e1f8845e9a23052c687c3f308c12e962358ba4832b14cc29880ad032a0f8c25c4d0d8a6602b2685cccf05e506560d181950159342615a82f29a0f04bc0ad4d058c76092431282a69a0701e403b8bb48e5f07143974d018d861a9a67fcccb0b2516de2db82ac99fb1a1467dc6c30b252ed625f851c974b0fa422d4b8f8b06170a5c6c07b018e02b2329cb8d02d2194a5c6cb8f171a05c45da4b8f82de05ac0b98b8e8ca705b40b58ba4809f194c0274cf98ca6019267bc49319eb0fcc22f4cf38b0616f2673c3f30902117a11ec2050479338634d868508a9336629885ba830301640c080ac99a7160c24585be98d30b9c63482e8999b11a43394cb380b2339a64cc2f9048532460c182e098d309341584231830608c213ec225048509de13e82770ad108c61188c6898b30924151437986f201ba62ac3bb07c91b862dc85348dab1b542ee46df805a0cea30bc5e30c2e063a2feccd30c5d17ae3178cd90279083e36f82e0840f17f42e640858bd60212019c0bb041e01dc103803285430a842ed46df846216ea36ec5830b751b6e32685a6878f0f1c05646d98b7208c417446d782d218ba36accab0211032e06580888d9f180c317423d841e06c411e81fa8d9b169c32682f28d8b0b8417182310d7b160c24585ba84771b4c34c84aa807708440f080b50076)) (q (ReplayFast.packedGroup 6 0x47406c82390bba177c65585e707a22cdc204813702a61b5c5d944098a4e015c02e821b15ea01645cf811d0f3d0f4602b805d15ea00d4043423980ae017457a8059173e047402d861f17c9086e10d83670a4e0f441eb83570b2e017402c823902321024254868f1752047c5e744a98142024c02e805b00b2008400881ad02a20bec19d8ba917d230c43588bb6881308e408c821b06ce149c1ab859700ba01643dc811d1752112420484a88f73149c11c811906ae165c02e8b83082212a422445e380ba01645c9811d169912a601080110676103a11cc21b06ce149c1eb835700ba016c02c8021002208e43cf842d067a2d545d48be9026a03645e781090c0a178c30f423987a604bc382421b87a6149c02b805d16361bc41e883d7095204640978135150e2afc02b805d00b22a740b180d900b62b3c05280a301421b3c10e82150436084458f8add16062bac2dc82f909420b9c22582a904722ac2254c05d0a4e015c02d8acf00b22a741e883d70142024c2548abf035a0bec581816f04ba086c3588ab102a605445398a8700e603642e544a986ae165c02e852700ae016454e83d309522c741b28b0b0d1e2a1c08d87048953149c25483d309f2017402b8a610b2e1ee43bacccb0b291c9617d81ac8a4f0d641b0835f06ae015c29386ef16251a3e097840d0891181e09a81ac8b53183409e452786b20d841e883d307ae165c05280a100ae00743768af31622181c34784a1085a10642d48aaf029e368429b82970a4e16f22d4c5a900ae016454d805b159a013403a81690d622c042dc8b15043a3372347c05716220fc434784650df70294010838c8d1f112c02b805b159a11745868311070e198c32b8d5b0a6e2c52303c05706b201641b08a9b06ae11246358119025e106455e8b5502c6036431786010c0e180c330868f0c2a1bec2258239155e11745868311070d1bee02b80591536058c02d8acd014a028400e84a10b521bec557814f1b42063408582ed16021b6458a821d09b214a237dc0750d62328c580821d0b722c52376c3570ddd042e026825d04361bb408546ef8042004419d46358142024c08c81ad1691174e10e821115fe14fc57245978df62bbc2cc859708560d5c02e8057004200442e98dbb15e9174e1ab8057004200441b08359067a2bca2cbcd7915de165c2cc87250142024c02d8059003a004408c81ad169203ac2e9827f050a03fc15a824d08821dd43c48dad0c6a330a2e9c43501421c940498119035a2bbc2cc86fb00ba016c02c8057009a1bbc6d68761178e2ee455d8b9117920ea412e80bd020a2f0c36c8bcd043a174a577c7250df62bbc21a842b168d371602e80571b952d1e0508093023206b402e8057003a004407f8b471b8e37146e4811b1b972a341af8a86968f007408c801101fe028404981ad1b5a1e5c39080f3168d372602e805900ae2a941af8a9c9b8f017402c836b06c22ec408f8bd89b8b017402b8ac506be2afa577c4390df62bbc6bc4dc38af2166a6bcc4391b891c963928d790522370c6e2c4350e05370e6bc82910e4a2bbc37d4d79885635e400e80111b8310e407f4dbf888e03fa6dec367175135e66bc84390e4a1bec21a805d004200443818dbb86c20d9c19e8c189af310d4392805900ae35e4381819d026d35e639280570042004421c8707067a36ec3864aef8e161e7e1e987048e4b1bec02e805b00b2015c00e801102322bbc2cc872504fe0b1c21580ff086a1e7c5bb8b551af236dc1ac8af49b6f015c5794d7986ce04745ce4b5580ba2d541b0836716f12d5602e8057150e0d645424b4980b2015c5a4479f803a046400880ff00b2015c3cf87970eea11bc07985a30eda2cfc540476d830a1f72392c42b15de2d546db84350042004437d833d0b321db439080570e4a36ec394476d8a1a0084008833d00ba015c6bc876d1b7a07445798af506b21e926dec0570ec236ee1978af29af335e43924db78df62bbc5aa85990042004421a833d1b6e1d8439081d10a1a1e926dcc1050206184a6dbc05d172b0d841b38c1896ab2bbc2cc8db700b6046402c801d00222e5408e80ff16a936de02d805715912dde010801106792bbe21a8aee96a315fc146859a95df046437d8057003a00445ee8db516a20d841af8aef085603fc5bb872495df01645a8836100ae0d7c55283591626016c56a802100220cf420681e1151a2bbc08d82ff15892d4602e805b00ae2d445678b1d03ca015c02e8119003a004421580ff0e4a03cc5434b518232017402d805906d601845f88b5117612f7639081c70f451c6612e87188f17071c3c547e580b6015c56881eb17b91db63b681d10fc935e63e381d10ec51bee37d84351af12d2659f8b491502016402b8da982362a5a5a4c059167e015c55d4b3f9692047c0908b3e96932d2408e8b909b4f007400880fe9af310ac08c801d0022368c6bc8da701fe2db26d3c05900ae2be45d0c11d174135e608c85991af2369c6d487208df710e437d4db58afa166a37dc6fb0df136ce0f08aee8df7070c37d4db18296056a6d7c63304ad36b63cf870303161e226d5c11f02422d126d4c6f900ba0074008872501fe03cc5c083631711369e390805d00ae00840088b19164e0d6c5878da588560cf25bbc0f315192d4614687190df2166400e8011023e047412e842b01fe2d4417d8b769b47) (q (ReplayFast.packedGroup 6 0x29945f5859902e213d4224840b084a162c2c1803b009a02e408f86e90e22042c30387128d67029404986b28d730d8c1b0835d0dda0d5c052809300ba10245bf8c3f025e1ace27a83e48d1f350c1f24671884a162c14c464580b2015c0b3817115250f662fb867107b118de0fa8c4a8c3b017402c85630aba109230dc58f0c2f324c12b45ed8176079c10885ed0d9e177400080628c0f00dc1724215842a06c2288c61700c5104610a8cb4881b151c6074315824e331a170c397070d07ee00880ca80c30b84581400783c21ae2001c003000e017402b831500c212cc57d8b1b025e150c595835b03f5018618a800700ae14440308b2515f60d6409781fb881a2c42030c00700060c54288841106ae015c25a860706b20184097843f16ee2bca030c06100b6015c2068acc80c30ea402c805700c22c4c54d8abd02c607ea305c3a900ae07ee3058adb042a14dc37d8545162a2c340fd8ae88c17028c00f81fe8c0f0c5402b800700060f4457c45ef8296093415645e58f6e1eb419587c48823015c1af835b161e104457c453f8b0a3682288c31500061444003452788d635fa288c05700ba2bd41e8c12f09e90c560018007062a109c1ae8367064201741e884b3062630921e8c05d003a00441e883d6862b000c003835700ba0084008831509661444097843f067a2e5460d4511800e000c27ac4271b4d137631b8cc289b72f3c1b08bd0881b10346d344af987a12dc5e94411881a0c4a1e8c12f01fd0c561ab842706290d0e2a48c0a862b2ddc60e8313825e369a001c003058b1f640e3872684bf2bf41ad8af28473154412b415584ba30ca030c02100223272003c239000e017402b8a8700060184003805d02aa2e042168b5506ae2dda11cc00700ba015c543815517020dac1b38b5506ae08e421f8b768473015c02e8a8700b22d0c5c184b5169a047c5c28b6b0b321c442138707091612043898709198e11ac3608677080d055602e8007170612cc001800702aa015c02e8a8700b62d6c2a482c516c9055602e8b83170a12cc2cb82390fc1001e003800306ae05546d1825e858b079c393425f86c2097a030c70b00c21c9a12fc05b16ba078c393415586ae001c1ae8361004200440aa8d4316f9055621384b30a4d001e00384310b2d001e02b8a8b0006055421987e1000e2a3411cc5050fb1001e0018057151605545408357004200440038a8916aa0756216833c800f046402b8007026a29ea0aac05700420044208841902aa12cc5448d4316a9055602b8a8106ae1f841e88a891b8a0ea41af81d504720554268851082ab1bcc0aa87de8473028404980570182030c53d8a7f05fe06b20eac05900ae29e4050809302de058c541872514f5055602b815514be016c53e805914f2013401b8009151e091426e415580ae016c53e821d04222a3c29f8a7e801317c432b834b001a0c5418985cb04be002201bc4d9043a17c432b834b001a0c5418985cb04be096c004c58f0b9e1afa001c0570946086c001803707a22a22003c05900ae29e40b1805b14fa0174543804d0a9214f453f8a8f16c202fc1da84d9000e0d2c004800d0d9d001e32c86570c0a17c4003862e806f128c001821b06ae017402b80371b462c62091c35b161d039629b8b2881c7195c1a540378006086c2cb803700ae12bc34b86c30c16048c071812f02562aea071c6f9189e1c4201bc00306ae368c01b408b9b662b5201bc05704362c9457c83570b2e1a3c0978b0f061600fc1ad8b2701c600dc2a28aec806f016402b8aa102c6016c56881af14c6078405f80370115038e02b807300ea29d40aa8ab48117084402685ef198a1ae42e485d109b6135c07180e503a6173c6dc86bf0b1e1c4201bc05b00ae2b4410880591542058c05280a1009a007404583b506860eb459481d51642186c30e85c90c8a038455a845d0942053c14e82c48007086c1ab859700b6016411c8003006e1a3c09785e506ba181c2a18beb09ea2eaa303c5970d1e368c01dc05b17a22fac2f382ff02ae0bb4604803b1675179609785e5014a028402e8da3188a2f5c20c85e705f6054437d85370b7a33b22f2c54300ba016c02c8bef175e13d60f1811f0df100de001823904360d5c01b84f506d2165c02e868f1b4630da27ac35700ba368c623403784360d5c052809306ba0d8c01b83e5187d00de001823906ae165c347400384360d5c0528093000600dc1b183e5171100de10d8357014a024c02e803689e31414386412589ea1574278400384360d5c052809300ba000c01bc3e51701000e11c821b06ae368c02d8b5d00b22d1427c859703c6000c5b386eb0e66165429f86c917161a641da821d0d6612ba001c05b16ba078c01b8b8700b22d142cb800305da1ccc2ca86c90d3212bc6d581630249000e02d8b5d042202ec0d781e300b22d1405085e7169e36ac0b185e50c3e000c12c85dd16ea186436c81d509b22e2a2f3c0a10126181a293cb7716f508e610d8357014a024c11c83e516d908e610d83570b2e017411c8449081a12a61eb8543081310241b4835d184d102660c8363183d0f5e611835d183508e610d835700420044216823906ba0f4419e8c1a87a30d5c6d14239814a024c02e83e51845086e1ab805d00ae0084008852704362bd45ca8239193a2daa11cc21b00ba149c02b8af500b22e7c1e983d701d6) (ReplayFast.packedGroup 6 0x294049802100221a3a043c00b006e01741ab808d07ae021a046c00b000603ac1ab808d006631aa046c00b006e000c0468599026a02cc08e871109f20374213870681bb165436083570f6e1c1438684731a6d02ce02e80591b7a2eba046c35707ad021e043836706d2311a043cc3706d630e2005c03700060174005808d1782021c058c09300220222043c05d00b22e4c06c805b177a03ac2f1803506ae01340108011165e01cc05880b30bd2021c30f81af0bbe17242fc832301ea2f3c1fd83388167017459780b100b22e4c06c805b177a03ac2f1803506ae17842fd806301ea07a41fd8bd916ee15245e7836717ad0236001800b006e017402c8b9301b203ac2f1805b177a18f42ee85df0bf200d41ab80f507f62ddc5e78329064a1bc46ae400b800600dc01a835700ba016c02c81210166041c0aa808d02c605945cf8b99175e2e6c1b3836b007618f40f38ba9176217742ef85990c3217e45bb83fb01ea002c06e81d31ada1f8421f871082ab00dc001812100ba016c02c815517de2ebc606815381b2054a0aac0370006048405c803506ae017402d805906ce00ec0c786150bc217ec0c6863d173205545f4418d80ba01646038b9b02ab2ddc06c83fb01e9041e01b80b9000600d402e805b00b2055401d810717ca2e7c0b183450819041e05180931932041a01dc4a30075041e1ab8003006e05541b3836b043a063406c810705da086a10ec05d00b615145f8418d80ba01642a28bb0820f048405c803500ba058c083818d04ba185461885fb01ea0fec5bb4155816600dc001805d00b601646118bef175e036410d82ed05f20554083421b8146024c121418981b21b520a9c6d50c7902ce0fd800301d6058201bc05d00ae000c02c8af5153a036401b8abf0236058c31786030c2a054c0c48b19043602cc0fd8a728437128c02b805d00b22a740b1811b031d0626251805700ba016454e816301b2046c31786030c2a03040c7415380ae017402c8a9d00062bd401b8abf02c6036408d862f0c0618541ab8da3163203040c7803b894e086a01bc05d00ae016454e80d906ae0294049803700760f9458c403b8bce015c02e8059153a0bec581816f00b62b3c17f8aeb04220974061803b0b961ac40398ab102a629ca01dc05700ba0e9c37d8b16806f04d425b8037034a0a6a01cc03901e900de1ab8599087a2ddc1b2400386ae00ec6d1800280670fbc207400380661bb402e805700062bd4579835915f1000e376803306ca12a401d800308ea0d5c02e805b00b2015c026812f0b320c4c22486450816134c21285870b0614d401b8b1f16162b3c58c83b7043a030425386f30fb20cac1ec40378dda00cc2548365025e16641ab800308ea017402c803b0892102c21285870b0614d418984d30c8a13e402d80570766179401b8359094e2b3458a84d90fbd00de02d8057009a2b445318b2909b21f7c38787f10dea062401b4535814a028c29a44d380ba015c55e8ac106b22afa1b2c05d00ae0e6c5858b1906ca2c721cdc12316260d645934313800611d402c80330dda12a4097803b06ae01742cc8c6b081619c20abc35915a1039653a835914e101e6574835915d900ee01986ed0006017402c8057009a128c01d807901ca2c2c55f8a9d150e12dc0b88b1902ae0eac1b28a73163a01cc05b839b0a8a2bac10883d881cb016402b80e515362af40b884b702462c3c3058b1281cb015c07284b706b60f4456240e586b60c2c1ac83b300ae013425485e515822c9c0b8815714ea151457681670cba0d2c26c80e482cf01cc10880b50bed01e601d80330dda000c02e805702ce01e457a8af30766097c1ac830b15f20c4c26981fb14d9134e02b804d00e602cc2e985f68627015c02e8af5076619741a584d90a7a2bfa03cc03b00661bb4001805d00ae0c4c5858079163a06141e8c47507a101e602b805d06ca2c640b380a300ba015c026801f0a8e14e437d8aeb03fe2c7c58b821115ba0edc26980788627109c0018475030a1bb4019805706262a141ad83d11519181e02e805b0b0e13ca2f2c05900ae2a6c1ac8aa082470d7c091451186ae1792254c05716aa2a221e8c54309710db602c805715360d641ad8aa10a862a9201dc03300b6015c56483d114f900ce02e805b00760db41b3836900662fbc2a18bf0881b047c288403386da0da41b3803b081a12a40d78032895301745c08543170910361b683670dda0174254403386da0da41b3803b06ae017402c812f00662ec462383d717b2047c02e86f903ce1032019c36d06ce00ec02e85450a8600cc60644f58b061c4a1ebc4b71b4500ce051809300ba004400f85430a6e1bec0ff808918863124600803316790db601d86ed00ba0db461b836b1872017402d8be90146024c008801f0a8a14dc37d8c0703fe022461d8c3517fe2ce40d980338a2a00ca1b6c3571b460174376803b18322de4097805b17d201645d484b7179e047c1b681e90df10db6376803b00ba01645d484b7179e047c1e68c1916f204bc61c836d0b32197c38886c70b29042e317847d0d22182201dc6b906c20d74376800306ae0294049805d021600ec097843307ca0f5a085c3b300b601640268b7b16822d646d18171096e15240fd8b4b16c62cb408f80730bd900ee00184750d720d8c1b0835d07661bb41ab805d00b601643598c1b1756)))) (q (q (ReplayFast.packedGroup 6 0xe221fbc5930d82097e319867704bd0f662ac840287af2974522859d075d0f463608594876334f420243af98c60e221d4c31b005615f42128621049a045a1d3c4c506850e6e08b842487130fa43bf437b8b0633621b7c3e9174a3214200436d8ac61092089c3f7022634ba1b4c447194d0d9e340869285eb1b6c17a4127824e164a1b2ccfb0c950d8e30b8c4c86bb342c626435b96d22dc42d58b6e86b331f412b434582ea02b21a1c59f1a550ce62ce866b0d82331a192cd011b290c4e360858e85f3000c3cb42ef86f60dcc09242ed8af216fa154c0c30c59096e2cf825a84bf100c2ac825684bb168c682425b897e34aa114c59d043b15b467f421b8b3e33fa0b6c3b1071102f62ba8d3e801713ec0054005817a0012027c0bd009d00e606d803882470d8c091414182da0502109c0e10c1d08462348d1e83f3085c0fc41fd80aa0eba01bc17f006d031615f80668083010406241fb82ca07ec04c8089031200641aa41fb82ca06241c7416582ca074c04441d7871e0e341f88317081d07561c7838d005a0c6c690820283a7005c00c81ff01560e320dac5bb0b82157c1548460835f1d1c0e487da831f155c22d418d8296118a0c4c14b02cf11842b382b082cb025c04c81ff005a0e320abc561055505560d284b882a7052c0434121849a0a0208dc2d10c8d042e2c4828501eb159427940e58ace0a1206ec3c9030616e425040d98366075a05dc4951a1d02e6198832f110102ce48c83311205021e1f8846080f3132c01740778ada1b442d6406385620baa01ec1b5045100de1e1845d094100862c384ec801715bc25e8d990b1d002612385da8007000c0058357001200841ae836300b21bbc2a18bac8043000c00583570dde0db2004c3570016000c37780590bca0d741b08baa8007002c02e86ed00120d741b080630042000c26d84b5095e05c401e4003801600241ae836106c61bb40318c3f00b62fac001811d02a615146044021806e002c004835d06c20d8c3768063187e1664001802101d60d5c085406386ae0f5c1ab80a501260f94010800300120474374800b06c60d74376805b094612cc03b8163017200f45f6815300c500f6251800300120474005836306ba008406c83b3010e109c30484310e0e1a44388847d007a165203bc05b009a2f4c5dd8bd502e20ecc2a485ed177d00263768021000600dc005835700ae02cc08d80bb00120f3425b84b315862af41ad83d100ed002602b800b0dda000c01b80210166046c05d84d3096a0024588835916490026001800b006e008437680b3023602ec26983650012162c0d28cda8013002c1d98171000602cc08d86ed01ba0d9401b80210176128c02b804d0a8a01e410880b101ca01cc05a81670d2211f42d0853700161bb406e8171000603641d98037004202cc08d80bb0b96096c26984b50c3a015c091812100ba016c02680f509ee136400487f082430d5c02b859907360f341eb807706b62af205dc0eb06ae02ec085c033089102ee1ab80570b3210ac2cb839b08ea0f3430e8607017502ce3768021006e002c0018357016604840858448824303ac019410b86ae015c2cc8da3073502ce01080b308621c42059c0210dda13c400180d90016109c38385950d8219dc05983590752041c25180570e1212045888171021502ce01084f10b2a1b1c32f84270e0e02cc1b7410788d60fa420040bb80b6015c03b80bb09aa2b441eb8ab8817703cc3e3407780ae2c9c1eb8ac4807b1b0423583e9017500ee2d68c530b25001e0d78006806b352c2584021806a0d5c010801103a900d601a80370006002c1ab80a50126041c01d83e5023204d401e807701b212cc21f851102c6016c02b8acd15d22c4410880bf07661b3a03bc057157a0d6c2a18ac4807b07ec039805714e20d6c2a18a768077002c01a8057020e01e401b813509a602fc0b181190006036401d8c9f0146015c00f82ef160e00f403b862903fa2b8201ec057161e00f4185816301ba03640268121035e1722090c6010c5d00ee005803500ae041c03c8037026a134c05f81630232000c01d818f02c603642fe4107806a151c2a2836481eb2ca41ac8b1481bb016c02b81571599018e0b180d90b8e021c1a18c40806b00d41ab84331b4500d6005836306c2000c01a8037026a046402d80dd0172041c5f9818901ea018a083c0b90312187a07ac5450fc903761ab835d00ba1bbc26d40bb8cee1002059c3290e0902362b38288806f000c07580371692015c005835700b2023454b836107ae2e82046c003006e04743768057000603ac01b8b4900160d5c6db835907ae2be201bc057006e0d5c0468af900160d643778af2811b00dc04680b30c121974005805715e60c2c12f805b1592017429e871b076a3562059c357014a024c0598057006e000c02c8a9701b22aec0b1862e806f002c1ab80a501260d841b18037017202ec61680b3179502ee01b80bb00160d842a28543180900de005836100b600dc06e861f17cd0376001803700160d7402e805b011a10245f1863d0a92300a046c357011900de02e80370dda102201bc6ed006d021e0b8862e806f002c1ae805b17c60d8460d85dd0c32028c02e8057003e14f42a4871b1806136410981e7196a07fc5fb400b86ae0294049805d006e002c04386ed172a308c059c4b707c9021e3768086811b) (ReplayFast.packedGroup 6 0x15b41928d1b097e00b43528bb503e61bcc34e899f0f6a10a44c943c1838e21fa003c59f0472001c2348471035f07244794007897e06bc3cf8325000e072445b83c112351e7e503846d14751d1e37a874701091e261e984aa8e8f0d5418b831b0b3e08e4392872788d211c44fc4725940211b451b471b8a0a21da386c1c910951c2e0758dae8e0b0ad415742398ce631f420780eb047233fa37ccc770b251bd60a980848dd7071c41f46db8a0e217a1acccff0ce615441ac46b1838622622a2c2290b2a072428288ee8a470c84075840e82c710b441c4007857e091c62685451ada1b0435f86cb02c61a9431c864d0a3231d41788523017e001a338c2bf189a151435f84a518a2019a30fca4f08e2283a0abcc950272348a042c08502ae242430cc1c9145117de29085f71936355a300ca2d0753072448641579a220e3c0ab80a906aa31cc1d445d5944211b44fa440d920211a4481415782ae10340428d1118e60e3c1aa80ab005a0c740ff85d5145617f60e4890a8bab0f146a080ab070214942ea81c90369178e4aa81c911651756482890d064a241a0e5c47908f5055e0e58156894f17542c74157810a344436d81571352268436a8381071e265c0558099078a11b42f189a70bfa18620abc6db1a2202142538a35143e31cc1c0838f06aa27cc05580a9078a0c74236825b0b9607cc2908a2f0bfa13b430f8156894f1b6c68884a7010a1b546398381071e0d5405583c5005a0c6c18e86010ada0c9435884b9030a164c36086cb0d4a19345da82f303e60ad41e086708d63286c35889ee8c0328844fa846d0c011b6e6888085145a28ac50c89ed0d6311b411446a1849a0aca34fcc5d19d1129e688808518e60e041c78355078a0c7425345d3878214962c3865e894f129c2928a1f146a289423c846908f628bc2fe80208a4b167c29285d30c03167c33986c30392180448645fd8b3e1ad434f84f90a1e33a40e388828ba711b423489ea8a4b27a450b8a210ada134e2388cfe894f167c50c8a2d1456288c2b6846919fd0c962fb84fb064911ee2fb8c9b0d711036688838887af361c35043938392071c4214389859617042e983c50a6614941c94085810a072e688837b071d02160e58431010907ee235847313f10216688838f0772072c25c8355003200ac0fd8381010a134c2ce819f0dda03fc235815f02721032042cd11010a11ac23988f3039227e2042cd1103f6072c1c783b909720e241aa801900560e041eb829d033e03fc0af81390392167c206808487af34440fd81cb071e0ee425c83890b3e0d5400c802b07021b4c344819f01fe057c09c8ba5045229021c4c3810da2167c1c4859f0dea0fa40e486d911fd0e26521846b07d21b4c33e8689094d072e68881cb06aa0e3c63980a90751072e688865d0702072c375859d0db60fa41eb8a030db2292a0e5c3811a2211ec2cf865d03961be438286b103aa0e242fe8a048e0b27f431489148df3197410d4085810a23ca379c3c105d219c615585610cbf077427b41cb83961974114447b87020e3c0558355005a07fc2cf865d053a197c6a086f30dea1be423d86708df3167c49085fd140d1bd62cf89170bfa27fa379c69114b50ea621c83a88de30cc419789c08ddf03cc20146ed9226072451f44d3948e297423584b9033e134a36dc59d0db6087452246eb8db6291c52c8a130b421ba61f486d887af10241eb46db88d611bc51c46d98662222a36bc1dd09e51b561dc838e8da311ac23989fe8d9f04e40f982b08d7314842b985ac8d670fa444546b18b3e318a0e5ca4108d6072a355c2470a531adc68d447b87d2167c2e5825b0ce618ec10c86c30cf21a042f2840308aa2e94077847708f614a409d860d0d551a466a989668cbf0e3c0558355005a07fc054865d0b3e02041c0865f0c761a045d281390d1f31a463f467194b624d43148a148cbf27fc5218629122d1976235847308de27da322c0f307ed149601681fe875f04e415741d5922a0e2448f41cb8b3e29341d78a40836b070c4494189831207541e281b4836307cc5da4085866211cc2cf85cb0d6a096c292866d07460e7c0e581b1016e021231ec24d1a820b1c2bf828d007a0a02317c1c710ad18b600b8c608c5311cc2cf85fc8c43152c09284cb18c1187e18c81250c3e00f46a0461f8b120c642768125063a076c1c6809907721866121854a829b053416d84610abe16fa30ac1c71091183e0c580348c17072448f440584ae15642a88405099a163a304c50519e1181e2bc85ba8c07147c6cd46018ada163c28388488be7091c2f945fd86621b4c12d866f0bf708241d145f9926a24b42fbc4c50a4214622f6c1c9126517a612682c70559179e0cf80fe8bcb13ec6ca43f78f9a0fda0abc2e902ad086e2b6821a8bc714842e545e187720e322efc3310015177616b85850b7d0f061268d4886330c641e0838c8ba7055c2df45cb8b3e12fc6cd45c98b0e15a2280c50b0a02227a2e3c5830ad1166600187a68a93000c3c44545857e0d7229ec17d05cd14d60158511803203fa278c0eb04ad134e41e80f309a5136e079825689ab03cc64b44d38f9a325a257c507115512a62ba82bf0b5d06460c880ac894f100c5d280eb0272057a22dc2d708b511762c384f688b716142e14447990631620c7c63b06861a040c7440d98c62e92204c56d19fa)) (q (ReplayFast.packedGroup 6 0x724489867b1211297e2d0818704ce0f4c307875f039210b4484475f8392204a133c1c911f5061e0e488da81831b3c21a859f0182099c3af818707a6183c0e48167101a110c480475f8b3e1b4c3378a6107a60cac1cf83810392234c46a867b829635ea133c4350d9e03042cf898d050e099c22183eb8392238a133c26702a611d43ee818b079f0724404428783922392133c511138903062cf8a630182061c1e9832b070a0a1a0c3c59f030e297c2218213839223c20c3c66b0c92062c3ee84751a120bb2060ca630b3e177414e863b0c721a8c681882d070a19ec52e825b0b96091409c81f30a3e08641578607056a11d4632854f07d629b408c821304ce19ac34a84ab0fba03041e781871949099e02982670ebd29b62e5851f0c0e11d42cf87dd031610ac4104a63931a167c369866f14c20f4c1958385073d29860e488d0931b072446746cf886a177421c86ce9297070c44247e18fc223da4a0c8ab13f523ae0e488ea905b0724470462988de18a440ec6f1047118a6237862908de26343dbc32f04711b3e23783fb0a221b3c40e87b713a628fc41889f907a6167c416481d88de168440e89391282063c1e9860f106d25064128a35128924e64178a35129d2076237899d1322063c4d846cf88de1b3c3db881d10470724489481d88de167c40e882307a620b40e4880c905b11bc307482392821944411481d905a19444a547b7903a1edc49c865181e61942367c46f0b420fa436c85a108de1b4c33e89ad14bd18a60c783850c52233a33dc3850b4218ec12d86cf14b906c61c28331020e0dbc33d81390d5206c415847e183862232288c14b0fc2291c69084650456126424d8255071a14440634a5f905e202e0e4880a94bb1a043518458948f005c01488329477056c023c15d008e03fa51cc1351b8528d6123867e8313052c0c48462945f167c3694a258b26314c2d74a2181520f9250dc18b0fb9285e1948238906703fc4d0425f93aa287441983d301e6097a50ac32907a632340834a138d0a19e408347e182961f82502c9a1140701240af49ff8872202a33fc0f30cfe149a2abc3d30c1d11661c28c5b08b2155c4fbc4750a32147c30343c588060f143ee47e785621f9c15647e18ace0fe411580170fc104d609a8d068bbb093416b87050636177464483910842171a4f7c3e708c91dfe165877e82cf19ac34a814b006a12ac0c2847502ba059c0b2846285d30ba463f49eb8b3a167c52e425f88de12ac12f869493d3081c35649ad81e6149a328c24718d917160888704866b1714328833492d311d42df465d8cba25a2103c475037f160c379418f87d20e1419483d308020e7c336867a81b711d46cb403998da06fc104818f01b6081c01c45d78bae041a09dc13b0c2217324d3cc630d5b0fa435649a182b633bc0af49938e0a264c18d499f8b42167c51c49938b0a0b5c12685dd0c8e0e44210856892d325a4238846913d125a64f5846d142d255e2a7888a925726dc23889c68a4b167c292491b87d235aa455c4951a2121de2d0859f1439217e2b8856f12ad2156123857104c11f8607f87e08a3b026c28e470380061c0a425c07d00361f62421c46f080d0dbe235836e907b01f4012822a86cf0e141e9846909560d9c22c47e58ae216423f0c0c7055a05e40ad47d9855a0abc03f87d88fbf01f403f82ae8fb7024404d81ad1acd051e0a3822a8fb3094c12a802e8f9b11c463647c598fe0abc04b8165035a05723bfc2af055a01fc2b0877e818f056c0af80c703591ee62d0859f14891ede2d0859f13591e7e11081fe8eff0b2c63f82af045a16f2382c24d05ae16141e0828888b7093422d82d70b0a1bd615583910ad11bce16585be8ddb18ec3408c5a8dab0c5c1c646b3870a08422fcc4c50a42351c6ab45b1873e34cc25543af83e60eba2acc1a1060913c61f3855909e11476053818318fd0846234859f0c761a0435a86a908f208443bf81390aae153c28e85b10ba707cc38244f189e2103a292c59d0b42291a1e2c0eb030a056a1acc24d05ae0ab218dc24d05ae0aaa11cc5a10d65072e005892a810b15b42b88968800f020404286f50396001c0428239085624c40e48a568473001c37a808506aa0c5c18d840f01d60d641c782390b421bb21c7c47108d227ea1acca39140616842368358800f0214215800686f707240e3884c800f021404086f5000e072e36a84b9071e0d5405580a9005a0c6c18b8155081e05440ff822b18fe31a42b08cd8800f1bd41c7837b0dea001c1aa831b005a0e3c05581ff063a0f140548c7307021e7c0e585f91a8214942e945f9805a1bcc2e9c59f0d6a1aa40e485f8839700b42e981ca8f3f1e7c34747a785320c0a3cfc74708d2182a3a3c1c91229072e5208a5b149a072c529468f948211a4526465f8392071c42a43c1807a0aaa1c4c22b0ac213dc32f803d045e0aba115c2b1055a08ac0ff40078dea0214003838f077205541c48355005a0e3c05581ff1a820c5c18d840f01d60f042cf835887830f04347856d0b260724360863304ae091c458846d11691a3e3cf846908e227fa1e0c61f0ada0c941238d82864b2574234895a800f1bd41c7837b0dea0d5418b831b005a0e3c1dc80a90156021404080070972103c0a881ff0d1d001e37a8355062e0c7418d838f078a02a40558c73010a0e043a380070782) (q (ReplayFast.packedGroup 6 0x29043598a0c810700e430580390ca200244f5846f035e072449a8931097e108c2b385610aca093445f8083122a0fa4266868503aa0e1447e4083807224c43ac89350296348423284750a3a124c1c0847b125a020c63f82af045a00f418c84f681071d643aa82b50592019c05686e30342193c47e815d0662020c1d14423807224c449a846f13d6103448a83e908f2108c09c891b0d0a1a1c34486790d521b9c4d685f9102a24b426688bf058e0a2c2c48120899b091c2ba869a884717a415688bf056a091c2ba86e500cd10360a5822b029600b468883f3080b124c1c6846486b3052c158822b148e06740ae816519d506be01c8009035e072449a8931122a08de35988fc835f00e4328846f029604ac15881c903e624c412d838119d504ae0a580090ace093412a8d2108ca35a4249849705d2025c0d7838d00322684044812b02b90026004823706371ac448c4237846e00240da846f06360fdc0798811124a167c6a985c511710c6e11b8009036a11bc455825706360fdc079883706b217144b1435988de354a18dc25708de19ac31d86c10d46101416b858506b21c1418d8121027209cc0f98cff0b2a15342a7856f09f2146c2e1851f147a2e3c2118124880b11bc6a981c310c506d60da8904846f002401c8a4d1456295c237859f046e1dfc09c814b1482318c4f442378072295c2cf8a4d08de1b4c33e88ab148226b441c85c5124e295c23788ab14820fa411b859f12ca091c3ce85d914a508de4d9859f056a319c11b88a28013103436788ab099a267c0e4891d121e12fc23583e90da619ac339867d0d8231f420280f3101e171445b85710011170e517863b0d121a8c22b85c30a351b3e26680390c151336455840d0bc6072426646ad8e8a02ca266c25f08de0fdc07983d1101a171435543d188de19ac11c84cd07a11aae12f8d53116919fe1f483228cf7159401045438286150a2f1c0390cbd1036455865110ee178c0e4840d0cd61b042f285d9120d178e43b82d70cba354c2f145c388ea147c2e14651807217f231ec77f05961bcc0a185bd0a871274059444389f6141c44d43c18b42354a191c5710d5502ce2998c7b0ab202b201cc03901660f04059803914020c8c51b846d086a285c4ed43c18856288a1cfc46d0dd102ce1918039085619740e4890f11ea02cc11c8902871f0d3c0924121849a0f0409041478052051a191cd1107e6052c2be836f04aa124c455849719da10e42a141af835a28ea01cc1af0c7a10e41c7803912c620dc123839f085628fc33f8a2880730e3c0d784390c7a00e42cf839f08560d9c221859f0ca21acc19189ec8ca3256c41886511431110e3398679148620ec4d6842b14590e3e0d7863d00720e7c292867b08860e3c21c86730cf2208c356842b0a211ab64d6875e8a23072448444438a2212fc21c842b0c7619cc34086790d5a11e4359821307d226b448d81390886205a356cc7d065a072445a880d09b7091c26d44438cd61b8c2ba80670bb60ad4221467b807219be0e4862e8cd3072448b4629838e1c322d9c13902b5150e1c68019085620ca133c4bd0d6d06be01c839f0a4a06bc393854304ce16cc31486b300e918a623c8a1b087220ba2eecd450a3516ce5078a59086a27940c78557145a10b441d42678e4e27e421a89d307a610e41334543936226d44ce86b3135506be01c839f0a4a06bc2a185b30bba1acc307c1c9038e214a2eec47908d2072450d89fe8b6700e42f68039035e11a42d981c9086a10ac477818f121916ce0e488fe8a8700e41cf81af08d214942a184790cd61a542d986b3086a1e244ca45b3886a10ac31489968a8710d421586291351110e12282ac835f00e41cf8525088606bc23881c9086a23942ab84391019110e0e488d4875f11e433583af0dc635121ecc67318da19e41ec43af88f211a4335863b0dc61a0435185b31236146c15a83ae818f357c35640a782b6031c053817918fd0e8625f851a873f052c2be8d1107e6124c232836f071a095400c89a1085637021b7cd6104550d9e23784691431099e4188a3f0b3e183a12fc5a10b3e244a12bc5a10b3e28fa0b3c0cd02c1030635a84bf1ae900e62ee8579086a00e43bf82cb0de604e40a58c8908ea147c21c842b0cba03041338167139a21dc12b416784ce097c50a81670de22782133ca0b13f620744f840c18cba167c060826706de27b41b38a1886df095c191c93913f1099e2cf89bd13a6297431d40c18182099c10983d306560c8c196c1c912010c8e1c28a5d0cd20e7a133c9c5136e0e142e540c18b3e03041978167035e095e1e9823a82cf284c35640c18b3e059c060828682cf269c4dc40c186620e141b74039818200e403ac9250386228201cc0c10d9e10d401c88ab0e4d00e62ee859f0312095c3f083d30c1e00e403a8167085a20c203ac8ab143100e62cf83d30c1e1b4c337863b070a29741cf83a100ea0cb4191842b0b3e24143e18955048e00e212bc42b134906264a588e88183030423484710d9e099c288814b0312126424d82131b020fc423281d7071a110c075802d0f8a08ac15a824504ae18cc3248c8f10151446215865c84cf22ac4cc40c18d9e10d406088eb14be099c4a083d30656208c0a5818908ea14441f88465070216c2288c14b066e144453285431471099e369866f04ce0f4c195839f0702) (ReplayFast.packedGroup 6 0x27b2041c0a70242020c06d80ef0e4e093412285670296344445584650926075c07581650ada360a0b2c36312cd03be053847108de036c4f640a78242093404180db01de04841268165085a029c2b0859f00720b2c37984750eda1e9a0b2c121049a091404180db001205ac0b2859f035e075423c83e90319059606d808300120484126816b1a2211d42b685930ace052c23286bf0d92314434c8165191506362b6859f0b26102436086bf0d4a1adc62885170a261772090c0db081a1c9c09080a7081a020c06d818d058e350412d8d93037607fc11081f302c615b423c85930d921a642568185060907ce1148a42831b036c04180a702420fbc1d480ee8243036c0c68009014e020c06d81f3058e162c090828b043628b4322883a83e71034004808301b605ac0d784790ada167c0ea83e902ad07566a98954835f167c6a9895a82d7167c34840a78106036c053816b049a04ac0778469064a26ac3388a4282d7036c0b581af07461c9a0d7c0db031b10341b3416b814e020c06d859f043a058e49481c3114903be2cf8d530452259a053c0db11561c9c077800901b6020c455842d0fb609342b082450b3e19ac6a98c6d0c9224ec45c895b103203ac647818b014e0ad467f82f7027215342a7816281df002412d80091156020c06d83ef085a160c2e3836f097604e4393859f0cd6192436080ef1aa624ec40c818b191e33fc17b82b50a9e22e40b1c59f040a170a077cc4d12b5020e06d803901de296c0b18567048a1594129824d035e036c01c8a5b0106052c690838908ca124c371870b03ad058e06d803901de075452d40ef81b600e43f587ed01de160c31e40ef81b600e4041859f136603bc34781630852278c2ab8a0c81df036c01c808307e2052c1d18d2108ca091424c81d701d61f3450640db81b615142f180ef01b606341268245039222dc2b8852281df020c06d818d049a03bc25f859f0392240c45b867f121d03be041800901b6063412685670296348423284750702072445b83c11241036e07780db031a05ac0f9825f08d2208a12fc18d01b603bc0b581f3049a08de0e4825f08f507ce12682450ace052c69084650786075c0758d83115602120b5c0db007204ee0e4893081df0634126808301b60024042829d03e605ac29281c9122624cc3a8874f121222f41f484790646164c26084c30d821afc33b868318a2041c201891b192a0ccc077813a82d7063406d8083001205ac0f9c46f0a2105ae2b38d2108ea052c232824d010a072449985930d7e1b246288699192a059625682b5030a0abc0b2815c827705ac09d40db831a09342b08039046e036c0f982bd06ba07242118469075d108e31784bf0ada10b42c986c10d3a116c1e9c47909990d7621682cb0efe1bcc2de807d0272050c23a849d03921ab423487a7030a12b434a86970d061b0c68a8456857b0af40f9c237031a09342b381f3029611941c08d1108ea22ac25f81c906ba230462684290d8223bc47f869d0f6907ce0c68d110926125c23a8d691156036c0f98236878b31ec18441f38296159c2328381049a095412281f3033a056c07581c906c61baa164c46f08e225220f9ca3b030a06840e481f3095a11bc48683c1116507ce34a86930d4a31445da81f3055e0ad41648c950eb602b21aec56d06ba164a1e0cc4d06bb1b0435f86a518a22ed42e98c9481b708dc0c6824d02560f4c21680db06ba072423483c1045223021aec1c9101a245c46a835d1169036e2cf824d078a11a40e4842d01b6167c1268d8d078b167c0e483c487a7063409582bd846e167c00481c9057a11a410e83d112190af6211891682571714095422d845a243215dc3e90a5108de15e82bb0072072448a83d3046e24d21e9c0390eaa06342b082cb0efe1bcc679807d0a850af6041818d0ace00e40a9814b08ca0e0423a81c9085223b447e847106560f4c2d842bb810610b42cf818d049a00e42e281c9038e237445f87570ea6245440a84690316169c3268c8f05ee0af415d87dd006a11dc15445c5885a1f6c1268153029622ac24b80a705d203f404b81ad011205722d6c59f08da1bb2291c3ef0a4610a447345238a0a1a7c2918d8280f3132403c43a382a612541d14545839224720c6c18d06f50e8e1f8814b06de162c1d144f78a0e227223dcd531179063623d85e309ee06320abc1570b2513de2348228831b06341f784f7075219ba27bc18d08f611a42d085e309ee19cc36184290a8913de0c6842d08f611a42d085e304b607241e080db915a201c67f818b0ade1f7406d88ba878311a41e041578d821afc3418c5102ae115a266c6bf0d92314434c8c95095a0ad40c287a6824f15b4093447b881a18a222dc42911e61ed4472435d857e062c1ae44238392240423782288747052c1d18d10878b22d42b88cff075f11c447943a98596160c37a8cf28747125c3f3425b8e0a0fbc20d845a845b245c1f48323118106360418009031a14941d483d10cd1063600485ed00120ea4237814b056207cc2cf867304b619e41c08465031a0f9c23a83c4842311c44fa4083801200e44f5808314b629345158a5708de08b42b382450aca094c12689650aea19ac371838914820fa41088cdf075d0e264b2857514ae052c690846508ea1ae42d68a530a3e0c641c4422d8072020c526800914b6295c0eac40d035f))))) (q (q (q (ReplayFast.packedGroup 6 0x101e02e805b00b22e9c5cb84d91745099e13384070afa10a42cc440784ce162c2c1800308521d843d582c50f2611c4203442388f21e6a203c59d1aa50f4e23786f886c311c43d642678b06161c2c5857d0ad6106413387f102af1dc412382c50ff21f2402e805b003a00442cc84370e2203fc079836102ae34443e9415781e6167423c89ad07d22d7c5c181570ce90d863b887f90146028402e805b0f060bac66182c30c622d5c5b98c5109b2355a133c2c50b16000c13387610ec610dc23786450df9099e2b582c50b261b04001857d0b06161c2c5824706c2108c20385a107a610dc3cb83e904ce1e8a1e9c6c10cee0f4c3e589ad0e250f4e23483d2880f15ac2c986c10cee000c3de879b08de10dc38480f3080e1f3c19887b0884710642af840d8df6117a1b0c5930d8218cc00187c70f4a10dc26d870e8667160c02e805907e61254212411f80b601642b2855d0509042631985a3049213c42e7400d8b120d9c2b28288800b16741994001823e00141b08605021200340008cf8881311b433944038a8217021fcc0d519790f1e2988d0c8787089c6aa43c185aa0b4c05641ab83560c12037c47900cd0116022806e84e309c42b443af8ace34b21d4c07d00fe026c04e8c6910950c9e23584730f65066e04a819b064d08e623582388747139c2b44389834a05821b7c18305cd0dae495846f08e626ea1b3c58909e50d8e6b280fb0fb505d60ba814e86bf09440a7435d8902343a1accb3f157636a4540422184920882178c20505e10cce2d1859f13150cb66088c1d0b563082108c211144e11cc5034327829e0572110c2b905490596048809d048505260a4816484030884100431f81560c7a01bc03702b10c9604a8a2084fb095413e431f8132090a174c5e905310b6e0be814e85b30ae417942bd87f20524202845f08c20e340a48c6e8577051423042af8296364c3f342ad800606c4390425f8ada35bc68e425b8b12093c2b4422d845a32c442d4255812e0254173421b843630aa129c35f06d62bd2127c24f04a507ce02480ca821f043c09b41b183e606c2129c251005d08de1de83e4845b0afc1618868845715b4512403b8ada00ea10fc54f0801086e61785ab18290846237821083e707ac0f08ac883ab34c422441bb85720a8a0d8cbdb03c62b920d1c04b01fd065608a8d2e8153026405481ac8323066c0c8417982f20b9a0b6c3f5063d05961fc846082af135c2e741538da217520a3c0030e7d04d600483f1029608ac016813480ef01dc09dc427001104d60a9874b08c9048614d8284810b12fc28c4077827601dc126814680ef04ec00f81350a4a05940048121010a1444411819502aa11d40ab82450bda068c1f4846b0b1e01dc36086bf0d0634dc35b8c5108aa0cc419384bd192a087c0b641a38a0e0724429419587be1bc42eb4157810a208c23583e902ae17b209ac00906b2159c12a8134803f00240d2801f0ac2068a0b2c4bf0b3e002409d81a5024206c42b382450ac2095412681a3026a075c0e4822d0ada0aec217859311ca1b0434e8608828f051c00481a51a820b1c1828303047e090414581ff002e03fc0448160803f00243b481a502ca0b2c1558305047e151c0ff8155003e321a09dc1bb032a093409081d5104608dc235813a837706ec2cf8195049a04840ea81c903e611ac11c8d53066222c20f9c8f308e61aaa0eac0090ace075410d41bb832a09342b38121001206ec0f9821b065907ce0ea832c8377167c0e488b311e211b46a94195824206540d881bb081a17b4114846b08e627ea0ddca33081a04ec11441b1832a04840eb840d039218a423581b1045223fa0cac1211156264c0dd81951046168423581c908f506564c98165115620f4004859f097e07cc1f481c906461ce40ca41f3801207243a281948377059441e800903921d0c0cac48b0b0600e20c6c58909dd04ee4f8846d1439048600481bb0ace09142b08255049a065409081a5034627ac2fe8135031a04ec25f874707d210bc095855b039224d42ba88be82570cc409541358296119437d8769034a052c6908487090628ec09a83c483470b2c182853b0b79048612682550ac2159c09089eb043606342fe813b097e1d1c1f481c9126a17cc45f41218012048424586bd19a614e416d84b90866068c0f9421d8916365a0f9c1f3022e10bc2128599078d086e12682550ace00240a58d2108ca121c241808105d20e3404b80190f42179c4d041f3802603fc6b241d7839218520eac4851a4106ee0048195035e06340dd87b903aa28443748a4483ab00240ca81af031a06ec004842f001206bc3a381b10f6e270a0ddc1950012242c4f98a31035e06340d78a1f070a12fc2cf842f139e0cac35a83430cda17ea0d7c4811a21065621880088287050c28e418d831a11ac23689f2831b287c23989fc82d711d425c416585b6050c156412b865e270a041c3310105048616c85330b79036e24785c081070cbc4dc4039832a16ea004c00901b6020c01c8a4d024205942b38245049a25742b88d8301d6103c500846d146e052c095815b02be068465041658012036c041840d0e49048600480db010603be51184731401002606d808300722934077800901b6020c525859f007229346a9825b12b9002606d80830072293400480ef8452293a041c0db010601d2053c47108de) (ReplayFast.packedGroup 6 0x18403880b51b161d2205ac4ff013f072438b40718fd207243a64061813a026c03f807d02ca01c403085610b12018a030c0b5013e0184080836d00e2027401284f909e6120c27c84f300e205940ee859b02ca02d404f84f90fda1fec3ea87350a121ea426087e308f22bea05ac08100fa118c0b2807103f2020403e84f908ca157c2b1856709e60774260859b0fda1cd428487a880c3134403080b50836027c6c0844b01022a7c18883ad00f6299c01380130696195419f866105c22a6a04fc16500c2027c04d8027002612840868427085e12cc19e81230f5102d60388165010201fc03e84f9016a2aa456f8a9515c6114c07140b5816a13e40b2807101c6026c040802301b22c8c073811708721fec23c84330fc5039e040826f15ed036627c816500e2018406c80e3813a026c040802300fe01f40718063022e10e42b384670fa9038e040807d0b1209bc13d83670ac6119c2cd87d481b30c441d684d1013a026c03f802500fa161c1a5865b0ba2036403185650dad036612c827b01b22a9c2298ad2816b01845518081153e0c4403e8a910766114c03d8a6709a2038c1c58387072e02d42618a9a81c70ecc0718662816b020454f807b14ce009c009839715360cec220833e80e305942688061010201ec0388027002601fc03e8765038a039c13681410ca602d45488a67152a2a8c54f8453042e0ecc1888169154204fc1c3839715360ddc19d413f88a60a7c3328611027d05a602a80b7068d05060e280e704da027c04d808100fa04346c0814102de33b403f808115be01ec53580270026111419e84b302d22b6a0b7c10d1b02020403d8027002601f414f8a69156607e4222833d09662abc0b4c12304290506086809f0136020403e8ced1b020204013801300fe01f4222833d08ca12cc2b3812305661dda086c09f013610c425040b589f20714073826d09a201fc03e80b5156e2b8c14f810d01022c8c18883ad069502d62688081004e004c03f807d076602d45598adf053e05041a5834906160d5c6d28b0c828301f40408ab3021b19543068d4c816b134403d807d03fa1954306810d016a29a414f80e1028104360fe86590d1a18141d9816f00fe01f455480e108a604340d982c308fd02d626881fd0cae0ecc0b7805500e201f410b81690be202d405b8aab156a363c2a0812484db1344040807d160a2ab41368a9902d22c22136c081160a01ec5378027002607e4222843d067a12cc0918b01042b0e5c3ca41f98102027c04d807d19d905a60b480e108a607f42d48654838b01f403f86a109f22d440fc8215038a0ae43c681c70e3d08563f781c70e6d07e603f807b14de2b641048717013a02440f6824315cd05962ec84f902ca370c3fb808100fe2b5c57b852b0a2a2bfa0d9c07f00fa2aa457181fd19ca05020b2c4f90a5602740128ca90249018627c84b900c2059429581b282cb05943fb41dd813a026c03f807d04da018a0d9c07f15ba020458b8b1f0a2a1fda0b2c081162e1fb415284c10f76130c3d4832b1615018627c857b0b3613e40308b5100f629cc03f8add0412059438b81ed15d501862bd84d1013a01fc012807d09f20774279856500c20ac43ae4061813a00940ee8acf00fe2b740f2806119721042030c07f15ba06cc03e8ab100f629cc04e809b041208540fc829d00c112e625d84cd097213fc27e84350e4512e604e802509721caa266c7ed09fe1cd2261c02700261eec19f83851b021f52260c02700260f7c6a1837e854b027c04d808100fa33b403e8ab10102118c15287d489771cc404e80250973077c0f28ace86f7125436e431b86f60c6a24ec49d19b1127e29783f8854f09240fa82a68933168c633448f845e06da189cd370625005e00b86de890709d40ee447d9b8611f420b812488fb08bc13681b687870f241e144558b06127c2df41b9858615c428184550372331a22ac1d108a9022e04581e303d62f7a23dc3c10b7d0ee60e381c311710a9658d8453162d09961dc86d48057005401540cd84960a92015c02b0675010e02180fe80a703340d6405180a2014c13244618a5613b222dc84708b623f428388f688b7211c21a88e10a1223da211c4c906a213ca09ec47d027a18343454197832e0b3c1834419892a33d2206c45b0c910abe15a8968852f1a6423a84ac84cf007400884411b7d079e2b0855f029616dc690415783ce099c2cb841902ad099e0f384750afa055e2b5858b0b0e160c2cc87f10852055a0f3c267003a00442c681e7055e1c042a4858b08520a5c07f8634855f099c23d81e7855e0b14001840d03ce120c23084370845120e384847909e9079e2c5856b058a164c365864d0b1a099c050809300b6016402b81190316323c0d682f7052e2aec5dc8b9103ce1c6223bc761086e1bf2206c40d055d11862c18460881b157c23a840c855f0abc133847708f710dc2a444778b160abc2c1856b0b261afc628800308ee10dc3b04477818a118621b87aa855f162c13382af0006024c05081ad0b1a00740088297169203fc23084291b59118620c8bc8855f0abc1338701024e0afc2c586fc855f1634133858b052e0abc31a84f4855f160c008801d01fe03ac2b582c504ce164c36086330aba15840508477055e118223bc7910e261f5c2c9818b08d231da230ccc30f0d116e31f845784920a9222ac24b04c1)) (q (ReplayFast.packedGroup 6 0xc058805b00b2015c0a7877104fe0bf40d8414f8f061fe405180a100b6015c12c82c305d62f8457881d103d21fc42878c1680cb02c421782c500ca1f240e7808b80060674388846f030a160c19987d301160bf40a785be839f019421782c50f9211bc00180b1033a1c440c282fb0b060ccc2df87d3029f11d425686950cee26b2032c00301620614217806505f6073c162846f0142017402b801d0022160c19985bf029e11d41e984ad0a9e1a5434b8d190cee1b0c07584010b2a057c19084f901960dfa0e7c2c50ef2168c19981b90f7a1a6423486d28373160c19985bf0f7a11d469c406580060614162806503721d8c62686c90d32160c19987bd08d212b423a85bf05fa022a0dcc2c508de000c0c2805b00ae055c0d8809105fa16542df82970d9104fe02e805b03720b0c3e8858718ad04ce12581cf05820982062c05d00b2109468885870dfe06e438740b1886e004400e80ff01620582049c05b00ae024c53e81e114fd024e0f181eb16a5022e02d80570361000e062813319a2000c02d80570126028c121808a8007000c390813f086a1cca0d3c7ab0a1e1fd20a3c2b705e2312a09fc0c50b1a0a6c099c4370263000c5ee411f8386051a08cc5a10811031608c80c5023e069c383411f886e04ca062c119026604fc098842f086e055c162805d00b6016438881df08ea03142b685710ade1c4c37e870f04fe047c2dc845c818b11bc2c986bf18a2031438983330e12168467f41df88de017402c80e5084a1bf41f98c4d0e121b042d0866a818b016c02c8127018a0ad413f86fc82330464099801d0022069c07f842f0c69069e214813281cb017402d805901ca34ba099c1fd034e03ac09f8599003a004409982f903be03fa099c131027e16640018427085a36b409941fd827e16640988185000604ce0fe81330ec107f602d805904fe047c15a800300ba016c1798d9f0c9613e436183670b2615bc3d24133989a1b2c32682f7046a04ca0efc3f708de10cc16241a780b2015c09b83590e0504fe21a813f08721c0a09fc00317ba099c22286348267016c02b82ac82631e2c38e404b8096280a096c1a70611048e4f08d6311d103464b6850512ed033e16f845480830a4c1e08cf2805b010401680d106a610cc1f2402d89d200b42a58123019e088c2728133025a0c0c121412d84ea039a03ec07d068901060208131025a058204dc1fd0556053a031c06315e100b61ba813f09be00b404d809703bd0e1e6268c53095109c6127827086ef15842b284ee86db11d4632436985720d721b1c6950c92062c64782af09590d7e20682f286bb0bcc6678cc686ab0d54283850b13210d5638d887886970ad41414349856e0332173c983057a26ba0bec4950176160c2df817d041d043615c81268203040408642bd83160b9a014c02905790ace1b982b2840b161c1024123819e048a03dc07b19c50d1e2c38422832f0a2c0cb433d8b06127219dc46d08b10cd62d083d0865314b41c642bd802a0af2193c46f1429063e235818e829b126c0a6431d8a0a1402159c3bb056503962af80e4862705cc2d585f4862303f407b8078851f365c14785d8861711c4198831285cf0b646678d1c85c312f42638334857f14ac08d41f18a0607440f8426581d616ca084c2651a25002e00583210bca1b0408486be856712dc35d426f84de16fa158c2b90452347409386cb094a193416c42a588de33fa151c1c710d506ce0d984ee853b31ec1824293878211541e3426f86060c041e185bc817302e4137888c851f08bc648426f910602e41948884817302e4441421f843e164a136c28b1991083e10785be847b146c32182a2842b222428389e48417121c15d4209863a0d52102c4c906a213b20d6c1ad1666081459841fd849a0d7a0fcc3f10ada103c190869e83db04e414f8465070217da0f2c6af058604e4693812683bb0ad411541c589ee293a0d9c5650aba0a020d6c20b04122fd20bbc0cb0032178204dc06d195a026a0b7c4e509d615a20b4c4e3074505960bf81588283034c659413f86ea137c6568176825f015c06780ac824718b403640bf8b3e02fa08ec9a5057225e2086c967136a0adc4c34101820224ec161896a82030afc15c893681cf1074209856881c7125c15d40bf8b42168c4bf409d817e08f204dc01902ed02460f281ef1591022e04581ed03de0794563408187de172203fc5630abe1182030cc4d1906312a012c5a10b461df2009cd8b00261c5c283874880470c9c3df846d0f5d006e14d828280271d9403080270046004c012801b086a1b8200dc07f0122004c04d801b087206b403d807d02b2008c21580fe8037009c00d801300fa13e45a88d910eba038c3ec407f8862039c3ac876900fe009c009821d075101fe3dd87f70f0a07d408087d5070a08743c2878f013a026c040807f0ff60b9c15c8bf8820301f41ae40e7899a1fca05ac1f50169018e08e8b6880c3018403180e70afe13e42cd802300260a3c08080ff087a0d8a080c09b012201ec03e8d5102b1039e03180e7020204bc149410180f601f46a7815881eb04745ab40e789f236d2031c4f916a20e5404d809d09f22d4403f807d0fbe0b2c031856101cd018603081ef0e69039e2cd80e385f6359a06cc56101e9018603087650122004c1b4806c816b14845fe407180fe01f416b86a080c3) (q (ReplayFast.packedGroup 6 0x17644ef856f074e13141c083850bb627bc4e940bb81b6278a005c4bd0ade002a02ec11f01760174404412b8a06277a05dc117028604ac00481c90b06233c47388c5031611a405d88e48257045c0a189db08e226f205dc495017604ac2df4143822e050c02c814d0cd61b0462680da829b01646a989e28287050c2c1898d0392016409988e6828701644c8894513b61614099404d809a057a09fc32109e20c8a099c66b06c504c60e48844825704e415a835e823f10b402d4117884e016a06dc1c911d9017e248805f0356031203ec2cb0fbe050c058405f8482017a020c33d0081017e03280c501b5016e02f89c900ee016a02fc05f0012016a001c00300f9041e0018270820b000c1884079800601e207ac00305390106001804081e3000c12d40ed8006127a072c0030781031e00183f8818b000c1e340c38006064201cc003007102ce001824e8163000c05940ad80060f12052c0030bfd028e0018b8c811b000c1184065800631ea031c003015900be001802e80bf10c4219805b00ca3614046821d00be20a440f85df104d017e03180a313ae03cc1f4805900be0ec2051c0630c890236001848503ce053401c406593c602343228064811b11ac04989d280c711ac23989b880b7028c031805b092a023202dc0a300c615e41f9849506f610641768d9700b6367413b83408147000c051806307e6160c24a8d73067a365c3e08149057611ec1a081a1022e04a41e240a380c6028c1f98583092a106415d831903aa083a051c09300c5028600185850b7e0b7c01c40938006362424283f30b06082c01c408f87e6334c10586c4811b10e41f982ed05aa1f042bc81490832045c18c8424811711cc198830b0a9a153c1eb84ce80cb10cc41240638006018c2bc808f00ca27044dc879512da26dc4de808b014224f2045c46b07d2022c4df850d1b860a4451a881e8117092425f8059011a15dc045851f19120ad4049406580ca0fac4e440a1851a0b44137408d898a0232047c08f105a26f2047c0630af201944e289c9139a02841f3808f139614ac6cb850d08fa1762047c96f131e0e14236805908722084047848b138e062c35a863b074e1b343548681053e0cea050c36d070a11b4047c08f0c0d023612585770d36338435389f680cb018c032808d050d01964e983e900ca365c23a8c6513c101964e983e908e6277c4f084c500ca0db43034065870a0164301406380ca018c4db4093897e016434d86410116145462c408b80b21a6c35383a103ea2382031c9b908d626f44b689c30116176415a89c100c615446b188e080c7018c28388808117270c23589bd137e13ec2b780628107141c27d888680cb016403289d3138a275c04184730ce61b0c33c821e80cb0194236808b011a27341c284bf068607d4471408f8a3e172a046c059073d022e236806500b227244f183e913c20e142d68c6508ea365c4ef856f098a0a841d3406592e625c44b783310471018e2c880598b3e167402c89e680bf273c09589e280bb0724412405980ba22ac02c405d8b42167c4ea405b8af20aec10740598b46167c4ba404d82ea058200ec1d90319000e00184350261000e001872903921c52008c0f309b9000e08f8429085e0b1400180b1030a004400e804d0a7e0b2c0df87630ee211d41e9856f0bb21dba026c003030a0b1405280a100b211d4250814b0bd21d8c3b8804d0ee501660c282c51a22016c3b187710ee61d9c2b6847907a5007600e8011000602c40ce8185085e0b1402c87110e0e1c4c2b8820707a5016600e80110162061421782c5000601642b88c4d0d921a6402e83d308ea34440df84d50fad017600187cb059606e202cc003033a06143e487f908de0b2c2c18333011616fc3e982e908ea04e4063401d803a070c3aa401d885e02c462686c90d3200742ba8185058a11d41e9805e803b10bc16280b1030a000c0ce8011003a313436486991a761b0433b805d00b234443de846f00c60f9c377401d8aea1c4438383d308ea11e468887088023000c058819d030a10bc162835700ca004400e87070e26013423a8479011a11dc38483f3018901362b683d2803b004403280b1030a10bc162804d0f9634743648699003a017e1b084ac803b013405880650f96023400e8762809b10bc162801100ca02c40c2805d00b20134047856d07a611d423c808d01261d9a02dc00300ba016c02c805e811f0b1423781850ee6023425680f31a310236001805d00b6016423a805f81ca162c69782fb0119013621782c508de004403280b1030a15c462683d30d821b1c35f86c90cee188c31c869909620eac00e87870b46092c0998057009a017a02bc10502e635b2026c6f7079a0d5c02e8057009a0fa429381070b9e03b4078832106fe069c18784c705c20f54309405f8dee0eac23a805d00b201343eb847f07e61a34212808f0b0e017c06181f10fe9007621782c508ea017402c8479003a0b0c3bd809387e6018e0ab8424803b10bc162847908ea028c050806504b20bac00880b100ba016c02b822b0a3e00743bd8d0f0c3a054422e878103a2101c07a8aca803b10bc162801108f2313435f863908ea028c050806504b20bac2b880b100ae092c131801d00c6054430e8d0f027d007605882591aee000a008c003016206740a782ff0f921c4400e801101fe03cc049414f80ca) (ReplayFast.packedGroup 6 0x7fc6a0804d056a281465080950135011600084f90056005c2a58241047e32840ff8d41009900ee27c800108520afc033856d0b12347435f8c51008a11d420b8c8b00760ad428f854b0cf60904650841b05060bfc0b0404580020554689831707e213e40228589015e0c641c684250a5a09ec09240af9a260fc400084f9057e019c2c4838d063214b4212812504e615b42ce821b04a633fc0578471063502be44081c308b500760ec801d18be06f2054c2cf059a01a203dc8050a0e20ea00dc2df05ba01a2000c01b08520002034c3db07c2018a029c1690a95012e296834d00960824276404b8a5a0d341e5401b800210dc00d40378cba33fa017c8950a0e28b2016c4f909de152c265879f0555006e00084f9009602bc0ed802f005a000427c834f003609d433d85d90a7614e401b809502f605fc3d040378a3e004c031824d08ea00ec1288565002613e403480b301fe01ec1bf816d18f2014c01b407b800a0c8410880a90a9e222c3004069800a01a41bf83210092035c10880a9030a153c3ee888b144d006e000834f015e00bc016858909f2006c276807b0b12163414d828301ba0fcc0b4407b884205a200dc02f002602bc0ed801b09f2138c2a58001083613241a7802d0b12163414d8283030604bc03d837f01860dec16b85eb0e7a0132061c00906dd006e00080af03b600bc2c4858d00260f8403181150306006a057c02f09f21624000858d069e036420d8120815308440028cfe805f000427c802f00970f6c296831f0a9500be000834f0b12012c01780918ace09e4212402f809600b4004802f0b1a0a6c0ed8d9702d21054696817904aa14f43d0402f809607640ed8001069e044c2c4801309f20814010802f0ac6055c0ca806307c201a42a5837f028201ec0d1816080970004016834f0226365c27c80d90b1a0a6c2c4801309f204941b38281050a147c2978079056a060411580690122227444a80cd100900b62178000803f21fc28389b480071414437400180020fbc2c480030a3e14ac033803b08ea007c27481430849007e00080030a3e14ac033858d085a0a6c11582b50b1213e4057400380020d542c4858d084e10b400180670bb2007c1bd82d70a16141405f88990ffe1c9c099400389f20004102858d00260a6c01681db015219ec059835307de13e407e840f009601240b082b30006034c2a540a98b1a0a6c2c480a908ea049c20d834a8153000427c8205084e00b40ec83ef0026030c089802f01fa103c0248009009a058468980a90719030e27280e6805b13e40a94001805a11d4000851f0a5600ec0334001805a11d4000858d0186019c00f837b0a16141444c8893111a0c9c44b40c3805a000423a812706aa0434004811d01a211cc114402d9b2e019c2ce8001005a030c28f824d01f1019e033821481f30d542b6822b05720474152886d0a0e2602061c02d0a3e365c000858d018613a40ea83f301f2048c08f806713b20cd44f240678a16019a07cc35504560ae4004811d045211ac237897a818700b4000858d09f2030c0ea856306cd030e27080e6805b00042c4858d002613e410284490222045c0ed815709da104c1a9802d01e205bc13580c301f204da08bc0010b1a11240888d970b1213e41bb8289022e152c004827c822f00042c6844909f20494088858906ee0a246cb8c5500120952033c5051149000621980010a3e08740338475090200ec0a640678866163414d80010a3e162408b84e9029e10941fa83af03ba019a0a7c0010866163414d8117082a050e13c8168822f10cc28f858909f20d1c033822b056a02be13f8281083e0362033c21d0286045a000c4f9066e10cc10e858d00260a6c0a981db02a202e461080670912123420b841b096a12cc0318c19173a2f142a58c1b015e0ed4097800115e5019e27c81530b12053c13d827500ce055e2b184e50849053e19b815101720cb408b811f029e22420a9c589024a0ddc20f828482a3141c2858825137a053c4e4414d829a045a0a7c4730c89047608e850512dd053608f81530c89050e213811f0c8a0ca46738152827b14b41a681248247293c28289dc823f27442828a2c822f20ec282882a81c31f041e4811a81b70b340ed80db060d0046516883b0022261a06dc589044a089c0d940cd88de191205dc51f0455028e2ce859f14b101be2cf898480cf039c01040598176036c0518d1d0d7e314402c80cd05860384091806f00ce0a1a02ccd1d0d8201644a1893d020711c433540db8176036c05180cd01c2347435f8c510586048c03782870d8218fc1f981e481c302f423a82c31a3a1afc62886c10c7e276c03789d31a1e04e422b40db8176016c02c8947127e250c68e846f199502ee21380bb0146033421980db0586092c25180bd1a3a08ac12f86c10d860edc0b8863f01c220844db810308ae046409e40e18ae200441e740db939210cc2b880111049033615189728177050c4a240a380b627940e488ee80cf0b0c628862500ce11d40668139010d0176070813c80b7016c215801f8176017400f805d0146045c06d81430246047c238882c8287072445740a38236317c02e811b0a6614c4168853b0a6e0c140c980a30162004c0d6874082470724473411f8ae2016467f40d581aa02b206dc973022e276c474824900b227844de81f508e209740918139056a)))) (q (q (ReplayFast.packedGroup 6 0x21ea023c0470086005c024850305cd012643782bd10f100b627c801b0a9600740168647044a320412180c902ba0584074837b033500ee01d8503135e12644c1403b90de126443c402d89f2006c2a58235003a000400c803b0ada012428189af005a260a024c56d10de21e4016c36519a9006e00e8001001a004c1e68049003600b2024c001079a0074323802d803200c40238043002e00ac68e84710d921a64258818b0059011e27d8507088621c440082bd10f5011601480a7002d00b64d7850310f10076000800d085e002400e4019803200b200ec001003a00f6217800c803b0074168803c806f168c037401d803a00f40098036807b000401e802d0056005c2388228802f005c44c40438ffe140c41a403d803200ee0148228806f14c4067804100ca156200ec11b000200340188429003900c60008437001900b6452850314a900ae5048503111900a627d8507088611c4447401d800a00742c6831b08e211bc638401d84520714017807b01e6345a00cc4fb0a0e22a200bc503149100560c981450f4100461f980e2801b0c74041831d02562212000c01309f20004006828b002a00441f183dd0352036c03182cf0605004600a8001001a0a2c0098011077e15042978197018e02b2008c01109f216240008015001a0a2c2c68013003a0b3416780a9002e13b42b1819d015a0ef40ea401780260eec00b4003800621aa00bc0d500c5005600684330002007427c800d05160b3416780170a5a152c17e8099058e00442c680190f420d4c04c858909da158c0ea849305b60054074806d021d0076000826d0019006621b800c802f004c032812d00c50046216800d800216240068011049a0b1c6a080311a820b1c1268589007a00641444011801a00040088001001a05542468001001a055423a82bf002e0ad4217812700cd005e0d281550026122407a401180220b3c2a38cbe80230f8c1ee801300c60194166801d0609003600484f90b12000400680eb057e005c1678011079a0c940158193060a1504014865d069e0454276812502ae11d4114802f038a346425540298a6a00a40a280468023003400082bf000a03ac00880670ada00ac2c986c10d8619dc01d850b0a0a02e444c8843112500ae0008017012a003400983ef020a064c07e808902ba05fc0ca835101e1004627c800d002e32bc1a7842906fe1cf4008401780020afc002800d002600b400b8067008614d401585e107e6117c67b8475046e019401b8126808700040168017001a162400984f907de041407e804300ca1aec182830904d23524083402d8b1a00b4224800d0002162400984f907de041407e804300ca152c2978063010203c42ac8275068d010e296835309d900ee1b58672806f0ad42ac402d800213e400682bf069e10a429a8011002a1cf4014811306fe128404c8ca68023068c021837e801b00042c48011005a09341638d41001a00c61f183dd007a0a2408a80a5197d00b60088001001a00b400ec3e307ba13e4009819900c6019407682cd03b608cc1bb801d040500b61c4815b019605dc00a8ce705b6151c182402b8ada00da00bc0130152005c00980a907b6162427c806900ca03b40ed823309de132c101401787b6004c07a400d80220f3400b8001057e1634009844906e602a40158069005a045432e8525001a11d4114823b0389003627c800d0b12055c29c84ec805b0fcc24b81948057076c29782ee8033106c0aa401180020afc0088013085e019c2b68d1d0d7e05540d28c5108ea12242468c8b056a03d2008c0170b1a112400884f900020afc00c8009069e0dfc63c802b005a32ec0bd8164805b31e427c854b0482329c00a804c8057005c2c68449002213e400c8009069e0dfc63c81130099006600884f90002005c2c6801308920d3c1f9837f18f2006420d8493092e01942a5802b02ce023200cc3f31a42163400b83f30b1211241a78425002213e41bf8c7900020afc268800519ea0584035801903a60e341d2852d027a09ec139858d005a00c4108835b04360ffc1cc8c70806333fc2b6802f0c8a01ea016cc1d166a30646108bf71822306c0398055042e02dc1894011802e0cdc2178009005a004400082bf0062128404a817b02fe32840ac4031802e1cf4008809919420132016c017066e0d3c27c858900220004025801306f200b41a3812506ce0cfc29785630092065403280630342035a016c017066e0d3c2c484f900020044025802d07ce0afc292865d064200c42b6888b005d00c62928036805b1624048801309f2065403280528023005c19b84f9000216241b88011049a0b1c6a0803d005a0e441b34011802e0fcc19b837109f2000400980110836124c24b8065005600c41a3810b067e0bec0248160806309d4029402b801a0c041358052802313e400082bf000a005c1f98379066e0dc4190858909a2109467a8317071a0cfc296813d006209ec139802b005e08444ab802b0cde0042015c21b005600cc01d85ab1852013c57f403b9826013c5784033806616ac0f78afe806707bc578402b95f630940f7804e802f005c019401d8996007200bc017000210a415f80670056109c1de847500260c9435d8065024e0ad4182402b884e005c0848429002e00ac0f980090099005e01d84290056005c00082bf00ce347435f8c510ada011428f852f0b5e) (ReplayFast.packedGroup 6 0x241447b8001084e0162024c8f700020132022c0010386014a01ac003009e00d40288049039216744268847008a20fa028c04f038e00d601a804b009100d6028803500b7070c47b40358ada167401a831a80b3011c48c404f809e109c02480578b3a331c36080530392211c424805588e619aa029c88d009a224a027c1c7009e01460e18928809f013c2c6843f0532349465b82b5024e11d42a38154809f070c0e3890511ee0136239833880972264023888c8093215c0e488a4807336242428038808f11c419c4043823223d2018c3dd006101060948424807f11c423788f080670cac19788f08063039401840298916028200dc3f100520c5c23240119a9201e4078400f8066003c00d8951001e006c4af8011085a2564001808b12c5006e0088433001e004401f842d003500fe2cf802180061dd2007c03f001e00440208021048e000c2b8861b01d6163c361819f1b6201d40e488fb0232244a020c00f007e0024010c5710006163c360863f0d7e18e4365864d004100fe00789b1001e061a01ec5a30fc9003e007803388660042007c011085a00f4001803f0066167c2b88043001e2802019c59f006500fe2cf87e5001e013201ec011085a15c4001859f0b1e00f4360866b008611cc4cd403d8b3e268c4cb803588e21642019c4730fc900ae23988f480530fc42028086802300440148865038622f2014c0110052200c0e18812805300a400185710b1e1b2c32686bf0c721b0431f86330022136c010813b0c320122010c003005600840e180408057214c0a388728053004443e81c311b5004600883b910c6072441f40218ae2129c0f08854802300d401e804b000615c42c786cb0c9a1b0431f803f0ae2167c67f8021009e00a4008802b0b0e00ca01fc0090636011c066803f12f1013e01081af002501360538a22807b000c007804a806b00d4025400f8ae2163c360869d19d21a9435f86390c7e18cc2cf8cff039200f4007404b872621e40e188d68093204c26d89088067248c0198928807b313435f859f0ae2091c01d8cfe806b000c2b8858f0d961934360863f007a167c2b884270012011c01a8cfe808f204431b881a806b00fc4c08035191e05f4080403f80560adc6478918807b000c01e400f807e340c25f859f0ae2091c3b581c10646014418680df001e173431383ed089e11440428bb50692086466b404588e21f92021c46f0b21010615b88ca807b165436086330d3a167c25f813f19d100466738319002100ee25f869f07fa173a01ac98108d225f200ac095002900ce290838680231204008403188060c12006c5710ade2582003c00708c5000e0068429000500be19e8041012a0684056400d800610bc006402183f627b42368a18802725e42398976801b004c004800d008a0082006c5a30b3e3304006402d8b72017a010c00119fe153c2b8856f10be00c436c89608033029c0774013800610a4009821d0026365c00c84950cb9007e50784731459004e001842f0025006e164894d08e6254a008c01107e605241cd401380120064001800100260b8c00f802d004200042c6829504563474093851f0d7e0bbc1be80330c72073442a801a8043006401680090026007c0018001069e02ec010402d838a11bc017402189f21884010401380260004004803b0032197400a8003000213e42c3834f07e600b405581b7027900b6000858d002613e403280630a5e049411783011aee03d200cc035043a00640164035807a0024001800109f200d4295828f071d00f60008003006a004c27c85810a56176416a82d300d2152c032834d027a01fc247403b812e025404c81a105d603d201ac009000a00b200fc001020200ec283801f006a0adc433403b800208b42838100806b21d428389868063000436d894e805b00041148cff0ae2219c00083b8803316742cf84af014500362d1859f1311000e00680190006000400480588037218442c82b110b5000e0018019884e0062001c009003615c42c986c10c7e000a00ec98108e225da001c5050a16213c4508003003a07d4033879918b1006e282801a805707d403040299156023a00cc01900b61414000852b043a0dec32e82571aa625544b1895d129e063c4ad401b8002218c28589448033019c00c80291a3a1b04319807702a2006c44984db0ffd00a668e86c10c7e000402c850b0a0a000c00d88931142213c3ff824b058602f46b686af0e7608ac6b18057089a0edc02e401980ce006400ec00100b2142c28280030036228442782c303ea111c68e401b800221742828862803310cc00440178b46167c4654001800200342178009002e000401e40178036147c00e80010062011c00c85850052010c00b803b0a0626bc4c1818b0b4600ac23886cd055e1f72014c047003213ec28384430e5e1cb4438880110f6229c2d1818b0052223c06085cb0d9a00b43ee803503ee07d41c18173055100ee437889f0b4615bc269802a805b168c3ee82af05e9006e000800d003a13e400d83df0a961af410082350032001413e803b0056012428189af130629440168922809321bc43c889f1142213c15c80b4807713ec283888f10e221ec4538851005b0ae466a8c6703ea19245fd862b073a083200dc001003a13e400d854b046a00b402380190c8e0ad40248017005611c401d404989f6141c01488710932)) (q (ReplayFast.packedGroup 5 0x1b0c0248043023200bc47f88c7005a00c200dcce90395002e01e804b0d86011c31980490b1a01042d1800b02060464029809300360112005c041004600440058056808300f402586c3008e0124020801702320172020c1c9118d005e02481c9002e010408188c68077000415c805e804f09240e3803b004e002c008892e804f009c335402f808e00bc46840478d82011a017c0290092072401788c300aa0134008800b11b1012600481af00a6003c02586c3084e012408c82128087013c021404987f6008c225846b0091017e1ae8315030a05aa013c8ff08e6243200dc0930012010407580270006008c01e804b1a6a1b04190869d0c7e017c48c8a4b054e04e400d405f839233a448e4027923e0724013401b803634d202ec09300a501660eb81b480af072447c40538c5224440e1889680a30cac21d803480771b2c32686c10c7e0b6466a809d037500de124803a802b0da40c282b9002900a62138023804600f2012c0370cd5008e011801900961b04004866b002f005c0e48036804700f402586c1012600a40118071004a19aa027c5a11999013646981c91349012602586c1000219ac19c85a10091012e0008594809319a4521404780061652022ccc3008100ee2cf803a806b00d40c4404180822602016c8fb0a4223e2015c02d005500c615c8030805720440e187fe803300640e4802a8083071c436403f84920ae42d285730a4213146ab823d0dc618fc35b822107ce07b201cc65f004f228c0e189268023000c01e85890022009c307859f0eea11c4236831b0c520fc40fc820b007219ba013c1c90095004601e800d0022009c01f401181fa00f420580f70022091407586170b2900fe20580fb007e109c3ed403f81fa0414078403d801a003a01ac1c7026100c600082e4805f16742d188cc805b07240e387fc805700fc0158902802b330c1328456801b00d4001800d01c2046c3e0807d05a209b40168015005e00c406780b08063071c04f402f817e0c6c3938774802b00540588d811b0900360168035006200340048041072a000c2c6802f053210b432e803c801b00d40188003005a00242958037001a0114020c0090a560e54298858d002a031405880650342199c2da8309053210641f98319008100f60e381c90079011618d87270b2100c62c68035000600b40048031017e0e540178299085a19743ba403186f600d2016c0350d7a1da40168769034a05541f18030807b210401e883e806b01143378045006a01240e480470097071c4234047884e00040e481c7008e2132024c045006a00040e38056808b058c01a8001009201140e1804a808b109c02240498092) (q (ReplayFast.packedGroup 4 0xc02c40098aaa154c6be400188620002003c0030031001621c8000800710ac000c0390012109c01e804b0d8218fc3198001001600140518003001a19ac009801f000e11cc00a899c800f00540264001800e014c0018011198e1b0c00080050232016a003c0030022331c35f8c510296003400780070bdd00460048011035e014a008c0050016283c051846d0041001e15a8d29000d002601e8009001a012c360831b00160014051866b08e2187c00e82b11339002e00580290635002e00084a3001200f402586c1000a0094238805a800300042518009000a21bc000888d08e235c40234001807a0014005800d10f20014450859f00961b0431f86330d8600044468673023211cc02988930126229400a886f049a04d2005c899000b003400581c9002201240028047002e232402a88c6802f0044023800b03920124002866b003200f4000804b0d7e005c319869d003600ec6618933121a0ffc674401b808e00f4000804b0d7e002c00881c9002e0124002869d07be00d40198ce9004d005e024800511be230c46d804d0cd615b401b4011802200f400080470c661a740e4801b00460c840298d3501d600b46618016805b011c34e803d0002004400581c90036008c0298049000a19ac017805111fe231c47d803f11f1008e005803d0096) (ReplayFast.packedGroup 0 0x600040028007005603cc00483d88007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20585 : (runProg 6 (evenMask 217) (s20585,get4 s20585 0) p20585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h64 h78 h84 h90 h107 h108 h118 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u82 := (R u18 Z864 18)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s20585 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4763 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1073 u86 86) u117 117),(R (R Z5732 u102 102) u114 114),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R (R Z2157 u44 44) u58 58),Z7668,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,Z3424⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5127 u84 84) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1389,(R Z6738 u28 28),Z1389,Z1389⟩,(R u107 Z2428 107),Z3733⟩,⟨⟨Z493,(R Z5269 u86 86),Z493,Z493⟩,⟨(R (R Z1654 u94 94) u128 128),Z6848,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2674,Z3998⟩,⟨⟨(R u71 Z748 71),(R Z5566 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z7153,Z1871,Z1871⟩,(R u121 Z3055 121),Z4402⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1158 71),Z5767,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2228 107),(R Z7747 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3506⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1464,Z6759,Z1464,Z1464⟩,Z2451,Z3782⟩,⟨⟨Z557,(R Z5297 u86 86),Z557,Z557⟩,⟨Z1712,Z6869,Z1712,Z1712⟩,Z2836,(R Z4142 u84 84)⟩,⟨⟨(R u78 Z798 78),Z5609,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1948 u54 54),(R Z7252 u28 28),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u62 (R u57 Z3130 57) 62),Z4488⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5059 u84 84) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1228 120),(R Z5826 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2282 108),Z7815,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3593⟩,⟨⟨(R u7 Z343 7),(R Z5221 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1564,Z6788,Z1564,Z1564⟩,(R u57 Z2515 57),Z3859⟩,⟨⟨Z625,Z5446,Z625,Z625⟩,⟨(R (R Z1764 u102 102) u114 114),Z7045,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R u120 Z2914 120),(R Z4208 u86 86)⟩,⟨⟨(R u26 (R u18 Z873 18) 26),(R (R Z5659 u102 102) u117 117),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨(R u71 Z2016 71),Z7437,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3261 u125 125) u128 128),Z4564⟩⟩,⟨⟨⟨Z161,(R Z5095 u84 84),Z161,Z161⟩,⟨(R Z1363 u28 28),Z6003,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2344 u110 110) u125 125),Z3663⟩,⟨⟨(R u1 Z398 1),(R (R Z5247 u86 86) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1600,Z6824,Z1600,Z1600⟩,Z2651,Z3881⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z5494 u114 114),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1825,Z7106,Z1825,Z1825⟩,(R u121 Z2957 121),Z4322⟩,⟨⟨(R u18 Z971 18),(R (R Z5694 u114 114) u117 117),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u120 Z2075 120),(R Z7588 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3353,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4772 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u18 Z1082 18),(R (R Z5738 u102 102) u114 114),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u108 Z2164 108),Z7707,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3430⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5137 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1393,Z6743,Z1393,Z1393⟩,(R u107 Z2432 107),Z3739⟩,⟨⟨(R Z515 u43 43),(R (R Z5273 u86 86) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6853,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2682,Z4018⟩,⟨⟨Z776,(R Z5577 u117 117),Z776,Z776⟩,⟨Z1894,Z7165,Z1894,Z1894⟩,(R u121 Z3059 121),Z4422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),(R (R Z5775 u114 114) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7753 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3525⟩,⟨⟨(R u71 Z331 71),(R Z5186 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1487,Z6767,Z1487,Z1487⟩,Z2469,Z3806⟩,⟨⟨(R u108 Z582 108),(R (R Z5302 u86 86) u114 114),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1723,Z6877,Z1723,Z1723⟩,(R Z2850 u56 56),(R (R Z4166 u84 84) u114 114)⟩,⟨⟨Z803,Z5616,Z803,Z803⟩,⟨(R u7 Z1984 7),Z7265,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3211,Z4508⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5063 u84 84) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5838 u114 114),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u108 Z2294 108),Z7826,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3615⟩,⟨⟨(R u71 Z363 71),(R Z5225 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1581,(R Z6808 u28 28),Z1581,Z1581⟩,(R u121 Z2547 121),Z3863⟩,⟨⟨(R u78 Z632 78),(R Z5454 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1790 u43 43),(R Z7072 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u120 Z2923 120),(R (R Z4232 u86 86) u114 114)⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R Z5666 u114 114),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u71 Z2023 71),(R Z7450 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319,Z4582⟩⟩,⟨⟨⟨Z180,(R Z5102 u84 84),Z180,Z180⟩,⟨Z1368,Z6715,Z1368,Z1368⟩,(R u62 Z2351 62),Z3671⟩,⟨⟨(R u65 Z418 65),(R (R Z5252 u86 86) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1604,Z6831,Z1604,Z1604⟩,Z2658,Z3895⟩,⟨⟨(R u7 Z716 7),(R Z5505 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,(R Z7128 u28 28),Z1834,Z1834⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4340⟩,⟨⟨Z980,(R Z5709 u102 102),Z980,Z980⟩,⟨(R u57 Z2089 57),Z7605,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375,(R Z4676 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4778 u86 86) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1135 7),(R (R Z5748 u102 102) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7733 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3446⟩,⟨⟨(R u71 Z318 71),(R (R Z5147 u84 84) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1439,Z6748,Z1439,Z1439⟩,Z2437,Z3757⟩,⟨⟨(R u107 Z529 107),(R (R Z5286 u86 86) u114 114),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u1 Z1672 1),Z6860,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2716 u84 84) u114 114),Z4042⟩,⟨⟨(R u78 Z785 78),(R Z5592 u114 114),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z7192 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4466⟩⟩,⟨⟨⟨Z35,(R Z4877 u114 114),Z35,Z35⟩,⟨(R u71 Z1175 71),(R Z5784 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7769,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3563⟩,⟨⟨(R u7 Z335 7),(R (R Z5211 u86 86) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6772,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2480 u44 44) u64 64),Z3825⟩,⟨⟨Z589,(R (R Z5308 u86 86) u117 117),Z589,Z589⟩,⟨Z1729,Z6980,Z1729,Z1729⟩,(R u120 Z2859 120),(R Z4172 u84 84)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R (R Z5639 u114 114) u117 117),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u7 Z1993 7),Z7276,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3234 u64 64),(R Z4522 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5068 u84 84) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5853 u114 114) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2302,Z3632⟩,⟨⟨(R u71 Z367 71),(R (R Z5236 u86 86) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1586,Z6813,Z1586,Z1586⟩,Z2613,Z3873⟩,⟨⟨(R u78 Z679 78),(R (R Z5460 u102 102) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u107 Z1805 107),Z7080,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2941 57),(R (R Z4239 u86 86) u117 117)⟩,⟨⟨Z926,Z5671,Z926,Z926⟩,⟨Z2035,Z7463,Z2035,Z2035⟩,Z3326,Z4630⟩⟩,⟨⟨⟨Z194,(R Z5110 u84 84),Z194,Z194⟩,⟨Z1374,Z6723,Z1374,Z1374⟩,(R u62 Z2362 62),Z3696⟩,⟨⟨Z455,(R (R Z5258 u86 86) u102 102),Z455,Z455⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6839 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2662,(R Z3931 u102 102)⟩,⟨⟨(R u7 Z723 7),Z5524,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1846 108),(R Z7136 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z3022 57),Z4362⟩,⟨⟨(R Z995 u28 28),(R (R Z5713 u102 102) u117 117),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u121 Z2115 121),Z7616,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3385,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4807 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R Z5762 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7741 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3498⟩,⟨⟨(R u71 Z322 71),(R (R Z5172 u84 84) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6755,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2441,Z3762⟩,⟨⟨Z546,(R (R Z5292 u86 86) u114 114),Z546,Z546⟩,⟨(R u65 Z1698 65),Z6864,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2740 u54 54),(R Z4130 u84 84)⟩,⟨⟨Z794,(R Z5600 u102 102),Z794,Z794⟩,⟨Z1935,Z7220,Z1935,Z1935⟩,(R u108 Z3117 108),Z4476⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4892 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,(R Z5819 u117 117),Z1194,Z1194⟩,⟨(R u108 (R u107 Z2278 107) 108),Z7801,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3572⟩,⟨⟨(R u7 Z339 7),(R (R Z5216 u86 86) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1557,Z6780,Z1557,Z1557⟩,(R (R Z2504 u110 110) u128 128),Z3837⟩,⟨⟨Z599,Z5435,Z599,Z599⟩,⟨(R Z1760 u102 102),Z7009,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u120 (R u118 Z2907 118) 120),(R Z4194 u86 86)⟩,⟨⟨(R u65 Z853 65),(R Z5655 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),(R Z7413 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3257,(R Z4546 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5088 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1341,(R (R Z5859 u114 114) u117 117),Z1341,Z1341⟩,Z2319,Z3647⟩,⟨⟨(R u1 Z389 1),(R Z5242 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1594,Z6820,Z1594,Z1594⟩,Z2632,Z3877⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5469 u117 117),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1819,Z7099,Z1819,Z1819⟩,(R u57 Z2947 57),(R Z4248 u86 86)⟩,⟨⟨Z958,Z5686,Z958,Z958⟩,⟨(R Z2054 u56 56),Z7472,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3339,(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5121 u84 84) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1381,Z6731,Z1381,Z1381⟩,Z2404,Z3710⟩,⟨⟨(R u78 Z477 78),(R (R Z5263 u86 86) u102 102),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1637,(R Z6843 u28 28),Z1637,Z1637⟩,Z2666,(R Z3978 u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5545 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1859 108),Z7145,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z3045 121),Z4382⟩,⟨⟨Z1044,(R (R Z5726 u102 102) u114 114),Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z7654,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413,Z4730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4764 u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1074 u86 86) u117 117),(R (R Z5734 u102 102) u117 117),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z7689 u28 28),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3425⟩,⟨⟨Z247,(R Z5128 u84 84),Z247,Z247⟩,⟨Z1390,Z6739,Z1390,Z1390⟩,Z2429,Z3735⟩,⟨⟨Z496,(R Z5270 u86 86),Z496,Z496⟩,⟨(R (R Z1655 u94 94) u128 128),Z6849,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2675,Z4002⟩,⟨⟨(R u71 Z751 71),(R Z5572 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1874,Z7155,Z1874,Z1874⟩,(R u121 (R u107 Z3056 107) 121),Z4414⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1161 71),(R Z5768 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2233 107),(R Z7749 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3512⟩,⟨⟨(R u71 Z328 71),(R (R Z5181 u84 84) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1469 u30 30),Z6761,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2454,Z3801⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5298 u86 86) u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1713,Z6871,Z1713,Z1713⟩,Z2839,(R Z4144 u84 84)⟩,⟨⟨(R u78 Z799 78),Z5610,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1949 u54 54),Z7258,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5060 u84 84) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5827 u114 114),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u108 Z2284 108),Z7818,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3594⟩,⟨⟨(R u7 Z344 7),(R Z5222 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1566,Z6790,Z1566,Z1566⟩,(R u57 Z2516 57),Z3860⟩,⟨⟨(R u78 Z628 78),Z5447,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1771,Z7046,Z1771,Z1771⟩,(R u120 (R u118 Z2916 118) 120),(R Z4214 u86 86)⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R Z5661 u102 102),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u71 Z2018 71),(R Z7444 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3263 u125 125),(R Z4565 u114 114)⟩⟩,⟨⟨⟨Z162,(R (R Z5096 u84 84) u114 114),Z162,Z162⟩,⟨(R Z1364 u28 28),Z6011,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2345 u110 110) u125 125),Z3665⟩,⟨⟨(R u1 Z401 1),(R Z5248 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1601,Z6826,Z1601,Z1601⟩,Z2652,Z3882⟩,⟨⟨(R u7 Z710 7),(R (R Z5495 u114 114) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1828,Z7120,Z1828,Z1828⟩,(R u121 Z2961 121),Z4330⟩,⟨⟨(R u18 Z973 18),(R Z5696 u114 114),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u120 Z2076 120),(R Z7589 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3355,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4773 u86 86) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u18 Z1088 18),(R (R (R Z5739 u102 102) u114 114) u117 117),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u108 Z2166 108),Z7709,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3434⟩,⟨⟨(R u7 Z310 7),(R (R Z5138 u84 84) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1426,Z6745,Z1426,Z1426⟩,(R u107 Z2433 107),Z3752⟩,⟨⟨(R Z518 u43 43),(R Z5275 u86 86),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1663 1),Z6856,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2686,Z4022⟩,⟨⟨Z777,(R Z5583 u117 117),Z777,Z777⟩,⟨Z1897,Z7166,Z1897,Z1897⟩,(R u121 (R u107 Z3060 107) 121),(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4848,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),(R Z5777 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7760 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3528⟩,⟨⟨(R u71 Z332 71),(R (R Z5189 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6768,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2475 u44 44) u64 64),Z3820⟩,⟨⟨(R u108 Z585 108),(R (R Z5303 u86 86) u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1724,Z6881,Z1724,Z1724⟩,(R u120 Z2856 120),(R (R Z4168 u84 84) u114 114)⟩,⟨⟨Z804,(R Z5626 u114 114),Z804,Z804⟩,⟨(R u7 Z1986 7),Z7267,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3231,Z4510⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5065 u84 84) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R (R Z5839 u114 114) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2295,Z3616⟩,⟨⟨(R u71 Z364 71),(R (R Z5231 u86 86) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1583,Z6809,Z1583,Z1583⟩,(R u121 Z2548 121),Z3864⟩,⟨⟨(R u78 Z635 78),(R Z5456 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1791 u43 43),Z7074,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R u120 Z2929 120) u128 128),(R Z4235 u86 86)⟩,⟨⟨(R u26 (R u18 Z884 18) 26),Z5667,(R u26 (R u18 Z884 18) 26),(R u26 (R u18 Z884 18) 26)⟩,⟨Z2024,(R Z7451 u28 28),Z2024,Z2024⟩,Z3322,Z4586⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5103 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1369,Z6719,Z1369,Z1369⟩,(R u62 Z2354 62),Z3672⟩,⟨⟨Z440,(R (R Z5254 u86 86) u117 117),Z440,Z440⟩,⟨Z1605,Z6832,Z1605,Z1605⟩,Z2659,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5515 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1837,(R Z7130 u28 28),Z1837,Z1837⟩,Z3018,Z4344⟩,⟨⟨(R u18 Z982 18),(R Z5710 u102 102),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u57 Z2102 57),Z7607,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3378,(R Z4686 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4780 u86 86) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1139 7),(R (R Z5749 u102 102) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7734 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3469⟩,⟨⟨(R u71 Z319 71),(R (R Z5151 u84 84) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6749,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u107 Z2438 107),Z3758⟩,⟨⟨(R u107 Z535 107),(R (R Z5288 u86 86) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1674 1),Z6861,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2731,Z4046⟩,⟨⟨(R u78 Z787 78),Z5593,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1923 u117 117),Z7195,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4879 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1177,(R Z5785 u117 117),Z1177,Z1177⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7777,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3564⟩,⟨⟨(R u7 Z336 7),(R Z5212 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1499 u125 125),Z6773,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u108 Z2485 108),Z3830⟩,⟨⟨(R u108 Z590 108),(R (R Z5309 u86 86) u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1732,Z6990,Z1732,Z1732⟩,(R u120 Z2860 120),(R Z4182 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5641 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R Z7355 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3235 u64 64),(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5069 u84 84) u86 86) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5855 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2310,Z3642⟩,⟨⟨(R u71 Z368 71),(R Z5237 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1588,Z6815,Z1588,Z1588⟩,Z2620,Z3874⟩,⟨⟨(R u78 Z680 78),Z5466,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u107 Z1808 107),Z7096,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2943 57),(R Z4245 u86 86)⟩,⟨⟨Z938,(R Z5681 u114 114),Z938,Z938⟩,⟨Z2041,Z7465,Z2041,Z2041⟩,Z3328,Z4642⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5111 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,Z6724,Z1375,Z1375⟩,(R u62 Z2365 62),Z3703⟩,⟨⟨(R u26 Z456 26),(R (R Z5260 u86 86) u102 102),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6840 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2663,Z3947⟩,⟨⟨(R u7 Z725 7),(R Z5526 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 Z1849 108),Z7138,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z3029 57),Z4366⟩,⟨⟨Z1023,(R Z5715 u102 102),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7625,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3386,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4820 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1146 7),Z5763,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7743 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3500⟩,⟨⟨(R u71 Z324 71),(R Z5173 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6756,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2443,Z3763⟩,⟨⟨Z547,(R Z5293 u86 86),Z547,Z547⟩,⟨(R u65 Z1703 65),Z6866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2741 u54 54),(R Z4136 u84 84)⟩,⟨⟨(R u78 Z795 78),(R Z5601 u102 102),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1937,Z7241,Z1937,Z1937⟩,(R (R Z3119 u122 122) u128 128),Z4482⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4893 u114 114),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1203,Z5822,Z1203,Z1203⟩,⟨(R u108 Z2279 108),Z7802,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3579⟩,⟨⟨(R u7 Z340 7),(R Z5217 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1558,(R Z6783 u28 28),Z1558,Z1558⟩,Z2507,Z3840⟩,⟨⟨(R Z620 u14 14),(R Z5437 u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1761 u102 102) u114 114),Z7011,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R u120 (R u118 Z2908 118) 120),(R Z4196 u86 86)⟩,⟨⟨(R u65 Z856 65),(R Z5656 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),Z7415,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3258 u125 125) u128 128),(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5089 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1355,(R Z5862 u114 114),Z1355,Z1355⟩,Z2320,Z3649⟩,⟨⟨(R u1 Z392 1),(R (R Z5243 u86 86) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1595,Z6821,Z1595,Z1595⟩,Z2633,Z3878⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z5482 u114 114),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1821,Z7100,Z1821,Z1821⟩,(R (R u57 Z2948 57) u58 58),(R Z4250 u86 86)⟩,⟨⟨Z961,(R Z5687 u114 114),Z961,Z961⟩,⟨(R u120 Z2062 120),(R Z7578 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3341,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5122 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1384,Z6733,Z1384,Z1384⟩,Z2405,Z3712⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5264 u86 86) u102 102) u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1638,(R Z6845 u28 28),Z1638,Z1638⟩,Z2668,(R Z3982 u86 86)⟩,⟨⟨(R u71 Z740 71),Z5559,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u108 Z1861 108),Z7147,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u121 Z3046 121),Z4390⟩,⟨⟨Z1046,(R (R Z5728 u102 102) u117 117),Z1046,Z1046⟩,⟨Z2136,Z7655,Z2136,Z2136⟩,Z3415,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4767 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z1077 18),(R Z5736 u102 102),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R Z2161 u58 58),(R Z7692 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3427⟩,⟨⟨(R Z268 u14 14),(R (R Z5132 u84 84) u114 114),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1391,Z6740,Z1391,Z1391⟩,Z2430,Z3737⟩,⟨⟨Z499,(R (R Z5271 u86 86) u114 114),Z499,Z499⟩,⟨(R (R Z1656 u94 94) u128 128),Z6850,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2680,(R Z4006 u102 102)⟩,⟨⟨Z758,(R (R Z5573 u114 114) u117 117),Z758,Z758⟩,⟨Z1879,Z7156,Z1879,Z1879⟩,(R u121 Z3057 121),Z4416⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4843 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1163 71),Z5772,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2241 107),(R Z7751 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3519⟩,⟨⟨(R u71 Z329 71),(R (R Z5182 u84 84) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1470 u30 30),Z6762,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2458,Z3803⟩,⟨⟨Z573,(R (R (R Z5299 u86 86) u114 114) u117 117),Z573,Z573⟩,⟨Z1714,Z6875,Z1714,Z1714⟩,Z2840,(R Z4150 u84 84)⟩,⟨⟨(R u78 Z800 78),(R Z5611 u114 114),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1977,Z7262,Z1977,Z1977⟩,(R u62 Z3182 62),Z4494⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5061 u84 84) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R Z5833 u117 117),Z1235,Z1235⟩,⟨(R u108 Z2285 108),Z7824,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3610⟩,⟨⟨(R u71 Z361 71),(R Z5223 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1577,Z6791,Z1577,Z1577⟩,(R u57 Z2518 57),Z3861⟩,⟨⟨(R u78 Z629 78),(R Z5448 u114 114),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1787 u43 43),Z7048,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u120 (R u118 Z2917 118) 120),(R Z4222 u86 86)⟩,⟨⟨(R u18 Z877 18),Z5664,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u71 Z2019 71),(R Z7445 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317,(R Z4566 u114 114)⟩⟩,⟨⟨⟨Z163,(R (R Z5098 u84 84) u117 117),Z163,Z163⟩,⟨(R Z1365 u28 28),Z6611,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2346 u110 110) u125 125),Z3666⟩,⟨⟨(R u1 Z402 1),(R Z5250 u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1602,(R Z6829 u28 28),Z1602,Z1602⟩,Z2655,Z3883⟩,⟨⟨(R u7 Z713 7),(R Z5497 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1830,Z7121,Z1830,Z1830⟩,(R u121 Z2962 121),Z4332⟩,⟨⟨(R u18 Z974 18),(R Z5697 u114 114),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2078 u102 102),(R Z7590 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3357,(R Z4674 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4776 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5741 u102 102) u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2177 108),Z7713,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3443⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1427,Z6746,Z1427,Z1427⟩,(R u107 Z2434 107),Z3754⟩,⟨⟨(R Z519 u43 43),(R Z5276 u86 86),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1668 1),Z6857,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u120 Z2697 120),(R Z4026 u114 114)⟩,⟨⟨(R Z779 u14 14),(R Z5587 u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1920 u102 102) u117 117),Z7179,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3071,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4851 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1171 71),(R Z5778 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7761 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3545⟩,⟨⟨(R u71 Z333 71),(R Z5209 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6770,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2477 u44 44) u64 64),Z3823⟩,⟨⟨Z586,(R Z5305 u86 86),Z586,Z586⟩,⟨Z1725,Z6893,Z1725,Z1725⟩,(R u120 Z2857 120),(R Z4169 u84 84)⟩,⟨⟨Z809,(R Z5628 u117 117),Z809,Z809⟩,⟨(R u7 Z1990 7),Z7270,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3232 u64 64),(R Z4514 u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z5066 u84 84) u86 86),Z88,Z88⟩,⟨(R u121 Z1274 121),(R Z5841 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2299,Z3619⟩,⟨⟨(R u71 Z365 71),(R Z5234 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1584,Z6810,Z1584,Z1584⟩,(R u18 Z2576 18),Z3866⟩,⟨⟨Z641,(R Z5457 u102 102),Z641,Z641⟩,⟨Z1797,Z7075,Z1797,Z1797⟩,(R u57 Z2939 57),(R Z4236 u86 86)⟩,⟨⟨Z917,(R Z5668 u117 117),Z917,Z917⟩,⟨Z2030,(R Z7452 u28 28),Z2030,Z2030⟩,Z3323,Z4624⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5108 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1372,(R Z6721 u28 28),Z1372,Z1372⟩,(R u62 Z2356 62),Z3675⟩,⟨⟨Z444,(R Z5256 u86 86),Z444,Z444⟩,⟨Z1606,Z6834,Z1606,Z1606⟩,Z2660,Z3915⟩,⟨⟨(R u7 Z720 7),(R Z5521 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1839 u44 44),(R Z7132 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z3019 57),(R Z4346 u114 114)⟩,⟨⟨(R u18 Z983 18),(R (R Z5711 u102 102) u114 114),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R Z2105 u43 43),Z7609,(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3382,(R Z4688 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4782 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R Z5752 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7736 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3471⟩,⟨⟨(R u71 Z320 71),(R Z5156 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6752,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u107 Z2439 107),Z3759⟩,⟨⟨(R u107 Z538 107),(R Z5290 u86 86),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1675 1),Z6862,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2735,(R (R Z4122 u84 84) u86 86)⟩,⟨⟨(R u78 Z788 78),(R Z5594 u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1928,(R Z7217 u28 28),Z1928,Z1928⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4472 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4889 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z5788,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7797,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3566⟩,⟨⟨(R u7 Z337 7),(R Z5214 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,Z6774,Z1553,Z1553⟩,(R u108 Z2487 108),Z3833⟩,⟨⟨(R u108 Z591 108),(R Z5312 u86 86),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1735,(R Z6993 u28 28),Z1735,Z1735⟩,(R Z2877 u117 117),(R Z4184 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5642 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z7367,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3255,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5071 u84 84) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5856 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2316,Z3644⟩,⟨⟨(R u71 Z369 71),(R Z5239 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1589,Z6816,Z1589,Z1589⟩,Z2623,Z3875⟩,⟨⟨(R u78 Z683 78),(R Z5467 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1814,(R Z7097 u28 28),Z1814,Z1814⟩,(R u57 Z2944 57),(R Z4246 u86 86)⟩,⟨⟨Z940,(R Z5683 u117 117),Z940,Z940⟩,⟨Z2045,Z7466,Z2045,Z2045⟩,Z3333,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5114 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1378,Z6726,Z1378,Z1378⟩,Z2401,Z3707⟩,⟨⟨(R Z462 u14 14),(R (R Z5261 u86 86) u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6841 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2664,Z3955⟩,⟨⟨(R u71 Z733 71),(R Z5528 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1854,Z7140,Z1854,Z1854⟩,(R u57 Z3031 57),Z4374⟩,⟨⟨Z1032,(R Z5716 u102 102),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7641,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3388,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1148 7),(R Z5764 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7745 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3503⟩,⟨⟨(R u71 Z325 71),(R Z5177 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1447,Z6757,Z1447,Z1447⟩,(R u107 Z2444 107),Z3776⟩,⟨⟨Z548,(R (R Z5294 u86 86) u117 117),Z548,Z548⟩,⟨(R u65 Z1704 65),Z6867,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2744 u54 54),(R Z4138 u84 84)⟩,⟨⟨(R u78 Z796 78),(R (R Z5602 u102 102) u114 114),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1939,(R Z7249 u28 28),Z1939,Z1939⟩,(R u62 (R u57 Z3125 57) 62),Z4484⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4900 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1205 u56 56),(R Z5823 u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2280 108),Z7809,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3589⟩,⟨⟨(R u7 Z341 7),(R (R Z5218 u86 86) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1559,Z6785,Z1559,Z1559⟩,(R u57 Z2509 57),Z3854⟩,⟨⟨(R Z621 u14 14),(R Z5443 u102 102),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1762 u114 114),Z7017,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u120 Z2910 120),(R Z4200 u86 86)⟩,⟨⟨(R Z859 u82 82),(R (R Z5657 u102 102) u114 114),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u71 Z2012 71),Z7416,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3259 u125 125) u128 128),Z4558⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5090 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,(R Z5871 u117 117),Z1358,Z1358⟩,Z2336,Z3651⟩,⟨⟨(R u1 Z395 1),(R Z5245 u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1597,Z6822,Z1597,Z1597⟩,Z2640,Z3879⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z5488 u114 114),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1822,Z7102,Z1822,Z1822⟩,(R u121 Z2955 121),Z4316⟩,⟨⟨(R Z964 u84 84),Z5692,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 Z2064 120),Z7583,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3351,(R Z4652 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5123 u84 84) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1386,Z6735,Z1386,Z1386⟩,(R Z2423 u43 43),Z3713⟩,⟨⟨(R u78 Z484 78),(R (R Z5266 u86 86) u102 102),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1640,(R Z6846 u28 28),Z1640,Z1640⟩,Z2669,Z3990⟩,⟨⟨(R u71 Z745 71),(R Z5560 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1862 108),Z7149,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 (R u107 Z3047 107) 121),Z4392⟩,⟨⟨(R Z1070 u86 86),(R Z5730 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2141,Z7659,Z2141,Z2141⟩,Z3417,(R (R Z4751 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4769 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,(R Z5737 u102 102),Z1079,Z1079⟩,⟨(R (R Z2162 u44 44) u58 58),Z7705,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3428⟩,⟨⟨(R Z269 u14 14),(R Z5133 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1392,Z6741,Z1392,Z1392⟩,Z2431,Z3738⟩,⟨⟨Z514,(R Z5272 u86 86),Z514,Z514⟩,⟨(R Z1657 u128 128),Z6851,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2681,Z4010⟩,⟨⟨Z768,(R Z5576 u114 114),Z768,Z768⟩,⟨Z1893,Z7164,Z1893,Z1893⟩,(R u121 (R u107 Z3058 107) 121),Z4418⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4844,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1165 71),Z5773,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7752 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3524⟩,⟨⟨(R u71 Z330 71),(R (R Z5183 u84 84) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1472 u30 30),Z6766,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2463,Z3805⟩,⟨⟨Z577,(R (R Z5301 u86 86) u114 114),Z577,Z577⟩,⟨Z1720,Z6876,Z1720,Z1720⟩,(R Z2848 u56 56),(R Z4162 u84 84)⟩,⟨⟨Z801,Z5612,Z801,Z801⟩,⟨(R u7 Z1981 7),Z7264,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),Z4506⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5062 u84 84) u86 86) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5834 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 Z2288 108),Z7825,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3613⟩,⟨⟨(R u71 Z362 71),(R (R Z5224 u86 86) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1580,Z6807,Z1580,Z1580⟩,(R u57 Z2522 57),Z3862⟩,⟨⟨(R u78 Z631 78),Z5453,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1788,Z7069,Z1788,Z1788⟩,(R u120 (R u118 Z2920 118) 120),(R Z4227 u86 86)⟩,⟨⟨(R u26 (R u18 Z879 18) 26),Z5665,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R u71 Z2022 71),(R Z7446 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318,Z4570⟩⟩,⟨⟨⟨Z164,(R Z5101 u84 84),Z164,Z164⟩,⟨Z1367,Z6714,Z1367,Z1367⟩,(R Z2347 u125 125),Z3668⟩,⟨⟨(R u65 Z415 65),(R Z5251 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1603,Z6830,Z1603,Z1603⟩,Z2657,Z3885⟩,⟨⟨(R u7 Z714 7),(R Z5498 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,Z7123,Z1831,Z1831⟩,(R u121 Z2963 121),Z4338⟩,⟨⟨Z976,(R Z5704 u117 117),Z976,Z976⟩,⟨Z2083,(R Z7592 u28 28),Z2083,Z2083⟩,Z3373,(R Z4675 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4777 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),(R (R Z5742 u102 102) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7716,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3445⟩,⟨⟨(R u7 Z317 7),(R (R Z5143 u84 84) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1430,Z6747,Z1430,Z1430⟩,Z2435,Z3756⟩,⟨⟨(R u107 Z523 107),(R Z5285 u86 86),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1669 1),Z6858,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u120 Z2698 120),Z4030⟩,⟨⟨(R Z780 u14 14),Z5588,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1921 u102 102) u117 117),Z7185,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4464⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4853 u102 102) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1172 71),Z5781,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7762 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3546⟩,⟨⟨Z334,(R Z5210 u86 86),Z334,Z334⟩,⟨(R (R Z1497 u94 94) u125 125),Z6771,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2479 u44 44) u64 64),Z3824⟩,⟨⟨(R u108 Z588 108),(R Z5306 u86 86),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1726,Z6939,Z1726,Z1726⟩,(R u120 Z2858 120),(R Z4171 u84 84)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5638 u114 114),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u7 Z1992 7),Z7273,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3233 u64 64),(R Z4516 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5067 u84 84) u86 86) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5842 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2300,Z3620⟩,⟨⟨(R u71 Z366 71),(R Z5235 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1585,Z6811,Z1585,Z1585⟩,(R (R Z2581 u54 54) u58 58),Z3868⟩,⟨⟨Z651,(R (R Z5458 u102 102) u114 114),Z651,Z651⟩,⟨(R u107 Z1799 107),Z7077,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u57 Z2940 57),(R (R Z4237 u86 86) u117 117)⟩,⟨⟨Z922,Z5670,Z922,Z922⟩,⟨Z2032,Z7461,Z2032,Z2032⟩,Z3325,(R Z4626 u114 114)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5109 u84 84) u114 114),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1373,Z6722,Z1373,Z1373⟩,(R u62 Z2360 62),Z3677⟩,⟨⟨(R u26 Z450 26),(R Z5257 u86 86),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1614,Z6837,Z1614,Z1614⟩,Z2661,Z3927⟩,⟨⟨(R u7 Z722 7),Z5522,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1844 u44 44),(R Z7134 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u57 Z3020 57),Z4350⟩,⟨⟨(R u18 Z986 18),(R Z5712 u102 102),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7613,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3384,(R Z4692 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4802 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),Z5761,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7739 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3472⟩,⟨⟨(R u71 Z321 71),(R (R Z5166 u84 84) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1443 u90 90),(R Z6754 u28 28),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u107 Z2440 107),Z3760⟩,⟨⟨Z540,(R Z5291 u86 86),Z540,Z540⟩,⟨(R u65 Z1692 65),Z6863,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2738,(R (R Z4124 u84 84) u86 86)⟩,⟨⟨Z790,(R Z5598 u102 102),Z790,Z790⟩,⟨Z1931,Z7218,Z1931,Z1931⟩,(R u108 Z3105 108),Z4474⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4890 u114 114) u117 117),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1193,(R Z5817 u114 114),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7798,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3570⟩,⟨⟨(R u7 Z338 7),(R Z5215 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1554,Z6776,Z1554,Z1554⟩,(R u108 Z2498 108),Z3835⟩,⟨⟨Z593,(R Z5425 u114 114),Z593,Z593⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z6994 u28 28),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R u120 (R u118 Z2905 118) 120),(R Z4188 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5653 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z7370,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3256,(R (R Z4530 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5072 u84 84) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5858 u114 114) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2318,Z3645⟩,⟨⟨Z386,(R (R Z5241 u86 86) u114 114),Z386,Z386⟩,⟨Z1592,(R Z6819 u28 28),Z1592,Z1592⟩,Z2629,Z3876⟩,⟨⟨(R u78 Z689 78),Z5468,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1818,Z7098,Z1818,Z1818⟩,(R u57 Z2945 57),(R Z4247 u86 86)⟩,⟨⟨Z943,Z5685,Z943,Z943⟩,⟨Z2048,Z7469,Z2048,Z2048⟩,Z3337,Z4646⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5115 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1379,Z6729,Z1379,Z1379⟩,Z2403,Z3708⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5262 u86 86) u102 102) u114 114),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6842 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2665,Z3971⟩,⟨⟨(R u71 Z736 71),(R (R Z5536 u102 102) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u108 Z1855 108),Z7143,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z3033 57),Z4376⟩,⟨⟨Z1038,(R Z5725 u102 102),Z1038,Z1038⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7644 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3390,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4838 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1149 7),Z5766,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7746 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3505⟩,⟨⟨(R u71 Z326 71),(R (R Z5178 u84 84) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,Z6758,Z1461,Z1461⟩,(R u107 Z2446 107),Z3780⟩,⟨⟨Z551,(R Z5296 u86 86),Z551,Z551⟩,⟨Z1706,Z6868,Z1706,Z1706⟩,Z2825,(R Z4140 u84 84)⟩,⟨⟨(R u78 Z797 78),(R Z5603 u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1945 u54 54),(R Z7250 u28 28),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u62 (R u57 Z3129 57) 62),Z4486⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5058 u84 84) u86 86),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u120 Z1217 120),(R (R Z5824 u114 114) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2281 108),Z7810,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3591⟩,⟨⟨(R u7 Z342 7),(R Z5220 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1560,Z6786,Z1560,Z1560⟩,(R u57 Z2512 57),Z3858⟩,⟨⟨(R Z623 u14 14),Z5444,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z7043 u28 28),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u120 Z2911 120),(R Z4206 u86 86)⟩,⟨⟨(R u26 (R u18 Z869 18) 26),(R Z5658 u102 102),(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨(R u71 Z2013 71),Z7436,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3260 u125 125) u128 128),Z4560⟩⟩,⟨⟨⟨Z158,(R (R Z5091 u84 84) u102 102),Z158,Z158⟩,⟨Z1361,Z5959,Z1361,Z1361⟩,(R (R Z2342 u110 110) u125 125),Z3656⟩,⟨⟨(R u1 Z396 1),(R Z5246 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1598,Z6823,Z1598,Z1598⟩,Z2649,Z3880⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z5490 u117 117),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1824,Z7104,Z1824,Z1824⟩,(R u121 Z2956 121),Z4321⟩,⟨⟨(R Z966 u84 84),(R Z5693 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 Z2073 120),Z7586,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3352,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5126 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1388,Z6737,Z1388,Z1388⟩,(R Z2427 u43 43),Z3715⟩,⟨⟨(R Z490 u90 90),(R (R Z5267 u86 86) u102 102),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1649,(R Z6847 u28 28),Z1649,Z1649⟩,Z2670,Z3994⟩,⟨⟨(R u71 Z746 71),(R Z5562 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1867,Z7150,Z1867,Z1867⟩,(R u121 Z3048 121),(R Z4400 u114 114)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),(R Z5731 u102 102),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2154,Z7660,Z2154,Z2154⟩,Z3422,(R (R Z4762 u84 84) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20585 ok20585)
