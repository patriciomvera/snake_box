import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s33230 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 2214846487) (lf 14228488236) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 5903624711100845686792) (lf 140200551866543) (lf 140200551866543)) (lf 140202699579599)) (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 11611185285) (lf 117659958689846) (lf 11611185285) (lf 11611185285)) (node (lf 14564335753) (lf 8781505945485701529622) (lf 14564335753) (lf 14564335753)) (lf 1071986469458690218)) (node (node (lf 7674638256168252833928) (lf 123159530528864) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709976289488486540) (lf 1736804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16040845519) (lf 8121147479)) (node (node (lf 18143619768329) (lf 83570937692184) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309031) (lf 123159530373216) (lf 4228309031) (lf 4228309031)) (lf 66526963769431) (lf 3293449))) (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 12819095703) (lf 116559776186412) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 7674728314962298044424) (lf 13624713411) (lf 13624713411)) (lf 123710025179297)) (node (node (lf 7526974222789667537028) (lf 10201653272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11208532105) (lf 116560447340598) (lf 11208532105) (lf 11208532105)) (node (lf 15772278987) (lf 7969849213937586257956) (lf 15772278987) (lf 15772278987)) (lf 15906726061)) (node (node (lf 83417800140907063963435012) (lf 954848893110288408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 15033368672) (lf 12819243183) (lf 12819243183)) (lf 5839151123) (lf 1007677)) (node (node (lf 88520954929289) (lf 8633913981795782049820) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 1008923971121053782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1008925627905638552) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (node (lf 123705863938201) (lf 102266661453876) (lf 123705863938201) (lf 123705863938201)) (node (lf 14295867589) (lf 7674512144379207122956) (lf 14295867589) (lf 14295867589)) (lf 1859683)) (node (node (lf 1302673) (lf 918834388602028086) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 12483067962) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082885) (lf 7969930293024530235454) (lf 114912724082885) (lf 114912724082885)) (lf 1144045712696787118)) (node (node (lf 117110136283269) (lf 112160387203096) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 963886882180743244) (lf 1466419) (lf 1466419)) (lf 9002984002601856041108) (lf 69826438225983)) (node (node (lf 102814874558611) (lf 918820093944234012) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 139646433362020) (lf 105015911276699) (lf 105015911276699)) (lf 1810637) (lf 3260711))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 15235063971) (lf 963886880570130484) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 7010438369321756573716) (lf 14027382981) (lf 14027382981)) (lf 13208400242012121219110)) (node (node (lf 2214731785) (lf 15033491552) (lf 2214731785) (lf 2214731785)) (node (lf 33538124898341) (lf 1144016568390025274) (lf 33538124898341) (lf 33538124898341)) (lf 7449747535) (lf 2007219)) (node (node (lf 84023517546408279781031942) (lf 116558433927192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074917) (lf 1144026463994675276) (lf 4094074917) (lf 4094074917)) (lf 122610110881943) (lf 1153061708313116862)) (node (node (lf 88521223397525) (lf 1144000075715608604) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107357) (lf 855771898385514528) (lf 12685107357) (lf 12685107357)) (lf 105785658228184424395685918) (lf 3178809)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 4228112411) (lf 11543560236) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 7010438362724686807048) (lf 860289795624386718) (lf 860289795624386718)) (lf 53332690051161)) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7010483408616565243930) (lf 1663051) (lf 1663051)) (lf 1941613)) (node (node (lf 1812127763) (lf 14228217976) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 1736824) (lf 3288719403) (lf 3288719403)) (lf 12396716465226540220432) (lf 8523800631)) (node (node (lf 48929945346057) (lf 774704904660156444) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 14228062308) (lf 105015642841255) (lf 105015642841255)) (lf 1549291054346977304) (lf 3211535))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 53328528793629) (lf 1008900882584829996) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 7969930263337716285448) (lf 14161600707) (lf 14161600707)) (lf 123709890961569)) (node (node (lf 253969) (lf 10470088732) (lf 253969) (lf 253969)) (node (lf 11879620745) (lf 9371909859828724056118) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 8781505954281794551846) (lf 44535388921925) (lf 44535388921925)) (lf 62129856929895)) (node (node (lf 99516339626131) (lf 774702706844860440) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 917604) (lf 16040452267) (lf 16040452267)) (lf 14295916691) (lf 14020074998952721350716)) (node (node (lf 119307817394325) (lf 14228357148) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120606745) (lf 117655261184086) (lf 8120606745) (lf 8120606745)) (lf 14966939803) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 112162266251316) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 954875284410613892) (lf 7231799293808627335180) (lf 954875284410613892) (lf 954875284410613892)) (lf 15772442819)) (node (node (lf 1433739) (lf 1144014369970962486) (lf 1433739) (lf 1433739)) (node (lf 102816082649251) (lf 12483231802) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871693) (lf 8781623061066245931070) (lf 130305886871693) (lf 130305886871693)) (lf 1657386792662171728)) (node (node (lf 7822230218758660702340) (lf 10201366552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 1053958874728317004) (lf 12282405043) (lf 12282405043)) (lf 52232775721043) (lf 14093884496544365527102)) (node (node (lf 12550660251) (lf 116558702362652) (lf 12550660251) (lf 12550660251)) (node (lf 855787295844155546) (lf 128650914431082) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101304989) (lf 3195179))) (node (node (node (lf 1188959098322862084) (lf 3482023) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12013887651) (lf 116560313057332) (lf 12013887651) (lf 12013887651)) (node (lf 1712327) (lf 7969849205141493235732) (lf 1712327) (lf 1712327)) (lf 61030076604459)) (node (node (lf 5436088337) (lf 1138790) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238057828838834188) (lf 1144016568390189114) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 6375989319) (lf 1859795)) (node (node (lf 100615985504407) (lf 963853889852588056) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996995749) (lf 1144026463994773580) (lf 103915996995749) (lf 103915996995749)) (lf 118211661586583) (lf 3162371)) (node (node (lf 88521223348365) (lf 85769960947740) (lf 88521223348365) (lf 88521223348365)) (node (lf 851282596235411612) (lf 936839990213214246) (lf 851282596235411612) (lf 851282596235411612)) (lf 17114603743) (lf 3359035)))) (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 6375858207) (lf 139649520484396) (lf 6375858207) (lf 6375858207)) (node (lf 1144019320927797406) (lf 6051252706886319079432) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 53332555800657)) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 10847144912192639614982) (lf 954875283403014198) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328513094792527882) (lf 7010510433512864399392) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7315742765)) (node (node (lf 14161191059) (lf 123154631426144) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 14362132566) (lf 3154468903) (lf 3154468903)) (lf 15101206735) (lf 16577650871)) (node (node (lf 5972893717) (lf 7527082315773431414812) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322663) (lf 14228062310) (lf 135802505322663) (lf 135802505322663)) (lf 119311441764505) (lf 3326223))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53328528744465) (lf 94566053871660) (lf 53328528744465) (lf 53328528744465)) (node (lf 8338874188302428700867) (lf 6051198665889813790732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 141302345441441)) (node (node (lf 385035) (lf 12080701492) (lf 385035) (lf 385035)) (node (lf 96768164659336) (lf 100063612010550) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 7969849220534656024624) (lf 42336231399437) (lf 42336231399437)) (lf 69826438324303)) (node (node (lf 99516339658901) (lf 819738701776470040) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 983142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1728707) (lf 2105533)) (node (node (lf 972865490711134344) (lf 10469818396) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 33539064422427) (lf 123153356193888) (lf 33539064422427) (lf 33539064422427)) (lf 120960373571738) (lf 3178785))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1008894837687255184) (lf 12080414772) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12027736546106338197510) (lf 7010483400919983849484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13134604257418382426180)) (node (node (lf 1695879) (lf 13690830855) (lf 1695879) (lf 1695879)) (node (lf 6862972516324592599178) (lf 918836586081779770) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8707800064226900869260) (lf 1007735)) (node (node (lf 30238650343447) (lf 10201530392) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550856883) (lf 963882477289128012) (lf 12550856883) (lf 12550856883)) (lf 48934106488855) (lf 141304358756543)) (node (node (lf 18143888236565) (lf 1144030864054665244) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124085) (lf 1103463281961631756) (lf 4094124085) (lf 4094124085)) (lf 1826911) (lf 3178801))) (node (node (node (lf 10268844169) (lf 3252619) (lf 10268844169) (lf 10268844169)) (node (lf 55528894275619) (lf 9371954894725486215220) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630345) (lf 7010456384819777716246) (lf 1630345) (lf 1630345)) (lf 131407546245347)) (node (node (lf 11879456909) (lf 1138800) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 13691027532) (lf 97318390292621) (lf 97318390292621)) (lf 14027448519) (lf 991349)) (node (node (lf 118209782145171) (lf 1008889886126374936) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098981675319574692) (lf 117661972086870) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 135804116066455) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 100067101294636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732412989545260630046) (lf 1071961172771455038) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123710025162911) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 14966595743) (lf 918828890037256236) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 7674701293364533772296) (lf 5033730115) (lf 5033730115)) (lf 12986944728738600452128)) (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282290339) (lf 918834387058524214) (lf 12282290339) (lf 12282290339)) (node (lf 129206375243971) (lf 8191210140623480274976) (lf 129206375243971) (lf 129206375243971)) (lf 7315693645)) (node (node (lf 12013756563) (lf 128652189565034) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 15033204832) (lf 7449468967) (lf 7449468967)) (lf 15101206673) (lf 1007723)) (node (node (lf 5972893705) (lf 8264961085922410414108) (lf 5972893705) (lf 5972893705)) (node (lf 1107989974220161190) (lf 14228062320) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101272277) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 88521357631641) (lf 1053936878858616876) (lf 88521357631641) (lf 88521357631641)) (node (lf 1459208065340948484) (lf 7010429357724455305228) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 9445746397716005191840)) (node (node (lf 647215) (lf 12214255623) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 112162668904506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140365) (lf 7969885257028256448574) (lf 51132727140365) (lf 51132727140365)) (lf 140203773485231)) (node (node (lf 117110136316053) (lf 9371765728147973521432) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369155862660497424) (lf 139653681234026) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 121510599237781) (lf 1941693)) (node (node (lf 10404098780955983101962) (lf 139648446742556) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 94905178124558541550665754) (lf 139646433280100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510321693) (lf 3309861))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 2886000675) (lf 12080578612) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 7674701295563557027852) (lf 13893165251) (lf 13893165251)) (lf 56631493189671)) (node (node (lf 7600842271574581133446) (lf 1736839) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913991695749628042) (lf 1053958873520357434) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1695823) (lf 811091)) (node (node (lf 84022336846697872777953286) (lf 918817894384107544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 112157031956556) (lf 12550824083) (lf 12550824083)) (lf 103367511432038939215151174) (lf 140203773386943)) (node (node (lf 18143888187405) (lf 85768752889884) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074909) (lf 738667312957390860) (lf 4094074909) (lf 4094074909)) (lf 69825364418591) (lf 3391797))) (node (node (node (lf 106507) (lf 3449251) (lf 106507) (lf 106507)) (node (lf 11611185315) (lf 102266795671606) (lf 11611185315) (lf 11611185315)) (node (lf 1777861) (lf 7969741119849947774998) (lf 1777861) (lf 1777861)) (lf 131407411962027)) (node (node (lf 14026940553) (lf 1138808) (lf 14026940553) (lf 14026940553)) (node (lf 103915460010125) (lf 13691191372) (lf 103915460010125) (lf 103915460010125)) (lf 14966972619) (lf 2007221)) (node (node (lf 7896026205551489900678) (lf 83570937593880) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1098981675319459988) (lf 123159530209376) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 9076770979996205891734) (lf 3178761)) (node (node (lf 8117414155484147122316) (lf 8633913990591875072044) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96114251522628260181950494) (lf 7453115184498247565320) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 17114587351) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 4228128799) (lf 117659287601196) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 7010429355525432049672) (lf 140200551866527) (lf 140200551866527)) (lf 140202699579551)) (node (node (lf 1269899) (lf 3375485) (lf 1269899) (lf 1269899)) (node (lf 12148056197) (lf 123157516910646) (lf 12148056197) (lf 12148056197)) (node (lf 1712265) (lf 7453367393773962166294) (lf 1712265) (lf 1712265)) (lf 1071986469458493610)) (node (node (lf 1204243) (lf 14228217956) (lf 1204243) (lf 1204243)) (node (lf 8707709974640019669132) (lf 1736806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1712209) (lf 8121147447)) (node (node (lf 2214797335) (lf 1143997876692516888) (lf 2214797335) (lf 2214797335)) (node (lf 4228309015) (lf 1144037464882528352) (lf 4228309015) (lf 4228309015)) (lf 53332287348761) (lf 3326217))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 14966579351) (lf 116559776251948) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 7969885227341442498568) (lf 14161584323) (lf 14161584323)) (lf 141302345490641)) (node (node (lf 7527046280383705464964) (lf 10201686040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1368229) (lf 1144030865799495734) (lf 1368229) (lf 1368229)) (node (lf 15772246211) (lf 8781505953182282924068) (lf 15772246211) (lf 15772246211)) (lf 15906480301)) (node (node (lf 86321931657363) (lf 702645112806801432) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 139653010145376) (lf 16040468655) (lf 16040468655)) (lf 14430150867) (lf 893021)) (node (node (lf 119307817394327) (lf 837755300114546716) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421721) (lf 1008923971792142422) (lf 3691421721) (lf 3691421721)) (lf 14967087259) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938193) (lf 954865387663999028) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931077) (lf 7969660049559096819724) (lf 13758931077) (lf 13758931077)) (lf 6913040483)) (node (node (lf 1433745) (lf 100064618643510) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 12483084346) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323595) (lf 8191291221909447508030) (lf 130306155323595) (lf 130306155323595)) (lf 139654017433774)) (node (node (lf 6641530511650192507012) (lf 14228324376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 1008922878454530124) (lf 3691421747) (lf 3691421747)) (lf 9003002017000365523092) (lf 14093884496544902529118)) (node (node (lf 10537361555) (lf 963886878959517724) (lf 10537361555) (lf 10537361555)) (node (lf 105015911211163) (lf 128650914381926) (lf 105015911211163) (lf 105015911211163)) (lf 1810589) (lf 3309863))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 11476983971) (lf 1008922876843917364) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 7969669061156398088212) (lf 14564253893) (lf 14564253893)) (lf 13208400238163494748198)) (node (node (lf 3288473609) (lf 1106020) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 1053944574500454458) (lf 24741897609229) (lf 24741897609229)) (lf 5302214727) (lf 2023651)) (node (node (lf 87421443301523) (lf 116558434009112) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074901) (lf 112158239932492) (lf 4094074901) (lf 4094074901)) (lf 119311441649815) (lf 1148553160883421374)) (node (node (lf 88521223397517) (lf 85769960865820) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058221) (lf 972865488697360416) (lf 12685058221) (lf 12685058221)) (lf 12913288357382309134366) (lf 3211577)))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 6375596059) (lf 128654404042796) (lf 6375596059) (lf 6375596059)) (node (lf 1144019321196298414) (lf 7305586267904576503816) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 53332690018385)) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540203047) (lf 12214730806) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175202411205714526218) (lf 7010510430214329516058) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7584194667)) (node (node (lf 10134659219) (lf 139652204945534) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 17047388286) (lf 3288719399) (lf 3288719399)) (lf 12396716473473078771728) (lf 7986798679)) (node (node (lf 5972893719) (lf 8633850931400998748188) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841239) (lf 139652204839012) (lf 105015642841239) (lf 105015642841239)) (lf 1549304248956297240) (lf 3244303))) (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (node (lf 53328528793625) (lf 94564845912108) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235342531) (lf 5534689831825006821388) (lf 15235342531) (lf 15235342531)) (lf 123709890896033)) (node (node (lf 385041) (lf 85771236081692) (lf 385041) (lf 385041)) (node (lf 1450149) (lf 1008906378800791606) (lf 1450149) (lf 1450149)) (node (lf 51132727140427) (lf 7969849217236121141290) (lf 51132727140427) (lf 51132727140427)) (lf 69826572574827)) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 983140) (lf 12819226791) (lf 12819226791)) (lf 1761491) (lf 2105589)) (node (node (lf 720660063086346376) (lf 117658213859356) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 171527438237720) (lf 117655798054998) (lf 171527438237720) (lf 171527438237720)) (lf 122060556353738) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (node (lf 1008894837821505688) (lf 14228553780) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 7453160222693544607756) (lf 1630279) (lf 1630279)) (lf 15772442787)) (node (node (lf 1695883) (lf 12483354682) (lf 1695883) (lf 1695883)) (node (lf 129204361715875) (lf 139650460008506) (lf 129204361715875) (lf 129204361715875)) (lf 114912724033677) (lf 1657386792662171696)) (node (node (lf 7822230220957683957892) (lf 10201382936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 116561923670092) (lf 12550840499) (lf 12550840499)) (lf 48934106587207) (lf 141304358953199)) (node (node (lf 12550627475) (lf 1053958871507091484) (lf 12550627475) (lf 12550627475)) (node (lf 846779546229620890) (lf 1144042956669255786) (lf 846779546229620890) (lf 846779546229620890)) (lf 14832804045) (lf 3244331))) (node (node (node (lf 1188963496369373188) (lf 3359091) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15235113123) (lf 116560313122868) (lf 15235113123) (lf 15235113123)) (node (lf 14027382921) (lf 8781505944386189901844) (lf 14027382921) (lf 14027382921)) (lf 109412288176133265261609034)) (node (node (lf 5436219409) (lf 15704580202) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307602444) (lf 14228750412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 7449731143) (lf 1859763)) (node (node (lf 118208171548823) (lf 963853889986805784) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996995733) (lf 1144026463994839116) (lf 103915996995733) (lf 103915996995733)) (lf 135804653068487) (lf 3187075)) (node (node (lf 121506840682645) (lf 1144000075715772444) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 936842189236469802) (lf 1564735) (lf 1564735)) (lf 15101321375) (lf 3391803)))) (node (node (node (node (lf 548899) (lf 3260747) (lf 548899) (lf 548899)) (node (lf 10805829787) (lf 954875282731925548) (lf 10805829787) (lf 10805829787)) (node (lf 9371806279240076607646) (lf 6125039683181291503624) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 53332287299617)) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144912193109417990) (lf 7896125297933001785398) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893214411) (lf 7969741125347505913888) (lf 13893214411) (lf 13893214411)) (lf 7584194661)) (node (node (lf 10403111059) (lf 7517011975) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 14362214486) (lf 4228243499) (lf 4228243499)) (lf 15101206733) (lf 139654554370230)) (node (node (lf 2214797321) (lf 8264952078723155656732) (lf 2214797321) (lf 2214797321)) (node (lf 135802505322647) (lf 139652204839014) (lf 135802505322647) (lf 135802505322647)) (lf 15101272279) (lf 3195157))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 10625473221738958618640) (lf 1144008871808630828) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1613893) (lf 6124985642184786214924) (lf 1613893) (lf 1613893)) (lf 141302345375905)) (node (node (lf 385031) (lf 12080021515) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 100063612026934) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 8781505959779352690736) (lf 51132727140421) (lf 51132727140421)) (lf 69826438291535)) (node (node (lf 117108525703317) (lf 819738701910687768) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 17046683750) (lf 1450033) (lf 1450033)) (lf 1728659) (lf 2007261)) (node (node (lf 972865490711117960) (lf 128653330300956) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576050203) (lf 123153356292192) (lf 34638576050203) (lf 34638576050203)) (lf 122059885199514) (lf 3244321))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 1335331) (lf 12080431156) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 7969714092754625363980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13134604257418382426148)) (node (node (lf 1433759) (lf 13690830859) (lf 1433759) (lf 1433759)) (node (lf 8633859947400709554314) (lf 9371864826031473524794) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8707854109071898132620) (lf 974947)) (node (node (lf 47830836387863) (lf 139648178307096) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388643) (lf 1008918473428697164) (lf 12282388643) (lf 12282388643)) (lf 52232641470535) (lf 140204310388959)) (node (node (lf 18143888236557) (lf 1008892085149630492) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124077) (lf 666609718919331852) (lf 4094124077) (lf 4094124077)) (lf 53332690001999) (lf 3211569))) (node (node (node (lf 10268844169) (lf 3375481) (lf 10268844169) (lf 10268844169)) (node (lf 55528894341157) (lf 98964100382772) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335813) (lf 7010483406417541988374) (lf 14564335813) (lf 14564335813)) (lf 131407546245291)) (node (node (lf 14026940557) (lf 983047) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 13691043916) (lf 95119232770189) (lf 95119232770189)) (lf 14966989007) (lf 958565)) (node (node (lf 6715326495144419672198) (lf 1008889886931681304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675319574676) (lf 117661972168790) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 9076798002144061571270) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 102266124582956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732696719070832541742) (lf 5460866824533992112136) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 140202833862863) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 10671579287) (lf 1008922876307046444) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 7969849198544423469064) (lf 5033746499) (lf 5033746499)) (lf 12986944727638820388896)) (node (node (lf 112711552835717) (lf 702645114081869848) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282355879) (lf 918834387595395126) (lf 12282355879) (lf 12282355879)) (node (lf 15772262603) (lf 8781505950983259668512) (lf 15772262603) (lf 15772262603)) (lf 7315693613)) (node (node (lf 14161240211) (lf 9329115248) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 15033221216) (lf 7449600047) (lf 7449600047)) (lf 1008921229322190992) (lf 1007675)) (node (node (lf 88520954929301) (lf 102265050841116) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161174) (lf 139652204839024) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123709622493337) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954589) (lf 94566053969964) (lf 123705863954589) (lf 123705863954589)) (node (lf 13758931139) (lf 7231790286609372577804) (lf 13758931139) (lf 13758931139)) (lf 9445746397716005126304)) (node (node (lf 81605370723245044590002182) (lf 12214919222) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 14228602938) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 8781541996272953114686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139654017663182)) (node (node (lf 99516339626117) (lf 102264782405656) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 983152) (lf 11879702701) (lf 11879702701)) (lf 119311307415701) (lf 1810621)) (node (node (lf 10404224882845061103626) (lf 954875281658183708) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178115550791936065562) (lf 128650377511012) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6241755165) (lf 3162407))) (node (node (node (lf 1122439) (lf 3260783) (lf 1122439) (lf 1122439)) (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 7969849200743446724620) (lf 14430036163) (lf 14430036163)) (lf 61029808136231)) (node (node (lf 1187857) (lf 1736715) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 116560715776058) (lf 1417261) (lf 1417261)) (lf 5436465227) (lf 811059)) (node (node (lf 84023517438318590189256710) (lf 963886878691082264) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6863008549520194945170) (lf 1053954470105088076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 103367511432038939215151126) (lf 1153061708850118878)) (node (node (lf 85837127663781805736280084) (lf 1053928081826021404) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 855760903269236748) (lf 4094009373) (lf 4094009373)) (lf 12913288357932668993614) (lf 3424565))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 12148056227) (lf 8633913996089433210934) (lf 12148056227) (lf 12148056227)) (node (lf 14564237449) (lf 8781397859094644441110) (lf 14564237449) (lf 14564237449)) (lf 131407411765419)) (node (node (lf 11879587985) (lf 17046757502) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 139651667968076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16040714443) (lf 2023543)) (node (node (lf 7896026205551422750854) (lf 83570937610264) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 123159530225760) (lf 1499191) (lf 1499191)) (lf 9076798002144061472918) (lf 3211529)) (node (node (lf 8117414157133615890572) (lf 837764096207568940) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015911309487) (lf 7674476113383164837896) (lf 105015911309487) (lf 105015911309487)) (lf 14967038111) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 6375612447) (lf 123156845821996) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833775) (lf 7969660047360073564168) (lf 140200551833775) (lf 140200551833775)) (lf 9371954918370892693662)) (node (node (lf 1400971) (lf 3391869) (lf 1400971) (lf 1400971)) (node (lf 99517413499013) (lf 12214632502) (lf 99517413499013) (lf 99517413499013)) (node (lf 1777801) (lf 7674728322658879438870) (lf 1777801) (lf 1777801)) (lf 1062978719843958954)) (node (node (lf 1543675923) (lf 14228217958) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 15705210986) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 62128917192781) (lf 8523800679)) (node (node (lf 48930482233367) (lf 94568469331996) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691307031) (lf 14227914852) (lf 3691307031) (lf 3691307031)) (lf 66526426882073) (lf 3244301))) (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 14966841503) (lf 1144030865128407084) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 7674755336560062316552) (lf 15235326147) (lf 15235326147)) (lf 141302345490593)) (node (node (lf 7527046286980976582794) (lf 83572212826136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450151) (lf 8265105215404137693238) (lf 1450151) (lf 1450151)) (node (lf 8634004080183119200394) (lf 7305766428382346068006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130307833036972)) (node (node (lf 99516071190675) (lf 94568200896536) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 835684) (lf 11745452199) (lf 11745452199)) (lf 1745107) (lf 892989)) (node (node (lf 119307280507017) (lf 9371783744745506291740) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120623157) (lf 9371954913417183887446) (lf 8120623157) (lf 8120623157)) (lf 14967005387) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (node (lf 123705863905425) (lf 837768494790950964) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295801989) (lf 8191020978444014092300) (lf 14295801989) (lf 14295801989)) (lf 7181475939)) (node (node (lf 1695889) (lf 100064618659894) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082829) (lf 8781587032269226901566) (lf 114912724082829) (lf 114912724082829)) (lf 1144045712696787118)) (node (node (lf 7822122132367603810436) (lf 117657945423896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 116561923571788) (lf 3959857203) (lf 3959857203)) (lf 9003002018649834291348) (lf 14093884496544902529086)) (node (node (lf 12550643867) (lf 1008922875233304604) (lf 12550643867) (lf 12550643867)) (node (lf 855787295844221098) (lf 8053981286) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101305045) (lf 3326247))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013854883) (lf 116560312975412) (lf 12013854883) (lf 12013854883)) (node (lf 1630405) (lf 7010456383720266088468) (lf 1630405) (lf 1630405)) (lf 1925227)) (node (node (lf 5435957257) (lf 1138788) (lf 5435957257) (lf 5435957257)) (node (lf 33538393350181) (lf 1053944575440011322) (lf 33538393350181) (lf 33538393350181)) (lf 6375989323) (lf 2023635)) (node (node (lf 100615582834835) (lf 116558434074648) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557072917) (lf 1053954471044661324) (lf 3557072917) (lf 3557072917)) (lf 122609976631495) (lf 17249067233)) (node (node (lf 86322065875085) (lf 1053928082765594652) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 936838890701586468) (lf 12685058205) (lf 12685058205)) (lf 15101321431) (lf 3227961)))) (node (node (node (node (lf 548875) (lf 3162443) (lf 548875) (lf 548875)) (node (lf 4228112407) (lf 11543642156) (lf 4228112407) (lf 4228112407)) (node (lf 1144019321196298398) (lf 7969669054559328321544) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 53332690018337)) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10846928735012479320070) (lf 12214796342) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 7969849208440028119066) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315742821)) (node (node (lf 10403094675) (lf 117657073287254) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 123159664394326) (lf 4228259887) (lf 4228259887)) (lf 14027448525) (lf 17114783959)) (node (node (lf 2214797333) (lf 774704905331245084) (lf 2214797333) (lf 2214797333)) (node (lf 100617327796375) (lf 128657088397414) (lf 100617327796375) (lf 100617327796375)) (lf 123709622509781) (lf 3260687))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 1053936877919043628) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 5682263784414951669772) (lf 14161633475) (lf 14161633475)) (lf 141302345441489)) (node (node (lf 647185) (lf 94567329103916) (lf 647185) (lf 647185)) (node (lf 1351817) (lf 1053942375477182518) (lf 1351817) (lf 1351817)) (node (lf 44535388921869) (lf 8781505956480817807402) (lf 44535388921869) (lf 44535388921869)) (lf 69826572574823)) (node (node (lf 117110136283283) (lf 100065759117336) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 17046683748) (lf 16040452263) (lf 16040452263)) (lf 14430134467) (lf 2105581)) (node (node (lf 972865490711134356) (lf 123155772080156) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 171531867439128) (lf 1144031961552978006) (lf 171531867439128) (lf 171531867439128)) (lf 122060556353690) (lf 3490077))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (node (lf 1008894837821505680) (lf 117659824472116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687948871) (lf 7674521151578461880332) (lf 56630687948871) (lf 56630687948871)) (lf 128658095751330)) (node (node (lf 1302663) (lf 12483387450) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 954875283671449658) (lf 129205167055019) (lf 129205167055019)) (lf 8707854109071898132676) (lf 13577312605488510795824)) (node (node (lf 7822230220957885309060) (lf 128653061865496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 116561923735628) (lf 12148170915) (lf 12148170915)) (lf 52232775721031) (lf 141304358887647)) (node (node (lf 6862900449933387776138) (lf 116558702444572) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 139646433427568) (lf 855786745484361882) (lf 855786745484361882)) (lf 14832803997) (lf 3457325))) (node (node (node (lf 1188963496839159814) (lf 3391859) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 8338730055520019054755) (lf 1144030865665278004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777863) (lf 7674755343157132083220) (lf 1777863) (lf 1777863)) (lf 109412288176133265261609002)) (node (node (lf 9731940489) (lf 15704612970) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 117661435084876) (lf 97318390292645) (lf 97318390292645)) (lf 7449862223) (lf 1728691)) (node (node (lf 118209782161559) (lf 963853890657894424) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 1008923978503028822) (lf 99517816152213) (lf 99517816152213)) (lf 122609976533143) (lf 3195139)) (node (node (lf 103914654638221) (lf 98967589650476) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216705591) (lf 936845487771353136) (lf 69823216705591) (lf 69823216705591)) (lf 123710025162959) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 918828888695078956) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 7010483398720960593928) (lf 1597507) (lf 1597507)) (lf 12986944728738600517712)) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811120685952352403462) (lf 8265060179407863906358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 7674701306558673305632) (lf 129206509478091) (lf 129206509478091)) (lf 7584194637)) (node (node (lf 12013723795) (lf 7517011979) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 14362280022) (lf 7449468971) (lf 7449468971)) (lf 14027432081) (lf 1693419988264583256)) (node (node (lf 48930482233353) (lf 100066027552796) (lf 48930482233353) (lf 48930482233353)) (node (lf 135801968320663) (lf 128657088512106) (lf 135801968320663) (lf 135801968320663)) (lf 123709622509721) (lf 3162391))) (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (node (lf 87046200935750735069642768) (lf 94566053888044) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505150531) (lf 6272559594774731063308) (lf 55530505150531) (lf 55530505150531)) (lf 9445746397716005191888)) (node (node (lf 385055) (lf 12080734260) (lf 385055) (lf 385055)) (node (lf 32438747504683) (lf 1144014369366786102) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162629) (lf 7969876249829001691198) (lf 59928820162629) (lf 59928820162629)) (lf 110621361574202983892762670)) (node (node (lf 99516071190661) (lf 819738702581776408) (lf 99516071190661) (lf 99516071190661)) (node (lf 1369121227842879504) (lf 15704391786) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 119311307530389) (lf 2007229)) (node (node (lf 1269787) (lf 10469900316) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 7517028452) (lf 32439015923739) (lf 32439015923739)) (lf 1810525) (lf 3277089))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 2617548835) (lf 128654940913716) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 7010510422517748121612) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 107598678076771388835266596)) (node (node (lf 1695903) (lf 13691347020) (lf 1695903) (lf 1695903)) (node (lf 8633913991695816810634) (lf 963886880972783674) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 8707854107422429315212) (lf 1007715)) (node (node (lf 47832447000599) (lf 954875281389748248) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 1008918474234003532) (lf 12282388627) (lf 12282388627)) (lf 47834326425623) (lf 140204310388927)) (node (node (lf 15944730714125) (lf 1008892085954936860) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 720652914045222924) (lf 4094124061) (lf 4094124061)) (lf 69825498701911) (lf 3244337))) (node (node (node (lf 1187977) (lf 3408249) (lf 1187977) (lf 1187977)) (node (lf 10773132750418740527108) (lf 98964100399156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1712325) (lf 7969714098252183502870) (lf 1712325) (lf 1712325)) (lf 130307900334283)) (node (node (lf 10805715081) (lf 1106040) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125901) (lf 128656551526476) (lf 130303739125901) (lf 130303739125901)) (lf 16040730831) (lf 958517)) (node (node (lf 7895918115861830975622) (lf 9371954879332323426328) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098977826827436180) (lf 117661972234326) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8191327264458147414166) (lf 3326211)) (node (node (lf 8117414157133615939732) (lf 837764095402262572) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732696719070832541726) (lf 7010393326728413020168) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 140202833862815) (lf 3309887)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 12819095707) (lf 116559776088108) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 8781505937789120135176) (lf 5570617411) (lf 5570617411)) (lf 123710025212113)) (node (node (lf 112711552966797) (lf 810731504870522904) (lf 112711552966797) (lf 112711552966797)) (node (lf 100617059360931) (lf 963886880704348214) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893198019) (lf 7969885240535582031904) (lf 13893198019) (lf 13893198019)) (lf 7315497005)) (node (node (lf 7748434236364146507923) (lf 139647305891960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 128657893703776) (lf 11879702699) (lf 11879702699)) (lf 1728595) (lf 1007725)) (node (node (lf 84122774184073) (lf 837755299309240348) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107986125593821334) (lf 139652204839032) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14564368537) (lf 3293463))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954585) (lf 1144008871808794668) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295802051) (lf 7305577262904345001996) (lf 14295802051) (lf 14295802051)) (lf 9445746397715736690848)) (node (node (lf 1187979) (lf 12214255627) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 117660227125306) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 7969903271426765963326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139654017663150)) (node (node (lf 117108525670533) (lf 954865385784950808) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879686289) (lf 17046683760) (lf 11879686289) (lf 11879686289)) (lf 9003002018649834406084) (lf 1153055660864929980)) (node (node (lf 102815008792731) (lf 918820092602056732) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559979) (lf 128650914381924) (lf 105016045559979) (lf 105016045559979)) (lf 1843421) (lf 3211559))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 11476967587) (lf 8265060178308352278580) (lf 11476967587) (lf 11476967587)) (node (lf 14430101703) (lf 8781505939988143390732) (lf 14430101703) (lf 14430101703)) (lf 65427854647335)) (node (node (lf 1140957193) (lf 1736843) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 1144030866067931194) (lf 26941055131685) (lf 26941055131685)) (lf 5436465223) (lf 111830139851395718072385586)) (node (node (lf 84023517546404981246148614) (lf 1008922874964869144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 112157703045196) (lf 1482805) (lf 1482805)) (lf 122610110881991) (lf 1153061708850118846)) (node (node (lf 85837127663780156267462668) (lf 85769423978524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107381) (lf 720658411603361814) (lf 12685107381) (lf 12685107381)) (lf 12913153249393488019486) (lf 3473717))) (node (node (node (lf 352267) (lf 3506553) (lf 352267) (lf 352267)) (node (lf 99517413499043) (lf 112162400469046) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613961) (lf 7305766419586253045782) (lf 1613961) (lf 1613961)) (lf 129207851638955)) (node (node (lf 14027071633) (lf 17046790270) (lf 14027071633) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 14363033686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14966972615) (lf 8523817079)) (node (node (lf 1253401) (lf 1143997876692369432) (lf 1253401) (lf 1253401)) (node (lf 3691405351) (lf 1053965472334954592) (lf 3691405351) (lf 3691405351)) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 1302559) (lf 9371783753541599313964) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 7969624018563054534664) (lf 105015911309471) (lf 105015911309471)) (lf 17114587343) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 2080595991) (lf 11543543852) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833759) (lf 5903633718300100444168) (lf 140200551833759) (lf 140200551833759)) (lf 1843297)) (node (node (lf 1663115) (lf 3416479) (lf 1663115) (lf 1663115)) (node (lf 810742502000967812) (lf 12214648886) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 972891882010476680) (lf 7674755344256643710998) (lf 972891882010476680) (lf 972891882010476680)) (lf 1071985919098699946)) (node (node (lf 1812111379) (lf 14228217968) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 1736816) (lf 1433647) (lf 1433647)) (lf 12396644407632502292496) (lf 8523800663)) (node (node (lf 1677910025) (lf 774704904525938716) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 14227996772) (lf 34638307581975) (lf 34638307581975)) (lf 66526963769369) (lf 3162383))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 1318945) (lf 963864884968865836) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 7969903241739952013320) (lf 13624729795) (lf 13624729795)) (lf 123709890961617)) (node (node (lf 7527046286980775231620) (lf 819740903148535836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1368201) (lf 963870383869182006) (lf 1368201) (lf 1368201)) (node (lf 1679437) (lf 7969849215037097885734) (lf 1679437) (lf 1679437)) (lf 1957999)) (node (node (lf 117108257235091) (lf 954857689203441688) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 15704342628) (lf 12819226795) (lf 12819226795)) (lf 14295916739) (lf 761917)) (node (node (lf 88520954912905) (lf 112160655638556) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120623129) (lf 117654590095446) (lf 8120623129) (lf 8120623129)) (lf 14967005339) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3506533) (lf 11074117765) (lf 11074117765)) (node (lf 725166411895472272) (lf 9371783757939645825076) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 117111747289221) (lf 8781316788803793485836) (lf 117111747289221) (lf 117111747289221)) (lf 7181492323)) (node (node (lf 1302667) (lf 100064887242806) (lf 1302667) (lf 1302667)) (node (lf 129205167038635) (lf 12483166266) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 8191327250706466537534) (lf 112713566560397) (lf 112713566560397)) (lf 62129856716849)) (node (node (lf 7822230220957885309074) (lf 123155503644696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959873587) (lf 116561923588172) (lf 3959873587) (lf 3959873587)) (lf 1761367) (lf 14093884496544902398014)) (node (node (lf 102815008776339) (lf 116558702346268) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221082) (lf 139646433427558) (lf 855787295844221082) (lf 855787295844221082)) (lf 15101305037) (lf 3162411))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235080355) (lf 1053958873117704244) (lf 15235080355) (lf 15235080355)) (node (lf 14564335815) (lf 7010483405318030360596) (lf 14564335815) (lf 14564335815)) (lf 59930564976683)) (node (node (lf 3288604689) (lf 1106022) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 9371999934020294885434) (lf 26941055082509) (lf 26941055082509)) (lf 7449731147) (lf 2023603)) (node (node (lf 118207768879251) (lf 1144030863786229784) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 112158240014412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 122609976631447) (lf 17249059040)) (node (node (lf 121506572230805) (lf 9371999917527620468764) (lf 121506572230805) (lf 121506572230805)) (node (lf 12684992669) (lf 855775196920397862) (lf 12684992669) (lf 12684992669)) (lf 15101321423) (lf 3277113)))) (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 6375596055) (lf 11543707692) (lf 6375596055) (lf 6375596055)) (node (lf 1144019321196232862) (lf 7010456377123196321800) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 53332689952801)) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 10847144907794593103878) (lf 139650191573046) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328513094859710474) (lf 8781505947684724785178) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 7315742797)) (node (node (lf 12013707411) (lf 1144031961552699403) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 14362116182) (lf 7449485359) (lf 7449485359)) (lf 123709085573325) (lf 17114783927)) (node (node (lf 1677893641) (lf 98966515908636) (lf 1677893641) (lf 1677893641)) (node (lf 105015642742935) (lf 14227996774) (lf 105015642742935) (lf 105015642742935)) (lf 14564384981) (lf 3293455))) (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 53328528777233) (lf 94565517000748) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 5903624713299868942348) (lf 15235375299) (lf 15235375299)) (lf 123709622460577)) (node (node (lf 253963) (lf 12080021511) (lf 253963) (lf 253963)) (node (lf 1450121) (lf 100063075139638) (lf 1450121) (lf 1450121)) (node (lf 51132458688581) (lf 7969903260431649685546) (lf 51132458688581) (lf 51132458688581)) (lf 69826438324327)) (node (node (lf 86321931657349) (lf 954863186761662488) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040583343) (lf 15704342630) (lf 16040583343) (lf 16040583343)) (lf 14430134419) (lf 2105565)) (node (node (lf 972861642219094152) (lf 10469802012) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1531963) (lf 123152819322976) (lf 1531963) (lf 1531963)) (lf 122060556288154) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (node (lf 1008894837821472912) (lf 123157382692916) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027664488512300269574) (lf 7010456379322219577356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 59930162274341)) (node (node (lf 1433735) (lf 102263910498362) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 918836585276473402) (lf 129205167022243) (lf 129205167022243)) (lf 8117504253868195217548) (lf 1657386792527724592)) (node (node (lf 1237015) (lf 10201464856) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 1144030867275890764) (lf 12148170899) (lf 12148170899)) (lf 52232775720983) (lf 141304358887615)) (node (node (lf 1286173) (lf 116558702510108) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 666609718516678668) (lf 1548349) (lf 1548349)) (lf 14832738461) (lf 3522861))) (node (node (node (lf 1122437) (lf 3473779) (lf 1122437) (lf 1122437)) (node (lf 1351717) (lf 9371909858729212428340) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 5903651740395191353366) (lf 14564253833) (lf 14564253833)) (lf 109412288167125515646877738)) (node (node (lf 10805715085) (lf 1106032) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511147) (lf 123158993305676) (lf 103915728511147) (lf 103915728511147)) (lf 14027448523) (lf 1108019663920054450)) (node (node (lf 100615985488019) (lf 9371909843336049639448) (lf 100615985488019) (lf 100615985488019)) (node (lf 103915996881045) (lf 117661972070486) (lf 103915996881045) (lf 103915996881045)) (lf 135804653068439) (lf 3227907)) (node (node (lf 121506572181645) (lf 954862088592195628) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216705583) (lf 936853184352747582) (lf 69823216705583) (lf 69823216705583)) (lf 140202833862871) (lf 3162431)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 12819112095) (lf 8633995055385167888428) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 7969714090555602108424) (lf 4765294659) (lf 4765294659)) (lf 12986944728738600517664)) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419427) (lf 918834386253217846) (lf 11745419427) (lf 11745419427)) (node (lf 13758980291) (lf 7969849211738563002400) (lf 13758980291) (lf 13758980291)) (lf 7584194605)) (node (node (lf 14161207443) (lf 128652189450342) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 139652339056726) (lf 4228243495) (lf 4228243495)) (lf 123709085556881) (lf 1040507)) (node (node (lf 5972959257) (lf 7527091322972686172188) (lf 5972959257) (lf 5972959257)) (node (lf 855784546461073558) (lf 1144042962440667242) (lf 855784546461073558) (lf 855784546461073558)) (lf 14564384921) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 10625756950164884619280) (lf 1053936878321745964) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530505150469) (lf 6493920523659648335884) (lf 55530505150469) (lf 55530505150469)) (lf 8302034753247350751392)) (node (node (lf 647199) (lf 98965107179572) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 1053942375879884854) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 8781532989073698357310) (lf 44535388872717) (lf 44535388872717)) (lf 140203773485263)) (node (node (lf 117108257235077) (lf 819738703118647320) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124826914795126800) (lf 15704457322) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 117112149942421) (lf 1941725)) (node (node (lf 85231410240267290920763402) (lf 10469965852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124558541550665770) (lf 8053899364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510321741) (lf 3195173))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 2885984291) (lf 12080513076) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 7674638245168773726220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13134604257418382180388)) (node (node (lf 1695919) (lf 1736711) (lf 1695919) (lf 1695919)) (node (lf 8633913990596238000266) (lf 1008922877246570554) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 47830836371475) (lf 918817893578801176) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550824099) (lf 1008918474770874444) (lf 12550824099) (lf 12550824099)) (lf 52232641372183) (lf 140204310257855)) (node (node (lf 51129237069837) (lf 1008892086491807772) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074925) (lf 720652914447876108) (lf 4094074925) (lf 4094074925)) (lf 69825364418639) (lf 3309873))) (node (node (node (lf 1253513) (lf 3424633) (lf 1253513) (lf 1253513)) (node (lf 10773348923200854310916) (lf 1144013269855305780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027366537) (lf 7010510428015306260502) (lf 14027366537) (lf 14027366537)) (lf 131407411962059)) (node (node (lf 11879456905) (lf 983051) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 13691125836) (lf 97318390243469) (lf 97318390243469)) (lf 13893198023) (lf 2007253)) (node (node (lf 7896026202252887867526) (lf 83570400722968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 1144031967324389462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076798002144061571222) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 837764095536480300) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11732696719070564040734) (lf 7231754255613330292744) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 14967038159) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 14966579355) (lf 1053958872580833324) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 7453367386077380771848) (lf 13356277955) (lf 13356277955)) (lf 123710025179345)) (node (node (lf 6346382602072256233604) (lf 819738704125280280) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 819750800901554310) (lf 116560447193142) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461699) (lf 8781623044573571514400) (lf 129206509461699) (lf 129206509461699)) (lf 15906726093)) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 15033303136) (lf 11879702695) (lf 11879702695)) (lf 5839151171) (lf 1007709)) (node (node (lf 119307280507029) (lf 837755299443458076) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107989974220062870) (lf 1008923970986836054) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101272217) (lf 3326231))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (node (lf 88521223381137) (lf 100067638165556) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 7453151215494289850380) (lf 117111747289283) (lf 117111747289283)) (lf 9445746396616225063072)) (node (node (lf 1187975) (lf 12214951990) (lf 1187975) (lf 1187975)) (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114897932) (lf 8781560010671462629438) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 131407344681134)) (node (node (lf 117110136348821) (lf 837753101628162072) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318457409680) (lf 17046683768) (lf 97318457409680) (lf 97318457409680)) (lf 9003002018649834406036) (lf 2089087)) (node (node (lf 10671595675) (lf 918820093407363100) (lf 10671595675) (lf 10671595675)) (node (lf 105015911276715) (lf 8053981284) (lf 105015911276715) (lf 105015911276715)) (lf 1810645) (lf 3227943))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (node (lf 12013838499) (lf 918833288083767348) (lf 12013838499) (lf 12013838499)) (node (lf 963883583311200390) (lf 5903633724897170210836) (lf 963883583311200390) (lf 963883583311200390)) (lf 13208400242012121219142)) (node (node (lf 2214731789) (lf 14362402902) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350187) (lf 102262635266106) (lf 33538393350187) (lf 33538393350187)) (lf 6376005711) (lf 2007251)) (node (node (lf 84023517546408279848181766) (lf 116558433910808) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187621) (lf 112158239916108) (lf 3557187621) (lf 3557187621)) (lf 135804653084887) (lf 1153061708849987774)) (node (node (lf 85837127663781805736230924) (lf 85769960849436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 855771897982861344) (lf 12685107373) (lf 12685107373)) (lf 12913288357932668928030) (lf 3522869))) (node (node (node (lf 614411) (lf 3187075) (lf 614411) (lf 614411)) (node (lf 12148121765) (lf 14228570166) (lf 12148121765) (lf 12148121765)) (node (lf 1777873) (lf 7969849206241004863510) (lf 1777873) (lf 1777873)) (lf 1071986469458690250)) (node (node (lf 14027202705) (lf 117661972389974) (lf 14027202705) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 15034122336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16040714439) (lf 8121147495)) (node (node (lf 1677910037) (lf 1053925883742339096) (lf 1677910037) (lf 1677910037)) (node (lf 3691405335) (lf 123159530307680) (lf 3691405335) (lf 3691405335)) (lf 1777753) (lf 3260681)) (node (node (lf 2214846491) (lf 112161729380396) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866551) (lf 5534689829625983565832) (lf 140200551866551) (lf 140200551866551)) (lf 17114587295) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p33230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc2a245418dee150229ec6f70a79150e37b854286e71be41b943798df20de21b8c6f906e1073604181cc99fb1be467e4ccb80be332a3e3c7650e7908ce3e382ba80cb08cc0324d55842a01740cd8d5480db184c0364e078c9200c2702c7670e79380e35c833083e7017410a81a102e507c60f9873b03e11f4e07383348f931f4c3e44e018c42092a22fc06108bd37fe6b887f09b7318146dac52b0b611fd641987f49a7f038c6dc47bf862e015c1048db50f7e34fa6fec3850f851efe3df88710fe120563fb88149bf700b42244df9842a03626fbc165023935666ac82bc9adb015c6b6478d81d634f205dc78d017537d62cf863e9be703fc27880d89be303fc6f7c4f301b137b6241863e9bd7014c6b24de98d8e14226f3c8010ef137962cf86349aff35fc11b4de38836371a6f0c1a3049d377e029819300ca00141464d6b9ad602ea6eec3111a7d376e2dd8cdc9bb303fc6eb48039006203e440880e9baf021418e80d89adb0e0414a478780a602ec3c3887f0ef201a40028d42900b1d042f1478b817635b40ad406781761e1c3c5887f10e21de44028067000e113a6eac05f063e0362036c06d1b2a08da6e8c20900f637426e9c3870f8537460848dcf870e364228ac51501b1023601a808c9afb136c0298d7c9b9b02ec3c3887f103e14226a5cd4b0175372e029800700cd1e463c880ba9b93014c0c0815a9b8f19a42484dc59b2620826e1c2dd0669369e0c08da69b831e1c05d477d8efa21c43ea83389b7f014c0364dbd81761e1c43f877900d136ee23685769a87350c1474db9830e1f0a436c88710da1b726dbc053007201926dac3b307e136ce6c987d49a7734ec0364db18302038418587c29b5f014c0334d5380a600ec03347c380a635e441987c3051a003c0028d529af3014c3c0879d1af135ae6b582929b5b1d041fb47f390ba1fca6d5c221073136a602e82230ac205d23ffc8710ffd202e3fb880a8f131e2405d42339b2a08ca3c2cd930f090ae603e82b88fd7225444387ea9b4f014c0708201046605646bfcd710f650bde04080f105ee35fa43bc72910ea221c44247d190f221da3c7c78f01751f1e3e887c69b4b0a6c1cc47478e0e17543a34da3843a104a6d0c34707da0ee20f4c0ef03d1224644988911a55367e110840e9b3b13d406c47bb81da1eea6acc0bb1ab21f226cdc87f0f8d366612c865b0529365e43887be9b2b1ecc6c9c8710ef9364602a80bb1ada05823f4c8930fd1363e06a841299bb1b743948cdd10d536366c487469b171bc46958d898e5233744484d8799a220fa6a6c6dd1a9a20fa6bfc047013d35ae6b587be9a73015c6bf47bb810200fc04f4773807e01040fc476b8f761f0c3b587730ef2202469c4d858f1602ea69ccd3900d1360e43888049b031f0c41988089aff09641474d7d883611426bdc41b0aae115a3ccc1871ac91dc602a80e3030e02ec3c3878b0ed61dc43bc87991af3019400181588fa722043e94d77842e103a6bac0871ae713bc06c4d699ad202ea6b8c8710f3135be0738d3c9adb1e646b5c8710f1535a63c68cff02b11f5e3b987d69a73001c22841e9810207a469c479590fe1e526b3c055007203840c08d6580ca34ee05d8d3b0ef11e9642e87a49ac708742074d61864e103a6a7cd4f0f75357e10381589abb21fc3dd47a191021e8269ac0c11a69200643f88009ab702ec3d08d5991021e226abc321081d352e6a5878e9aab042c0b9479b8f3621743e04d5382b201946a8c7951a9f21fc3bc479391021e4a6a6c89310d535060428d409a970a346a4c7730f85351e195839c9a8b225442ac88710a9350e3e180bb0ee61e3a6a0c32705a934fe12c828c8fa31dac3e883349a7b0cd405d87d11a7721fc3c34d39808a027a69bc0c10186104a433c6cb0eef1ddc4334d358186103a699c6fd0e8a34c66698714881b140c266440b881a034c20542678dee11042e5853c84cb099413386ee9a5f16e411686169a5b05b41ce4d2b8dfa347a3ecc8870fb134a61f281311a4f1be41a483729a471ca430c8d231109349638487469a47221c41b4d218dee148c2c885cd026614fa68fc7170e8d347637b834b02720dca412c8931049346e1e383c906ae0b4a68ccd170ddd1f6e43c87da9a2f00ac016864c9a2b173c049824303ed344e135832905a5344619382d08ff70c941694769887200543fd887f0ed1343e34f85c109361332686c7170e861b24448889310c1342e30a883990ee21e441c4d09878e0f2c042825d064e0b4a683c56d0aca0472682c3df07951fbe43f87ee9a07031406a82489a03201c67fc85d0f3533f61ee834b06e133ee06580d1006133e6379865719ef1ca442188791111097e12f82610ddd33d628080d899e7171c2694cf18dc61ba42bb4cef805a108c212814b06da1bba417c87f105d33b6085814499d7171c26b4251817e0334126424b84a203041254ce9941e0f7c5644ce781a60932672c0fb067d18ae092827d006115ee19186c28aeb15ec37285748c4718cc315873c8c3b188c30e873c99c711842ba4ce18b9e0f9c39e4cdf8b9e1cf266ec8931105336e339832905a9336613182d099af21d4420c88710811f3639487cd10d2222a66ac5110a320362669c87319a3224c4484ccf87b62832666c5270a5200c2665c263064a0a7a25dc6950b6e12ea38ac6f10e29) (ReplayFast.packedGroup 6 0x39ca776c5cb0882150a775c34b07953ba629285429dcf0d2c1b94ee58e2215f2771c3491da53b86388839a9dbf148c2a04edd80ee06ca76dc86f10a619ba76cc5230a7d3b5e1a483749dab166429e4ed38e2205b41cd4ed1858e3412767c5c1093616aa766c5c31d813b2e3d688889d93125c2d54ec78e2205b4762c5970aed3b0e388816d0b2215da760c1c50b593afe282869509793af609e85429d7714942d54eb987be1cf275bc2430476036275ac13f06ed3ace099853e9d630cbc35f4eaf8b3218d2230c4610a793ab616386808777220c1a287e9077521de43b87149d570b1c1e24ea984ba0b4a753c7d110ad3a963ab83c69d4719143374ea189f61afa6d1c3270786368a74fc0571012360c6a48d8500160a3a74ec08101de036274dc7390e76133274cc5c10b613a5e02480a087f30ecc1fc4c5781ca03740718c569d2b11446f3cde700d13a4e10c80fd1bdd340602a8557110234040b04e91861a0fc2747c30d0f1e1fd41f84e8d8b9207ea745cde71b5d3a2601f80a09d0f0c8c742c4f50d7d3a0e08981f29d0314ac2d54e7f8436044c0e64e7d8d46135273dc38302b118f62cf86378c7a1cbc31b4e7982320d2c0e64e77841a0e1c0ac4e75889211e42df853e9ce714ac2de85e50b5539c60b9817b0ac206ca737c10d042607840e64e6d839a046c2d54e638eca398a6a5c07b00ae0c5c1048d4a9c0f192c7034e6b8b9a1cf2734c3871c110af618882bc9ccf0c8419f4e658e1e1d6a731c5931cc317bc31a4e5f885610a43774e5d9016113a72dc3e506e1356603e8313076635623e5c1490b9a07da15ec25907660e043e582bc9a9f09546db8d4f051939661a483709c170c447054e5789fa117a72ac05d04420362729c70d0eca17bc3af4e518f06208c2854e4f844605ca726c69f0d093916207841107c23912725c3811bb937e602e8df89c93172c39e4e47876608240db4e4586a20f2a721c321044a37c267ac22519e939060a2814d021e0dc271fc58f0a46099a71ec6130a0d38ee20b844e9c73042c0bd4e378026114271ac5011c610e2e1c9838b0ddd33d61978cf49c6737142834d959b2a08d2718c7591c5138be1c28d5e9c5b20343c88779101601a4003844e9c57155c0b04e29865e1b0a713c12904f600c2712c37b0811386e70d84089c47107c22f4e0b84b235746cd828d1c160af2710c54708bd387e12f82869b1b35243c08dbe8f9736343e54e1d881610243868e1b865e1d6a70cc70d0eb5385e11082ff821605ca17dc2ff0e720bea70ac32f0e9e103a17cc04701de0be40f6c1ed013d384e34f873c9c231d6419784109c1f33dc32a4e0d805604541b982868467096403e82329c170dec6f9c3af0811378e6c98dbe9bbf1a841804dc980fa0b746e4424981fa09226e8c0c90811372612b82329b8f109421186ee9b830cbc3a784109b631d9438685ef0eb53686444883b0c29366640e88889b1b365c6ee4d8b8302357a6bdcd490f0201a26b5c17d1b7d0e7e0ba871107310e5e1cb86e7073d359e6c084509a87364c034406d80a601b2119c309046534ce02b8d429a4b015c6b54cef8e2e3632667c04d19dd224e0708dde8ed701643b5488f8402359a315c1350c55223603f8dc6911701fc6f1480589da2012443c3171ba1221602c8d98910313946bd487f8e2e362a43cc0611be521c61008dc8811b08046d8407980f20232434c71b1b41217e38b8d3290bb1c5c692406980a601a2035c05300d519be38c866e8cdb1c64336466b8e3219aa32ac6f30ca906de03d81b6851b015c14642bb80fa0aea0dcc07b037106ee03d81ba88a70164229445180b21142246c07f0919113e02c844e88af016422b445580b21152148c05705210a5602b8294851f015c147429380ae0a4a0b0c05502c1056e02a815a82bb01540ae415f80aa057a0acc05502b1122e03f848a891f01fc24744bb8a0a12ea1b3c6f506cd0af603e82bc892301fc24847438e2e1d0a1dbc71b076d0eee38d83ba87731c6c1dc47458e2e1d123a4c7170e91216666789b48caf1bcc32b46518de61942329c6f30ca5213e43c884e904f21e4413484390f2210a41ec8871109205e44388168edf21c43b747e590e21f92406c87f1b811fe643f880c8fdb1fe43f647df8ff21f7a3e7c7f90f9d1ebe3fc87ae907720f441d481d907a20723d6c83d0f59214e434885890a321a4428481b90d2206a422c86910891dd644987749097224c42948359126212a3fbc7f7106920b63fb882c90471fdc41148339066217a3dcc8330f7120c642e88309053217441447e790ba1f9a3dac85d0f691db6440876c8ffb22043fe47b791021eda394c88f0e5122264468728910b2214394488391061ca2437c88b0e5121ae44487288dbb21bc36e477590d61b7200ac77500291dbe3b780148edb1db400a406581c2014c0324e098766082418983f09bbb015c6ee4d5f821201546af47478e2e1d1a68ec3dd1a39344e0428d128ff702143fd4d11810a3442053c081014d028e04080a286eb1be41ba43778df20dda252c08709490a7e02f829e85b3021416c42d1810a0b42169c08505a50b5604282d499b3021466c42d7810a0b5a29fc6f70a7d336e0428cda82e701740b9417980ba05e20bdc05d02f5028604080a0813f020404f40a5810202920bbc05d02ed05d602e81748a8b)) (q (ReplayFast.packedGroup 6 0x16b437683caa0c71cdc3968eaea0c3030c06282d3005e129282fc5050c29417637a871b07a221ba82dc6e70789416613982e8a0af0714816505586a20e62829cfb11aa941462c7853ca09f16642928f06a09b0f741e2406780ce00040068e8a83db03bc0f64e959d2a0a42825c0e30ed541266a88daea08f1bb41ce504586960f741e3504382f238e40d940a581e60292820c4fb065219ec35f476b9d2a1daa81fc18700d53f4612c8fd0a07b1c3429585f90ae540ee2fc8f04a0731d943af50378096052a646cabb07aa26a2628cc5119192ffe2e2853e832306445ff503587960bb468450339f321b2a818c6130a1540be12a831705193a260768e88833b0104085819d028940b629285aca057087c0a64d318dfa34c43a15029883212a424547fb84c61fea813c31707023492812c19301c236ba732c40f1cca1022811c69f0c92126433f5021810e01741ca838d04ca1bbc21780309fb700742108fd706923f6a80fcaff0b022c2235ec25b053d1aee35d80d70d793c2e16382fc98c7190c7a686ad1e153016602818718c540762c185851701406e34c86509fbb196c7ee50198b9e07ea79ac5cb0a85078e0f180a08c5b3cd430d46278c4e18b439e501786f63c8280ac20f2027155c0ad44d38b82134a808c5cd1db1403e1c3808ca01b0954146500b8d5a197a804c623036134e612c8d32984b0c4469c4bfb984a12c45fd4fe78e1e3f9a6cacd951b6d401e322868d0ca5401637486e30af1400e40787bca003190c3284fff862e374a7fec5cb1db13fee37e87429ff3126c33f4ff78d46027426b4ff58836122a7f9c2730d36195a74ac013000a3a527f8c7791002113a7f6c0d1019a018402e8fed0c093fbe030805d0a4615e27f6c52b0af1301e0c58c069fd7060c5ff4c01980e05fc6004c5f8326063c0c38c5e9fd30a543cd81609fcf017c02e83ff06a20e827f2c05f00ba0d241ce4dcb8efe201c6e5844e9d23080c7484dfd830e37f23b5c76b051d3f8e37486ed04d93f861ef83c69fbf09547eec319051d3f6e0a481430b9a14f27ecc5071a87350c41047ff89b612a424584390ffe20426f0c0d5018a37823aec70f0eb9337e1f08cde8213081c08481609faf14b47eac42f0ddd3f4e0cd81749fa30c4414a4fcf83ca05327e6c5930c6a3cfc66a4fcb89f619dc21784a488c317bc3b2858d0c6a148c23085729f9321bc429866a9f8f01740ba802501b13f1643a88410ca13f0e37f87149f83148c7dfc7110ddd3ef632286509f77085c7994fb98dfa1c527d9c3db1f653ede24d84d49f6b20744234fb38d3a022c437881b097d3ec638885729df31a4c35586451df219aa6ccc5b71b3212ea7d7c6a90c8e19aa6fdc0191bf53eb62cd8ef09f5701240534fa986661b2a7ccc84310c93376219854098f732041c08c7a990b171c7cc4c4d8c861bcc66e4c49990a31342548c48990b12b42588c849b4314146d04fa78a2618fa7ccc08701021a7c7cc4fa580ee06ba7d1c5cf09a53e862e8887e9f3f1b0c3434f9d8b3a14fa7c9c5bd1f253e6e03b81b09f33144c26947dd908a1f727cbc5c50b1a3b627cac6450ca53e4e04380830bd216ba7c8c087010616fc7c747cb8102009400b80830f9607c27c7c5250b613e161f18f849f1b21bc3bb86c890cf219c4374f8b90de21143284f899b121d127bcc71b07a63de27c3c087010614ac2fc85b29f0b09fc1814c6798ce16fc46e41d98102020c0e8c1d103b1319e06380250f0a05ea628cc6903aa316a0e8c1d118ce075462841d983b232227c1c5ef0c713e066468c9703a6316a3c2c087010636d203cc0351b5e1e1403c4dd1818e37427bfc0810106172412081f698cb1bc438a8875189f210441e86d50ca5076663281d9189d07460e881d318713df66a881589ef71c5c34886af107a22547ac4f798d220adc44187e9076d09ae134826b0ddd3dde377826b07953dd677983e701413dce271841b08ae200c2484f718c4218127b7c0ff0a353db6273841b0cb6115a7b5c65b08a93da62528f678b823c127b2c07f09ca20327b1c25504e93d8609a83789ebf15a4214845e9ebb182c2f04f5b843a0f0c0e64f598e0a1d127abc0fb1eab085c06c4f5381f63d4610c80d89e9f0c74176825d05a13cde10b8f369e9b1a4c7864891912221ca7a5c52d0ad610ac3774f4988b600c279fc05d1e7d3d1e2958ec09e8b3ccc06c808307953d0e25684a918753d063bb887a9d173a2c2274189988606246154f3f80c215d279ec4ff0eb53cee07e80ef18813ce626e8de708a93cde19084089e6b20ec4444f33810a0c9c06c4f318d3e1a02082c105021230b23b6c76d0ef51e2e02a878a9e5f013c0184f2d8eca1d6a795c5ef08153ca606280c30eb21b023e4c309066a1f2415c42bb8612095c16e82ba9e4f1b1c19c4f258436044c0bd4f2386920f941b94f21843a0f0c19384089e3f0f0c6884f1d8cda3c6e1f58f1985660f1278bc40f0782391278ac2b70d5632b2669ccd31a3d3c4e19084129e23170c39e4f0f8d5a343263cc38318f13c3632186529e17198441a883e9e1304c41b94f078b8a14f2782c52b0b59053608681cc828f053400c81469e071aac3a24f018a4a099a77fc32708213bf62f384a49df7149429e4ef98ca23bde42188569deb21bc3bb86ce9de703cc0514ef18b7e149429f4eef8936) (ReplayFast.packedGroup 6 0x325664a8cc30c26326264ac60d0c163252663cc971982183c663519186ae0d64018518f810602040fc518d86a20ffc3879126a3171c0c3808a80a3130f8468d83c9018641848c3c24f03ed46162c085871289460e0fa81f901de093a1d1d153151a0e8c4a85181878a344c3774da18b6e36828bfc4210949414629185cd20a145f62919050942f446c50b4f1d8c8e1abc78e8f58a2cb4594348868b147545ee8bd868f0d2228628bdca390d3a2d928bcc5cd026616742a251778dfa3c3a8bac6ad0d9145ce668913ea2e32c841d28a82a2df034c1128d1aa2db17542c08d30a2d70d441ff83c6a2d30d441ff83c4a2cf141404584bca2cb2f2434b8a3897b3022c5ec4a378c863d3441f884519a220d443d90bd201615347e14a2d946e1a5c3498a2c97770c3c69e4a3797761a6c51b51638dfe21da8b0c1730af9457e3d587af0fb61ca436b8366a2bb1b6c1b35127a24e0f128adc3d7141d456602280f1013d455e1e583c7064e0b4a8aac0d721d1454e1d283a91259454666b8714a29f0d447c148778de221da52ec6eb078919563ed884306ce297432a49d793ae2c82835c3a912912d5e346906a96a70e9c51f4a5d8866047c2a149d78b7226da4dec9bd138216dc4eb49bd8b7616e45ab4993932616dc2dc89bc935b274c57785bb1359274e2db85b9134d264e5a985bb13a526464c88a5d0b76264a4c8c5b70b7226428a6c5bf0a4a452e027804b0a85429635790a51a8a3d62685cd0b1f7145261a883cca28f1a6c41e5145a0de263a896c3d92259450e1eb827319f1450608f8366a27f1abc3828742a2430f5c890513d81de027a835c691140d41964218f0c9d831cdc8328ec109f641aa89dc86f10d621143ed913986ce1b6c329513787fa3cca89ac5d50e8544ce0e484030b5a1b943af51318a563ec2897c0d3048d44b61eb89849fa70f840e28fd2a123024c0fb909103f144ae29591298e2205b42bb51278ff64152892c047014d3f562168fd4a24706d42d6512184e643d288dc68d2235429632386af0cd541be1ed89ec968721ac421901a84d32d0c83790610ff6021c1344fd38b5a1b7c39e42699d820f840e28f4703ee035c06a849d19f616b40fc8d1b04d21b947e990a4a23f0f5c500511d89f6036250bd11d0d361a6450b511d945a1a745ad511b8d221a3c50a506d848205223e6c7cd05d12d0e015802d20d9271657f85b9135126ee5a189bb0b6e27125a1c5b90b762d0a88cc0470141445e4e785bb1699445657585bb1351434e58490d31495444e3ee8366a14f429c4c7511189de18d2887c68f221b1a345785077a0ee225a885c68f0d1a2d7a884c68f0d1a26f2883c701162d44161d28a8ea20710bc32651018a66072c2d650ff89de129287ec3ff0e1e1d7a76dc68f1db543ee21384f70949416e82d875ea1f3167c12350f78dfa1c145db50f58e32191434690f399ee194a7e4c7190c8a1a347e45053a0a615d2878c70d0ddd43be23f8ff6a1db0ea44a35099a1323eba875c1271bed424e84989aea1d3035420846178c2e20e641c8714a12b425452a50e78b96111c75e485790ae210c7de50e58de21bcc53950e39cde18e2870c8f5074a22ea86fc6f10dea22da86ec6a91605436e1e88ac6a1b30f4456450d787a22b2a86ac3a91285434e1d28a7ea1a30ea44a650cf8a5a00c2751c68d1d45433611c80d8a12308fc0a4476387fe1d8a841d08321211d8e3878762a197431452c50c98b2a15ca863c6e90dc615ca42fc6ad10bd43161ec89b69d973b2c0ef50c38c861a4c7c550c190aa42fe43186c89db7191c76d50bd8e0a1ab43a150bb87fa0e6a85ccb350d5a2cba85bc3d9136942d61ec89b8a1670c5c6fe50b180620d64857c52f0ddd42b629781711dc9410e82181b0a1571aac69850a999a24282853c3a5132942961ce8410a147214c44c874494d71bc453550a18d5a3d6284fc21301b142761ec89aca0fb160483e4edb8e323b6a84dc717107a21d47dc50999d4e3f0a84bcef70ca542561ec89b2a12708b44a4509194820f544c7508f94960f644d4508d9656422e1d28a84a113098c19282d892b716044ad50878886135a842c68b0d1a2e1a1ddc3d10e360eea841c3d107b2266a840c3a5151141fe83f868b0d1a2ca283fcb270d262cd283ec6ad0baa34c283dc3290d8141e6109824ca0ef1f447dc4fd981ca3f627d9c5bb1f6539d60278e749ce3088c7384e278506389a6acc2091ab101b6072806c9c1b042c706500b8e0a402a6e5c0e51b951ffe20c87fea0eb14ac7634f2781d63c9a7aec4df1eb93ce60728f389a03083c68043f986260fe269fc30b1a7d3c2e3508f0a9f83082c0dd4fb78b823eda7c1c6f71f813d8e01c8f629ed713ac7b54f5786423d5a7b8c2191ee139ee3b28f82911b083473d488b89ce2232442c4e3111520161088804862b0c54442488180b2220276ac5c51da9419e2e19066a0af16fc82b502989b640a27fbc5cf1fed3f4e10a8fd288c31c342304faf8d163eba784c3e51e1141ce196829e9c2308947084f7581e63dd27a3c5c31e8d41361a5904c9a2719e46894cd9864a3362830d06120de028a838c4a50a4a10842a14ec1894a00bc2168ec105ad340e0d18d02a0df006c00e906d85a6035c252506b8e6e1cb43ad87610dca0f0c2d650698cb61daa833c1c50b5d419639c8737038a))) (q (q (ReplayFast.packedGroup 6 0xe8a845c0170292463a836c5e91d9939863b28e609e8f17947a3506b908242fa64ccc9904d217241f0915703ee07e400d906ca03f0f840de91a485d7476c1754aa78e0e1c245534fd38b920f840e28fd3078e0f2c68a85e70bd63cca7cec3e1038a37d41e383fb07fa3b027cacd8921413b061f0919d04d207148ab8d150046036424985e720cd37d664c82690b920f840e291d722de3bfc11d91c69a370f8420181bd078d2e7e1208b578a2637d216fc6a905bd25c628b850f01b11326134876507c246742e481c50bd20f1c8ab913320ce3f4c20080231d8234548e880d884d309a42648b1892d3173429f462d92e216145cf455b8b0225a2264cb5704d23e542648b5704d2156c690862d104f41ac528462da12e156e84884c99a362d5c264862d04d20f847ce8b8b16de07148ef86fd0baa0f1c1e5851d0dca0fac3fd8d1f112e209c2ad814f073925a62c389689f3b16045b74d1b9a3609a45ab8f9586a20d2c7bbd08b14a1346e1f0918d1a362d5c134908a9a3709a452883e1232e407a5abc269165529860998f9c84d309a4530834b1a362d5a530c26906a20d2c37683e1038a170c5ab91df1d9a16c42fe8a6102660e8c13486ed23be09a41a58b5707c21bb40e28ecd0bfa170c2d88a61026617fc7c886e70dc222c48e991890ea21a9439e4d1b87c20d2c69087cb0b9a0d441ac83570dda415c0e285b1235217ec68d91af027a033c0618031049e125c05181f694c317342a181f9098e41c2134c2690c5b415c8f985f91eed09a680f862d06ba0f840e285c314c234241e383cb234e09a41fd87fb00ee4754158462d9f2a18b45274f778dee0f8429281c523e63ddc3888e049f2b425c3168f95163947a60e283c69f2b18b47ca8a4e94c329847024f958d1a47a431683e106e209bc7ca883f19a2212c78e8b7aa3e316144ba51e9a3d218b484b8a4ea3df10fc2a151e98c5a407c5914dcd81d2373287ac58114992d4e5a9892a8f1b0c343c6462d87c21324316871121ea1bdc29191f6a1eb18b4848c4c9236e298664c83e1038a14ac7a385c3078e455c2d885fb0bee0fec00d8023005e12948488f448c5b47cc8fc862d23de280437e869b04e62984533c58115f929868f48b048c5b47cc8fc91b713de0f840e283cb05660f1c1f5869b14ce29842ea862d0d5e2992264d0f50e7e1324702c3e1038a47c47a344c9a1ea1cfc134c3e1038a170c8ef83c707963bfc36f91a5042e16bc13481f70992381287ad0f523f20f8482b81c5235247c28fcd1f321e947d61d18a58a3df2c2437b83e123ea47bc0e28b090e7e0f8477f91a520ad47be8fc91b723de2c241d18d2123e547be58485cd14ee071481d91eea3f32c2437b83e123eb47d4291871123ef07147bb51f5961247ce0e291eea3e317ec77f51ef87c20f1c37b852520ae477c3ab8f76a3db1a348f451eb8b1e3b628f0c27b050600c28e1c1e106e544168828a5aa1eb407c5854b578b86071480f83e10dda1b9c1a8835923be3b342d887850bee17ec8d780cf01862d5c6a284a521f600748d580a303ee06a48f04d2d8e2234b280fd0f5203e470c1f08a51074a463454251c387c246341a58a85074e3c244a450f59656407e8d4901e85c318043ad42df8d361bcc16f883d110643d4431884b0d960b748f242df85be218c42088551f2a0b848f2485790ae479280fd1c316122bf45258a01160a407c38082730d3647a638a8cd71f29479e4a191d9874e29fa8eac33f01e203ec0fb51d38b9a071429291d30b62439c8ec5183817620c42ee512786a2449a64cc3e10056326284bc3e1232d35162e181c507c2125c8ea919096af093c8e3474990863d32316d1e51a8a1d22172c5050c590b7e32286cb05be0b9484b91e4945b2d5c5164d1b87c207d48c180d3042e346a851d0a323cb191433651e387ae281a174c27305d2476c7ca51e1833615e27bbcf7722ad09a62e181c504d216ba8efc5c3038a0f8476685b1234a46828eec71919ee3ef28edc7cf1091476624b9190a3ab04bc04c81f8a2df170c0e283e1233a3bfc11c916f23a9475e2e181c507c20d2c822919d1dfe45bc10b91d58b5e13240fb519987c246628dbc3e1038a46da8bcc44122f1474e2e791d107c246748ab83cb078e006c011802b064e09ac20180d90a4a42428e8c5fd092616ba8d3c3e1234e455a28ac60108ba15d2286c50d0a293e3e2e681c51f1d473e0e29194a39b09bc67e4f118d4a3c42890cb01149628043799120a397397c22f51c98de643d28e3c1f503ee01140a451c5818a18128e1c3e1038a0d2c8db51c181aa146a8dfc3eb056641328dec52d21e11036244840ca37714b437751b9891210cc26651b79a1233f28dac5d5217946ce02481f89dff0f2c77f83c6a34f006c01591a6a36320f444a8742a35f104468d51ad8e2e1c645e54f4189f212925a4d1751e823f0a50fc5d10c29284e509869d0d1e287a509cb490d22284a8d5c1f503f203bc05151a98bf23d1a8add15b14b12a7e38186ff153d338e6aa8ce2a34f05248ca51a5818e45ba8d1c4f3092613328d0c4f90c09007e041801f2325467e8c883c4a33b020c0139156956b1bf438186ff1569466e32386a90cd946661a59197827e0dca8cac3e123060f1c10b81f4a3270f1c1e480852321330e041808507911f2e05e80c7049e1f2a64cc1c122ad) (ReplayFast.packedGroup 6 0xd141e883b89687167477848c98cca1afa462c26f11870ccc15848c187063292453c06100be01746408c770cb631f244fc8e1074a0ea446288c9113e1c5c2c88d21114e16e41ec8e8f086638fc46088c30c861a645a14fa98eee3ea2913c05f00ba1bac371839c8edb1db403451e58aae00428ead0e504de0acc17e4eab87be3aaa8a2cead058e2972756c6a11d5942d685a8a5a98c71c146314f27861e3c9a1fcc20907f134fe1c28d3e96a702745a9508b87ca422a855c68d215544b62e191d4a1cb1a348f2506f87b241ba7edd12d22893ef63468fbc9e170f7c7854fb78d3e3eda77dc5bd244d0e8e2e183a29dcf0f747734ae78e2e2b9a747c5bf1df53a2e37a90e488c31714230442d885a3f6a6b4c0551ad1372e1018e8e9b2b0c8c19f44d181c23652267c4d10e6e133a6b3c381205d21c632d8d671fb900460c08dcb19fe21c400880031d15451e3799146989f1bcc62752478eca16f4923525587c609fc1b8525387c61cf2928c34f06e5493e07e8d9ca49b166c5ff524b84fe33f2924c3231ea5491e2f4863aa48b01dc0b68597035d22464488fb8a30f020c0409186a487020404384d4a483020c04385b0a47f46dc857512982ca0e7245fc3a5117d39160b691290dda3b8200fc3e10106021406380c91c8a007a076c0ed014548f690585b0a477319c0d85171a2e2293a8fad1d723e948e637586e3073548de14c826ca46b0a6c2075233844a103a8ffd19123fd1f2e2e6918f02661f2a8ffc5cd199a47fc0185231809a0522917c0310382464a296c52d086148b60b3811ca4570d4469651bb8e2246ea914c1330482166c31c81f10b4e14fa913c5e51e0948960998fac95cf1c6c38c8ae6a4472e042db8b4ca44304bc0285187817a031c8c35189a3122e0a905c0872415487e11283c6a43b46dc7df521b89e618121d1c1c30745486618e82d49f7f14ac7df52179b7216ba90ac31d06461a02909c31d05a1484610d8174a41f097416b4c05980a063c0bf8c0ca41b086c0898172a417108401852098dda0dca903c39d073208840ba4a6b8dea29aa902d1a10b611b1619786c4a3ef47dc51e5203892e13321cfc39f072d48067a085b0837f06fc2d651ffa19a04ac1f081c1023a07d40d19194a3fb0f4c56551fb873a47e608b86eea3ef2f2c15b8ae8a15f1c4485751f3825200c28e9c34d069e00c2669c6fd1f720fac66951b786a646da8e8c2230361470e295850ea36f0d5401851af8e86469e3828b30a34b2b241f68a8c9b3f0e741cc83271b3d46262db8b4ea2a7132458451378e2214bc1aa86eea19b17346668031025614fa7d1c09d1f4542fe0b68396a11704c41bc506d9f621c447e9c6ed07313e764a98b3f0752296a1ddc6f507753cfe120863695671c145594efd956a1c52033c05900cd3b0655d83ed14fd39f608781110ddd2a9e37e8aa69beb031406a824e9a8b08643024b9f847e43325a9c5cf1cf9143e2e185aa898709646ac43a38a6616b211dc5310949008e174857f07460d4413483e1038a08ec68a83cb22ae0f1c2878023226d0b262c2896284770f840e283cb22ae08ec1648ec087470ba41d184c3233209a42bf83e122a615fc2e491d116a5130e1d182e904d2479c12084c30afe17242898d4516ad130e2bf8f01098615fc13485c907c22e7c2f78e531cf63cfc2018401048242fc012908a973f1d942e48b9f09932bf42c28942898715fc1a58d1b07c209a43b285c90a2618d431f85f30486470c77e43a385d20e8c264857f1e0215fc13483e109861cb43958d450c3a188c6fa86ed1d99130e13485c907c241b447a8f9d0dda1b848ea84c30e793e761348f9d1fa5351613485c907c2071411d8eff0dda3b348ea8625010e46bc0678d44847709a41f091a5047618da836c57f231209a2264c26909921bb483651898b9246dc31f4efd878e455c8e983ca9beb09a42e483e1038a37d40fb861d098a419a1d1c2e90afe09a428983a3069609a41f091890c6e407c77e5189869609a41f0823b1dfb071477f43a386961322174c2e904d217248c48efd0dda0d448d3853f02660e8a82bc5791c9e15ca77ec2e920ae3bf28efcfb9220e1c528a9c5c922a647466908133048247448edcf2503e9415e82b82e887470e8c8ebd15316a54676159919ca3ab07142d85189a3120d4417491d51dfb09a41f08525038a455c0178efca3ab0ba48c4835120af09a41f081c520ae0f1c8ab83cb1a2a407c2f391d380463cca8e3c23b03c23bfa8c4c2e90746469c8c48d2123e9462613485c9238e462479291f523a304cc0d6518987c246240fa51c784d246de12091f49dfb172482b8efd0b61469e174859904d14676244866ea32f030c0608410a31304cc8fa5121848218fa85fc7650b9225c431a863f0be63ada855c6450cd50e8e8cc82e996120ba41a5835119320ba41a586e10dda2c2413485c907c241b476685d121560e8c85f50ab94ae42ac52d50818642104264cd08114a90ba68db83e1038a0f2c64c82b3011228b4890872714962c141748a00a2434484582516fa3c20dc285fc6a50e7a09a43b283510dda17241f081c51d9a16c42f585e70c4a021c25281f7235e007406180a2a12f164c7d34d4586960d6437683e1038a16c46a291c6a1232a9c59f43a386a21bb413485c907c2071476685b10bd6021c8d780cf1a8a)) (q (ReplayFast.packedGroup 6 0xc6495b44c1898245fa6f7c4e309ba30fc62080871bdd4d8e69f8c2aa6c336fc5f94dd3985606246e9535f8e7e18123becc37061e03ac95b8c330d8e0a8c61880390efa01a29aec2a7055a30cc4388c30a6b731149acc5a9185934461de83e71a214d5e27080e50d8e39446df4e159c2a33d431a53558a7e32940a6535386e2349c0258144a1af435c52d5351928229241d48af8a69b20f49a0d341269a27b29a7c58716f13e6e2cb8f9aa69b4d041e98a40a6972a141f68ac09d8327c44f983ed142115962b2856b04c931d67608b0a980f301c60b818718e9301e0cc8c06a693469459f46638c86198a99dc3df2675286e50d8a22a68f15c43775345a36e3b829a1c7110aed06fe2e181bea6830f5c1e889f298db173c26644b1a68231b42588c40a68312dc2548c3ea67f0c346de4d4381ca350c6e2533d840215440af503189ba40c203cc0dd00f1052e022814aa51301340a54dc589524a22285c0e50a1637146d7533b9a0a08741e25339847a18da99bc23d0c71317e1378f0a980304640e6418d98be063460053358b762d1a999c13f07ca17348c749018262463a172c5b705c923fe47f858112014cc606380bd0499186e282861aa65f021c042808307920f3439d86ed0b613e1604080851f094cb62e487c6a657228c1d488b4a6531e140ba839aa64f02040428ddea42f032c06380870106485a992c081010a1cb439883029f931bcc7e44ce18d463382991c59904cd4c8604584bea63f1b0c341531d810a020c1a88d04a637181498cc5bd0b613e7e042808307fe452211ac0cb0192021c0428f9e83a7074c11a5317810a020c1ef83c89dd7021404183dd1dd54c5629585b2a62709fc8455311824e059c2c881ae8d1f1c6434785bb10793a6601685311d324a7e94f85aaa61f26d44dc90a1136145468a88fbc9a1b0f7c17883210796087406c46118b72271a304c7230c121844686530d87be4c2c161919ea61700c40e59192a613124c2f385aaa60f0b1c1ef8f0b260b0c0c050c0f101414c0e1f1827f05f938662fc8e1890cf1bc44334ec587b616e441e416b82d63b12980c6930d954bfe3078205046d4bf61978680a5f73d34330826f25f30a2415852f78bca18d2832c2890cc136ce6d98f269f9b0e945404d4d88ba15e21b2c25505210d8e1b1836520ca21aa399cd4d0ca11cae399872b1f9a036297ac29f05613e2e3218f8aa3bb1a348ee4fcd8bda3f32979cb7b0b0e2582978c17325df00ac14f52ed8a324bae122863ea5d31c2438b83ed07aa3e226c3cf031b0e401a93bc6a924ee3eba973c33d0609475619991d49cd71bdc1f38e6aa5cb101c0ba52e38dee0e641ce822123f63e0c0ba52e19d324b7e81585aaa5bb0b0c68252db8d4e1b2296cc045014d48fe91f8030a493140492452d78936419a96ac70d0c061d7a90fc21f243d4b4e2e085aaa5a316642244c0b80a6015402c8c0aa59f1cdc39c81f6a59b4a9c6db50eb8a4a0d440e590eaa597148c93ac71102da15e2076c5cd24e900fe01f80ec9d87148c76152c99f2e17142c692c7809a14f2962c6ab0cd94b0e35082c707920f1437585a90d094b0608681110b594afe2e68542a57b0214194924ea57749a44c14fd38dca3f4a95ccb3315860fb454352b789d641a295ac6bb0d7e14043af52b386520b62958c5cb0a894abe31a80fd0c7130360c18193032e3032956c26b05a14aae10e83c31cd94aa61358d10a54f36cc19a4c71840631c2952c59917fd4a8e08b817aa2ff13bc8bf52a1891216aa94fc21f03993fae1118178831b06341138c5f1fd51f2612b82dd0f91372661b8c311b9230d294ec2011afe0562663c07d06120b7469e48c1870a230264acc95198d48460899210a53713dc213845ea5333a7c228800d801a004c69952979646254c11689b88c2b13b427086148d6b13b435a529589363a62949c5bd0bd216b2948c10b02ed44462f391110b554a3e53e83a514914a360b681b0a51704e41bc528989b61422943d1d3006204941b9528587ba0dda941c69325031bcc63286d30da243ca93fc1390b3a150293ec13f1e4549ee1598682a4f31bb437385769437249c2c38a1a8d9b1aac83590068957225444c8855107a1ddc7d784ab0d9949de25486c8a4eb333429e527389be08443c652718e7614fa937c3eb05120e62936c851113149ae25185aaa4d342846c38f4ca4cf1cec31d52658b3e3cfa931c3d510794756322884510a6475432950c1a18219aa930c04f2415470e2fc91c2a0970c2c825525f8d322d9292ec2cd057e09a26b9c213010603f46b9525b842607326f4c0eb1bd136f60298dbca4b30e146ee525789ba473e2a88e3a9bdf03e402d82251bdd41ee042832501b140b6271841b089d38ae1078e2a8873105c21c489d8cf641ea128c8f51162236444e889f00be01741d288bb073a1bb412848b78b7e40b2128c59d00ba016c0d88ca504a122768e7889d20be22da8e7c8a1075223d2870c0e300d1437e3bf8dae9b331a546cc4cd38dda0f1a44fccd311c2437c47a85811162237c46c87110e1a227a752c6e70dca071476683e11d49334e47a88b119a623848e788df0baa23ec38790e0a39f1c448704cd380be017445883a511761c3c1cb8cd311f5417e1d488b09d67170c8e7487189d609544384ca58b9a3aca63ec5b720bd29862e68a6098ef) (q (ReplayFast.packedGroup 6 0x7f46b2807b185a086c10e93b2a76f09ac16c53b39ba630e29d8c38718711f563ea93b1185e005410a939f17e54ec69da81930fab4e4c3ea80e781ce038c6e1cc2f002a2fca3eacdc30faa364c9d94dc3a7620a8c6188ccb186a0c246e1501383fa088410e8225185604148098c44a7674ecc9dac2a717e54ece15282a3186e30c40718db6a7630a8c61893b12725357e10a82131856357c61653b1854e2fcc01c837b03fa038c6d787790fde1e549cd92cd18714e6e10b8221043a30bc9cd8c2aa59b038c18692cd07e20b6c16e8c35075e33629d7ccff0efe36fa9d6c2a318614eae0c38bf2a753060c61753a789be36f29d2c215032e30ba403c831100d4e8e6218189032a085461753a1832630bc10a939f830e30aa9cecc2b042a064c617539b9b1630b20a7c227029e30e40d5838312594e6627f845ea5ff03ec6fc40eb865a140c15382a505462fcc61b8c57186200e47e38c3d09ba4dac3bc877f1b361fe43da939701aa03ac2808c2f188a064c97f5397986e0cb435f8665057630d48209395987e106c2484fc78072140c2328fc7187619949b587791b361fe415d8c35208230fc25884db083212329c9c2a5186d3f1e19684ff0d7d3a0e20d845088cf0e0c61540f588de30f200ac471187a005461c8d4b26de0a9c6198fc7188e0ab4618848308fa0e048068c4118761f1426e8417101603d42274015854e085c15782ad186630c412a8015186e0c2c80687c510163f1c623832f1bde03d471d847d187507ce2338c40834311bc621401598620dec6198057070a30ac74181f3034230b4081817908fa11c4241807b0a8e30ec61e8c41007a137420b8e5d00294e461d981baa71f083402a83871fd236146c88d97001e0a527f4c00900163fa29c6c20104064e2e615838f187147e608a91f8911f014c447880d185607fc1018c2d18720e3c792538981fe310426d84dd09be30fc61e8c45270f15b494d53859c6a311a6f9c17d030205cc61542b986120b746f982b8a7070a9415393818efa2fca9b8c5470aae4dc29bfc48517e54dee3ca8ccb06f60e3c615818702bd4de62b68c44a63708943ac867b26354ad66fe8c329bc7199416c4d8d810e30fc2418c4108e238f461e40f780b603dc06c43f58e7e0dec1d783ff07ea30e2239cc4508e6153462181a3185e08146ae81a506f605f402980db1b1a30e41c78c331b7e1dfc3da8de3101a002c1464de3840a036c06280c1017e376495a8c409b1b08143f781a502ca0dec0be805301b603049bc8d8d186e03fc620860f046e378c3d9537980f602c40008c2d07e201941d78b0d839e0732239cc4502da06944008b0d185e018c0d9817d01b6113c00384171b5e30ec3bf87b526f211cc6205379840a05f495ac60f046d2c3679d82450346310c305854d16193636101830d10191fc68208c348f7f01f41898d8488d71afc15186651b9106960b4805d02fa0dec26c81a517e611ac9bd87bf187a138c2758d8d187e311c6198087065a03623dfc16d26f2187e2348c4088d705b42359379188111ae0d28bf309b205b40b48bd108ce30f43df84e909c613ac6228c3f188e187c3f8860518661c3c3a685a5071a0cb43778677256906960d2846a912711a461e47f180c602dc05c84d90a0605b40b4817d06f61efc61c937f185e06cc30f86050e7e0fdc3f88d931b2e224a9bfc05d1e7636326ecc30b062230dc6ec8c34a6fb13d43ac861f0c091efe0b6816900ba136427184e909d630fc6228c47010e1d6467a86050c3e4dea235c1a126fa31043df8c3908d630f42758def065e311a9bec16d26f14dee0b6937b00e606ca9bdcf3b26f313749acc4db187a4a6c61f47bf8f7e03e40d947bf8f7e06ca6c6c0ad0172136427184eb187e311c04380d9065230d412c8d8d05191efe0b4805d06f613642358c3d09c613a42758c3f188a311c04380d9065a0ca46198c350f7e4d629bbc1a31b513cbe6e38f2ea6eb017c5e88db71b5e30c4019825b007600c46e38c3aa06305f40cc8da9188538f6074841b00b2136c03f805b055e30dc9b78e3d102220846c28203040a08040ff8c39188a30ac616811326ea40c462181a51b514dd604184db0d8e311c67a8f2926e71994248533f871e30ca978c22302e938f626d80e900b201fc9b78e3d188a0814307880d103e4cfa71ec4db0836360c228902d0a8e365c02d8e3d040608040ff8c39185630b40418f2506f60e3c619865b1bba311c61a875919ea0f0c69a4e3da6de016403f84db01d2203440f848501d2136c62192f11c794dbe185936ea67f137428392f188fa3d0a075c059186e03ac01c80690ef220046ae92f118660c2c12a917f051a311c1bd850109f6311461f8f65205a083c105854718563c9461652f1986e03ac01c80690ef2200426c877d188e140427d8c45187e01fc81685470aae15346158c4303464bc4908838f185a30e4104933ea6e305ec6154def89d237bc622536f854e30ca9aec665057630d27e3d35d08fa105c61d4d4b855e30da07ac54726de352c615821501e9352e2a8936c81eb03d40d0921102f23f1c616837b06460cbc194832d090630dc61c8c351866310407582591a954dbe2808c450a9a4db62428c42a6d703940344d3980fa34e29b4cf2709063102793d3670faa3c9a9b3c65b09d6360c6cb845126cb004c7ee517f81d6) (ReplayFast.packedGroup 6 0x38ac0ac8161188a151c2a88605188618849d440ab86f602c405a80ab02060a9461b830d18720e3c61593b5030e0412247c02d005641cc33b8355215e4e621dec3c318590386299811c81673f843fd83cc81630c1c6198319188e02c435f8c33062230d418b8c3901660f0c0168025004200648c880b10632311c0158bd10cf2038462283bd0a5e42c42b7811c877b14cc98d40e198660c4461a8319188e19ec61f8665062e30e405983c3185a0ebc1858c37001e009418380b101ee2fcc0108f57185e367462080b902063f043d187a91b262054248848f000e106c7a18c3d08c6038462140b398660c2c61b800f004a0c1c05880f717e60c5c61c80211eae30bc6ce8c41062230d418c8c47017202ac016802b17a20b6433c84091ac20d5485787591b1a311408b93991856479461e40b198660c5c61c8307001e1fdc2078319188e13ec61f84ff187a106c2808c45004236746208311186a0c2c61b8317187202e405980b1020600b400c8025075e46441e183bd185a3f043d187a9102a12448148665187640d461882550ede00e423e8bf28fef0c6462384fb187e13fc61e841b0a0231140108d9d18820c4461a830b186e0c5c61c80b9016a02cc0588307020600ac39f86b705a60b6417683af078630c461682551f821e8c3d4876f0fee00e42ef8bf30c1e357a6cec319188e003c27a8dd89b1b1d5433c86ee9b1713ec33b8f688bbb182c26f87f708ca30ec28585dc8bb72fcc30584df01d2119461d8d530a161de441785dc8a17018430580e9041608141088c2d185e30e404181991aa61e0c4118589084e13dc7ab8c3708be151c27b803b0c16137c0748d530a161de4363882f188e38a439f85da9af3014c30584df01d2203440f8589084e13dc71091829ab305f40ba4b0d80aa015c99f8c2a905b138427584e7188230f461f808710f1000e61780db030208041bd800f1af21fd41fa8003020b4ebc0ac4003830208040818003020a2c3403247d589c20c6c6c2479f986a30e43bc8d5d1c951e1e32d80f48b1303a42818c3f0962136c283406d832a01b2145c3231b39038607081951b5d086e4428c3481c7038c07ac2a51865038e0718bf309ba03a402c800f0cb6311c28083230d7e38d43328c3901ea375c06c8c35010609646ac8c2c81eb0c5c02e8c2b041a37f2071c00f002a30bc6c68e3d187e13e46ea80f718660c8c32d8c468023080c11b400f81c631040748011187a1f54619800f09be31141118225043e08646158c39185a30bc1c380f517e606046c581a199fe1dfc7ae41859aa630ea07ac011187a06843ea8c3301c6310400784df188a089461c822318560e1c10c8c2f043e04140748613030a4a72007c0e3188207f46e18c2f001e30e4110821d044a30ac0828c450c1e060c07a8c430a9e056c3cf882d0b1103d63c38bf3002203d2007c0e3188203a4145878717e6086c6e18c2f002230f43ea8c3300ae07f418b80bb0f6a003c6158223188a183c11b846f274a310a007c7d51866015c0718c4101d2086c0fe83171b0a365c0088c3d070e0a54007846f1ad238ce0c28c428437038c62080e9002230f43ea8c3300f602c4616821b043a087c6158c39188a4e3c2a781a08f0f370c61780e3188203a43ea8c330f0e01ec0008009185a086c10e8c2b187206048248e769c5f36fc3bc87951c5d1e1e6e18c2f01c631040748011187a1f546198fff188e119461d8787062e0c4461c8c35044a4ecc8208c451aa612c43078e328f0f038c62080e905161f5461981fd0f0d3ffe0718c4101d2004461e87d51866015c0fe93a1063236146c98f5d9aa635fa6e1c0e3188203a43ea8c3303fa005410a821717e630ac8598c3881d303940748dc29abf0054617428b802230f4145888788e22fca145c8870faa30cc18b828b18724ecc9d7939a910f004461e88871abe35fe2328c3a9abf00ec9d14887802211b461e401181c631043ea8c3303fa13740088c2b0442086c1118215187230b46228c2f062e01ec0748d5f17e6221c2a68c4308f230ec01d8dbc910f1f5461980111856088461c831703fa086c616807b01c6310410a8c2f01d2088c622805709ba02ec4188d851b06183c06a80d3110e17826afc0e3188213740088c2b043630b403d81fd0faa30cc02b8215185e03a41108c39062e02ec4188d851b06088c62280d501a61214621854d1eba221e7b5873f0d86311a008c0e3188213743ea8c3303fa357c6218887185e03a40088557188a089410f8c39185a041418b838700f635a40c0937e8023038c6208887185e1374074801117e6357c9b6488781c6310426e87d5186600541098219042e2fcc6168c45187203942ab88869abf038c62084dd0faa30cc2a88d5f185e0054109821717e630b461c80e5110d357e0718c4103fa03a430981851afe06143ea8c33267a404c9d840e381c6120c5f940e381c630e41128c4527660884615821d020a085c61780e108ea11a461d8c3d0076412480a40e38faa30cc0fe831701c630ac10d8223042a30b46228c2f00f603846af939d0f623ffa9cec7d51866015c0fe880d09d2224a7ffc2370c1a11fc6214d5fa73a038e9d087d518660e1c18b81fd01c6357c61780e11bf9038e3ce8d490faa30cc1c381fd1ffe40bc0718c31055630da9d9c217044230bc0c08c2aa7474e8c3ea8c3300ae))))) (q (q (q (ReplayFast.packedGroup 6 0x6e461e8115041631141d8c56d08bd04560dc8c3d076230fc0898c2d00f60454055929b0ac6341c232846908e2310c6228c3b188235e45f941b98372311c0128021001e02c406c80db089a30cc0898c2d0156196c27584c2876306e462380250042003c05880d901b611346198113185a02ac27383b1187a196c261c4c3185e07fc94c44c381b60fe600a92b717e50ec6058802d08be0ec439f81b9188e139c0128021001e02c406c80db089a30cc02b8113185a01ec08a80ab0a8e341c622820b017620c42f143b18372311c27380250042003c05880d901b60fe461c844d1866015c0898c2d00f604540558103076230f426181711a0e104c62283af0416356c7e044c3876230f405883b5805a117a1d8c1b9188e1134619865b098506e600780b107f230e42268c330226045c08a802d17a20ec433386b1187e06e43f986ef0cf2104461a837b02e237743de880f076906e600783f9037230e2358c67703721bba333c3b101620fe43628c3889870094010800f0162036406d844d1866044c61680ab09c64a640ff8c2f002a1dac5f943b1804a008400780b101b2036c1fc8c39089a30cc02b8113185a01ec08b81150156040c016802b17a21cfc3aa87590dde311410583b1187e139405d878f0f221e944188d49102a3f042f183af0a8e0ed416c8c351c4a37721dac66509224e6420d8c3c876319dc40241b98eaa0e4c20840b1889a30cc35880b1186a136402b8113185a01ec05581b9187a13f427b84ff188a30fc623820b0cd21e4440a84c28373113461986b1016230d412c84d900ae044c616807b0156040c5e78bd30ede311c28084fb188a30fc105841b017636143c88d330f4a360c40a86590cba3f040dc902d0922122c1d883b50aa6199c6ed476f84b213640898c2d01563f7432d87c51a72202c10587d3188a106c27c8c3e8d63044c08b80e90edd02c626c844d1866044c61680ab0162082c0ff8c45185e140427e8015188e30f48348bf2816313642268c3300ae044c616807b015602ec3c78d850f221e946a48d83102a02c462386b109ee30f432d93650fa7136422846b1822630b403d80ab09b21134619805701761e943c888150162311c6c28d83020600ac61f87d305b20ebc7e086b08fa730fc26c807b0156015c3c888150cca130a358cc4509fa30f432d8e8289871364248841b083235fc61e40b189b2040c01584ff0a0213ec61e8c45187e3f0420d80b087f311346198057022630b403d81150156040c01583eb04120fe42ef87f70f4a130c26c84ff0a0213ec3c88c3d188a30fc40a8fc108360ecc3e9849089871fdc3d283f90bbe044c616820907d611346198117022a040c016802b0fe61fec61f84c30d611fee01683f9100e1fec61e85df022630b403d80ab041211346198057022a045c3f98791102a1fdc3d283eb020600ac20d93730d631ac49c88c34900f0fe42ef8113185a01ec0558209089a30cc02b802d022a045c3f98791102a1fdc3d283eb020600ac5e88c45100e30fc7e083b3186a1ac433c86650dde124420d8c3d0ae24e62403cc2d0986201625285c10b59130e02b86650cf6130c61a47f397a21fcc62284e909ca30f461f93991b164d1a3f9cbd10fe61fee2b693988fef0fe42ef8113185a08242268c3300ae01ec05580bb0f8231143fb84dd09b630f49c38c3e8fef045408b83f9022630b4104807b0156113461980570bbe02ec26c87c1188a2f4430f87f3987a138c61f86bf0d8619dc3a986ee8f83137c27486b58c3e30f22efc021004a003c06d80e901b213d462043f9822630b410483eb089a30cc08a80ab02060084012802b001e311c1fc80db01d2036462084f109e613bc61e8c45187e196c3a087c10a9a310c2ef885b10261ad444287d38cca1ac461a45df81d231042798c45015a1e9441881b90bbe073c303822f1a0630ba3e0cf6d100e20121fccc47022630b4104844d1866015c03d80ab0f521e3c05d8d851a9220c46c183f90a8e1f0461e865b08ae004c6b647c18a8e15b44028c4487f3044c616807b015608242268c3300ae1ea43c888150f1e20cc6a487c1188a0fe432d8c3d253611a461f8465188240a461d43f98e820fac2268c33022a044c055802b0d6a19943588c351fa20dec1fc47c1889a30cc02b8113185a01ec05582090f5236146c1878f1a9200b472b8c3d0cb60e0414ace3705291ea608a811309da13ac2738c45187a30fc683929a87f3044c61683eb089a30cc08a80ab00561ac461a838107f11ac616c8fe105a50fe610483eb00ae01ec15983b31fa20f3453d87c11b2e1fcc6c286b107f11136089811700420094007844d01b603a406c876f988213bc27985b2889b1dbc61e8059022630b4977838f1872082408a811717a20e54377837b00f602ac3d48c47089a310426e878f0fea0824055802b1c120fc461a83af0cf24aca226c113185a4bbc1bd838f18721dbc61e87a9188e0164104816502e201ec0558021004a003c92784f5185e036407c8bf30326252c4a2844d1a751ea602c820900f602ac01080250056003c275878f0fea1f5c9c18c410f52036479d80ff185e30dc3e98e9105b638241d782d118691ea66208209015613cc6d68c448f470a943be476f82264bbc08b8171005a4a6c22f84fd0b6502c624883af1bc502ae183802b016202ac14f4105801e) (ReplayFast.packedGroup 6 0x178c61c8115187a040c02b8c2b076238ac6b880e11866083c2ab80b1185a046402a80ab005636443df8c35064a03dc14f8c4707363b843878741121d038628480e1186e045461e81b7188e196c0dc80571856083c2ab80ab02061ac47f48d908373045461e80571856040c18e8321186a30e41c386671c5506de0708c3700ae30ac1078115187a155c0588c2d0156040c00783230bbe03dc3c58d91036e05f41bd8387185e30e407d84090382091a07bc0b1185a00ac03e807f186a03dc61f41b781c230dc19185df00ae30ac1078115187a155c05581030375038602b8c2b041e045461e85570156040c07380e117e6005461781b9188e06dc0ddc1830f1506de015807d00fe30d461f81b70cf64aca0dcc0e700ae30ac1078115187a155c055865b001906de0588c2d022a30f402b8c2b02060ebc1e18c39070e38ac6ff8e9081c3039c07040f78cf6072c16c40e180ae30ac055820f1bf9003674f800d08ad02c605881b9188e038461980571856081c0558025001e0c8c2ef81b701ee37f45f941b78372311c02b8c2b040e01ec08a8c3d00aa02ac26c84fb0a021e4461f8c451016106c2ab844e8163015c61580e118660e1461b80b101c230cc08a8c3d00ae30ac0108025001e06dc61c81bb09b213746f780d91e762fcc0468c2e837730dc0db8c3901ce06e462380571856081c03d8115187a02ac0818021004a003c6c885470aae15446228c430a0233d43ac937d1ee2121408041b78162039c0dc8c4701c230cc02b8c2b040e01ec08a8c3d00aa02ac01581bb0f12153c0db880f186a0ebc16c86650cf64e520ddc115187a015c6158021004a003c26c84dd01b2310407c8f3b17e6403c61740b18372311c0708c3300ae30ac1038103065e0ca461c8c35076602c40dd41b981c230cc02b8c2b040e045461e80ab0cb613ac3b781b9186e039c35a8387091e30e20dcc76f022a30f40708c3300ae30ac1038103063a0c8461a8c3907660e1c0dc83148edf045461e80e11866196c02b8c2b0ede0e14358476f80ae30ac0708c33070a1ad608a8c3d09d6015c6158207015601ec02a879110161e3c6a480e11866196c14a46b1822a30f402b8c2b02060084012800f01b603a406c8c4109e613bc6228d01187d038607085e381ce4e4a070c1b50bc6015c61580e1064a0cac18f8c35187230dc1c1854e81c3015c0da802b01c1178e08a8c3d00ae00ac2758c47065a038614f835501c1093e310824e836f045461e8057185601ec1038103015636442a88c430aae31146b4817d00aa1e243d08dcb036e30bc0e78e008a9f045461e8057185601ec1038103015636442a88c430aae31146b4817d00aa1e243d08e470766073c6e58e01185d142602b83851855123e1908327186e30d40738d3882b7015c6158021004a003c0ad4115822a187a0adce4301fe30e46ea838718650456016811508be015c6158021004a140c074848f188a15742388bf30312056c05b8201041a081c6178c39185a3d5c61b84651876354c3c1882309e214242d484b089e31b1c9c244c38076350c0d0c5a9187d056e016811508be123c622855d00ae11c45f9818901d2151c61581030342056a247c0e900ae30ac10784df110e00b408a845f0a8e015c61580ab0206130c0ad848f0f15130e02b939e830b0f0c61a4115822a0dec02b8c2b0056035c14f83851865045602b8c2b0156040c08a84d909fa13dc2788c45187e3104107807f01d236442a7815d88da310a08ac05702ba33fc3bf847117e606146198115186e130c233c0e71eb90456012800f17a2045418f8879105a119c620418588e22fcc0ae8cff0efe1e746a480ab08de061461b80ad0229061602b846d08ca06240c243b5876a01a2237d0e1076b0014146415d80ae30ac237820f04023114617801517e60ed402b8c2b0206151c2ae818902b911be02b8c2b0206056423793aa898711b40c4446f802a11bc7198c2e822b015c61580550156040c01684c306420c7461c8c35041a01f408a85e31b09199e3cd8fd08987015c61580ab02060084012800f01b203dc06d80fb17e630bc0c0820102b235a4247ccff0002437a233c4db188e30fc24786be8763015c23341159ae238840b04109853e117c1bd8547021102c63d387f51cd1015e0588057188e0cb4619832f18720ca461a8e4b0162015c6238113185a0cbc61c8329186a0ecc08a810303730ec43de405789861ef405881b9186e0c7c619832118720c7461a8057187a0e0418a4057816206e461b831f1866015c08a8113185a01ec05584c30f521e242f1c0e90c3d130e0898c2d016206e461b832118720c7461a83b3022a040c1d8c7a1037506e60dc8c33022630b4058832b18720c9461a83b301ce1f249d641b981ce06e462284ed07622fcc9b4844d88e230f21d8c11500ae044c616807b015636146c1878f1a92003c1d88c3d0cb63f746928013000a0dec22b8d650a8e05f40bc43b1822a044c616807b015636f401d8d7e837306e427084eb0d6906e602b80e7022a02c40898c2d00f602ac016878f1a9206e461c8115022630b403d80b101ae00b41d88c3d0cb6409a0dcc0d7064e30d412c8fdd076230f208ac0b101ae030c0898c2d015600b401080250152082c0ff8209188a30bc61c8cf5002a0cac6238bf318660ec495b8c3c8163044c616802d0162)) (q (ReplayFast.packedGroup 6 0x366c8168c3f054a056e61880c5018630dc35f904126b9054e01c815181b601a20a7c32d0afe017c02a800f0a8e15442a68c2b188a05d42808f530365046e02a800f0a8e1544615838f02f5045618580e700aa003c6c98d971b7e11bc0be818902070dec0b940f7987600ec2788d43187e02ae3c1857f0616039c94d84650a8e30ec2ee8c450ada30ac0548c3909e234fc10384c3185902a6615820d1ba502363c188230ef21fe426d846518763d0c20c8de9091a2324623406580720c3c07392b700d230cc3bc805f1b36003c18782bb256e30d483d8c32800702a461b80e709ea003c241846908fe11d45f98c3d188630ec0cc8dbf082e04543bc8d9b1002357400180fd00ca30cc0468c35010a4af46fc8103185602dc8e7408d81fa13d402a800f1bba49641bd8c2b02f637e42a380ab089d0196007805f20f60a8c35f8c351862199415d400389062fcc05484f500ca30cc00180f680cb11fc24181b3185e02a461b8bf301ce310c0cc8dbf0ef23574400811508ea30ec2348c3d082e13d42818055001e0234615805d02e605d41bd85471bba113c61a80b701560dec185819301ce1a9c5e78bd3023630ec01d902500ca1dfc3c087b50fce1f5c11b83ab066a0ce42dc83d90d2e3e3208dc30b0326039c1bd8d4f186209740298055009e482c0188c3f083e01fc61e84e31a7a1e3c16d87f50d860fd4168408d870a0232001cc37185e064c06180e705461b0c35f8c310cca36dc6e4877919961fbc1bd938d00064b349c5411581ce0cbc194832d187230d461983811bba35743bc848317e604160cc8dbe8207016c02e936317e503de61b80e7001e017c196907b08d502a623f80a900b601745f981af03122282054c4f518863a1c332832301fe003c0548dd7010630d4616848308ea0a945f98c3b1866066401d82bd00d630e4705877881c3015400785470a9a05d40d18c428177014c66586bd186a30c403e83130072359205ccd9b017230d433482a318620aec9c940b989ce4e4c131832b00fe015419980e70546332c1c78b0d185620341038c2d1eb60f0c78f8d1105b202c63508304815b106c273880108a2196c619902d0a8e016403f8787054630dc3be8c3101ce3104406888f185e140c79d87f900be003c1088c4509e641ec10d40a981fe0a2a02bcbf3015a02dc05c80a90156003c02b83231be102ae0438c3f09c6224a054c05f2569015e6178bf3186e015c26c800f01b202a40588003185e2fcc02b80aa81632fcc0c0814e8157136436140a989b238c202bc32d065e30cc8078c3880ab045461e80b1185a015427484e30342311202ac0a901c231140828c4701ee06dc08d8057185602ac0818055185e08040dd40558152041462380f701c231140db811b017630cc08a8c3d00ae30ac02a80ab0042009400a924917e630dc71681531012202c6a4878308de05446df4153822a30f40708c45023602c4616902d0341041605480e1188a045461e80bb1866196c0db811b00ae30ac055800d04020fe461740a9823602ec61980e1188a02c46168057185602ac08185a9187e01fc0548105188e0cbc61c820d1b9d041605480b1185a038462285a9187e046c05d8c33022a30f402b8c2b0156196c9c78f73187219a41938c348153035c08d80e1188a015c6158103015203a40738c41186e056c191831d02c2311c61a8797101e041208dc0bb186603846228115187a046c07480e7036e310461b80d702b60c8c18e8c47186a196c7e890030209046e08a8c3d00ae30ac2a88c430a8e02ec61980e1188a02ac08d8201041a30bc61c801507622fcc95b8c468237015c61580bb18660e141278c39022a30f402b8c2b0aa2310c2a380e1188a02ac081811b02a6311c07b83b1275235a2127c115187a015c6158551188602ec619805501560e1c08d8153188e03dc6c28d931b2e06e61da937e82a702ec6198115187a015c61580550156196c18a8d851b06365c14a411b81c231140588c2d037202ec6198057185601540558d851b2e046c62383291bba30d208dc115187a02ac32d82928177038462280bb064a30d41968c4700fa02ac18f8c3701ce015c6158055065630e41068791102a04160588c2d022a30f42d48885187d03e60be824f031102ee0708c45016230b402b8c2b0156040c015800f036e02ec07c8c4701ee0a7c1bd8d91041a30e43ac848a81f3041407c4119830e36fa082c2a707662fca05dc0f9022a30f405d9383188d02ee02b8c2b0236054c0aa80e1188a06dc0588c2d0232045461e80550156040c01580f70a020a7c05d8cff020a1d64387839a82374ed408a8c3d00ae30ac2a88c430a8e038462281b70156040c0158315023608041068c2f18720ec422b448b8396103a22bcc4701f20ece08a87a318790ec628087591ee10c560708c45016230b40dcc07f0341046e6b4837b053d03e60708c45036e02c4616811b022a30f402b8c2b00aa02ac0168021004a003c6208e9309e630bc06c820101f22fcc0c085a9187e01fc20d87891bd6203c01d8039091630ec61884a71ce906de0108025001e036c07480d909e63102070c1b703720dec01580e118660cac14f41b981c230cc0db832b00ae30ac1078115187a155c0588c2d02360464055810300562f442f18d9100fa01fc61a8c3f0786422414f867d07221bba0dbc0e11866) (q (ReplayFast.packedGroup 6 0x6ee0348c3d00aa003c0d2817b02bf15b43e08c4481d3068c0ba40ad8cb6000a034c069188203840198c33061600545f980e7256e000e0018c4680d3112c070803318660c2c00a8bf301ce003c8bf815f09ba311c0348c35010a0ca406c805d185602b4074807f208230fa074c053101a36146de8e2d0ef2365c0028dbf02aa0a32056c20d01d230e2034c033186600545f980e109ba45fc623844b02be01540348c39065e02b40748c2b1caa020c0438c2d187e082c0ff841b188a30bc3ac93770d8a04543328811092103a610780b99c6a3112056c0331866096403e84dd002a2fcc070830b01ce014c02a800f101a361471687791b2e151c6df828d02fa05540564069806630cc12c807d09ba00545f980e10616039c0298055001e01a44068d851c5a1de46cb85471b7e0a340be8387015b05d4615406989ba00545f980e1006630cc18580e700aa003c1068c2b00d20a343e28d5d0ef243846df800702fa05d42a38e5c80d300cc1c08c3280cb00540568bf2806701941968c4701c201a462086c709c20c9461a807d065630e418380c900be039c00a8bf3017230c412d80e9187a00cc0d0c08d188900ce00a8bf300a6015410893a7101a00cc40f81ba81d30ccc00a9380815b36cc9b5406980ca03841928c3500fa0cac61c832d188e0c1c073801517e611a423a8c3d187613ac01d80691b7a1de41088209015a31140d08c2c817300e416e92a700d1019602f800f01d231046ba8c3f0172019461e40b981d2187a032c0e91882017c070801517e6003c05c8c4509e641ec61a8003188e19a403293ac8173138c03f80e918820384073801517e6000c623830f017236f4075c039275902e600a8bf300aa003c0848211041e30e461580b902e61de46b540e981d230f40708333002a2fcc3be80eb188d0576184821a81d30384073801517e60a8c0468c31188a00e426f80e9188e1b1c189815c81d3038400a8bf305463f1c61840e181d2310461b829501c103a661b846901c303d461e80e108ea30ec20b8003188e21c4071c2ab18610386070800f188203a40718c35010a37541278c3281c709dc61f8c3d188203d4071801517e635f44048d49184909de61e8c4109ba00545f980e901c2038c00780871baa30cc12782771869093e071801517e6003c18e8dd7067e01741768c2b18620e14127427786221daa070cc3d01c6035c06880cb002a2fcc00782ab054a30c4619803904ee311c7ef87c51aba202c3bc9025185e4dac6208df109de311461f88811eda03846154277802a2fcc01c8055001e000c2808c41188a03a479c937106f6093a071c01517e601540078bcf17a60a9461982ab186200e414582bd187a196c32e8659188e000c6ca8c4105b61374071827726d631143bc877b100235743fc87b71ace3d8c61c835f05de13ec61f841b205a154c9b886dd06f6214c6ee836485df196c6238323001e2f4436186bf0e9e19943508e0b0e7a0bbc61a42bd8c3e0a561528c33052a13fc623831905790c5628184b11a8610649b586a90ef21fe4246429580c200545f982ab186200e41528c3304aa01540078dd7186a01f4188936b0ef23574146925906f630ac0bd856d052a3112145c73b0e6e00545f982ab186200e41528c33179e2f4c19c80d709b20a2c620833f05b60c0c1598315187a196c32e865901c6311c9b58277188a13ec3bc877b187e20043fc87b7083640b47b1855306be1b744298365a1ca124218acc4101d213642da801517e600e45e78bd309fa13dc27f8c45188e0c641d98c43062a0d946fe8c2a876700e4305831326d609dc7ec877b0962430c3db83611ec50d9627b8c3f00fe13f462284d9002a2fcc0298055001e0c542b18d591ac90ce619c8c410e761cdc00a8bf3055630c401c82a51866003c1b28c3d00c2375c181833f26d60c843cf43658672310439d8737002a2fcc1558c3100720a94619800f0cb6038c623936b188a36543bc83031002375c820805d187e30ac2ab902c86730a941458c32866f37cc6174315840a083c6178c2b0c523782189c60b1ca24daa15ec4fd09ee311461f807f052b119461d846d188600545f9850b1af109de12a803926d609dc3dc87808517000c623865b1125093e1b280391af508de9bc8c2a837700c420f8427037630ea10dc2dd066d06ee6e28c3e82c305840e641b981ce08da00ac015185e11c42418c3d188238f461f81bb0372352a0ddcc2f040a07fc9ad41b9889a121400a8c2f1c7a30fc26e805926de03a46218613032e0a9c11b8c330f661ec49b3880d188e01f43f841b7839a30b20afcc3d18660c2c02c80e909b201540078f27188e13ec2808c3f188a01fc20d815f0f1e20346c28d490ef2360c22793710a9a0dec0dc8c4282bf01540078205041e30bc615801501c22fcc8168809101635243c18dbf076a05f40814109841e08449c5408d854a11b427e805317a230dc046845f0a8e15b42b28c2b0312119c3bc8d930f2a06dc14f810906f630b40af820d187213c42618d7e836f03a41958325065a30e461a8c47041a01f43ea408d883e30ec01d8427187e13f407480691a861b1c623832d011905861d78e9082a739c4622414f84a60ae461a4063854630c40a9877910020a8c61881530ef21fe46cd80031882137403180c5017a05840a7939682c30a8c61881530ef2) (ReplayFast.packedGroup 6 0x83400a8bf306f60a943b88c36801b096c797400b800e0a241cb4007806600545f9800701f630bc0c98033018a030c0098063186601940058319062e311c61c83ff0d85002e0318c33001a3574009837b1bba30d4019800700ca01a4388806701f630bc06d801517e6014c146800b101a41540ff83bc80cf00cc9c4800680cb018c619800d1aba004c1bd8ddd186a20bc019800701f630bc07f8c4100d2151c06d801517e63d3c6188d4f205e4e2405a83191872311c69a87590e7e311430785e080c70a940034013800e03d4007805502e600cc00380fb00d20054009800d100200cc00380fb185e03fc62080690a8e036c00a8bf300aa13747b5902d188e30fc8208c350622019c1028152802706cc2b18c3c801b1de4019800701f630bc06d801517e6064c6df400780d2001c61e856d188a158c621801517e630dc0318c330066036c08a87b31042003462084df0c16141c2328f43187630fc05581f2801b01a40038c3d0ada31142b18c43186e00545f9803301fa30bc0ca82050c1a06e2003cc3700c630cc18580690a8e00343bc88011aba001c056828f0026114a003c065188601a42a3800d0ef220048168c3f186e018c619830b002a2fcc01980db256e311c6ae8d9b018602fc02a800f179e2f4c62084dd1c76412c2278c3b0cba19640038013083a0a340ad837b24c2097461a837d07021b7461c88531c22382c6228faf0625019600687791aba200461b806318660c2c00a80690a8e00cc02a800f0ac2311427480e7089e02b40098101051a068c081400d802a2fcc01980db00aa003c0068d6b02e5003600a8bf3186e018c61980690a8e00cc06d837b001a31142b08104801b0c2c00a8bf3006613a40068205185e3cec9b5846f000e39743e2400d8066036c00a8bf300a6003405680651881018e61b80690a8e00cc06d80bd002a2fcc0298055001e02ec0b98711071e0e3461c830d01c230f4031877926ea40c40c98c45185e13a40848f3b00cb38b4000936a80c7038461e8c3701761fbc00a8bf3001e01540b9838f18720c341bd803301b6014c1518c3100c6310c6d48c4509d204246638f6507ee30d461f87412082311a031c01517e600e41bd80330332018c9668c47271a019479d8c2e81c300545f98c37001e015405d8173071e30e41c680690e220dec01980db017a158c2b68c43188a066408493750ef21fbc96693ac817701a401980c317a205b405d8c3d0ad215c407040bb82fa00cc06d801517e602ec3bc8dbe817701a40b6817d01c6311461b8d9b0066030c00780bb18720a8c665829f029e30c2073c4e91002115205dc4e90066036c061801517e6084405d40e380d200cc0618bd10ace15bc070c265053d01a601980db017a00545f98055001e05ec0ba817d00d230f40708c3701c630cc1c78395071a30e418693750ef21e043f784730fae0cd49d682db061a05f41bd8033018a030c00a8bf3001e0b749668c35271a098c1688c2f075e09149af83f281c7038461b8069187a0154007817b02ea06940be837b0066036c062801517e6014c144830b01c6196c0568c4702020914074823f1b7e04543bc8d5d08e60a34302800b0eb21c3c6c28c3920aa08240db40e381c230dc185801517e601a461e8055001e05ec0ba81a50066036c3b540e180d230f402a800f02f605d40d2817d06f600cc06d801517e6038461c838f186636fc3bc8d5d08e63a5401980c50186196c62387590d85038602a800f02f605d40be837b054a30cc01980db002a2fcc18b80a99a9e038a034c46d00aa003c0ba8033002a01a479d81b280d300545f98c4300aa003c0bd817502fa0dec01980db1b7e1dfc3c187e7104601a47788a67075901a62328c3b25361622019c01517e6015400780e100d230f40af8c41041600cc27e84ff188a311c102820f185e30ac05480f701d2310c30593568153082c0348c3d006613f4622820f185600545f98055001e05f40cc81750ac6310a019c20b002a2fcc00780a91856083c1008c45185e03e40348c3d006630cc10580a91856083461c800f00c23ccc61a80e70ef2357492c40a981ee057c62080a900d230f403080e1006630cc185801517e60154007817b02ea0dec0be80e70ef235746ee828d052630d400280852536388c06c8c3f18760ca418a8c4681cf00545f980e101ce36fa082c105188503de10d8c390416057c6208069187a00545f980e1006630cc07382371856083c622855d188606246df846501ed08de2a3815f188201a461e801517e6158c2b68c43188a06642ed421b841601a461e820d042208da105c15f188202a40348c3d00c203840198c33061600545f980e7001e082c61a821b187600ec0f98dbd0ef201fc0058d5d187e0a3427b8f33070230e210dc06908ca30f2105c0a901c200cc619830b002a2fcc073805300fa361400a8bf301c200cc619815f1882364c0f98c3b00d230f4231811483e700ec9b541bb840230ba0afc069112502a60348c3d0c3e07cc62280e1006630cc18580e7002a2fcc0af81bb015230e40348c3d00c2138426d8c47187e021c67a41f381c200cc619830b01ce00545f9815f037602a461c8069187a018400784df09da13946208c47187e0cbc6ba41bb80d230f40dd8c4509be07ca0ddc069187a15740f9806926b1057e0348c3d00aa003c0dd815f02e9)))) (q (q (ReplayFast.packedGroup 6 0x338c31c43158af2042c82b4313859e09b2188c34507a20d9a186c3e1038a455a184c21d08210c1e854883e82ab05545ee42ef8d3e337a176c13103650bae2fc912a857b1c6c1a3886c851f190c14742bb8bf241d215cc26f21150a7e2fc852b1d9d0a5630590bc851f225414788968527190c37f86930d92218c432828f9082213c97d428b8d3609cc42087d9227109de9a18fb102e23d2212cc98507a6266a12acc21095a307a127cc49190508de00d802b0289086e061912e84231c6c931420f8d564392105ce1b0ebd07ce9b584dd1fe1073e0fb804503e906ee025804703f106e66f3902c836f0adc05741a590d61b5432841a38222433a0d0c5c5027214fc37685270a5247841ba4195a5be36d20c8c6a1067d06265458a83097629f20c2c5eb037d060634f8ff882c300bc16882d70652408a0afc2eb0ca5057635082c707be0c0a0adc5050d91056609d80088227044c1cd415382d20d4485d4151888e3cd20a7c349026a0dd208dc2b3076d010e0258043035d04661a48d2c822b091431e410986924952082c5930ae903d680e80f50b0e2db2081c08700be0cb488e40f9810e13e47a840f78a2633aa07ad01d16e903ae4b2895b12b903a637286ed0735039e5ea8bd71d95038e34986430d923e6432840e1981a301a05dc43322a102e62c88ed8816f170405840b587b61a7404585bb0f9902c637c9252815f1a2c8cd407b86a201ea056c441256102ae1f28eb480f70f8403d40a9856e0d1c1f683d3076d02368ed81aa80f73b34896921f234101a635082c70d09019e32582cf00cb126c7264063939e16e45c040578d3e1a8c13440558e5e1cb426684d5006703cc04f40158d463e8a009c6eb0dc60e62007cc05031606640c8400d865e3d52005c92d12a60fb449d4007898a3bcc00e90fe80071aec36184fb0d09000600a800b000200cc0038c3702020c3c001400781ea001c615801517e6002c6178181000202d401980bf00aa0c2c6ce8319062e0c4461b8c41188e30e461a800d185a0f0c7ad8f4f039e30c4268860f017100360038c2b006600545f9800b185e060406d8e2e8017000401980fb186e0c3461c8309186a0c3c623830b186602d40038c2b002a2fcc0058c3d001a1de49bd85470236155c62183b118890036019801517e6001c61580db0231002e000830d18720c2461a830b186602d40038c2b0066036c06280bd002a2fcc02a8bd119960e241c891cb030e151c9ba937b0ef100060038c2b0066036c00a8bf3000202dc005800d1e75002e0008015001e00cc080800b1125003e00080b7000e30ac01980db002a2fcc07f8c41001b4ad40058c3d002a2fcc26f81a08017001c6158033002a137427584e918823cec6238057188900060038c2b002a2fcc0c3800080130d2c9424001800e30ac00481bb001202a43c087d70ef220046cd80071856083c6228207185a002c0098c330002018c61b803300aa3cec00783890722019461e800d1862019c61a826307863d6c78f90891a2202c2033c03301b60aec0ae86650d8e3ca4623400d80663cec0038c2b017e02f400a8bf300aa2f440068c3b082e495c2278c430a8e1df41d88c4680cb00cc79d80071856083c6228015011a2fca007c033001202a43bc8d9b000e30ac1038c2d0016004c619800100c630dc061800f1e4230d49d682570571002600580131866000401980db002a2fcc02980eb1ac900060038c2b0066036c061801517e6003c03e807b015e00040048c35185a36bc1e187790f2a38940ac4013800e30ac0098c3104aa01943bc8d5d070a0a32032c013186200545f9803900cd004e00a8bf3000e30ac0c38065186e002c0038c2b0066030c00a8bf3001e01a40098207041e08046168c45185e3cec05487791aba02ac61e917f188e38443ac837b081e37740c240ab8066001c6158201185e3cec1078c45040e30b400580c5017e02f400a8bf300aa2f442d380ab187613c426140ab809e107c018825f0ad6388a054c03301b600549b04013802600ca034c007185600cc06d801517e601f403d80af186a30b480b87c280cb001c615803301b600545f980fb185e08046fe4063800e30ac01980fb185e0804009c0db002a2fcc0298d3a8017001c615803301b600545f98c39001630dc07d8c2f0302004c61983870151002e01980db002a2fcc0298007185630e4106800b1b0a365c4068779002630cc1c3846e802700545f980eb000e30ac61c820d002a2fcc029803301b61e64005c00b1872001c6158033017e00545f9805500fa01fc0008009186a30fc0098c3104ba498461d80630ef21e540c3888c80c700cc06d801517e6015400781f31b5e3cec19b4013987200545f980071856061c00a8bf30012001c615820d0066036c1c18064801730e40058c330026018c61d805500fa30d4131807f187e00cc05f9261186201ec616800900020dec0038c2b041a036c00a8bf300ca062403487790f2a118c61e8e2b0b523112034c01517e6019e0a8803280cb05646a88db680c7004c004800106f6001c615820d0066036c00a8bf300c630dc07d8c2f03023df46d74063802601ec616800906f6001c615820d006600545f98055001e018c79d8c2f030205646d3879d039e1fd40b0406386f6001c615801517e6018c3ca818702b1018e00a8bf30ef207ca009c0071856) (ReplayFast.packedGroup 6 0x20dc1d0857f0b2234bc4a843a194b21bd41e789b70b7223d42e8852b0e764904778853d084201341d083eb0f0246921d6c7170e7614ac2d685d107ce183c1f183cf14d6018c41e8895166213c43568b3a8743469c67742658fca0eb20c4c73b0a560eec2d685d10c1e1bc41e783e70e2e06244e2883d112a3fec58186ad160d062630d873b0a560eec2d685d11b6a0f7c1f3860f24820f8c39a8731079e06244cd8a41119616e443f83a507d629e41de857f0b0e3bc429e867d12761084026856d236e198c13283a0877b0f3c1f383df0efa266a0c4c61b0e7614ac1dd85ad1b6a0f7c1f386b50c1e0f8c39a8731079e0ef42bf85870c1a3bc429e8421009a17dc0c48e3f13a50626778852b0e7614f40268db5084210cc1f183df07ce1ad42d6860d0de21c5c2e884890c1e49041e7887f10de0e941f5881b0f021dbc0c447818cfa15b49a245f78a5616b42fb85d11b6a49044c7892b0b72198c71f887f094a0fb4325921d147d0ef630d83e70c1e0f8c1e783bd0efa263a1dec61b0e7614ac1dd85ad0bf60f7c1f386b507520e943c0891f115226542c880b902da14f40938137077a199a3c0c60f079e1df62dc84e48c371cec29583bb0b5a17ec1ef83e70d6a183c1f183cf11c2293c30d83a9128e1df42c880b90a7a049c09b9171077a05b4333477d938a139230dc3e307ce1bc438b873b0a560eec2d685d10c1e0f3c30d89c5107a22547fd8b1b0d5a2c7a30dc57f0a5614f48b884650cf90eee3078781079e0f7c1f387830efa1744815878710fe0fac2fd8c011cfe0f8c1dd8a4107da0e6c51f43bb8f061e043be860f079e0f7c1f3902b0f0e0eec2bf84e487770f3c1ef860f07ce1df481587810f0606d42e885a90f0e1bc438b883d112a3fec39c8ef10d4e2aec30d927b07751e1e1f383e30f0e16e43c48aff1de21644876478987ce0f8c4c88e3f14c51e1e4e28ef10b221d323c1c3df07ce1ad43c189b90b722c8a3c1c3e707be1ad456587810de20f7c1f3877d0bf6300473f81b50d6a183c1f183cf0e36220c3f48a5b18ee0fac1d2839b151d1e061f383df0d6a2cfc1ef83e70efa17ec6008e7f036a183c1f183cf05b633a438b8b21136e29642dc86f511061fa44348c77151a0fac1cd477d87ce0f7c73f852b0c3d1dc62db85bb13a91dbe1f187599c7e434a35ac73b0e6217e481d870d0ebe10bc35a46c799a23d6233dcc011a320732307c67b0c1e2bac1ef83e70d8e1c4483f852b252a39fc24d876f0eb211fc2bc44d38936134a3b7c52b252a126c6878e7f0eb211e42bc476b88fe13323acc73b0e72119423484cc8e9b263c48f83a9136d186e58186af160910be388852b0e761cd439885f91c3240ec3af861b080e16ac2178677039a00ac32646c787be0f3c307867b0d8d1d0629585f920761c3473f85768d8f1b1c3498b008d8f1d0459e8af7053e1b1a3a0c52b158e2bdc54586c707da4a5476781b50ba221a43f5885c8dbb2abc3468ab68d8f2ca43468b348cf738fc33d46c58136050a35ac21d04151ac64ab869312b119ee39d83e30c1e19ea33ecef10a561c4428485790216124233dc52b26a2164429e84650a1219a69478af88ccf0e7491a839a8cc714ac92085910172182c2ed889f1fdd197674b82fa8cb33bec2f286351cfe11a42ba463d9f9616aa30fcdbb0af9186e29585f920761c343af90f1043a30022b0c5611cfe3c12309d34b1659183e34c86951651183644f8fec8c173bec2f290e28c031b9c37086ed276d178e3008f3c80f312b403c45e1a53e16c22efc3ed0e8d177638186fd1551176e09381370061037e0ff80de87ef16fc1fb43f581fa0fd2231c2ef08c5162638391348ad3125c74c456787be4b0a2b2c68b2589158e37f86628abb16f48884557a6661f2a2a9c5991e01136e1eb84da8aa3138c7fa44518b3a114208ac5190229137626e8e3a816f1a8c05b454f8b9647ba285c5bd261114262c892ca8a0f13ec44e44fd80be41ea00fc029003d13de2df8eba89e7148c964442d8e2210b2278cffb235d13be1f0922e89db0d548fd44eb8d1a428a274c5b922cd1396378909a89c3172491442df8e320b7a26fd1a91c09136e34d905889b30064706401f802e007a26ac5c12405134699588f8898b1bf488344c38b8e2d5a260c5c7212d12ee2db8ebe89631a3442b41e38b82468a0e9c5ff226503be07781e281bf037c0e9431f863e3d4a248c143028e0134747448f8b8e18fc39684cc891b1b94823448b827202e2239c5f90b7e40f487d8eba88df16dc30d446b8666140c367446788960a24836446384d21a8c66f44578baa0fb4677445590ee1c5436a8fc488a714945304451826e11142a0415b8d2a056a227c6410ca111369518e390a7d107621e853c883704cc0d944198b36329220bc5c70f8d0fe620083c887ef3a3c2608eba87eb13d40064317862e3c1a1f9c5950ae90ef6376835106a6073491e43b78ca61f7418843b594ae2a2c1d28b3a87670ecc5e286af17910ece35586ad17850ec68828b3e872b2f1c5e686a917950e3e94381351a4d0e36102820311210e2624d872f0e5a1a1434186e90e9a16aa1c3c5fb037d0d96387839925ca0e721a2c69d1d890ce624d92e10a66051402680451f6d0cde32190bd24da402a19ac6930d5641ac7de43258d0a19fc19486c2863b172c29e43178c6a)) (q (ReplayFast.packedGroup 6 0xef21c7c05b071d068602d81a081f3016c07c41a380b6068a13bc05b04ed297602d8f2e93ab016c930400d80b600324e9c05b1c29273e02d8d0c8e57016c39549bf80b64c324d3c05b261503b602d80ec9323016c8cf497180b635ca4aec05b250d13be02d84ee92b7016c5cf495980b647fa4abc05b241524be02d90cc921f016c8e948fb80b625c247ac05b236d143602d850c91df016c8f048eb80b64642473c05b2325238e02d8fba91c3016c7a948df80b63cca46cc05b1e89232e02d8f569193016c74e48c580b63ada460c05b1c4d18ae02d862a81b3016c06c48bb80b63352018c05b006122c602d8ccc915719248de48a9a4220e6a453c6a3016122864188eac913f0b1c1c4489d8bd23b3a11dc5e9252608ec2d7489784de401a1dbc273076d224e73685ae83db01240f6488f8d460274181488d8eee1a4c8ea86ca910f09bc1ba46e187be1b82442c6eb06a238443404881858e29740344879814e3eac022854290e34854078833e878721a41e1929490d31a7c24d8e350d05217676792d70dd201962e0849b00ca4aac2d7485b80b61f2c935803090af16f42f486e90dc616ac33b882090671bbc418c05b1c0d20be02d85e91f260fd4410482d8b223bc2411c125102520862f48f2c9027016c8b747e98b82384a2aac05b04f6478432487cc870717a43b2863886ff1a8439e43198bf215da147c43f0639095602d813b23e509468fc817483e309545fb40dd863203720c8c47f0c75046e3768bfe81a316fc77440cf8dda150a066c0a303e102fe0fa8f7503e101862198e8e80bf0f9c04e86a30609017609f83e524124afa02dc8f5017e034402d870f1fc9016e05f80cf019a22ec1d388a100b6102468e88d880b70e9c45088e711c6190c47780bf00ba0184353805b02363f0a02dc69300be016c43a887b10821ddc32988c50d95018612883a71142239c47186430dfe1bc4030805f0322229c7e188c106fe0e1443a8be7194e21b42cb855511bd09461d388a100be01741c0819118f2167446c4191817e017408dc57f1f4a04e446c40d191c6239c37f88ef01a2033c02f805d00b623ec36186ad051e42841f5839711760e0c63d40bf91ea238c47788e70d26190c458881300b6017c13782b1017e1944219805d074a22ec24682511daa236205fc33311de033c05f805f00ba20fc42087e910c61b2c1d2836106be1a9c35686a9117623ec4758397244e3f9c0c883eb0d02046c465481391de22c402f805d00b63d3441f8849108a0e9482f8cd10fbe21ec45d88a11f860e5c2bf83eb035e428408f88fb0622204a40fc5c51d5d206e34586a90d91204e7f388ca90231494776480f8dda1f2c405c2cf0795201e02691b28dc31a841638ed107921b843758351044a1cf46e08eac900b1bcc86148038b7221da400c7370ff11fee3448a170ff319fc34283292559180619386008fef17342a247f58d5212d625a86c88fe70d547694021805a00847918e271cb11fc677b90aa8fd7165499c47e78106427a3f2c0c71dd6103a3eec3df07891f663888579200a1bb407a47d78de62e222eec7010bb91f562cc85c50a891f4e666854281eb46ec91f40eb81ea03aa3e6c6ef0f9714cc3e6424f9892093c3e58c4a8f9b14c401847cb896e321a3e4c6a301ed1f1e2828af880fb01f403f8cae843318fc10c863487eb1d9481c863907ea18d2147c69311323ea414744af8e32210442a883d1f7a12bc7d747c580d213ec75647c38666317a3e0ca4907b2269a080c24502011efe4a783a914ad1ef638b871b15d1083666582b084132ebc5d485d51781081e14c82b084031a8432582c50d0107fe0ff82070402083464441ff8f7a07fc1048c728f7b31c463747b999961a023d8c18702fe300a3d4cc61031e30223d3c3df058e377a3d2c3e304fe0de23b8c771137e16e45aa43c1843a0f0460040dd81ba4ada335c6490c96176a25ac4b5095219aa3d1c6f71c9102be7e18ea7015d1e8629585768f3f28c451d8a3d24d228d23cec64909461a1a3cdc7370d0919d637486750b611e664978a9d0b0a2a823cbc5bd0bce16ba26ac43b09a90ece39b872d22410e561d983948aa31544401902c8f2b1bd48af81de8f1f1e3c5af869d14611e3e34d869914311e2e34d869913fd1e26162864b246d1e1e38785e920711e0e162826c8f0301dc24346c58a521b123bec59d01591dbe162864b04d91cd62ce8f008cfb1a4c62646678de64772331c5050d9d196629180b90b2214242ed841f0a79186e0b68f9a8c1f46dc018864b1f05183610b820a81bf324464580df18a907660ec88aa86571c442bc80e9065612322fdc4650a110ef606491b7077917de7958e1c8adb09e41408030877b1c446a393448777148c78343ada55e091c31c41898312164c398873b07be06241f38658874316343058f9683130e841ef83e70d6a0624388852b07c61cec1d8917123ea1c5c2c880b90a7a0654244876f1d160f8c3348433079e36641da43a183121c441f190d283130f7c1f3818907421ad458543a183120f7c1f386b507c63e741ef83e307ce1cec1dd8db50a5616b40c486b50b2218341de83b083131cec29583bb0b5a36d41ef83e70c1e0f8c0c483a107590ef633e856d1de214ac39d853d009a108492091b70bf61ad433343a18e2e17441e78b21136e29642dc86f5107a) (q (ReplayFast.packedGroup 6 0x2b025b0d0db14ad27ee56083d114a1268e1348c4a931b27ec4d183d3131927ee1ea83db13f518b61ea89ae8ab7156c3164b458b9a2d124f0cb610b762782176c59f04820bb25a0c9550b0a2d026bcc95d0056204a6bac1391f2d35ce0fc8df50fcd35c62888e62995f164c6154b7f8bca39cc1fb8caf09492dee0bb92910a522ffa5b9c5991d1e3c04292855d1a0210f4252482387ba208c7734b5da08608840d842c985922dca288c5111ad927265bd85b9139127765ae85bb13b927364e685b916fd35b67298eb11b6135ae52983d9136135a60d9810b036135965fc89ae96972d2c2dd89cc9abf30041b94d5b888a012c2a24d59916210740a18031087a1f4a20ec59d0a7e167420e85da9aa708843af4c4599960bf20e4c1c91889338e0e48ce30b5e1bb490f4ce3839216c2315c34b0c563b9a2bbc70d01b239543018576968b04fc8f549c7968a271a4fbd3351391267e67189ae9313267c4c483d513ed267e1ed83d3133d354654383a514a5353e4d883db141135361a58f1c92bf4d3c4af4d4b8a563c142d58e7f21f615d21e0c3c1043a351e0a683729a870f4c55f4d3f827e0f9402e83731a77111421e890e94c3475c03b8d210266167453085290fed34e6699828304f62a52548ca830b6e2a421c3c3870a560e8c8b042ed80ee0bb269ac6ed069e415a699c3e51cb60de409d890e952b0f9454a4b4f844a08842ba4a95921e09541b94997932e16e42dd8a9493a327442dd8b4e9a5f0e9c4a14d25874e2652184c34b07ba33f468883091a1134461a583dd19fa3aa41e24d0d82722d0a1bbc34d06ed26662dd898e932f265c2db89989a0f16747474b5995e216ec4d746118c222de24ecc9d90b762d62571c71b0e322b8a681c3a712950c5e2f283168c7b16f431e430186020bf231ec6e30c7907760da81dc9a0330ec778494f929e2a2a67fc5e919fd253e1d3894e936b2bdc2dd89b499ff0f0481c40f381e6446267ac5db017133a610f86048153281c59380a91581339e6668a8499c70f6c5034cdf8dfa1d12563ca0d07a62b1a66ac5bd0bc133361d38948998f0e945284caf849e18da31ec6e90bd218f4410403f807e07ea648ce7d02890fd65aa85f307e9322e38d871915890fce0b683f2974317e47404b5196a216dc8278ba099130f6434745898b6e36242c44c8795ee1a745064c8386a23c72612ce7321f630925a3cb4716f531ee5bf85b71695258e5bf858712c531864588c6098ef17449504c718186035c28d4c6fa1aa292a630c5db2499317e2df917c98ab165c6a643fd82d20ff41cb4ad595aa160456b4a6794ce2bfa626d29b099d30360d681af00e241e2180d1190601078e0f1860496b7031406a824c8beb345c73e44078e1e101c2fa875e959f252c1d48a528cdb285c5ac8a1516b61abc3238f1d0cda0adc5674b6f981a2dba4b0cb710b0a2582625ca0707a62b025a3c5b7168d2b0e50483d3158525ae2c3858112d5312668b9136980f16747788c071d1d311e21e892e988b1f2c2d94c439de222dc2df92c11cfe496c0d84c418b7a1cf212cc25907aa0f6c4f94c3fa4220e5a5a2c5bb168930f645b84f918750e1e2958386987714942df8c398bc204342d84c378dd216aa61ac0c1238930ce37b85250ddd30c620280d898430fec1fe80d89803050461044478b96111c29f853d087e176a223c5cb0a4e22c42ed84470a89024e04980d881670d4482a88a901652e9612a8f2296ef4b1c29f496796ee16144b3496f98022e942c3896e980316048f84bcb8a4a300220dc24108352e8e38d8bca92e7173437688f5088a3af24b6c96d174616144b9496d8b0e16044b64c2f848a0032616c59300ee09049464c2b8bde0fd2612c5e522613086096803096ab167c3b28b6d11762d52417c5bd105d307e2de863f0c7217ac45d4c0d8b0a257a603c43d0bb530161aa912887eb1d941fa4c03825600c2600c6f7229a387a5fdc69505c92abe38783ff155d2fe61ec8a5097ef14c47644bf3964e3c0c59644ed89da481a5f3c283029d18ae315837097bb0f7c8a2420f90e6334443a8855041e46fc7814bd7821a05125eac8b1051d2f4e24c805497a310cc08f92be8343166c0d043178a46171418b43bb8b1a0eea18bcf970b1a0c5a5e7c3db228d1e862f287a097970f4c8a34bc7891239ca5e2c3e7013a173c0fb4bc1856e13aa5d7c1391f592e7e77d85e51cfe1e82135c26b05ad2dd604580e696db17d499b4b57907e212c8724b55a5d6036259ac3331e152c7e6938ed7050609ec39d88b10a7d0fd61fa875a961b17143b285251de24a4c2f490e295d3171477885e9156f4b042484aaf8aaa449a554d1810eb92a8609c8ed6953b19043e64a7b90621a92535c33b067a036225bc0c319cd12a63b082171cc9093e06280d5048d07c6127818703e22fec25484b717f1298e1f0835107fe47a2447c49b1f1d11ae2358ff68fef06cc0d7823902f5169e1f3888e89c311f4158408d855a0232265c3e5027e482220cc299006102fe2e684e1083204cc2cd82410fee18fc31c80490996169c05f480f813e133a1bbc23706ed016e02d880e8fa7016c3e947e780b61f9a3ecc05b0fb11f3602d87cc8f97016c3e543f580b60fd207ac05b01e919ae02d866a8cb3016c32c460f80b6183a18fc05b063d15b602d856c8bb7016c2ed43bd80b6) (ReplayFast.packedGroup 6 0x341a18bc3e30de204e46e486dc835b301c37740ef8e662c0439980ef062e06b438180bb119a191434687030de22bf45838a0116060b7c35491150b3e01dc289894b109a21d432f86610e2a112c2a5837d090e10cc345494b9082215480391cd1bad233605d86450d1a2c1c3d2924b04fe495458181250dda1aa403b88cd109a218c330894d0d95233642a8faf0912335245cd29b090d1cce07783170e0602ec378859b0b8a04e429f85450a3a1bb4219837307c628b439983470d1623940d047339a3a23340d040efa1a6331c1d281ad131e0c5c05d807702f603bc7ed873282f7166c5ff81b3035e14a411e817a81df02ec03b83a5116a06b44c783170b8a049c09b8d5904f203bc399cd070866110433385bb251d03be45a81370b8a049c6ac802f131e166c1e783d5148226fc16187350a4a11ac5ae80ef06060bec396855d11951a2e38c86450e650c5e0d683170e061c6405d86f11a1a299c4e2871510ea1a2c51688b88d17299c38a8875138a1c643788b070d1620f44a0d24b191922e66d4883c8d1f1c6441e868f22190c5e05d83a5062e1c0c38a88751082331c7de84331a0e434a36ec6450e3221044368fbd0a3a337218bd0f5149d06b605d83170482172436e813107ca07d4792859f03591b7653090d2817f1cc405f420f84de083a18bc31714ce1c0c05d871510ea210436e8897a1a62c041f2889706f1228e6a18a048dbb04c4348c3a5149511ae2929201116d0c5e05d81331de2167405dcd9d062e24b418b8a7f08d602ec2c38585062e15fc5408a83077638fc21e8b7e88d702ec2c283170afe2a0453f8db723ad0c5e1d38943074e252418b83a7124a02ec2bf91d70996247c4a5846b0b763c044a0446b85be253a18bc3a712860e9c451831723ae02ec2bf92550dda34ec7834317874e475c05d88a3128e16044a292551b9e1e9215ecacd0a0a2b5a102c6e5207100567fb8957002902ee05d82051511083e235805e840b0af405d82050d22475c5458317168a2a1c3b286ff1f86083c5474317862e29fa348c0bb057a1b740c48a85150e2a2c32286ff1f861aa48a8887510f6223442a87770d461fd453e4205917202ec102871913e22a0c4ca8db3150e1a442dc9162840b0af40c480bb11721b7416d8a8b15062a1c54289950d523f0c2dc887b10fa1ddc446883b0d4608125a2c9f115162a1c6a68a7891732d1405d8a7e840b24b445c88bd15162a0c1028a7c968b475c5a282bc817702ec6c14d3d9a2e43c2102cc7d0a0a056c23782050d9e18541878d3c8beb17d40a24dd794022c1c58181b71575375649283a913d9353615b80ae9a5f13944a940a9945a2c945968d4d015127fe4ff83d3157102ee05d8d2e9ba730ac0658d6c90071fd458340bba3ae374c38c8703057a28b41d38ccd1baa37046da880301760eea401c803128d375605d805c9ba70af41d392550f4a228c6e7c1410b1e372e3738d3508b6243a69ec2311a7937261a083709b8b024406c42bd857a479a066c1791e4a4a4406082150199253619992f8857b462c38a88750fa20af454491d71a7e370437887191a7e210454290070d1a3ef4137843319fa36b443585b9209e2a0a15ed18b0e2a1f4443a86f123ae0e9c681894d0c8e333438c8d3f123e2104803868d1f7a09bc2198cfd158a24ec43582bd0b72147476a89469b8722c41618fe29b83349448f4cffa1262c620a8c6ed02a127d64fa8fda995f1c3465748238696208a644c6f519112db63b28b6c8837166c20d4c2b8e1a30aa010c3e500410e862de83a085170f5c1454c078dce33fa440cf91180d1fae34990008faf0f7c44045f18be21faa33ac7370ce9178e38685e28ad317042b444078eca101a3b6c6f10fad18061df86008a9f149c2a744ab8d5212aa02cc0591c590d8e37a8362834b1bcc0d2405380a61db2216c02d08590ce62e0833882bf1a6c0af4dbd86924d4a4e7c081139d330e34590c0832b14ac0ca4aad8a4a4d524d3d32f134d2a96350930692c325845c846cd8d261b32274c69d09d126fe98b89be9323330c4c84a93952616dc55246dd8dba1a4c3458aac9b77169c8ce8b5293f326541168a8293430134720498b93160f6c1e989a0931727e41ea898a9b6f04fc808496994020f4c55d44cb827e132c4b44a03940616146dac91f07b624926d9c99507b627c2501ca0307b626aa6d7c3a71b5b29e41ea8994958b247c1ea893a9417282c1e98ac49b5328041ed89a8942326e41ed8a109b4f282c1ed89b29b3b25341d38a889b3716543b28e530bde17dc11092789b2f1a8c04a92e685b31a8c13f83e30f4a49541a68d931c82026c18282d90605364e2d3805f05b30cec16c4c3d9876129406a814d187933fe3768cff2525364637685290a4e23bc1ba4d8d8c261a6c7604d8b9afa3b525bec9b90b762bea3f2c0c90fc9272e5be85b91395083e544820f1509362609688129b0b4ccc69c843f00b92aae60088ef06f12a5e54b85b7155505461a68c0102a2243a6c1c3a712991e661d3879895471bc441e88751f7221dc3818aa291b3100c20088d88c1b183481c4d7f8062036411e8d6897e7184c5f94d79921e35e254fc6f1107a21d454f87149a7f4ccc69f4d7d888a10f460088b1254935ee88f8a4a93eb09a49a0499da3c629424c3c987133a0f6c4fa498787a60f544c3462d8c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c2674bc7855a121a5bfc23501e92d8e324862319f61b0a5b0c4991c9926263448a2d248620c24c3c9871e9a2622343c6490d0d278e4208f4c93bf48142d6434597324a543b68b9d0e2e277c85092690689277e5b180b513c50d165d889df16be0d1444a4b5d8c2247b44e54b4592c62602240c72f0e5a1eec240847b09ad2b864af897895472a8c272871b15c1285664386970d2a1a4c50a4b418d2e1a6c5df4af588561c4c3774ad78dce1bb430f4acd8d2e1a6c4bb498d8dce11fc2348d34850b0bec18286a1276d09f6699827d050a2a524c5c98b10ed1dc63b8898d10ed2a5e6aa925102e512b65fe8c29184e308c256855095270cc406c4a8f84d20b3c826498b931647b44c34a8b8b762f3a544c04f010e1084540c90f1abd29fe904854094c3021c24c8d789427000c3404a0b86520b42311c6810d06021c41842498c4609221c2ca0b070a0e0463f4a0b98f2329a502d18b10ed27ee016801d02891fc67208378806b1fc48034001806e00d4000404f809a013c1bc415182a2204a4e1c6eb0861248e491893725d224fa4d4c2b71445268e06b8d8e934303f428d499786e20dcc0258cec929b26841bc49418e2216540b687a091db164c6124585968216ec490858513852336387882e8c8f191c357913f0a9a197a44bcf0118490c7603b8513063908ee46281ce839b101c38785bd111a17a4410889309f6129411d802d039922361ff87868efb1c3c4104517908221547de91b9215513f637f870116210ae6380858110ed02ee922816d0e220d449158d05053213f40d18c548153250c2c38afe800f001c54480bb000e02a415c8baf14fd0ae615c80070176434c53089950b761cd494741e983d2027c28b863e8d2329f42dd8994863b121c351929b099902a618e8007017602a43488a7e815302a418e80070176434c8b885b922f22652054c00714fe02a43be831c8153434c18e800722e202a42c0889681533ddc346831d000e1c6405d888d0cce21dc219870101522a02446c31d000e223443a87150e02225e71f8a80911b21544208725150a27d43228fbd200e10cc1378dbb147e0f644ca431d800e02ec15c8a91132e34840998a930e023bc4068857f0866454454b42b9800e29fc00380bb111a0ae444b831d1509225e53f8d1d1b590ae600382b90175223600380bb150a28fc53f82b9132a0f6418ec37d0ccd0ae62298a7e83433c345974007800e2c1418e8a2d03420ae43bec0bb0d2304e43be41a1800e2bd415c831d01761a440d08b048eb321d43e888410349068600388ed034202ea348c703163a16dc58281391a3a282c64588770afe3bc21c1c5bd07050c66295870d06310c7600380bb160a233415cc007193103be04280810605001e077800705721a4418e888d0b8e02ec2ca87590e62144c97b47598a2617c43ac488d800e0c7407780bb05723bac739862b892e208a18ec6910c5602ec077800705720c744e28b0114022c1c16f8b029007208c3facfd70b822e82348c2b907ca001c2e780bb0262463c0778f090dd634e421d845b092e14b2315c0bb057203bc00381890d224c4c28985f10c561d6677d86dd9cf2351a315c6a31dd613543154691817603bc00382b9063a1a8c98989c503121c643788b01160e42144a0886f21ba2232345c5691af10c762e5848a841f10cc10742b9800e1d6407740a98b22148c18e400781de0ae405d85950d221a2c00387f50e62200c13785bd0f0a30ac36e8d750de2285c38c8da90e5221bc44191c90fda214c66880a8800f090409883e51d1a165473985e5000e3cfa3fac5bd0bca352c2de8e730bca14ac87d863920a63b9a36ec0bb1aea4452345c6910dba1a2c15c80ef0e321c0c05d86f1221e4c4c88a883d10de218c44a8853249649545838d9b17e619143338aeb0fea2c0a348c68b0d21200e2de85e519fa352a36ec0bb0dba200c07782b90b2a16f42f2924b1a95200e36e868b211d1b7605d9313057202ec07785950b92090473d8f471ce6179486b89fb16c2122493286450d56140c661468b8d160ae407783bb086602ec6908d75074a4a3c663898f0b76199a345c2b901de0eec2198461017634846ba90b50d163592347d0b714ad1a2e1d28a57178e3be215cc2b90d1e446c36e89ad0176225c38c86f1107a21bc575886310a62c0432288030ccd0ae634786dd135a02ec07782b9112e0e94345894b0866199c528494b8afe3a3a44bc2591fb61cce68e8da88dbb1a3c13480bb01de34844b48a1315fe1c6437890d315d604c42db886b1086225a347c94b0e661b7438c86f1135a25344d48b010d1e1a34322866710c621bc4298aeb1007200c581494d919a02ea4a5c7330dba02ec4a088cd82721e92399d0d3057215fc07783a522e24a3c66384731d1e296c2198a570a0a0cd236ec0bb262602ec0778d2121a5137e1a584de8d1716fc245462d90ee2bac2db8afe862f427452742b98e321c0c05d868b062e28b415c8b1915e216dc43b89a3133d0ae638182b9135a1b7412c91ed04de36a409c800885731c0c15c91ec862f1c0c39989ad0dba1ccc077868b01760c5c925862c862f1c0c38a887523da09bc18b8cfd19190c5e2c883168e671a2c98980ba8d17434c0778703017634844d6868b0dbb1c64378871510ee21d434791088d1702ec0778d210e0635948a8837d8866) (ReplayFast.packedGroup 6 0xa0c37c8a150b8e3214709890f132e0ab4570c64f0c6206620e3c0bd0f420a0c20580b70b26071c5708b45855a06620c5c0070d760e54664818b19012b868ec9348959b2d144bf47a1817a2b3457085b50f42002c3f8806f06e21bb41bb83790816355436e85ad0ba2161419c800712fe0b5c35d8b45927e26044948f15130516164e891170b0a2242570c371017a253405b83790fe20114566834118e62b8450a800b0eda01bc376837704b2355436e85bd0b5a1744559887f12a51e8605e83710fe201bc1bc86e7016e164c6af87a0959b02f41bb87f100de2a641bc8045129a102c05b8acd2522305412c8ec10c264d2434d800715c244543cc4ae18a261a7c6754799a6921e6456bc71716151e663cc8a04959b1fc4037837706f2164c6af80e11533086c67292f493f30ce435840e78496039a4bac3db136d193e60a920d132e24cc1b680c1013e193a4aad2f312be161c4b19269170524e66768345845a2c82142cb4100c62e445ce8f95173107fe1c289f9192d071e4cb8c6709b2372c0bb40b7816e0a0c13f826f017a0ab415181ff06963b9c49a8d25028a034c0e3921f02220c241e383cb07d60acc1a282850f8f2d143e3895324d22b82142c9530e2e36d494a8284868b092c070857f0b42187c37d83451dfa21d442089390c22267c4aa84e5171525567b38a149273157c78689c91a9e31921a2c3450f3d157e34d8693141907fe137824b081609640ff800b12622b445e989230abe0dcc1a7895512720e124aad20d02e6030404f81d11241157e137825903fe002c2058ad117a6248c498836d132e157c1c2492394362d144908acd0f8e190c9348ccd0b7225d23e3d2f312f5157e2bf8145021a102c0058ad104b20a142af83391811157e2d0855f1ecd0a164dd8a15153e25920ffc259081609bc12581ff06e6063444d834f241a05cc0bb80c11b96027c2bf82850c9f074467642858c264d244e28a9883ff092c1b689971149039e3798cff17bd02de05e87f106f20dc41bb894d01ce01bc05b81ff12a233f4205800b15a22b143b38007156a339c35080b10b6a02a46508cb50c9e21da0ffc37919fa102c1b8834f049603849488e4f131a31d40c98c9501522c8205bc0bd0fe20dc40378cfd049615fc2d080b715ae17444918cfd114902de05e87f106f20dc41bb80e70ece33f405b800b158a25442058ad10afe001c55a8ce70d4202c42da81fe816f1be41b886e70dda0de405e87f1008a0ddc0738cfd05fe034c14283330b4215fc3b3876d081631d42b080b70b6a2b444aa8b8117322da464687c696d31a543498b5e8f8f1f1c77a4ad184961c5c94b8be092ab2ad46738daf03ff21dc349894e81cf01bc0228cfd04b2102c1a0811f0496355417f8e7912720384005891f01d6286c4c68acd00da0ce4003806318e501b649081ff1376255404580e717ea01b462c4939849615fc2d08ad70ba22294491c00b114f25444488952914b102c63a8c148a7322c46c540bd8a72166408d88a7050609fc13d82ad0b320db449c8b7b0e2602f407089231162092400388a484931ba411a88b0817b1be412782491afa02f406382468493166478386e91162472c11a80c70492121a49cc523124514e629c88a704f624e41b98f9114f7300421e8e8e92730db47c88d3b14fd14e649c83730a7214ec29a812d0ece163c453827b0df229ec775873d18023bac141827f0df211fc38986ef1faa20c43528309099e030c04f4a7b8b1e24e41b985390a6a04b44538f9104fe1d9c141827b0df21c4c5ae873d14f61bba49cc9391f2234ea49cc8a706da0342491cf911b15229e1b888a71f2234ec74748a786f216642c78539252224e41258cfd08161d9c05888a70d121a840039349137a121435d8395182a2fc44918982927312142c7859906e22b440608c3512712b461b885990b1e0d3466e80d301ae181449cce79116d24d61a58ee717ae3bfa499c4d902e524c649a8933126249a449c4a99a506253a4bbcb951ef22b6a358c6b10d2a1a644bb43ed8d261a6454c8b6907da2b4254bc215152d302637c8e41028a0db40888d18887f07c457c411b82360dca0ccc19918fe061c60d4199831606646044151887e054244dcc670102020c0c6800b03a2226a6b2c72d0605064e60d8193192d357e11b899705fe0db46aac0c101a633726a6c007137a24fc49b834718e7001c0058929127e25e44bf86f31ef1305660a81930306302260acc73030e3052487c34b121e05846434ccd8de643ca48fcf81123d2f4e4bc8ccd12611e8e21f8bd30f4524b61c2892c9a9700b42df8d47894617826a1c0d301820cfa692d20d1c2e0f1a676cd25136d337619f92f4998f1a0466c82b09787401c7a68bc29987128c61d42e18e1a1adc1704c998df217e470c87cb262a128c33b8c8b921e43c2643c6eb16c2243a63cc6f90b1e2a046e588aa985330a451d83db13d131163b6886f108a1ddc6148c271762056c5af4c29979247245df4b5d8ad2170490b803093172d744c54c27a3923c345c64c2391fe24224c3c64916c21a145098427084231c42434771942a17744c3877097ff31141584bfd85a2284a5f9c4a319a9261e38a887710ea21044c34ab39566260a124c5130d4a0922559ccef0e122aca5a5c9c7169627dc93489d0979f164c6e54093887614345e3929b08b2)) (q (ReplayFast.packedGroup 6 0x13d40e44309816e0d041848d388683170c8c34309823602dc35d86491a7e168423c852c839331c4361411b816e021c69c84a30d7502de37c80b70bba046c775924b10460d0431581c9083e01542b585c71c260c24061809f121b144c267456b82360d2c37c8eeb016e208c0e48e5f085218ac1a0924b1222408c18480d3121a17042b585aa9223072408d8eeb016e208c1a586f909fe244490f8f4b0c09244608d8eeb016e208c0e484290c564b4c1a041c98682046c77580b7104633f40e48911126b144c21d8bc680e301c412281b0922307242cf80b68d931c5c8d841c98c560d0408d8eeb016e208c017924b06961774364890d243e0722486c5c10a6216ac30280d70a02408c184486197364a0c5c546c98c560d0408d8cfd04de3bac05b8823005a00bc7738d1d249617740d180770876165c3b684870862140c32490c70b82262400391ad0ba2018c1ca8c290d923e344308a111a9e45cc6d346cd859a2d82315c34102363bac31580b68683046c77580b710460d2c37c890d016e0d042cf8077023633f41378eeb10463474925834b0bba1be436687131b8e121c4888d090d4a3c948044911816e177408d8d1d19fa09bc1a086cd0e263bac411802d06961be42aa46cd8eda167c03b8eeb104600b4017924b142a39cc4ab84a3090e001c1ca91ad0a06445c6148f8d1422267c3668da687730ee443b490d88b610a457a434182363bac05b88232496243463883090c9211d42348340921b02dc08d924b142a34744dd85dd19fa09bc7758823005a0d2c37c890d0e26155400391ad072a36a4622490d816e046c9258eeb104633f468e826f0b2e116c5e384331219243e67c8b2a921b28546d489bb15ae242667c8b00918f2e045cc8505169901e662d8cc1197a01e460d47b78d261a645b34629a60a0bf208dc0b7023609fc16d840b02fa0d743148007269201dc1ca86bb1946307413ac03900d61dec3db82751ec6095c6548ccb19591b76744820c8c5302dc2ee811b0d423e146bc92550dd61bb4251867f064a035428086dd0b651366349869915ed07660039349068d046e05b81d90c52136408d85dd000e231a26cc5dd14c2321426c8d7904f619243cc48c78ad224246bc4629881602dc2ee80a70c52184c3d081d90236271c50a82590eda220c6688709965a2ca48508b248c53285405b81d90236096488a86290bbf2b9c00386f3072a4d244418cd10bbe3d645ce4629942a02dc2ee80a703b2046c12c840b0c5209bc38487a10fe120066bc87cb005a2fca3f8c6f310d6210c3f6cf0d16051c2695c8643199a1c5c318c71b1595046e2cd8139023517761418f6089b30de41b881350dda1b9c37584d88683128c298843083b302dc1a0827b05061fb40ec83410bba1db44dd800726920d1c12c8a1704de001c8d6886b10862e647a685df800e2cc21a3cadf15622ef41a386308bbb0d040ec89bb016e01dc3b6828304f609642ee87bd0f1e220c66885df10020ca603b83288bbf1be42cb870912ba231c48888cf123a177c48645dd816e01dc1a0828304f61774400834104f60a0c05b80770bba0ca6324802d0052128c3e585e10e6e261c33f832917f917762058341224a1fc40ec80b704b215fc2cb85dd0f4226ec50a88768e131924016802909461f2c38987088fe307644dd834104de09643f8480192ba4cc491d47f19b1a2b5c309876d10d6210c78692b88fdb2d742b4802512b91e8638b871b17b62694569808b13f91e6634f8e4d141619fa314c0b706e21bac37386ed06f204d4092879886830dc405b8379026a04940ec86eb0dce0d0437687a12692018c3b687990c511e8637586e70dda001c3ccc6f90e12021c2518d788e1320042f0463195be3de4518462992ee288a26cc6f914c21a7c3fc41d9881602dc09c928b06e609ec376834f09b24d240ec8aab0a9e16fc6a585e1093a41c20ecd33103b1136605b8139251609ec003859d038f0dcc37586e70dda1be429f8a7f0e6e2a243fc40bd9f22352c55540b7817a02dc0e3834b19fa3b9c1418145126a487c1f6c5bd22010ee638b8c651715071e05b80bd038e495413f87a50dda0d044a687f10eda01143e483ed00162b1435884d90f7a24fc49b8983222e1ca43848cef0fda17441dc85bd224513663e484d922a61ac456291151a5d0fb605b80bd038e09fc3d287f100de4954376840b07da4d2431892910332305431086291cde16b2318c34f0b26066454b8e4f131a18da1f6c0b7017a071c13f894d0f4a1fc402287c900de495420584d9252218c40cc8613222a0fb2318c0b7038e1e9492a80bd04fe25343f8806f008a1f2400386a109b24a442058631182a44543cc46318c6218a40584799816e071c92a87a5017a09fc4a687f1008a1f2426c861307db0fb4646879889b31b9c2c98b9e838f1e840e384d88c9f479c4b244d9801609bc240c481130225ec95d8978890324c44a78bd31a0649a44a941c78f42102c05e81c718ea193c24080071611120626c8b450b6a136414180b7017a1be448791171c261204570490f817a479a327c0bd038e31d43b682590c9e001c8b291ad107a22545ce8b99154e3c0c5ca44d989b205da327c0bd016e102c3d081c704de0a0c63a890f0eda0964156864f152e06642bf8aa30f7a2e745cc8aa71f122dee3568b30954717746328aa2921f) (ReplayFast.packedGroup 6 0x98c1584039972a25a45ce8b911ef6288a000c001016e1be40278eeb069633f47738d3924aa062c3898fd51b8e00e468481e5121a02dc0278ee70696495467e80391a1207947848001000e254437c8eeb1a72062c3898dc71faa34948e386a5055a03842bf862705d207c45af4039809e0d2c37c80b71dd634e4000818b0e26371c7ea8e5f19fa3b9c8e382831e1249548cc827d00720f1c1e281bd059a22ec4a18bc7090a34940cb8c148073465c01c80a30331065e69283eb078e07940f882bd087d062e0f5804e8263116c2c98934809f02dc0278007026223e469c4131800202dc176802f009e04c43d282d7000e4d2420586bb072a31ac0168197159a05dc0bf8c80826302dc02780072692102c09881972522254400383950d76062c242808c832f013c00380012692102c35d8395003a00a40178bcf0b26495466482d7159a062c0cb8a971935061e3d887a8811b32040c38c1c809f02dc02783730002172404681fb1a7208d4374924083f704a43898e5b05061be40148554811b02dc00085c9011a1e1469c408d816e013c1b981291cb60a0c13d80010b9200a42f2885a809f000405b81fb011a02dc37582351a720ad4251834f03f605dc2058d3f18ea454c05b836d04de0ab4151804f001e0e14498404f88da11e402742bd874e29f215ac0b70dd608d469c801d069e0d3400085c9056a1a8442d84a30bce0c9215ac379016e1bac11a8d39069a1b9c37680010b921be425193190ff2078439682b5090a37b215ac28d0f3a336490982b0851b01e46ca8cdd065a0ac20fdc0b70dce1bb40fd800084fb10ec34f84990a2631b212bc3d3159107f64bf893f12f2260c5e0892883731b040dc408d8b9204c48458241011907ee2e492411ce6179469c842721920e1a0f9c1c50b8607be29884a30b61066632486870cfe3c849674001800233f415182ad016e0d2c92a82691dd634e40cc90231dce3c248cc86f903de168407587131b8e397c2438c7103e6465c8e0841083e734941e381e101c224b20f7c00103d7137c05b4199800202dc1a5925504d2066477341e78e8a2cfa0ccc34b0df21d9c01c83c7078a079c339873c807338a419790e8800302dc01c80011a72021400b80250aae046c39b8f850c46001c0cc41b9810a102c48c88ad119e247448d93491e290666042840b072a4d240b0c1eb19590006000843b0372000405b802f0072408c0cc8161000e102c02e8a2d17120e545cc8cad23ee07cc22d81ee83e72a9c3a28895113221043bb8bc30d9609bc16e908b1436168466441efa0460e5465d84a70a8e125c2a88cbe83d72e544d48ada837300e40009023000e4d220ccc27f1b25000605b8001083e017421580e50072102c22d845908d206640039349072a06e20e4cb8517161ab45c34199803a00b4014802f0cfe1a1c39b86a105a2034c302885a800b0e046314001800a02dc00080070072102c69f9349072a066423a81b9918e33120ccc007072a4d243b69223005e102c02992551cb62e4416b8b99068e09bc656926923ed014e37689c2800b108405b80390002001c9a4805d082a102c37c8395197632dc002925504fe4c4c3738ca3007a014c6648d3501d5014e242847f0b423074662854703e500163b38f10800300e432484a30cfe1a843438cd9005e484c05b873705a2030c00e80a3005a034c298843108f234fc01480d710b618142a384330ba231c4344840b08fa0ac4137800118ea00140fd822703720664911918918f62d1c356805283731c5c38d8bef057a2e6a0ccc199189624220ccc65719f2211c56388a313fe20ec2828618800b04c417f81990f8d00061378415003a0014098800082af2da43db8bbe80ff2ad44b48876807302dc01c84ff00fe34e406486c2823724048c3407f807210a405b80e508b601fa072c087084e34e2066cd390c9202c60b08b60807302dc01c85cf0df21d9c70986ba80ff170c28785b10a0233a203ec32501ae2ff203cc0c3018a1b0a02cc6bb106219e433880c916c5013e37686eb009d00e605b80390bba046c02c8f090dda329498986eb0df21b9c3fd908b04de0d3c09886a705560ab43fb81af0366151c2b98c67047e17442808d390146146c2188433000231d402992230f3e01e45638c4b158649a48fe40798f7a243a029c969156a2c2c43f8c7b168e18249348b788003102c256805318ae000465c81b91979016605b80391e121bac376811b08f21aec027c431046a34e201cc03924aa1bac3768309023602dc027847d055e10c435d932704f9013e3b384cb24aa1bb41a786e720ae03ac3d2929105b6102c0e484750d761a8405881eb03de038400580788073046c05b86bb007201bc23e82ad06e21bb4375834d086208d454a4039942a02dc18484cb0eda046c35381c9086637ec02784490846109423a802f082a00e413782ab054600140758c7520ae1bec05487bd24462e645ce8b911f1249a4625400584de28542058053197232f46608c1b1962329c18580050a8e03341c2819912610016072807f09c640b402c81f3101207f40028d4912660e1414640538c264d2432b8cd71df900e635d80b70996102c37c83711aaa1b9c69a81730ff203ac6058cdb00fa31d465c8c7f197a32ac6608ca1183606642718257007240fc0728927127a07cc0298779056a055c40641c9890e))) (q (q (ReplayFast.packedGroup 6 0x10cc1ee840b07c60f3c2208a15001600ec00386bb072a353449c8c9a807700041ee83e5004e092c205873b007611f423c889b1b2214fa01dc001079e0f741f283e3004e10cc2208a150016111412587390df20dac096853b0a6e00ec03182bd0dde1c4c4d6840b0866110450a800b15a2039c435884317a610cc23290010aea25ec7d0897c80c7000401383dd081611f460a403ba41a393c45b400ba692002c4d686130eb20e9c77e85871505009e000873907ba102c1f183e50e620f3c0318027000e1aec516839526922fc401d87bb01ee2dcc88b85df03b100ee01386bb00020f74205800726920e541f181b90e7600ec1b7920f03e2058201dc0270d7600041ee840b000e4d241ca8cb7183a00ec031860700fe05f42cf806b19921dfc414858a80ff009c003839500020f749a4840b0d7630741f186f900fe0dd463586ed0dce063c1358acc80ff00041ee8027000e4d241ca86bb08160f8c1f2873b011a08dc16b8d5515322b3417f8c14804f018c000873907ba102c1f183e50e760f3c013826f06de01fc63a81770f7605ca0bbc001004e1cec1b7807f00c605dc1f283dd08160f8c1b7859f1dba0be41e7873904de31d40b9c0f702e505de00083dd004e09bc39d836f00fe31d4031840b0e62058c0bb806d22a605e410a829682ef000439d83dd07ca0f8c031802706de01fc1e781770e621ce407b82f9098105de1378c75081644940b9ca150f421db45a5883d112a1fc438441638b2601b47f58179042a0642013c06300020f9439d8731004e058c0c5402780c600041f2873b0e62009c0b1c07700ea121424180a78432091c31f402780020dac031873907c60f941ee873b0e620f3c37c81630e2605cc053859f024a04d417480270c96013c19286ef239607fc2d284870d024cdc16588ba814f102c94882371aaa2a640a680a70c7e0384289800b014a454c48f40a7a5221db4205857f08fe31d431d8c150ba2029c02280f7142a05da053c5d106721db450a80a702ef1e842c28a05156505ce827806282c7000403183dd0e761cc42c9860a81af31a40bf8ced18fe4834628406d8816061c327406380020f7420583e307ca1cec03680070d7606e41ca934917e200e48be81f107ba001c9a4840b07c60f94096813902ee092c6408c9b252e060c55381fc8073001c9a48063007102368be8139011a25ec4c1870503f901b600083dd08160f9439d806d00fe058c0b98077049631d4156837503a20d3c15380eb02ee035a0e8c07706ea1b9c2388d3482e7058c000873b00da01fc1ee840b07ca1be40c5826f06d231d40b9871303a23b740d7933116b612dc6fc91cb01fa2f1a0e8c24b01d60a5a0b9c06d03160a0c13d816300020f8c1f283dd0e7205cc76e81af266212dc0b3883117f905ce00083cf07ba0f941f1873b00da01fc0c5826f18ea058c205824b15a20a5c0b980e112462f4a0b9c00107c61cec036807f07ba102c0c583e518ea092c90681730dd24a5489281d119da248214bc193090105ce906800107ba0f8c39c873b00da062c1b4827b0df22ff406981730a5e1bbc2b78f0482c7000439c873b00da01fc1ee840b07c60f941e7857f052e168403b818b04de09ec141836918ea058c0d584b705f22ff4320847f09ae28544dd87a10ee2333459541638e26168437c82d10dd2058c02c42d197fa1bbc06992a2852f000439d806d00fe1214131c00107ba0f942cb8c7508161cec0c5826f090215840c3418b80020f8c1ee8739052d01fe067854304f60a0c124406d80020f7420583e307ca01fc1688c7500da062c3dd806f00ee2f5c12580eb123e3e04676418b80da0b4403f800106de0dac1f183e507ba1cec39c818b024a04d4174802f0c96013c22f8325090e07fc0c08f6f198d062e11b82631aaa1ba40a689de80db00041f282d100fe01b40ce818b08e240120c5c00107ca01b403782d100ee06741e783dd07c61ce463a807f0e761be464886fb0f761db4241847109ae15d450a89bb0ba233bc585406d80020f3c1ee83e507c61ce408f82d118ea01fc1b7840b0316006c09a804504c6355412586e90dc6053417f831501c211a44fc891f067201b20c5c2d100fe00041b7836b0e720f8c1f283dd0e760f3c37c82dd024a0ba4325804f064a07fc311818b19b20b2c29582b119ca1bbc7b781b10ae2121a16ec11f18ea102c1258237028a2f5c131810b19e2401407085d1067211a44fc88a7014e01b60368a1a85a33a3c03fc00106de1ce41ee840b07c60f941e7857f05a21db416e85a100ee049409a8c7505d2192c0278325093628544dd80a70f4220f444a807f17322e748508b9085d3016413142dd8b2e08dc174814500de098c6aa86e905fe0b72174c597046e042c088848505bb165c125857f04c611b437188a50afa002c2e888a685a30dac39c86f90b1e050409685350e261bbc15ec64b00b10ad690a833e811b3074046818f252231aa14bc3750dd60d34131cbfd242a098a146d1d12085098e14687b90561062e3408cd903160ac20ffc677051a000e2838003052e09b20fdc6ef07421c4a0dcc0070192032c0dc40cf819e0dd20f8cd910a85058e0b18e7f13bd07ae56f82b7146106667db80331a1d065e12485428317485405b40d783fe24b205bd159067e03fc26b4059906201640428622809f035c0628a13067e) (ReplayFast.packedGroup 6 0x2aec58583ab15fa26c498787e1146e190c35683ef1aba403433042578e2a21d437884e5107a1c6c56e42498b2a30aa072c00b17ce064c072820b83fe082c50e419383260842072c00b01ca08744dd8611139a27244e58fc30dfe42648f6915110f6122413784330eee396440d85031d35087612c800b0de2087443a8fc30e2a2b8c369870110d6210c124826f0ca62c92124ce59085e2dc210ec6f1107a1c6c38c8ad881cb002c5f3819903f626ec30889c91f8621d442080e5200107ee0fd8fc30e2a1c045b841fb84b21bc443a81fb107908666eb8b04842b3b8c08c852b053648cc76342118f0e101c2f4877d0b7a1014750889283b3126c13d879917ce0d2437c85550f96059491c8ecf034b4aa4434419997ce0d2437c842f11563e1c6bc41938e1e0d2437c84070bd21df47c988570b7a224c3e6904104f648da072c4330331002e00080e519fa09ec003800b1dd60a0c0c540e58002002c00380e5023717242f48f93074634e4017801d10b50396005811b0afe03920bbc8b90999039600087650bd216f41c1882f255e039410d824f0dca1f9c949411b8002002c0c7800b02e609640fd8001000e019488a8a9e81cb00043b285e90b7a20bc0f693370dca4a4c792814d1f4900ce3728e6f2525002e003800102ee064c00583e5003628544b480cd00662c0407285b5023634e453384a317410396378886b108602a4845826f0fd903360fd8a9f15221c0c31640338afe1c6c56a903d01ca470a00dc3e50b9e046c066400b800e05dc0c9800103b2002c00d8a6700020a7c003401b82e609644e281a480170964003871d0e361b4438f829f15aa2b0438a849b18ca1d6413784331a1e3edc019801b008a002c3cc420b8d2e2e1a0ffc6930d3628820fec47f08f2343a0ecc00702ee09640c98001142a07644dd81ed0afe2a7c0fdc71b157507b62fc870d0e820c643978d530415076612c8a15231626ec0eac6f115761c6c41e887514ce1c520e8c1390b22122c0e3c73b06f209ec0e341a590ee1bfc3818a868327001c0bb85bf03261a7c24d813f0882009a09fc5250b7e04fc61c41939a7e001c0bb800103223434003817704b2064c2bf896d0ab63a3c21989ad034a1c6c40281b992d62c6a0d2cabf0b0e24ea0c9c00702ee096450a85250b7e3e44378918b129e370438a88750fa2210440b89ad032608440d2843303e230e42448abf157213a44f941938de221d441e871b158106462df858f0e81063e2cc8b0c80cb17a442b889d00ca08120c5c5e90b7a0fb442d41878d3e105a0bbceeb02ee060e0f98d3882ff07048ca405d850609ec775805d087a256202dcea5038a016c377417987ba3bac0a08c010d3e1e8a0bbc1771b660e9c3998db482ef33f4141827b04de0d2c77580010df205cc0bc817710463474455918b14ce3194580417799fa09bc4a7817f074e2a0c0bb8a8482ff33f413783dd1dd6251c4a492830b0202a463c894482f333f41418ee707ba3bac37c85b5138a26b4709849b025a054402a41778b0e4a0a0b9c1730d2e1a6c5944173941a1a4c503416790ba1d443f441638ba213da0b0c6990e510486885925e822f148c1478c011ff9041e4ba8a0e820b20c461940f792a20d144db40e781a60b4c03e40d7966e0b7c507408d811a0bba05cc45b0209029e43a8859133e278c6a7408d84fa1d9a03fc3c5082201f61e2821d079501b6350930280d72d0451d8693146100e62e58e12806f095c5074027a48607c2005c6eb06e9000600083dd08160f8c1f2835d004e002c0be80770072167c04681b3035e39fc03680070d760e549a48c1d18d6323c01b810700d61dec3c9812103aa07b462e406d80020f741f2800b0072167c03b808d035e39fc39d806d004e0f8c39c807f04f60a0c03e8dfb022e4a52046c001001600e4031873b00ee01b40be802707ba102c1f183e50e720d741b5836f009a049404f808d000e1aec1ca9349183a328c62e827505c60b9c65692191965023617482bd005e013c19282b50892000c1588ccb1e6100e6000873b001601dc036802707ba0f8c1f287390eda00e4046836f04f60a0c03e80a7036606bc73f821502ce045c4ef40a788f2009a046c00107ba0f941f1873b001601dc036876d0072009c39c807f009a049417482bd005e013c192849b089101b609c80b90b3a06cc0d782150899018e2cf873b0e624bb2005c02700020f7420583e307ca1cec398800b0076018c03680070d760e549a48c1d011a0dbc4a8818f18d50236046834d046e0dd2046c03b08f22a6403ac4750c7d01b603180010e621cec1f28027001600ec1f183dd0e7201d41b7827b050631d40b1807d1bf6144c31a8eef1fd601b203ec9d5057a01f203ac06300021cc439d83e5004e002c01d83e300fe01344fd8237089211e454c8fa680c7000439883e500160f745b98027088a002c000806306de09ec12492a480c7009c22280010e62002c1ee87390df201fc1b5812d0a6e0af40fd403b80ea11ec23b80a6801700041ee840b07c60f94005803b000e1aec1ca934917e200e201dc00b00020f7420583e307ca0f3c63a803b00c601fc137848115a2092c04680d70f76064a046c76d14362554142407f804e11f40c540638076002c013847b04c6168201dc00107ba0f940058027009a27ec19c8448801700041f2824b004e)) (q (ReplayFast.packedGroup 6 0x9ec3e58d4711dd06860b280d3035e1b8c1508bfd072e066619783270d0104ee00580a7042a34a45f3801b06921be476b8e59024a1ce439d82bd046a04ec37285e1094600c414c826d0596299c0cbc07700c60cfc158413b8f9a0a646cf826c814f006c00580a7027609ec14181938e1e15fc41780eb0bf214ac7c382768277029c00d857f00160d2472c8e5b0e621cec26480a9080e17bc1d640ff8e1e15fc417842f01d5029e00d80a70015034e0b28c05054206ba062c39d033a0ac2053cbe71a521c3c2bf83490df2064c0cc8c23014e09ec2aa87cb024a05946068df6814f01dc5f383490df23b5c72c81250e7220c43e6802f05320ac443882b5018a03fc22f848709a6112200dc0d31dce3bac00d8cfd04f63004096826f1a3a04ec005927d069206dc51680a7043a0fac0fd8a2d07ba1c5443a887310aa33440d08b2d032e224424b8162843b0d241ee8cfd04f6039c688829b073d065e4ec866d1e3a16ec4ed40a7814e1b4c36886ff0dfa353c6668bb8814f1c540538196836f006c2df80d31dce3bac67e827b18020a0c458812d04de347409d800b24fa0d244188179043a216c2518f83142a1bec2e8871510ea21cc4208cd104c6065c0db89e113b242f44ee41b78e2a21cc4128875108217440b986571e1a1b642198431089615645a8419789ca319459640d381a609ec137800b003649f41a486f9032e28b413e86fb0e2a21d442a81a1036d065e00d85251f22034c141827b0276002c93e83491a9630040cb849b252a3b3c3cc8e7f0dc60e741cd829b2465065e2df81970a4a352c73a425788664002069c28500163964398801b1dae04e4096813b24fa0d2437c8f9104ae15a460082991c7e481c371826d05aa3504069839e84af30ec5168c3d1faa1bec12b8b73135902de72c873b0e723b5c09c927d069202c4600829925c609b437282cb0882099c05b828f890a0ac2142c13b0016006c1a48e591dae04b439c8141057a3e0c26282350e761cc409c927d198630ec600849b00060a6450a86230596095c4d6803b8a4a3b54968803b183e339415842578e2a21d412c86f1107a1394318413b8036002c1a486f902763bac1ee8ee71a3a01646c4413b80161c3c00d927d06921be409d825704f609f62df8525186609f48818c3884fb3e4461980d11a2e297212bc13b00160d2400d927d1dae04b409c81f18e1e06446198c3b06ca0a64881417382e6194a0e4c7010dfe2e9a09dc13b0506002c387801b24fa0d247c885bf0a4a03946a5812d03e2204473a4173908a21ec27e87148277002c387801b02370d2476b8141025a0392082c70f10621bbc9718299116103967c881048037002c1a480e51cb609ec00d8eeb174a07cc18640598e1e46348b583ff115622a200dc0e50016046c0b98a2d142a0d2472d827b1e4604ec094801b0d3e321402c80b1174905ce00580e50692396c08d81730392095c7dc8fc31771095e43a8855036f2ca45608a07164a06dc59341c981ca170c08d800b0692396c13d8f23027604a4694821d0dca490442d85d1171641dc5c581c909e108761a486f90aaa031c3f2932882e709bc0b981a103f71bfc37e8b3283431c548f68875108206820b9c5c304f609bc791813b02520d2437c81730df613143c2855482e7170c791813b02520d2437c871510ea21cc42088250ca6195c32086d9086608d47df8ba510b61f2c25185d10862112c2ac8afc8237002c387834901ca396c13d8f23027604a469486f9023607ec27e8a2d02e507ee7df9103238505ce387826f16021c5443a884123da194c78689171539046e2e18e5b07ca1be408d91870aa903960b980e4834b0d2437c833909360dd413d87990dd21b8c94a8ecf1cfe069491c40e583f603940058349043a0f7467e8ee71b7a09bc13d8111021a0f1c8ab83eb252a36a45a584e510c108760fd821d0dfe1bf45c9421d843a1c5443a88550431087600580e503f6087438a8b0110ea21041a4825713ee0ce424d837504de09ec32986410f31095e0fd800b0e2a21d442080e5043a3c341378ed70672445210ec25904ae139437f8b3283f7002c072821d02e607ea10ec3dd22d6072c6de41fb81ca002c0fd85b5043a10bc2fc8d27258236f210ec4fd03f616d438f80e500161c5443a887b108221443bb821d0422262c4e589c91376184413791511cb210cc39c89cd1036103484c421d843a184403289c6843b1c3c1a486f9043a1df442b80650d4e13b44fb828904d7190c330421d939226ec7868339110d07ee072800b06921be410e81fb1f7e10bc2fc8f870c9639646938dbd05062f5c960872f193103960058be701ca3b9c092820b19fa09ec1ee8eeb0f9609ac3448a2d142a01645308ecf030209d6280832484d7002c5f380e51dd633f413d87cb1dce0494105826f10460f741a486f904d61c44771894102da397c2aa83eb1dca17444488a1110c2272430889cb0dfe47b2135c6f9098a1c5443a884104c60ee41358b291e1a2e3a135c4c516021c5443a88411e9a47b432b89f70866125c02a87e91719098e4cf88591e9a353a105ccfd07ba3bac1a486f9155d0396072825902fa002c1bd835d042a13141058257160e2c04262871510f6214443a884104c616ec58583ab15fa2c0c3f18a370c8640043fe803d0872402a131c4c50e2a21cc668887b10a2) (q (ReplayFast.packedGroup 6 0x42413f80010f4a03341f183710dce1bb467e81ed0bf2038630f82ff1c2e07a2066c0030212001c350827f07c61e9410c83710dd61b9c3768cfd1f0a000406681351af2080c53584a3036d033610e824b00061e940849291043209fc67e82af04c6168407580e1191a1ac4066426380060424003827f07c60dc41a7834d0dda33f405e421d800604241f1800104fe301c1b842198006042400386a107c609fc18286dd00d906fe2ff81be8407127c35b867e83e32a94022815c83d3158439792d483731d94729859305c215da0dbcc390bfe1cbc3af83c10b65064e2cb927482eb05045ea8c0081ff148c2c8813901fd04c638783651a2e13b208ec4fb1125046e3f287cb0015046615180c4822f041400d40c7987e0f1a062c28304f60d2437c871116fe0e741cc864902e21f94477401786923b8c08c816d002e1f9414d802d024a14bc08e88231ac5029e1a48e5b073a36ac05340a99dae04b40a088311cb21cec1a48e5b19fa14946a58c01053209b4165800b073e0e5c1118e7f116d00a6374800b247239fc97885ac803720c40588030802f2f9c1a486f91dc604643f28299106203d2005cd63246616b2001c00b0692005c0628003003615fc054827b018e045c014864d1f05045e2bf852301fe09ec096871106921be452e894a818f002c00d857f002e000c29180ff025a0504388834901c902a629180ff025a05041a48e5919fa1ce439d8f830a7a0af4212864d053204ec2704003818a02a400583490006045c01280c70fca0a8c1cf4117802e000c13d82831162006c2bf800b14f603fa082c0c70fca08d40ba923881ff49c469340038036002c00b927d0afe3b5c72c8cfd025a1cec001803b8a4a3a3c2f08421088230f2001c00b002e33f476b8141025a031472c8739057a08d405b873b0e62006c054927d140615fc1a485251d1e178466180ff0866000c14c8623059600ec4b6855b12de1c5c0dc89ad10090316054800b002e006c2bf80c5023609ec1418f87022e0414239411b802e002c062927d1cb233f421740c580160d2438780a9002e0314098811b05464b8a08dc70f1a2e046a098c0c50152002c00b927d06923b5c67e812d03e1031600d80a90016005c387857f0692031413d8283020a009408dc2a3240d04161a486f9020a22c4016812d0a7e1cec54040ff9f223bc46618c00818b002c00b870f023502a600b801b0afe04e477840a786920e6476b8cfd1aae031200bc01b0afe002c1a486f9014e03fc2648711002e3bac1ee8cfd1dce34248938c4910260a0c2fa81bd07f6371c72f81b704d1005e005801b01fe132405383490326396c054801712be240c098401780160d2400d80a701fe13240c98e5b0152005c4b188f10261005e005801b014e005c07f83490326396c1378b0b099202a438881e9120a4bcc098c1311a7107a6934926f18c5064e053800b003603fc26483490df207a413d80a90ad2064a054c57f184a02a20f4c00b003603fc26480a706921be476b823713f6064e3268fbe81ff006c2bf800b06921be45f380ff1dd633f4411827b0f96064c3888e5f24e9064e053800b01fe33f45f38d291dce3bac1378823002e006c2bf8a670b7a064c24b843b00aa07a40d041939b5228b458082030e2e1bc488a8192840727448e48b968343144c21d8c4d178d064e67b8c2681ff002c69480170036085407f8193004a021c3f288ff19aa0a8c7e94193814e03fc907827b002e002c10a8d2917ce1aec00d857f06921be43e5819311de15a43528a6719aa275487d8fd5093a2f1c0d0851905460aac398836f01a63e941c98330834331042de8077178e187431985ad1cfe06c20c9c57f024a05947d240ff8016005c10a80a717ce34a4516801b0afe0d2476b8e59024a1cc439d819301fe020c04387e51216490447f89050b5e03a42e8819b0c7e140c8bb890683270a640d0813b9a8648646ab801304d903fe5738a2d006215a412c86f1222a220c425821881a7036411e8c1e802f029c005801707ba463200bc0d30016006c1a4813b002e006400e8d3901fe204a09dc0d30036002c1a4813b1cb609ec0c9413b81a6002c38780a7003615fc37c85f51a4e1cec0548dd30991034e005870f003615fc5f380d3041604ea0dbc8bb178d034e1a4812501a60dd20c1c70f080a369209dc00b1a52029c00d857f04220bac53340a7836e002c00d80a707ba33f4773827b050604ec1378183040602a20c1ceeb0305080e4fd8bd7134e3bec1f5896716de0b24934896083f7408c192807909ea027c21d84ce836f029c77588230c92002c67e827b050604ec3e584a3036e1a7c7678275204506de0058d291b5244540538eeb19fa0a0c773812504f6006c13786f900160d2409d8d291046192407a8a670b7a216c2e887cb09464c640da8a1502fa047c1d7837b0de20d745808c4f112a0eac3f087ef16161c5c7fd8d2b0e52333418d83f10f5e190c10181db136104ee38783ff05464152053c6f90016006c053813b09920d240db827b05062dfc374857f015216f42f2924104ed06de0058e590e761cc476b801b027613242bf860b0151068603b82b08277002c5f380a7003615fc09d827b03420dbc09281b70106021406480cb046a19d43618622836f2f9c694857f071e200419441a184f62f9c6948d270e721cec0d082bd046a) (ReplayFast.packedGroup 6 0xf7401c81410936015200bc0031612002c6c281e90036002c0a0801704f60dbc2b48f911501005e005801b025a172c00b805300020d24084856900763e44600829902760a3a00dc003004e2c2200bc0530002002c34f801b002e031419c83491f0604b40a082bc8037002c34f80530002042405e80b70672049409a82bd046a02e405888ef003601dc158804f0af6060205bc00b0d3e00040848139025a050408282bd022e09ec05b40bd80a60004084800b1a4e3b5c39d827b004e069424d87990dd21b8c92081d8804f014c000800b0882009a029c05300161a8c7c283e3017a177434540bd8f4a49541a6800b017a0ce416c40bd80161a8c7c285691801014e05e8052804f172c6938739004d03563a4886a819f38fc005405380062c24005805304f615a47c88c011021014e005800300a6033c09f849b00bd014e00587650a2617a403280528153154c00540a78a5619348784053a48e093c029405f93ae035a029c21b0d7e12a2014c00323322c22005c1e91a7e07a40058cfd1a3a3b9c1a5800324aa1e3c08f912500a6002c67e828304f63bac29c400b80be000401487110236071c005873b0b7e396415181b88017017c00081090052046c96c811f038e1be41a4852b0e22000c0ca8fd701aa02a43c781b90536002c7708e7f1df6014a014c05f0002042412c80030f7a00a439d85b50b7e39643c781148053000c37c802900be00041a4816f014e03dc58440a78006017c0008109005245ec3de8259014e09bc075816f0dca00a406a801d005e4904001805f000204248bd92d9023e343407040a782de1b9461c80290912017c000810904b2000c05391170eda0e540988fc9166d034e398859f00c6034a06acc39094a3d0406a814d0b59029e02f80011cb21cc40b78003021200a48bd92d9023e34345b98052805305bc02f80030f7a0004084825901521e3c88b811502de017c0008349021202a40cb8e59014e1ce414d819d0736066408583490df230e43779021029e00a20cec1090536396439c800b03331ba405c419780be0004084816f0152000c88b878f0f7a096408a816f00be02a400081090dca30e425086e31cb21ce40c680b9072e39fc085819d0b5a0ac497882230c0a48540cb418d8dc61b940cc800a82df017c0f4800300023b5c693873b1a1a14947c88b1f0a864a9423d843d049623bc0b7818d12a105be73f816f13bd02a600085251f2204e46a5812d11de02a208dc6f900020d247df852b1a4e3b5c39d827b018a312488185e0818b0004693873b0f0a3b5c141827b0e220d2437c80c50aaa0a6c0b8811b1dc104c65af8bbd176e04c476d41c7842a00020dcc0010692029c1ce836f132d03ae88b80ea822b09bc075c76d10de21141018b2a81c314e402940c18de6383a05cc29905362ff202fc05f0172042492a87a50dda07b42fc870d0b2e038205cc003018202e44de80d6818302e402f86f901820d2445580eb022a04d40928d2d0c360a649988030822b030405c800301d64b6408f8a1500a503ae02f86b51a4d03060f4805f0e1a000c37c81d10a46163c060812d02820c5447c883108b6322a060c58f038e47aa05cc05f0eca11842f780b901d635b428885e307e642b412792671b7902e602f84610006394c6d8832f0bde1d9417080b90692101c2c988f901b232bc08a873b1a4e36f44cb8111268502e602f8e531b620cbc2f787651ba217dc0608221195e164c05c81b90e7649e4297881284072e447a68b9883d7167c1fa413183d62ef202fc05f017b34340f4406d89f61d6a02fc0bd00be07340368003023e042496c917b00a503de61e8fd5187501b605e805f069204c202fc1e9017a000c0c7805f0a4a16fc61e802f025a050461d89570a7a2cac090929100da15fc0b580f71675017e0c780bd0b7a301c2f48f9324aa4b0410189fb11de017c40942038eca2dca0c7c00302aa2c22098c6f91dae0a8c09840cf86ea0de4376873b0a7e11e406740bd83d2063c1a7834d0dda02f42df8f9106d20dac69d80ce81ef26dc57c8ac901ee2c841ea82e480bf1cec11b85e9258205140208a9900bd063e0018b0924aa000c101811f25b21e3c0c78052840714946a583751cea03420f4c003161103ae3b280ea836f14bc69e4053849626f4083805282eb10cc76a416b8e361c6457240d796762cac06b8b3082ab034423c8ef080bf1cec398805f0c7503ae6b68e530bde035470e40cd8dc61d2c33f405380a6283a036c24b0de62eac67f897902aa2ac202fc47f0c71014e4db8af901ee2dd2001c0030212001c3508f8507c609fc06683710f4a017c09a8d7914c2321c03682f10876014c23484ce80db017c03b806c80bf000c066805f04fe1e9467e8109000e0ce4066800307c609fc1b8834f069a1e9408480070d423e142e58aab02ea054424c876a80bf1be40018109000e1a8400083e3082e09fc6cb8f85013a017c2d3833b058a03ac12a849908762d4a075c5cf1ae64062036c0030212001c13f820d00d9033600181090002001c35083e3019a09fc1b886eb1f0a34cc10186ed01d606fc53540eb8006042400080070d420f8c066827f06e21bac7c28d3304061bb4182806d01220b040df80d8819b086400183e304fe0dc437586e70dda1e9408480070d423e1400080cd01d604d46bc820314d6180c0b540eb8006))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c34c86f110d61f6c5258273032a457466641958e2e0d8c581419186a205747558f0b01ae16f43e285e7094230da010c3ff0e1e0d448be81910e5e00820c8c6f707fe1c3c1a8852322fa1cbc39d8aa881ef1bdc292863d035902960008007014a3f6c8418049211d029600086690d3203dc8b889ad23ea001c37890d3032a0e9403b83b50a0a02943508049032e29e2052c0010cd20e941da8505132a22fc869869913e209cc0c88be5014a059a0cac00101ee45c433490d3135a1a648fa80070de201dc1da8505032a27b435080491482065e38d82b91dea061c199818917fd06560009171076a14144c788b521a61a640c886d5028210cc80d8fb526410646282800123ea167403b80070de2222415c8ef51f6620740c38333086613a476f82b122fa12243358ccb0f3503165838abb018a28020a0ca57149e292c4c78e8f1a0e15fc495822d028105ee04584da81ef000400383b523ea19a4349818f0b8a166c0ca88bf074a1a444ca8191076211845b6844d00e2006c03b817b2086047c09b8127044e356410089f104e6022c07b4191800206448fa4195800219a40c9c999000247d40c7859b0b8a0ed43348193076211845b6844d00e201dc0bd9043023e04dc09382271aa247d42e2859b16da001c45a898f0036356410089ed0116077c3d588430fd610cc0bf4193800247d40c781918b360ed46a886930de21c5c41e8863109a190c7c59175201610cc281844b0f01063e00090d2830f3f34526417fa09e292a0bcc89510c60a548ba416f8bf6317a0b3c27317b10566322884d109e210442a8865096a3ef20a8c7170d5a45d485090bd24e6219a0a7c6ad052505161148d6e82831bc45fd846f0da220e209fd28109ca09cc512413b800201dc37e82b114ca0a2432186ad0cc104e68ba90bd0a06174440f4135a17a1534805413184e63fcc66684330db645043ea412d89ca29b2094c0cf0252174441f8cd1217904a637b8ef11d1e1244219844f1cf904963258312823714946a541198b1a225a08bc5bf08d504563248b6082271a6425741098d2a12aa082c6951b41040634a927681ef0f643ca40f18e0e115a075c0011c3d039e1df888481c30f0c42e407b94c601ea06bc0f1139d033e2df8ab71de10336163856720b502263508e6b264a198c2db815b0a0a0ccc35383050402022404b84bb097e22c424484330cfe4afc0958830809301240f880d0818b2cd433140bd8d420b1c50940738a3201cc08040b9a1a2295205bc405053642fa058c097244102ae2e48f910a4a1df43c385e9015616ac20284fb118902ae3be8787248e101474240a78bce128427b405d8e2a029c43a8873079e2154668805c814f21dc27287191671024e1ff89be811b16fc0c885f91742453c7e5876280eb0a643c1405f85320c4a02ec725212a42d48418c831ad5016e43b8719160901663b28d6d0bde178c1f940559a023bc474784211879014e37886fd1f11013e23c8074809b11f423c81b31ad24a22024caa50092057201dc1691ac100e62de85ac806711fc267402d88020b34701402796ae401a010cfe10b461d7a00dc6b90d6e036200bc5210ed1002e374867e8013007472b4003870600cc41740018016000c37c80171dd60f741a580010212396413d8283003603d40048021106200b2004c0171dd60f740008e59050609ec37c834b003603d469381a30e22002c004864d1cbe064c71f89fa8013005c000800907ba396408c801b802e0f74000810906963bac00580030df2006c7848d3900b20234016401b80060004084801b00be005c0138d1d07ba000472c827b1a4e04241a5801b00163bac684810d1026125c14187cb01ce1be4285803907f6308447d82450076067c1c98ccf091d00ee2cf80708073005c013800106963bac1ee8d270212396400d8d09021a204c141800b1a22030c14d809f072e067c0d040278016005c1ee80011cb209ec69381090696006c2e082831dd61f2c684810d1026125c2d580e7001227ec0a88539186a486c407401b802e000400483dd02123964141827b1a4e3bac005869f02f2006c4118a610c9207ea00dc14517ae044494a400987ba3964141810906961c3c1ff916b0226082a000c0170696495400580270b9e006c0008017001235c4134400986963c242e783dd1dd61be434f818711560bbc00488ef118205fa004ceeb001205640948255151e0b3c3a78622804f000400d870d002e0d2c775800b0df2200c00d8001002e002c013829f0e1a0d2c775800b0df206dc01c87f511dd00e61a583dd0df200241bb89fb014d009e067801b802e0d2c92a8017004e000c00d800b005b008c5954027802e0d2c92a801b0006017c00080171dd6002c2e38027104617a45fb4027804e006c00b834b07ba3bac0c789fb046e455c0e58812804f000c00d80a900bd006e00b834b00363c2437c800b07ba00040c380270b42346c775802d0506063c09488c110621b34049402d869600041ee8eeb0df200240ac81291062016a013c34b00ba02aa00dc00b0d3e000400b834b07ba3bac37c801b104617745308371005a1fa4066855480371be4005801707ba000400d8eeb1dce27ec11b85c109361fa41c4816719c60b344d3850d009a343a00dc6f90016005c1ee80390882009c44f801a804f3bac004854f1e6a14a4477401b8df2) (ReplayFast.packedGroup 6 0x1bdc03b818726221c34291845104be03ac4198d5900621a840c4835b0e5e116c06680e70ae500b604683a5214e0f6400283b1000e16ec34c805b04de1d9401686a11aa2190c66690d30e361bdc2e28eb914f100b6853808d00b60e9400283b113e2022c1d288bf07b2475c00385bb0d3209bc6a88643199a057c869871b0666171453c82a3005a029c5aa408da3ae001400390a70b761a6402d826f115e22cc51f88b50e0604045259171076a14140a2906f2106023414085811aa2061c786807710824c4443192db1141051652586f722e2475c1d8826f250616040c3870d0a46097c4404101916a00141d88007214e016c0c9906f21060a0413c818a811b0f6c2dd871510f621f43bb883b02b6198c2378615061e0512002d0a70b761a6402d826f0e2e00141ec808c800b016c13787170b761a6451f808d1aa23c3441f8cd1000a1a3a046cccd0c863542002c0052141017e03b828c80b7016c578800102a2017c02d8101132602344d78b0f16322fe438085810572139438a871b0e322cb443a887d15822c9c40b883b06a20ffc7558b291602281c63e85bf0a4a31dc274410182a2017c02d8b59135e2c3c5fc808d104e04045938159039a2cb20acca510e022fe42728c89109a22543238b248203016c5ac815102b22cb44728b010b8a04020acc8e50e2e13942bf8b011d1e01dc5928445087a2ca463086ad10ce0a6446141518d2a016c594408d80b63dda02fc00100be148c02d88e5011a001c4138509248a114422d812711ea00c4052c2991a59023602d805f11ca02347bb85090a464914228845b024e183a046c05b104d017e580805b814a016c1e7805f1cb21f0202fc05b079e029472c80a500b6420c1a88fdb0e4e1c941e7805f011a1c048478049212a19140a883170b02454438a843710ea21f442a883b02b242d48b482b30cde12243ff8a1f09ed05664398cd110ea21542c085d50e8e342c3ff83eb1e323a8a0a8d08f02a2067485a4151a11e1a3c2cc90950e021c9435581591d1e10cc7de91511ad620fc6688646811b29341ec89aa80bf016c7ed908300be0c5c8478049212a163c347808d08e642d2046c50500c20cd202fc05b21063f6c052819111d9016e000805b014a4d4446a805f0b6a26b488a859b0a4a2334747843300ee107414c82b106661c8c5be8af3136a400435680759082218c980405f80ea016c9a8805f15de2bb457985811f8621d44208aeb15ee0df43f54075814a016c9a8816f00e9017e02d88d526a2029402f80750b8a01dc029870f0eca0692029c4fd0de2234c4688a4915da2bec5798af70e2e1a4c3568a3700a61b247c6886704e6175c2ec878c80eb016c575405f80b64d444a080a480b7017c4d68001014a017c046819500b601d434c86f1035a06e42c08b170e1e2c440a8871b036e2af20dccb230e1e2c6c0a8871b157e06de44083ff053241520d6c05f032a01d402d8699018a1b441be8454818b13f443b405b8d32299c525928115fe2bf4139870105721c5402d871b10f61ddc0624195814a017c03a861b00ee491425b8b5b266206542848ec3262204dc22d88e1033f081c0184195814a01d4046859705d62c2a046c08d0d321bc438b883d09ca065415c8b1102f22c4a0cac05f0d32139453386f10e2e01d458d815186fa3e2a0a0ca4f05722932046c699014a01d40468ec30ba221fc1f58ed3217e0d4c284844b0de21a6438b883d109a0a242b188e90b7e1962046c6990de21c5c41e889510c606540a840758002017c0848075230a017c56786ff18de1a64940887708aa1c6c38c8433017205041d4827312760124492407580ea3e74052808d18dd04268768a4e80eb017c34c84e500ea0ea44a386f10e2e20f456781790f7d01d64958587149d017e052807500be16ec08491150b3623344dc410980021d3202fc0a500ea04240cf819d00bd06960f581a1880a0a6c3ae8323056104063b2870f03d6030c0cb405f8de226e45508a5b0d322ccc59e805f16721c6464486671106218c425810080bf2ccc47e859b1d1e10cc222843d1f1623d4630871b0c96017c565419f821201d405280011f3a067638780f68213042403a81310149065e203870f00361d6c3ae85f3186104c658581258b3e2332084c00118dd01d6000819d00ea04942dd874d0b363a3c0528433023201dc440829905620ccc2dd86fd0e2e1a6437889b1136626ac4da86af021245440ac8646824b067403a80d38e2e1a6437884e50afe01843338f8b165d01d6052807506a204c40cb85bb1f221494053874d249a43ac09b80e511020b3c092829d0722034c1e24197814a04c403a81910e2e1a64378886b108613942bf8e8f08663e2c5298ff3141104c605280750322065a03ac19d0d32029409885bb1f22149408d874d1336263c92685db023e19ac1a989b100ea190c1db8984826306740cf8699014a13942bf85c50dfa1bc409881a111d2149408d8ef111022ddc47a866b00e904c638b86f110d6210c3ed84e50afe1bf40d08a53026228220d0c71710d6210c44185c50c863e2c78684330a7a14743ba835f02fd067e05287170de21a6441e884d09ca15fc2e286fd159e190c7c584330a7a1b9437486ed0f7e4b8c3569064833b065c88a819985b61c5c3788699107a2254431815191ae236c5818151160d065e88a8a01032b)) (q (ReplayFast.packedGroup 6 0x3fec69586a707d60aac094c073152500fe2e28241026600fc20d4063818e009405f83e900c61cc42e2805b0b36356c071825b1f5a1494683855d18420e5c0cd804e818f343406341258c461a1427d800c818f049413780c6824b114c02d40c78b3a3bc40128a15023e04cc7ed89ad018e0494094871706fa33e2094cb330c863c3466688490dae1f7c1b38a710b0229ba092c0250e1e2f2a088ce3f00b503e68c2810881d31c3c0f584050731038e2e280ce819b0c7c4658e44818f136494040bb8e4e1c8c38f80e280bb1bb45bb405187fa05a41cb8d770361009602e802500a2000463792450c3604bc0f08239047e23742cb816d018e1c4405d80d90a2a315420780e8818f0ef422d832a80bb01440008c6f00a204c401283e700a201742da80f90d46027406382410199031e27e8a670e2a21ec3bb887510822c0c0638b0681f3017438f8727000213f403b802500a2038c2cf8241024a06c40b480f914ca167c03b8001160e29b4088850324ca174485e8337112a112c4208257090d04461f38f7f00ee053c8bb833b0ba222ec93240f989fa03e438a887510822c0c5858b0715d62d24259900081f31c7c27e8b07161602b63798b03015a2bf4321835f01f221b42a4854b066d03e642688950269038e533862c80bb000402e80511495031e786820f2001017601283e700ba172412080c70d460274066c51319e607dc2d49264818f01440928aeb16162c1c0568361033102b65818a3715f90176012805109fa299c38a887319a21bcc43a81451576298c5818b0b160e033457f4025804a02b4028800100ba31bc2e385930a2639840c486a30c3617c41228089054a0a8c14d8299060a020404d80e2811301dc044922b217e355c158405d804a02b4028800118de062435180010c3649149988b5b009a0a94151830505fa365c0a588e30fe5013630d8077011242fc46582b0804b0144098800100a231bc0008051015a0174012829b05320a9c2e3859f063a0134221843b048a23746bf803102ca06bc088850a804b00040288c6f00a202b402e80f90a26171c000859f00ee0c740268443087608f41228025056204a498e8a6b0b8e031c24989bf0bce1f2c7f192ab0f2d04a66ab8fd3018f23742858a6a804b10cc2e3800109fa1a8c13780c70cae0094602816510921b943718397035e1f7c08f81290a163082094c3eb1ac2274c340812914da29a46c38a5482530c4455d40f9800231bc20387650e1e144c2e386a30b3e01dc60284c3063a18d4122843b0be6031c0d080f9119233ca063c6a304f227542b6808119e5017600084fd015a0144533871510ea21ec439884110a23344098812904de01743df8acf0212190c0668f9d018e0a240c9866100fa1aa405c40cda36a05ba063c00103260d441ef83ff018d0176000805114ce13f40568131138a054402e800102622714066815882a31c3c0a8800109fa014405686a303220a9414d829903263e7c1ef815322d6365c182850d01b2072c04d84d519f5064e4e2815883231c3c00089c502b206361ff905482b3420c0ea4151800213f40288a670e2a21d4420826f025204c63498b0682533c346b589c9250102b6028805b054602b2071c59301b21cac2f6845d04ee431c37680f4815b000463780ad0002445402d826f211e038c38b813081c713643f840ad8002136402d807518de02263888001248a301481b4075a22a016c1378a67211e4a02028c0ad00a205647804051815a01d422983e70002155c26c87bf159e4d4432186ff02121414028857f0b1e1c540b9887510f609bc40b87770112206c05c405180a2173400080ed06a60a6413c876f01721aa403780e302a2042a037c6e50dc614f41368433056612c2028c097050201bc222813d00a1042e01583530532481a076cc4701d9033e458841c815b000405685cb0d4638fc27e87351e021efc567857f03fa11fc38a80b910ea1aa428b40ad80ea1bdc000805b04de09e414082a309b23e442df88811ab21efc56783550dfe3c3441f884519a221ec38a857f1d1e3bc40678465021617443ec8397073a42f43ab896e80eb166400080ad244a13443df8acf022e10cc23e8445087a25cc497829904f20ac43b7833301721aa434980752001045e9128ed50faa1b9437486ed0a52149c09e841925c502b62cc85c5000202b402d827905020a8c4668f911d1e3bc44408d59087a04349a887bf159e3e74067810b022e1a6409486e1072e1a840c640ad8b3217140008e3f0882099c05687c9063a1b1204cc5cf0132421a0c0c6f70d3e1494447849b21ce4a5476781c3106206043a987f88317289453683d7027d05be7dc887b0eee214443a88410dfa190c786900122ea217c35686610cbe359c6c084dc82bf070409181f480db03e4036415988f243ba0a8c43320a1051638d83d11079038607084ee800b00140c780010e6a475a080c001076102562bf8f00811b3c042cc808c80fb1a7c1ef82c702ba026c04a8115010223ac4c8807d11b2006c24a868281cf0f7c1638f0b02ba0454040809b11d626448aa80d680ff0b1c03f40e1859e2642066c49b00d21f5c37480e0811b126c34f85251c7e110427b9295043e078a002c001000900b678686c7107d001694790a70b761a6402d826f000a001c1d891d7011a0f6445f802d22e24a04869857f0b02) (q (ReplayFast.packedGroup 6 0x166c2e28399002246b41ca80b3009e0ccc15586cb00de218c51c89e515162d92008c0531f5a04dc071829900260d4c053857b00220b3c1e287390d0100460128053014e15ec7d68137024e034c071802f08be0a641cb819b0026341c1298077244a4b64000915b00d6166c2e2817d06f61ef473f80110165013e4f485bb16cd00463038475009e0aac39682b501b6004404a8dbf0ef21dfc6ae87b51052037c2c582911992196c65c409597ea306460781d709722702008c2650f66004404a858b105620a46a4877f1b7e30446b38c12812b305c64f8c9318a6037464e406580020192029c095026e114c0298735015e031c049c59d110201540178092818f031c062811a815f114c0298735004a1edc04a89bd0002432c37980cd235a21bc3bb80ae81a70294284845b006102be03b80251102341c13c8299086602ba066c0c7005e2202063c127026e176c2b688f50f11025602984530b3a01dc0d781b302ca05a425b8b5b25fe093407e8095087a11142b6819e818b0d441ff8eaa81730a6401dcdc3007502de13c8788815f1edc15883330cce2d9458e86631791014e39a8453004a014c4de8a1500023f6c5a18137024e1c3c44080b306a60a64072839907fe05aa029c02508a600047ed8a15137a2d0c08f80af00a602dc50740538de621bc4228f0d00a629d205bc27314b102ce0008d0700cb10cc03240af8e2e2cfa04ac5411ebe121a03ac71713d629dc51e816716d5019637980651f1628d201dc2991fc63f4c01d848c80cb1bcc05b8f8b14e9016603b84410011009601288dd1f220092029c6f322750096000802480871c3c1ff80b2804b010c012805300b2019463784f31f2e050c015828702210196021805900a601d463780251baa1a6c032857f15d202ba032c6f7004a375434d8fdb250213941378f9d00b614940324075808601643a68053004a16ec9a88c6f0dee14940328095098a149403a8dd4815f00947ed86f31f3a1c5c4358843015e3c0402d40af84de3c3456740658e1e101c44680650cf64a4a03ac08d02ea01d202cc04318de016402180531f2e04ac05740b78d36450a057cf9709e6163437b81191ce610b43074059808631bc01280431baa1a6c02980590afe045c2198445087a03b447a802b02160a64372870f030a3e74567839f20020fac41f8cd121421efa02cc05300b21c3c2cc882e80b300940218dd523be21d4292805900a6210434d817f08664004567405990820a2c5e88ff280a7010c029805918de009408487110dee148c057857f1c7e016c075844500963b7a057c0251baa1a6c3a685b91fb64a04137811080b3010c63780af004a010c0298059268227d41a88eb303e604f4095860e815f014c0218109015b16dc71f935080b31734021905123d610cc21e84450256199c30780b880a7010c084802501f2014c7ed824b0e9a16e46ea869b250209bc139805b12560504116871917c607f405c4053808631bc01280431baa1a6c02980f90212298c02c9351030202e432287bf159e05cc0578273056e290202cc02526821a6c2db928104e6031438d8a4080a7010c637804301f2477c43a887319a23e7402c8717004a1bcc292805300f61e2c9a64059808604242db935100a7010c08480251022047c02983a905162492029cf9d149a1efc8da8ace809b065c02c40438002010c012805300c602b402685c7049202260b6859500e2186c11e8089053603642f6845d07e5013601280ad00a6018c4e2861b0b2e2d6c02680cd0abe0aec7ed8b03161628043218717228e3334426826f04e604ec52b40ad80a602940b68711248a165c091812f0062068c22d8578808700943c5805300c605b405280ad1fb6016c88a826f050e4a042bf8042815b014c61680250f16014c031816d015a031c05b80250f1635ec27240c78e4e1c7c31686ff168d02961a980a4816f062c05b861b0b2e14544ad40ad82da02b492286df0dd21bb4246812f053203d2056c16d0e2215fc2bc861b248a315422d812f077a256a031ce3f1a4203fc3888bcb00b5014e000806300a6009403b80c70b8e00242198443087623d405d8a4b0abe13f458380ad161502ee387818303d502b6056871510ea210405d40098a26167c2e38177090e1cb41d9929b098618d426780092279031e52584fd14ce07fc38a88751082031c3f640bb818e195a03ac71510ea21048a88ff314a9018e39a80538002014c03180250b3e233427e8075160e292c58580ad8e2e02b203ac78b23be21d442087ed018e292a031c001004a1e2c03a84fd004a1e2c533871510ea21043f680c71af602ec533871510ea00944f78ba300c6298c52140c784e62802031c78b14ce018c05d812c80c71e2c533813f16161bf405d4053818e2ebc063802500c600fc02d85c50b36356c071835304b603a412e826100ee09bc7ed878b0dee3eb408f85251a0e04c421983cb078a195c0da83eb0716211c03881b10f5a308411380a70bce13dc244813300a647240ed80d313cd04ce012878b00b609bc32b883f19a22df466f89b51df242e2098c0c7004a1e2c031803f1fb6016c2e2859b1ab6038c1a9825b01d23eb408f825d005e01dc1378525187a341c61c8c43094210cc2e885eb0cae21243ef813119f21c5c38d86d706ce291a098c0250f16016c13784330cae20fc668912516fa) (ReplayFast.packedGroup 6 0xf2037c009151900f6000803c80d700241da4045808a04340f2814280d32314032c5e910420cbc81c401980320d64768809e808301040d380010285018e1b6903680c300240c7405d801200048b8402385860b3c011405b80f215ec18040158d46143404c801480b31bd40a240518012434a027c0090cd101360048f76808700240c38b14807f14ec918403d801247d201dc009000d00e634980d4805b3b44375806880571bd41ec886e8023188492d80388013002400888e480130004004402791920c12004c009002200f405292451602142422d85da8027010c86c8a44801300445808011007a009c00480131659002601385c5002200f4004802d0e7e114c0278137019e09e402d8b2a804f009c0088b00804f00f4229802d007a00240088b29161e2c645928027165a341c44084450056024a013c6ad22da009c5d8402d807a004439a8b00804f43dc5af8bab02ae2edc28285d51e1d00260168009007a029401d816d0b2a01c402c8765009900260048a15001200f40168011004e48945804027804e0044578803d005a167c02d88cd04de004401389af0b7626745038b29007a01dc016859f0de22cb438b886f110602d4580877719a20acc2e28d5b01c62c941a98139214242f439883eb0ba20f146214009807a00b4008803f00ee002201fc441160100f60138011104d00ee2e28658802717142cf80bb00ba004a016c02d00222c62016c03b005a009a01dc03d004e0044503801116521a5c0e48a510022209c58785810e2a21d40288011104e1bc40a28ac100760a644408b00807b009c008802d165a209c4ce803d007e01462dc85b7160226bc8bc8af0807f072401f86970d3a082448a891317522ed42c088911a62185c685831b0d660e346e6403f8e2e07243788877107a0ae45d48179174d00f65178a33144e41f4515402d8022209c0318b00804f00445954025a2f2005e05f803e8023000400884d1004a000400b90cb22b6010c564803d166e0094000801100862b241a88b3b079e2cc4354802d1f3a45a41598051004d00b6016805186c2296201ec3511d56031476883fb007a02f2021c3d114b100b63578725079e00b478d8026807b19240e088310ada025c0ae4033a2263d32015c353016d00862e6813d100e4afa00bc0251612005c01083bb0866004400084611f3a16340128b3b1662190c38286ad0fd620fc6688835214242f4805826b07d6174423340218dee005c008802106a200ac3878765080e0ffc0218eab0eba0e6c90882511a260f32015c0110002009458a8033166e00ac01e4033804a00040088b3b16623e7438b801700660142010c025002e0084564871b00a314945988b3b02ea201201ec68d1f3a1c1c3798b3b0d563f24364848902c500860088017007a1c3c085802101560842010c0110002149444e802126a100f60128017166200f4015c0250002004459b8f9d004a00040088b3b1662005c292802b26464d42015c525002e004400086f30b76044c010874d112a00ac1a98299030a42841f5839e807b009459d8033802200047ce8525011a4d442dd80210e9a00ac1a98299030a3b541cf843307d60c1c3f540218b8a16ec3a6859916ee03b200bc02516121bdc012800100222cc459086f316761a4c00b803306a2014471f93510a0a00f47ce802107fe00ec21e84451dc20a640b8803080a32c842db85b926a21d342318a630ecd00ce00b8025167600cc2c78ac916621c6c0308804806700940008011015a2c8200bc0250002004459d86930dee2c84379801706a200cc0288f9d0e1e0ffc0218eab073648441e391490e6243f43ae82231a260942019cb210b721d34292807a802f0094000801116761a4c59086f30066254447988f714b22c545648b310b0641740a2871b0c8620143bb8837199a005c139846f18fa198c0ad82310456174c5dd4051962a01445984033804a00040088b210b6a16dc2dc93510e9a110440885251e0204f409580650e1e06fc0858031092e16c47e7803280cb2c842db93511022047c2dc874d16761bdc3b3808d19c22cdc322869314b22b241db8a0e8023004401288f880a71a6c0294059985a0222029c273199900f638b86ad1f19005e321870b0d26333401e827106be19f428f801680a31c2c35685d50d9100460128011161100ee387818c80231cd400880530b8a00ec387876500ee07ac0098281034100ee02980110b36114c03b804f026e038c1a98279053202dc158833b01420144535805900763b5202cc53700aa15741ef82c31ac9013e2cd85c5249a15142948527088a15b405c8c608023014c008859b088e029402c401180a63eb409b80110027171405d835301c50046012805300223eb409b80e3053201dc158826104ba09bc91292d900e600040358d07179610cc23a86fb0cae20fc668801307d6013c1ca81e6809f166c03b85250dee0e2c0d883eb1f5a049c09b812520c6174468f8b3e802701ac7d6813701c60a6403b82b104de341c2198657107e33440008bcb0df611d412e922525b2166c1cb8169033618dc2e885e702521a9c3a18b3e80230ccc02980251f5a04dc0718353024e489496c800122b601ac2cd86f70a4a341c21980111cce01c41c9838b05560394320807500ca0e543289033009d004601280531f5a04dc071829906a64894000915b00d6)))) (q (q (ReplayFast.packedGroup 6 0x9a40f783e100f60134013c1cf006201a401e401d802a0f8405c8269003a07142e1807b207602b40f7802f0936128494d8039010e009c40381cf0ee626844ad80be80730f8492e83f8805f170c0e283e120ce16c43a88cd2805b034406e8a4f04e600e2013c0a100621d441d1401d87c202e400a826907c2155c2e681c50a4a16c403d80210946256200ac1c5002a0f8401685cf013a07e45e2801d008a02cc3a886a3080200fc013804b00d900560168bc507c2173c04e81f9008a007405b84030802032c6fa8123025e02340178014805b0074022802d080610041f081c50b8617f404081f7007a00fc4ad408181023712016c001012a02ec016866507c207142e185ad20ce0e8c2988087011a12940dd81cf0ee6201c0588df4808b011415f9317003a0f840e285c3078e1bb42d685fd0bfe0364048804d03ed01161f081c5079100b600e802d018d00760e2801d01120f8400e85c903ee0074022834b0105011600e8d0505e6396c041403b818e0194080803b008a13ac07f406d874616b4298808c803b02d403685c3038a0f8400f8767015e03841e49045078e0afc17a86ed06b207dc0fc85b10b5a3d0427c801d12b6351402a814881c3019403680fb0b86071402083e107d6038c16182f503ee07e410b80e120ce16c46dc85310a660392070c0e1018d03966fa812f19f5038e1f580c70b8607141f083cb0dda16c4070c489214a0402036c5c30ece01b205ac767016902f61f083cb0792089478b403381ca038405e80e307ae0024019834301cd001600292e8821b2ab401e410b8b7e16aa01cc6f30071042603c853c802f005c01e40f98aca3c6c78140a9820e03242dd804f01f202a4030410781560182039c6e500e502de35180b6817b038c13980e481374464024401980ce021c04d84c7006202f40868018800b00145bd4103800a4242037c00500dd04060028b308027001400940ff800a2e7207ec005020d03ee002812081f300144eb4037800a00da07bc00522b503d600291ac81df001486240ed800a432a075c00511e503a60028ac881cf001454d40e5800a2862071c00514bd03860028b6681bf001454640dd800a28a206ac005141d034e0028a3c81a300145d940cf800a2f32066c00514ed032600289b6818f001459b40bf8b42121a05ec5cb24861f4a012c03d004a0182013c2171196009a05dc35d010700f4912805080db020c03640b981064cb205bc083082d02d604184628167020c67040af81063ae2056c0830e7902ae03c8f00814f000402740978106452c07540658002019204ac00514b100ee01d839481071bdc37c805080f70d5c405404d92b600f2016c2c707c21a8403d83030f4e0cf4140804d005a021c04a404d858e0f84350807b06060a043d3833d0106013203dc3e10102024404b8095009b07040de807a800b0014000804c8087000402140a5842e4202050c3e101c1027e04f879080fb01f4073409f813e0004459409f91ee00241d288bc81331bcc0b040959da20b1c1ac83c9080601ea049c45300790216000806a800b00040048005007a114c028407f810a021c06480cb263d0196026806514e5016e690803c80ab00f468385bf23d61bdc0c4805506fe10f429184511a42163c0048f910cd633d4100805b0e9e26fc0f6405b80aa1a846908e3f03120b1410086850942016a02ac07f087a148c22889bf1a42163c02a407f9c7e163c239807e811b00c447592dc80ff34842c78e3f001211945a7808d0126268c03f4093887a163c2328b4f011a024c6908e3f0012026404280948133163c5a7843d1a4238fc00485db058602568cb90810cb9024e29184511a4238fc004818923d61cdc07786291b4618041938413058648b4018408d905a049c21e8f910ad901fe69b8f131d2e237c17d407784e600ca03ac5b500e714f403040538c86014a036c3e706fd0156292826700a901a61f0815e802316ec008406580124232031c10f00c5011637f807480830024080403f9f22018201ac7170b11006e34a866280231a74990400f8f4e0aac0ae400d87be01fa003c00922e1000e00180770705000e7c985e90eca16f400380030486078494985af0dca01940368068800716f42f4800725821d94006800f0c1a000c3728010801f001c00085bd0bd24b040208f930eca074c00786e50b564a4c01a8635255e25c42008761011a006c08183f7206e0ac201ac007035200f2007c007000216f42f492c1105e019441081a9049e051c01f80f7008a1afa006c5e9000e1d9420390fd001a053445b8001028d00363c3877d0bd21d9487e84071f2616f4120811d185d001e0048f930bd21d942de8095001a40e43b08e530dca1a9c2d5929309123c9410980730036040c049862f000e120c15881af001e09bc4bf803512f1024e3b285e90b7a18d403bc59f0079003603982171f2617a42de8077001a0cbc3aa84fb0126102203bc03d1b62208437292931e4a16f42f48077013218bc0d740998eca379204acf930eca03ec0468f37042e232c190809510421b9475290f90ab9025610b8f930bd216f43aa84fb0127419c0f58246811b03ec2f487650b7a40e43b086e5064616ac27d8f930bd21f9c006820525250226120803c80f7006c45040798b3a00f2022cfb70a4a0344022929480eb1c143858bac80e7091401e40718356) (ReplayFast.packedGroup 5 0x2540018001000e0074064800b01aa002c053801d00ca09cc36b86d50e42007c042802100c21414292865510f220640b38011012e10cc03c80728017002c07480c700c200240428001012a005407786f5003e02a438c8017014e00f400185250b7e001c282801b091216ac2e881051a4615fc113805e80371c6400ccd9908660422007c11f02a9002e07480030d42002c03281010c86000404a80ef01520314745801f00d6013c0038505001e21bc00c83330036218c627826f0092014200cc2c707be1a8433282db06021e9c78580c301b603cc35e8bed17d208cc5f5400f908a1ddc32987c30d9d00360048019001e465c00a8027058e1a8403f83df001a3c2c180804700ce0454475803103963b42006c019001e455400a8027001a000406b82f7014a42041ac807d0442052c74480708033003c00a8027001a0b1c0ae87a7014a420499d82210552018c038400f802a009c00786a100fe00641638bdd0fae13ec1ef86a10af6126c1804019858e1f7401487d6801b0b1c350807f001a1bac342800f003200a604784a311d5006635080190135003616386a107be0034755933b0186420419783010f4e1a0c00cc4990031009e0208009018e02143558061002e0194322907f01ea1bcc00a80a907be040c000809501da032401588831f921b244298cd10912174407c86ed0215008e36d80c0802f01540558027023e00a41dd846108660194080800101ee00bc0118017015100a62c78523000200b401485bf0a7900b602a80f700ca0404013811f0156163c2918039005e10cc03a802d00d62854080806501ee00bc745886f0eee00cc0ad86ad01a6014c066403980ca0404013811f00aa00bc011805b015100be38b86d701a6033c03b80cc80531c34291858f0bf211942b940278b1e16fc76c4023900a01aa010c5bf00c1007e000806b0d2a013a00ec01f003a007c010401d80c20054134803f0039008602b800a803f00a4041401d87c2071429280210b9a0f840e281ef00f6300c8d5400b838a007400f83e10b8602b4005802f004601ec0f780270dda14cc1e383cb00620c9c11d402787c2170c0f7807b0b5a1894013402380160f842e1802320ce16c437683c707960acc1f585250bca007401d4023801600bc1f085c3015a007400a80230b5a407c31281f7039e00e41e580bd11d6030c24b80a280730f848308d15092e237c4734023801600bc00a83e10dda14c41e59157094a008c032402f87c2170c00e85e70b5a419c376848909420f1c063907f07d6040485280408017170c00a8269007200bc25090670b621404005403987c249741e583c90dd64bf2017c5c3002a)) (q (ReplayFast.packedGroup 3 0x18400b80430baa1bcc38b8d23045203ac11780350e0e33bc18d808b1112207425e84e7013e20547d9843501321f3c445817a800f1bcc43587db0b364934783811f0866008c1b3400380c202ac00140058082003400280e88007000c0538061010a001c1d785bf0a4a002c244810b0b6217442ff800f106e31f42bf810c801f000c05385b70002001c00f80590129002e0308003014e021400080070a4a16fc1d780130e363a2c00c400380060172003c0010006001c042801101d2007c000800b003a3f6c0548015111220743d680a701aa032404584e9091201442df8525001e07742d8401580023a2a008c0e90002) (q (ReplayFast.packedGroup 2 0x5c02186f3000200740748037000e01742db80f100dd001e0128001800201940018041020e029c00580d501fa0254032827300c202a408380a70d32000c0208717001a001c01e400d8a4a0182005c05d00161414042400b8192018437980fd0e2e02a401e80d51f6610cc00580950a4a49fa005c05d0d32) (ReplayFast.packedGroup 1 0x6000400380c90152019408380a70d321bcc0428009000a037a003c09300c100060328107014e1a64001804100c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33230 : (runProg 6 (evenMask 217) (s33230,get4 s33230 0) p33230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h42 h64 h84 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33230 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),(R (R (R Z5237 u32 32) u42 42) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,Z6733,Z1594,Z1594⟩,Z2444⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z902 84),(R (R Z5434 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1862 100),Z7264,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2767 u125 125)⟩,⟨⟨Z386,(R Z4564 u42 42),Z386,Z386⟩,⟨Z1126,(R (R (R (R Z5611 u32 32) u42 42) u96 96) u114 114),Z1126,Z1126⟩,(R u71 Z2023 71),(R u57 Z3021 57)⟩,⟨⟨Z551,(R (R Z4901 u120 120) u124 124),Z551,Z551⟩,⟨(R u28 Z1346 28),(R (R Z5772 u42 42) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2248,Z3357⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),(R (R Z5274 u42 42) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6858,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2487⟩,⟨⟨Z295,(R (R Z3998 u32 32) u96 96),Z295,Z295⟩,⟨(R u84 Z999 84),(R (R Z5471 u42 42) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u109 Z1911 109),Z7535,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u126 Z2807 126)⟩,⟨⟨Z461,(R Z4741 u42 42),Z461,Z461⟩,⟨(R u71 Z1163 71),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2099 57),(R u62 Z3183 62)⟩,⟨⟨Z577,Z4975,Z577,Z577⟩,⟨Z1393,(R Z5797 u115 115),Z1393,Z1393⟩,(R Z2291 u124 124),Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z797,(R (R Z5327 u32 32) u96 96),Z797,Z797⟩,⟨(R u100 Z1749 100),Z6896,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2507⟩,⟨⟨(R u71 Z320 71),Z4326,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1053,Z1053⟩,⟨Z1951,Z7787,Z1951,Z1951⟩,(R Z2875 u120 120)⟩,⟨⟨Z486,(R (R Z4827 u32 32) u96 96),Z486,Z486⟩,⟨Z1235,(R Z5708 u42 42),Z1235,Z1235⟩,Z2186,Z3231⟩,⟨⟨Z631,(R Z5010 u124 124),Z631,Z631⟩,⟨Z1485,(R (R Z5861 u114 114) u120 120),Z1485,Z1485⟩,(R u126 (R u109 Z2382 109) 126),Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z847 65),(R Z5373 u42 42),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),Z7044,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2635 u52 52)⟩,⟨⟨(R u7 Z339 7),(R (R Z4442 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1081,(R Z5576 u114 114),Z1081,Z1081⟩,(R u7 Z1987 7),(R u121 Z2953 121)⟩,⟨⟨Z519,(R (R Z4863 u42 42) u115 115),Z519,Z519⟩,⟨(R u28 Z1299 28),(R Z5742 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2222,(R Z3261 u125 125)⟩,⟨⟨Z679,(R Z5046 u114 114),Z679,Z679⟩,⟨(R u126 Z1536 126),Z6315,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2426,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1600 u96 96),Z6755,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2455⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z917,(R (R Z5439 u32 32) u96 96),Z917,Z917⟩,⟨Z1871,Z7298,Z1871,Z1871⟩,Z2772⟩,⟨⟨(R u1 Z398 1),(R (R Z4584 u42 42) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5615 u32 32) u42 42) u96 96) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2053 u36 36),(R u57 Z3031 57)⟩,⟨⟨Z555,(R Z4932 u115 115),Z555,Z555⟩,⟨Z1378,(R (R (R Z5777 u42 42) u114 114) u124 124),Z1378,Z1378⟩,(R (R Z2264 u36 36) u42 42),Z3384⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z762,(R Z5296 u124 124),Z762,Z762⟩,⟨(R u65 Z1700 65),Z6874,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2493⟩,⟨⟨(R u7 Z304 7),(R (R Z4070 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1008 84),Z5480,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z7604,Z1925,Z1925⟩,Z2826⟩,⟨⟨Z472,(R Z4782 u124 124),Z472,Z472⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2119 121),(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z585,(R (R (R Z4981 u32 32) u42 42) u96 96),Z585,Z585⟩,⟨(R u28 Z1410 28),(R (R Z5804 u114 114) u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u109 Z2336 109),Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z806,(R (R Z5341 u32 32) u96 96),Z806,Z806⟩,⟨(R Z1763 u114 114),Z6909,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z325 71),Z4366,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1060,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1060,Z1060⟩,⟨Z1960,Z7793,Z1960,Z1960⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨Z490,(R (R (R Z4832 u32 32) u96 96) u114 114),Z490,Z490⟩,⟨(R u121 Z1265 121),(R Z5713 u42 42),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2190,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z641 109),(R (R Z5016 u42 42) u115 115),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1497 u125 125),(R (R Z5869 u120 120) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2390 126),Z3519⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3830,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z854 65),(R (R Z5379 u42 42) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7141,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2735⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4452 u32 32) u96 96) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1101,(R Z5586 u124 124),Z1101,Z1101⟩,(R u7 Z1995 7),(R u121 Z2961 121)⟩,⟨⟨Z525,(R Z4870 u114 114),Z525,Z525⟩,⟨Z1319,(R Z5751 u120 120),Z1319,Z1319⟩,Z2230,Z3317⟩,⟨⟨Z689,(R (R Z5054 u120 120) u124 124),Z689,Z689⟩,⟨(R Z1547 u96 96),Z6431,(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u109 Z2430 109),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z725 7),(R (R Z5246 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u96 96),Z6779,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2465⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨(R Z941 u20 20),(R Z5454 u42 42),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1897 u45 45),Z7414,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u65 Z422 65),(R Z4668 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u100 Z2061 100),(R u121 Z3060 121)⟩,⟨⟨(R u28 Z562 28),Z4941,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1385,(R (R (R Z5781 u42 42) u115 115) u124 124),Z1385,Z1385⟩,Z2272,Z3390⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z776,(R (R Z5301 u114 114) u124 124),Z776,Z776⟩,⟨Z1706,Z6887,Z1706,Z1706⟩,Z2499⟩,⟨⟨(R u7 Z309 7),(R (R Z4262 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5497 u114 114) u124 124),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1931,Z7701,Z1931,Z1931⟩,Z2839⟩,⟨⟨Z478,(R Z4807 u114 114),Z478,Z478⟩,⟨Z1177,(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),Z1177,Z1177⟩,(R u121 (R u109 Z2126 109) 121),(R u126 Z3203 126)⟩,⟨⟨(R Z597 u92 92),(R (R (R Z4986 u32 32) u96 96) u115 115),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1455,(R (R Z5841 u114 114) u124 124),Z1455,Z1455⟩,(R (R u109 Z2346 109) u125 125),Z3469⟩⟩,⟨⟨⟨Z87,Z3789,Z87,Z87⟩,⟨(R Z810 u96 96),(R (R (R Z5346 u32 32) u96 96) u114 114),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1788 u36 36),Z6937,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2581 u52 52)⟩,⟨⟨(R u71 Z329 71),(R (R Z4425 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1070,(R Z5539 u120 120),Z1070,Z1070⟩,Z1973,(R u57 Z2938 57)⟩,⟨⟨Z499,(R (R (R Z4836 u32 32) u96 96) u124 124),Z499,Z499⟩,⟨(R u121 Z1274 121),(R Z5720 u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2198,Z3247⟩,⟨⟨Z653,(R Z5020 u42 42),Z653,Z653⟩,⟨(R u62 Z1507 62),Z6030,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2401,Z3545⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3854,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z873,Z5402,Z873,Z873⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7179,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2746⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4460 u32 32) u96 96) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1105,Z1105⟩,(R u71 Z2010 71),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z535,(R Z4883 u114 114),Z535,Z535⟩,⟨(R Z1336 u92 92),(R (R Z5756 u42 42) u115 115),(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2235,Z3322⟩,⟨⟨Z699,(R (R Z5209 u32 32) u96 96),Z699,Z699⟩,⟨(R Z1574 u32 32),Z6597,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2434,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),(R Z5266 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z6851,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2478 u64 64)⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,⟨(R u84 Z945 84),(R Z5461 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1903,Z7458,Z1903,Z1903⟩,(R u62 Z2789 62)⟩,⟨⟨(R u65 Z430 65),(R Z4716 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u100 Z2074 100),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u28 Z566 28),Z4959,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1389 u92 92),(R (R (R Z5786 u42 42) u120 120) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u100 Z2279 100),Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z785,(R Z5308 u124 124),Z785,Z785⟩,⟨(R (R Z1734 u36 36) u42 42),Z6892,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,Z2503⟩,⟨⟨(R u7 Z316 7),(R (R Z4317 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,(R (R Z5510 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1939,Z7778,Z1939,Z1939⟩,Z2866⟩,⟨⟨Z482,Z4812,Z482,Z482⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5649 u32 32) u96 96),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2175,(R u126 Z3208 126)⟩,⟨⟨(R Z621 u45 45),(R (R Z4990 u32 32) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1470,(R (R Z5856 u114 114) u115 115),Z1470,Z1470⟩,(R u62 Z2364 62),Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1792 100),Z7004,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2629⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4430 u32 32) u42 42) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1075,(R Z5547 u42 42),Z1075,Z1075⟩,Z1977,(R u57 Z2945 57)⟩,⟨⟨Z514,(R Z4856 u120 120),Z514,Z514⟩,⟨(R u121 Z1280 121),(R (R Z5738 u114 114) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2210,Z3257⟩,⟨⟨Z663,(R (R Z5042 u114 114) u115 115),Z663,Z663⟩,⟨(R u62 Z1519 62),Z6047,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2420,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5418 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7223,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2758⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1119,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1119,Z1119⟩,(R u71 Z2018 71),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z544,(R (R Z4892 u114 114) u124 124),Z544,Z544⟩,⟨(R Z1340 u92 92),(R (R Z5768 u42 42) u114 114),(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2239,Z3351⟩,⟨⟨Z703,Z5231,Z703,Z703⟩,⟨Z1579,Z6725,Z1579,Z1579⟩,(R u109 Z2439 109),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),(R (R Z5238 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,Z6739,Z1595,Z1595⟩,Z2446⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5436 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7266,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R Z2769 u125 125)⟩,⟨⟨Z387,(R (R Z4568 u42 42) u114 114),Z387,Z387⟩,⟨Z1127,(R (R (R (R Z5612 u32 32) u42 42) u96 96) u115 115),Z1127,Z1127⟩,Z2030,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z552 28),(R Z4903 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1347 28),(R Z5773 u42 42),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2249,Z3359⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),(R (R Z5275 u42 42) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6865,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2488⟩,⟨⟨Z296,(R (R Z4000 u32 32) u96 96),Z296,Z296⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5472 u42 42),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u109 Z1914 109),Z7538,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 Z2818 126)⟩,⟨⟨Z467,(R Z4749 u124 124),Z467,Z467⟩,⟨(R u71 Z1165 71),(R (R Z5637 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2112 121),(R u62 Z3191 62)⟩,⟨⟨Z579,(R Z4976 u120 120),Z579,Z579⟩,⟨(R u28 Z1397 28),(R Z5799 u120 120),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u109 Z2325 109),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z799,(R Z5330 u42 42),Z799,Z799⟩,⟨(R u100 Z1751 100),Z6897,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z321 71),(R Z4346 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1054,Z1054⟩,⟨Z1953,Z7788,Z1953,Z1953⟩,(R (R Z2876 u115 115) u120 120)⟩,⟨⟨Z487,(R (R (R Z4828 u32 32) u42 42) u96 96),Z487,Z487⟩,⟨(R u57 Z1239 57),(R Z5710 u42 42),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2187,(R Z3232 u64 64)⟩,⟨⟨(R u109 Z632 109),(R Z5012 u42 42),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1487,(R (R Z5864 u115 115) u124 124),Z1487,Z1487⟩,(R u126 (R u109 Z2384 109) 126),Z3505⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R u65 Z849 65),(R Z5375 u42 42),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),Z7049,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2637 u52 52)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R Z5577 u115 115),Z1082,Z1082⟩,(R u7 Z1990 7),(R u121 Z2955 121)⟩,⟨⟨Z520,(R (R Z4865 u42 42) u120 120),Z520,Z520⟩,⟨(R u28 Z1300 28),(R (R Z5745 u115 115) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2224,(R Z3263 u125 125)⟩,⟨⟨Z680,(R (R Z5049 u115 115) u124 124),Z680,Z680⟩,⟨(R u126 Z1544 126),Z6335,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2427 u45 45),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R (R Z5243 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1601 u96 96),Z6757,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2459⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z935,(R (R (R Z5440 u32 32) u96 96) u120 120),Z935,Z935⟩,⟨(R Z1893 u45 45),Z7323,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u62 Z2774 62)⟩,⟨⟨(R u65 Z415 65),(R Z4588 u42 42),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5616 u32 32) u42 42) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2055 u36 36),(R u57 Z3032 57)⟩,⟨⟨(R u28 Z556 28),Z4933,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1379,(R (R Z5778 u42 42) u114 114),Z1379,Z1379⟩,(R (R Z2268 u36 36) u42 42),Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z765,(R (R Z5298 u114 114) u115 115),Z765,Z765⟩,⟨(R u65 Z1701 65),Z6884,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2495⟩,⟨⟨(R u7 Z305 7),(R Z4116 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5488 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1926,Z7656,Z1926,Z1926⟩,Z2827⟩,⟨⟨Z473,(R (R Z4786 u32 32) u96 96),Z473,Z473⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 (R u109 Z2121 109) 121),(R u126 Z3200 126)⟩,⟨⟨(R Z593 u92 92),(R (R Z4982 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R Z5805 u114 114) u124 124),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,(R (R u109 Z2342 109) u125 125),Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z807 u96 96),(R (R (R Z5342 u32 32) u42 42) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1765,Z6911,Z1765,Z1765⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z4370 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1062,(R (R Z5520 u32 32) u96 96),Z1062,Z1062⟩,Z1963,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨Z491,(R (R (R Z4833 u32 32) u96 96) u115 115),Z491,Z491⟩,⟨(R u121 Z1268 121),(R (R Z5714 u42 42) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2191,Z3242⟩,⟨⟨(R u109 Z644 109),(R Z5017 u42 42),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1498 u125 125),(R Z5871 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2391 126),Z3521⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3833,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z856 65),(R (R Z5380 u42 42) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1851 100),Z7144,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2740⟩,⟨⟨(R u7 Z344 7),(R (R Z4454 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1102,(R (R (R Z5598 u32 32) u42 42) u96 96),Z1102,Z1102⟩,(R u7 Z1996 7),(R u121 Z2962 121)⟩,⟨⟨Z526,(R Z4871 u115 115),Z526,Z526⟩,⟨Z1320,(R Z5752 u124 124),Z1320,Z1320⟩,Z2232,Z3318⟩,⟨⟨Z691,(R Z5056 u124 124),Z691,Z691⟩,⟨Z1553,Z6475,Z1553,Z1553⟩,(R u109 Z2431 109),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z733 71),(R Z5258 u42 42),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1605,Z6780,Z1605,Z1605⟩,Z2472⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨(R Z942 u20 20),Z5455,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u109 Z1899 109),Z7419,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u62 Z2783 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z4681 u114 114) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u100 Z2067 100),(R (R Z3069 u115 115) u124 124)⟩,⟨⟨(R u28 Z563 28),Z4945,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1386,(R (R Z5782 u42 42) u115 115),Z1386,Z1386⟩,(R u100 Z2273 100),Z3413⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R Z779 u32 32),(R Z5302 u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1712,Z6888,Z1712,Z1712⟩,Z2500⟩,⟨⟨(R u7 Z312 7),(R (R Z4263 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1023,(R (R Z5501 u115 115) u124 124),Z1023,Z1023⟩,⟨Z1935,Z7704,Z1935,Z1935⟩,Z2842⟩,⟨⟨Z479,(R Z4808 u115 115),Z479,Z479⟩,⟨Z1182,(R (R (R Z5646 u32 32) u96 96) u115 115),Z1182,Z1182⟩,(R u121 (R u109 Z2128 109) 121),(R u126 Z3205 126)⟩,⟨⟨(R Z598 u92 92),(R (R Z4987 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1461,(R (R Z5850 u120 120) u124 124),Z1461,Z1461⟩,(R (R u109 Z2347 109) u125 125),Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z811,(R (R (R Z5347 u32 32) u96 96) u115 115),Z811,Z811⟩,⟨(R Z1789 u36 36),Z6942,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2582 u52 52)⟩,⟨⟨(R u71 Z330 71),(R (R Z4427 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1072,Z5541,Z1072,Z1072⟩,Z1974,(R u57 Z2939 57)⟩,⟨⟨Z500,(R (R Z4837 u32 32) u96 96),Z500,Z500⟩,⟨(R u121 Z1276 121),(R Z5732 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2200,Z3254⟩,⟨⟨Z654,(R Z5036 u114 114),Z654,Z654⟩,⟨(R u62 Z1509 62),Z6031,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2406,Z3546⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3858,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z882,(R (R Z5406 u114 114) u124 124),Z882,Z882⟩,⟨(R u100 Z1855 100),Z7193,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2749⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1108,Z1108⟩,(R u71 Z2012 71),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z540,(R Z4886 u120 120),Z540,Z540⟩,⟨(R Z1337 u92 92),(R (R Z5758 u42 42) u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2236,Z3326⟩,⟨⟨Z700,(R (R Z5222 u32 32) u96 96),Z700,Z700⟩,⟨(R Z1575 u32 32),Z6713,(R Z1575 u32 32),(R Z1575 u32 32)⟩,Z2435,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),(R Z5270 u42 42),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z6852,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2480 u64 64)⟩,⟨⟨Z292,Z3976,Z292,Z292⟩,⟨(R u84 Z948 84),(R Z5462 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u109 Z1905 109),Z7460,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u65 Z431 65),(R (R Z4724 u120 120) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2080 u120 120),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z573,(R (R Z4966 u32 32) u96 96),Z573,Z573⟩,⟨(R Z1390 u92 92),(R (R Z5787 u42 42) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2281,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z788,(R (R Z5310 u120 120) u124 124),Z788,Z788⟩,⟨(R u100 Z1739 100),Z6893,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2504⟩,⟨⟨(R u7 Z317 7),(R (R Z4318 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R (R (R Z5511 u32 32) u42 42) u96 96),Z1046,Z1046⟩,⟨Z1945,Z7781,Z1945,Z1945⟩,(R (R Z2872 u115 115) u120 120)⟩,⟨⟨Z483,(R (R Z4813 u32 32) u96 96),Z483,Z483⟩,⟨(R u84 Z1209 84),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2177,(R u126 Z3209 126)⟩,⟨⟨(R Z625 u45 45),(R Z5002 u42 42),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1472,(R (R Z5857 u114 114) u120 120),Z1472,Z1472⟩,(R u62 Z2368 62),Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3822,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),(R (R Z5351 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1793 100),Z7005,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2632⟩,⟨⟨Z334,(R (R (R Z4431 u32 32) u42 42) u96 96),Z334,Z334⟩,⟨Z1076,(R (R Z5549 u42 42) u124 124),Z1076,Z1076⟩,(R u7 Z1981 7),(R u57 Z2946 57)⟩,⟨⟨Z515,(R Z4859 u42 42),Z515,Z515⟩,⟨Z1282,(R Z5739 u114 114),Z1282,Z1282⟩,Z2212,(R Z3258 u125 125)⟩,⟨⟨Z675,(R Z5043 u114 114),Z675,Z675⟩,⟨(R u62 Z1520 62),Z6067,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2422 u45 45),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z892 84),Z5427,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1859 100),Z7226,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2761⟩,⟨⟨(R u71 Z368 71),(R (R Z4466 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1123,(R (R Z5607 u32 32) u96 96),Z1123,Z1123⟩,(R u71 Z2019 71),Z3018⟩,⟨⟨Z545,(R (R Z4896 u115 115) u124 124),Z545,Z545⟩,⟨Z1341,(R (R Z5769 u42 42) u115 115),Z1341,Z1341⟩,Z2240,Z3352⟩,⟨⟨Z704,(R Z5232 u120 120),Z704,Z704⟩,⟨Z1590,Z6726,Z1590,Z1590⟩,(R u109 Z2440 109),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R (R Z5240 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1597,Z6744,Z1597,Z1597⟩,Z2452⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z907,(R (R (R Z5437 u32 32) u96 96) u114 114),Z907,Z907⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7267,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u1 Z389 1),(R (R Z4572 u42 42) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1128,(R (R (R Z5613 u32 32) u42 42) u96 96),Z1128,Z1128⟩,Z2044,(R u57 Z3029 57)⟩,⟨⟨Z553,(R (R Z4924 u32 32) u96 96),Z553,Z553⟩,⟨(R u28 Z1349 28),(R (R (R Z5774 u42 42) u114 114) u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2252,Z3375⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z751 71),(R Z5276 u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6869,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2490⟩,⟨⟨Z297,(R Z4044 u124 124),Z297,Z297⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5474,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1920,Z7598,Z1920,Z1920⟩,(R (R Z2821 u114 114) u120 120)⟩,⟨⟨Z469,(R (R Z4771 u32 32) u96 96),Z469,Z469⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 (R u109 Z2115 109) 121),(R u62 Z3192 62)⟩,⟨⟨Z581,Z4978,Z581,Z581⟩,⟨(R u28 Z1398 28),Z5801,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u109 Z2332 109),Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z802,(R Z5338 u124 124),Z802,Z802⟩,⟨(R u100 Z1753 100),Z6898,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2512 57)⟩,⟨⟨(R u71 Z322 71),(R Z4350 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,(R (R Z5517 u32 32) u96 96),Z1056,Z1056⟩,⟨Z1954,Z7790,Z1954,Z1954⟩,(R Z2877 u115 115)⟩,⟨⟨Z488,(R (R Z4829 u32 32) u96 96),Z488,Z488⟩,⟨(R u57 Z1242 57),(R (R Z5711 u42 42) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2188,(R Z3233 u64 64)⟩,⟨⟨(R u109 Z635 109),(R Z5014 u42 42),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1495 u125 125),(R (R (R Z5866 u115 115) u120 120) u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2386 126),Z3506⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3828,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z851 65),(R (R Z5377 u42 42) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7059,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2719⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1087,(R Z5582 u124 124),Z1087,Z1087⟩,(R u7 Z1992 7),(R u121 Z2956 121)⟩,⟨⟨Z522,(R (R Z4866 u42 42) u124 124),Z522,Z522⟩,⟨(R u28 Z1302 28),(R Z5748 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2226,(R u126 Z3293 126)⟩,⟨⟨Z683,(R Z5052 u124 124),Z683,Z683⟩,⟨(R u126 Z1545 126),Z6383,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u109 Z2428 109),Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z722 7),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1602 u96 96),Z6760,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2461⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨(R Z938 u20 20),(R (R (R Z5441 u32 32) u96 96) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,Z7366,Z1894,Z1894⟩,(R u62 Z2777 62)⟩,⟨⟨(R u65 Z418 65),(R Z4616 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R (R Z5618 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u100 Z2057 100),(R u121 Z3056 121)⟩,⟨⟨(R u28 Z558 28),(R Z4934 u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1381,(R (R Z5779 u42 42) u115 115),Z1381,Z1381⟩,Z2269,Z3386⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z771,(R Z5299 u114 114),Z771,Z771⟩,⟨(R u65 Z1703 65),Z6885,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2497⟩,⟨⟨(R u7 Z306 7),(R Z4248 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5495 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1928,Z7659,Z1928,Z1928⟩,Z2830⟩,⟨⟨Z476,(R (R Z4800 u32 32) u96 96),Z476,Z476⟩,⟨(R u71 Z1174 71),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2123 121),(R u126 Z3201 126)⟩,⟨⟨(R Z595 u92 92),(R (R Z4984 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5816 u124 124),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R (R u109 Z2344 109) u125 125),Z3456⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z808 u96 96),(R (R Z5343 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1782,Z6912,Z1782,Z1782⟩,(R (R Z2556 u114 114) u115 115)⟩,⟨⟨(R u71 Z327 71),(R (R Z4372 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1064,(R Z5532 u42 42),Z1064,Z1064⟩,Z1971,(R Z2902 u64 64)⟩,⟨⟨Z492,(R (R Z4834 u32 32) u96 96),Z492,Z492⟩,⟨(R u121 Z1270 121),(R (R Z5715 u42 42) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2194,Z3245⟩,⟨⟨Z646,(R (R Z5018 u42 42) u120 120),Z646,Z646⟩,⟨(R Z1499 u125 125),(R (R Z5872 u120 120) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2393 126),Z3531⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3835,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z859,(R Z5381 u42 42),Z859,Z859⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7158,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2741⟩,⟨⟨(R u71 Z361 71),(R (R Z4456 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R (R Z5599 u32 32) u96 96),Z1103,Z1103⟩,(R u7 Z1997 7),(R u121 Z2963 121)⟩,⟨⟨Z529,(R Z4873 u120 120),Z529,Z529⟩,⟨Z1322,(R Z5754 u42 42),Z1322,Z1322⟩,Z2233,Z3319⟩,⟨⟨Z692,(R (R Z5195 u32 32) u96 96),Z692,Z692⟩,⟨Z1566,Z6515,Z1566,Z1566⟩,Z2432,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z736 71),(R Z5262 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z6784,Z1659,Z1659⟩,(R Z2475 u64 64)⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z943,Z5457,Z943,Z943⟩,⟨Z1900,Z7456,Z1900,Z1900⟩,(R u62 Z2786 62)⟩,⟨⟨(R u65 Z427 65),(R (R Z4683 u114 114) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u100 Z2069 100),(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z564,(R (R Z4953 u32 32) u96 96),Z564,Z564⟩,⟨Z1387,(R (R Z5784 u42 42) u124 124),Z1387,Z1387⟩,Z2275,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z780,(R (R Z5305 u115 115) u124 124),Z780,Z780⟩,⟨Z1718,Z6889,Z1718,Z1718⟩,Z2501⟩,⟨⟨(R u7 Z314 7),(R (R Z4264 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1025,(R Z5502 u115 115),Z1025,Z1025⟩,⟨Z1936,Z7772,Z1936,Z1936⟩,Z2851⟩,⟨⟨Z480,(R Z4810 u120 120),Z480,Z480⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5647 u32 32) u96 96) u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2166,(R u126 Z3206 126)⟩,⟨⟨Z599,(R (R (R Z4988 u32 32) u96 96) u120 120),Z599,Z599⟩,⟨Z1464,(R (R (R Z5854 u114 114) u115 115) u120 120),Z1464,Z1464⟩,Z2348,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z5348 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),Z6962,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2585⟩,⟨⟨(R u71 Z331 71),(R (R Z4428 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1073,(R Z5542 u42 42),Z1073,Z1073⟩,Z1975,(R u57 Z2942 57)⟩,⟨⟨Z503,(R Z4849 u42 42),Z503,Z503⟩,⟨(R u121 Z1277 121),(R Z5735 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2204,Z3255⟩,⟨⟨Z657,(R Z5039 u120 120),Z657,Z657⟩,⟨(R u62 Z1510 62),Z6041,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2407,Z3547⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3859,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z885 u20 20),(R (R Z5410 u115 115) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7198,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z2751⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1112,(R (R Z5604 u32 32) u96 96),Z1112,Z1112⟩,(R u71 Z2013 71),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z541,Z4888,Z541,Z541⟩,⟨(R Z1338 u92 92),(R (R Z5759 u42 42) u124 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩,Z2237,Z3327⟩,⟨⟨Z701,(R Z5229 u114 114),Z701,Z701⟩,⟨(R Z1576 u32 32),Z6722,(R Z1576 u32 32),(R Z1576 u32 32)⟩,Z2437,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),(R (R Z5271 u42 42) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),Z6855,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2482⟩,⟨⟨Z293,Z3986,Z293,Z293⟩,⟨Z954,(R Z5464 u42 42),Z954,Z954⟩,⟨(R u109 Z1908 109),Z7470,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u62 Z2792 62)⟩,⟨⟨Z436,(R Z4732 u124 124),Z436,Z436⟩,⟨(R u71 Z1158 71),(R (R Z5634 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2083,(R u62 Z3181 62)⟩,⟨⟨Z574,(R Z4973 u114 114),Z574,Z574⟩,⟨(R Z1391 u92 92),(R (R Z5788 u42 42) u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u100 Z2283 100),Z3428⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z791,(R Z5312 u124 124),Z791,Z791⟩,⟨(R u100 Z1740 100),Z6894,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2505⟩,⟨⟨(R u71 Z318 71),(R (R Z4319 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,(R (R Z5512 u32 32) u96 96),Z1049,Z1049⟩,⟨Z1948,Z7783,Z1948,Z1948⟩,(R (R Z2873 u115 115) u120 120)⟩,⟨⟨Z484,(R Z4816 u42 42),Z484,Z484⟩,⟨(R u84 Z1220 84),(R (R (R Z5651 u32 32) u96 96) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2183,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z628,(R Z5006 u114 114),Z628,Z628⟩,⟨Z1475,(R (R Z5858 u114 114) u124 124),Z1475,Z1475⟩,(R u126 (R u109 Z2377 109) 126),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z843 65),Z5366,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1796 100),Z7008,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2633⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4432 u32 32) u42 42) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,(R Z5550 u42 42),Z1077,Z1077⟩,(R u7 Z1984 7),(R u57 Z2948 57)⟩,⟨⟨Z517,(R Z4861 u42 42),Z517,Z517⟩,⟨Z1288,(R (R Z5740 u114 114) u120 120),Z1288,Z1288⟩,Z2220,(R Z3259 u125 125)⟩,⟨⟨Z677,(R (R Z5044 u114 114) u120 120),Z677,Z677⟩,⟨(R u126 Z1533 126),Z6173,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2423 u45 45),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z895,(R (R Z5432 u32 32) u96 96),Z895,Z895⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7258,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z2764⟩,⟨⟨(R u71 Z369 71),(R (R Z4468 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1124,(R (R (R Z5608 u32 32) u42 42) u96 96),Z1124,Z1124⟩,(R u71 Z2021 71),(R u57 Z3019 57)⟩,⟨⟨Z546,(R Z4897 u115 115),Z546,Z546⟩,⟨(R u28 Z1343 28),(R Z5770 u42 42),(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2241,Z3353⟩,⟨⟨Z705,Z5234,Z705,Z705⟩,⟨Z1591,Z6727,Z1591,Z1591⟩,(R u109 Z2441 109),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1598,Z6749,Z1598,Z1598⟩,Z2454⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z915 u114 114),(R (R (R Z5438 u32 32) u96 96) u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z1866 100),Z7278,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u1 Z392 1),(R (R Z4580 u42 42) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R (R (R (R Z5614 u32 32) u42 42) u96 96) u120 120),Z1129,Z1129⟩,(R Z2052 u36 36),(R u57 Z3030 57)⟩,⟨⟨(R u28 Z554 28),(R Z4931 u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1358,(R (R (R Z5776 u42 42) u114 114) u120 120),Z1358,Z1358⟩,Z2261,Z3382⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,(R Z5279 u114 114),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6870,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2491⟩,⟨⟨Z298,Z4062,Z298,Z298⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5479 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1924,Z7601,Z1924,Z1924⟩,Z2825⟩,⟨⟨Z470,(R Z4774 u42 42),Z470,Z470⟩,⟨(R u71 Z1169 71),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2117 121),(R u62 Z3193 62)⟩,⟨⟨Z583,(R (R Z4980 u32 32) u96 96),Z583,Z583⟩,⟨(R u28 Z1404 28),(R (R Z5802 u114 114) u115 115),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u109 Z2334 109),Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z805 u96 96),Z5339,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1756,Z6900,Z1756,Z1756⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z324 71),(R Z4364 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1058,(R (R (R Z5518 u32 32) u96 96) u120 120),Z1058,Z1058⟩,⟨Z1957,Z7791,Z1957,Z1957⟩,Z2888⟩,⟨⟨Z489,(R (R Z4831 u32 32) u96 96),Z489,Z489⟩,⟨(R u57 Z1248 57),(R (R Z5712 u42 42) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2189,(R Z3234 u64 64)⟩,⟨⟨Z637,(R (R Z5015 u42 42) u114 114),Z637,Z637⟩,⟨(R Z1496 u125 125),(R (R Z5868 u115 115) u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2388 126),Z3517⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z853 65),(R Z5378 u42 42),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1849 100),Z7073,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2729⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,Z5583,Z1088,Z1088⟩,(R u7 Z1993 7),(R u121 Z2957 121)⟩,⟨⟨Z523,(R Z4867 u42 42),Z523,Z523⟩,⟨Z1313,(R (R Z5750 u120 120) u124 124),Z1313,Z1313⟩,Z2228,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z685,Z5053,Z685,Z685⟩,⟨(R u126 Z1546 126),Z6415,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u109 Z2429 109),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1603 u96 96),Z6770,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2463⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨(R Z940 u20 20),(R (R Z5442 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1895 u45 45),Z7369,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u62 Z2780 62)⟩,⟨⟨(R u65 Z421 65),Z4619,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2058,(R u121 Z3057 121)⟩,⟨⟨(R u28 Z560 28),(R (R Z4939 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1384,(R (R (R Z5780 u42 42) u115 115) u120 120),Z1384,Z1384⟩,(R u100 Z2270 100),Z3388⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z773,(R (R Z5300 u114 114) u120 120),Z773,Z773⟩,⟨(R u65 Z1704 65),Z6886,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2498⟩,⟨⟨(R u7 Z308 7),(R (R Z4261 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5496 u114 114) u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1929,Z7674,Z1929,Z1929⟩,Z2836⟩,⟨⟨Z477,(R Z4803 u42 42),Z477,Z477⟩,⟨(R u71 Z1175 71),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2125 121),(R u126 Z3202 126)⟩,⟨⟨(R Z596 u92 92),(R (R (R Z4985 u32 32) u96 96) u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1447,(R (R Z5840 u114 114) u120 120),Z1447,Z1447⟩,(R (R u109 Z2345 109) u125 125),Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z809 u96 96),(R (R Z5345 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1787 u36 36),Z6923,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2579⟩,⟨⟨(R u71 Z328 71),(R Z4416 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1067,(R Z5536 u114 114),Z1067,Z1067⟩,Z1972,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨Z493,(R (R (R Z4835 u32 32) u96 96) u120 120),Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z5716 u42 42),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2196,Z3246⟩,⟨⟨Z652,(R (R Z5019 u42 42) u124 124),Z652,Z652⟩,⟨Z1500,Z6029,Z1500,Z1500⟩,(R u126 Z2394 126),Z3534⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3839,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z864,Z5389,Z864,Z864⟩,⟨(R u100 Z1853 100),Z7173,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2744⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4458 u32 32) u96 96) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1104,(R (R Z5601 u32 32) u96 96),Z1104,Z1104⟩,(R u71 Z2007 71),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z531,Z4875,Z531,Z531⟩,⟨Z1331,(R (R Z5755 u42 42) u114 114),Z1331,Z1331⟩,Z2234,Z3321⟩,⟨⟨Z696,(R Z5198 u42 42),Z696,Z696⟩,⟨Z1568,Z6583,Z1568,Z1568⟩,Z2433,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z739 71),Z5264,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z6789,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2477 u64 64)⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨(R u84 Z944 84),(R Z5458 u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u109 Z1902 109),Z7457,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u65 Z428 65),(R Z4696 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),(R (R Z5624 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2071,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u28 Z565 28),Z4955,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1388 u92 92),(R Z5785 u42 42),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u100 Z2277 100),Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z783 u32 32),(R Z5307 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1731,Z6890,Z1731,Z1731⟩,Z2502⟩,⟨⟨(R u7 Z315 7),(R Z4306 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,(R Z5503 u120 120),Z1032,Z1032⟩,⟨Z1937,Z7775,Z1937,Z1937⟩,Z2865⟩,⟨⟨Z481,(R Z4811 u124 124),Z481,Z481⟩,⟨(R Z1205 u20 20),(R (R (R Z5648 u32 32) u96 96) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2171,(R u126 Z3207 126)⟩,⟨⟨Z620,(R (R (R Z4989 u32 32) u96 96) u124 124),Z620,Z620⟩,⟨Z1469,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1469,Z1469⟩,(R u62 Z2362 62),Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z6987,Z1791,Z1791⟩,(R Z2586 u52 52)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4429 u32 32) u42 42) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1074,(R Z5544 u42 42),Z1074,Z1074⟩,Z1976,(R u57 Z2944 57)⟩,⟨⟨Z506,(R Z4853 u114 114),Z506,Z506⟩,⟨(R u121 Z1279 121),(R Z5736 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2207,Z3256⟩,⟨⟨Z661,(R Z5040 u124 124),Z661,Z661⟩,⟨(R u62 Z1518 62),Z6043,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2418,Z3550⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3860,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z887 u20 20),(R Z5417 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1857 100),Z7218,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2757⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1114,Z1114⟩,(R u71 Z2016 71),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z543,(R (R Z4891 u114 114) u120 120),Z543,Z543⟩,⟨Z1339,(R Z5760 u42 42),Z1339,Z1339⟩,Z2238,Z3335⟩,⟨⟨Z702,(R Z5230 u115 115),Z702,Z702⟩,⟨(R Z1578 u32 32),Z6723,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u109 Z2438 109),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z746 71),(R Z5273 u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z6857,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2485⟩,⟨⟨Z294,Z3990,Z294,Z294⟩,⟨(R Z969 u115 115),(R (R Z5468 u42 42) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1909,Z7485,Z1909,Z1909⟩,(R u126 Z2806 126)⟩,⟨⟨Z440,(R (R Z4738 u32 32) u96 96),Z440,Z440⟩,⟨(R u71 Z1161 71),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2097 57),(R u62 Z3182 62)⟩,⟨⟨Z576,(R Z4974 u115 115),Z576,Z576⟩,⟨(R Z1392 u92 92),(R Z5796 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u100 Z2286 100),Z3430⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z795,(R (R Z5314 u32 32) u96 96),Z795,Z795⟩,⟨Z1743,Z6895,Z1743,Z1743⟩,Z2506⟩,⟨⟨(R u71 Z319 71),(R (R Z4320 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1051,(R (R Z5514 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1950,Z7786,Z1950,Z1950⟩,(R (R Z2874 u115 115) u120 120)⟩,⟨⟨Z485,(R Z4824 u124 124),Z485,Z485⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5652 u32 32) u96 96) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2185,Z3211⟩,⟨⟨(R u109 Z629 109),(R Z5009 u120 120),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1484,(R (R (R Z5860 u114 114) u120 120) u124 124),Z1484,Z1484⟩,(R u126 (R u109 Z2380 109) 126),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z845 65),(R Z5371 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u115 115),Z7038,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R Z2634 u52 52)⟩,⟨⟨(R u7 Z336 7),(R (R Z4434 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1078,(R (R Z5575 u114 114) u124 124),Z1078,Z1078⟩,(R u7 Z1986 7),(R u121 Z2952 121)⟩,⟨⟨Z518,(R (R Z4862 u42 42) u114 114),Z518,Z518⟩,⟨(R u28 Z1290 28),(R (R Z5741 u114 114) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2221,(R Z3260 u125 125)⟩,⟨⟨Z678,(R (R Z5045 u114 114) u124 124),Z678,Z678⟩,⟨(R u126 Z1535 126),Z6313,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2425 u45 45),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z901 84),(R (R (R Z5433 u32 32) u42 42) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7261,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z4556 u42 42),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1125,(R (R (R Z5610 u32 32) u42 42) u96 96),Z1125,Z1125⟩,(R u71 Z2022 71),(R u57 Z3020 57)⟩,⟨⟨(R u28 Z549 28),(R Z4899 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1344 28),(R (R Z5771 u42 42) u120 120),(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2242,Z3355⟩,⟨⟨(R u7 Z707 7),(R (R Z5236 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1592,Z6731,Z1592,Z1592⟩,(R u109 Z2443 109),Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33230 ok33230)
