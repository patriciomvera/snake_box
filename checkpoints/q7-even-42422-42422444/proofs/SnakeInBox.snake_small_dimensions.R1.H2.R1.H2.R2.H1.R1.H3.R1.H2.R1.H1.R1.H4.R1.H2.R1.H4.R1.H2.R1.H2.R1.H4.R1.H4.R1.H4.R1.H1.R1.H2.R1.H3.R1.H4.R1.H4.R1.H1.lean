import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s42751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 6493992586751244533782) (lf 90117)) (node (lf 15944730714125) (lf 1008922874092453972) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220062870) (lf 7822230227550390878248) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769429) (lf 8855392030659290234956) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 10268844169) (lf 3277113) (lf 1071941381092212762) (lf 10268844169)) (node (lf 15235113123) (lf 6641602569237720039448) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 9150666016837537234984) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 9150611998930776129622) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10805715085) (lf 3457393) (lf 8781442906086034505770) (lf 10805715085)) (node (lf 97318121824393) (lf 8855419023669752184856) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813212455107) (lf 8265060178308352278580) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175128745) (lf 6272631650169745866760) (lf 16175128745) (lf 16175128745))) (node (node (lf 100615582834835) (lf 1116978478823964700) (lf 1071967769371279434) (lf 100615582834835)) (node (lf 12819226791) (lf 9371765730346996776988) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 8486457137089800208438) (lf 15101206733) (lf 15101206733)) (node (lf 202317723713616) (lf 855760900920426508) (lf 202317723713616) (lf 202317723713616)))) (node (node (node (lf 1204359) (lf 3293453) (lf 8781442895090918227990) (lf 1204359)) (node (lf 4228112411) (lf 1117010364392734806) (lf 4228112411) (lf 4228112411)) (node (lf 11511308763640348606488) (lf 8412535045109425029160) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 120410617757850) (lf 8486529206778466173004) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 112709673787525) (lf 3162439) (lf 7674701306558673305632) (lf 112709673787525)) (node (lf 125905692598437) (lf 8486313005409049673752) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868503918561476612) (lf 9150404810258172526636) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504023779) (lf 9150666044325327929434) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403094675) (lf 3416479) (lf 8191210149419573297200) (lf 10403094675)) (node (lf 129204227498147) (lf 9150666008041444212760) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921869) (lf 8043744285419708792884) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 882780299661443080) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1677910037) (lf 1144006673389568040) (lf 1677910037) (lf 1677910037)) (node (lf 132503030833297) (lf 9371864809538799108124) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 8412724203990356328502) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 6272586620770541846548) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4630618117) (lf 3244315) (lf 6125039693076896153626) (lf 4630618117)) (node (lf 18144022470681) (lf 1117021359777448042) (lf 18144022470681) (lf 18144022470681)) (node (lf 1532061) (lf 9150503887250951602216) (lf 1532061) (lf 1532061)) (node (lf 53332690001951) (lf 9150566961834990714964) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 385035) (lf 3490135) (lf 8781650066171335786528) (lf 385035)) (node (lf 88859811084653856798556166) (lf 7822257240352062128152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 8265105209906579554348) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789605) (lf 9371999957110039068772) (lf 15369789605) (lf 15369789605))) (node (node (lf 46732801187861) (lf 810731505138958360) (lf 8781532989073698357310) (lf 46732801187861)) (node (lf 1351106279510458380) (lf 6641602571436743295004) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 8634085131775761973300) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 666609716570521612) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84122774184073) (lf 1026919680415924276) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550856883) (lf 8634058096983858167836) (lf 12550856883) (lf 12550856883)) (node (lf 14295908548) (lf 8265060181606887161914) (lf 14295908548) (lf 14295908548)) (node (lf 16712130791) (lf 765693306419363860) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 319495) (lf 3195179) (lf 8191120065332397817882) (lf 319495)) (node (lf 1008894837821505688) (lf 8855139800492854706200) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 140200551866543) (lf 8486484150990983086120) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 8855491114249139077204) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1695879) (lf 3408231) (lf 909817290588504100) (lf 1695879)) (node (lf 8486322024707295297670) (lf 8486457120597125791768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382981) (lf 7896026217641687826484) (lf 14027382981) (lf 14027382981)) (node (lf 16577781959) (lf 5682263782215928414216) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 1143997877296545816) (lf 8781541999571487998020) (lf 117110136348821)) (node (lf 3288719399) (lf 8486313007608072929308) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 7822257256844736544822) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735727) (lf 7010483400919983849484) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957989897410068490) (lf 1116992772206690358) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691405351) (lf 9150620974244193681436) (lf 3691405351) (lf 3691405351)) (node (lf 135804653068487) (lf 8412724206189379584058) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563640382) (lf 936830092259754004) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 747680007421476886) (lf 155659)) (node (lf 10805813403) (lf 1144030862645379156) (lf 10805813403) (lf 10805813403)) (node (lf 450585) (lf 8412526037910170271784) (lf 450585) (lf 450585)) (node (lf 12691792317210438565912) (lf 8265123241897275113548) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 106507) (lf 3473723) (lf 747685504979615776) (lf 106507)) (node (lf 55528357437477) (lf 8264916047727113371672) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 7527082324569524437036) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 9150666042126304673878) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11879456905) (lf 3424627) (lf 7305793452179133595690) (lf 11879456905)) (node (lf 11879653541) (lf 8486511163792654336024) (lf 11879653541) (lf 11879653541)) (node (lf 129206375243971) (lf 8855355988668131672116) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712081637) (lf 6494001586253917896712) (lf 16712081637) (lf 16712081637))) (node (node (lf 118209782161559) (lf 819747500218302504) (lf 1071978764487606360) (lf 118209782161559)) (node (lf 1450033) (lf 8412553052910864777244) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 9371900852629469298742) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194321) (lf 8781587004781436207116) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1335435) (lf 3260687) (lf 855766398478565398) (lf 1335435)) (node (lf 6375858207) (lf 1144031962425442390) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629418) (lf 9150404808059149271080) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 745549) (lf 9150666036628746534988) (lf 745549) (lf 745549))) (node (node (lf 112711552835717) (lf 3293511) (lf 7674728328156437577760) (lf 112711552835717)) (node (lf 125906229502117) (lf 9371756720948718764056) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931139) (lf 9150422824656682041388) (lf 13758931139) (lf 13758931139)) (node (lf 15772475619) (lf 9371972933313251541088) (lf 15772475619) (lf 15772475619))) (node (node (lf 12013723795) (lf 3441023) (lf 882802289893998640) (lf 12013723795)) (node (lf 129205167022243) (lf 6715371533333206204444) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 8634040095779488186420) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 5534689831825006821388) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1677910025) (lf 1116987274916986924) (lf 1677910025) (lf 1677910025)) (node (lf 8855234388183685070992) (lf 8412670146501176623132) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134467) (lf 9150593966940080570422) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 7305604288900155785236) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3244321) (lf 7305631313796454940698) (lf 9463472261)) (node (lf 6509830173) (lf 6198808653873847435288) (lf 6509830173) (lf 6509830173)) (node (lf 102266662387868) (lf 8486457129393218813992) (lf 102266662387868) (lf 102266662387868)) (node (lf 105784551419033653416149022) (lf 8634085149367948017748) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 647215) (lf 3244383) (lf 7674611236765148987428) (lf 647215)) (node (lf 96218610196643) (lf 9150422813661565763608) (lf 96218610196643) (lf 96218610196643)) (node (lf 12027664488512300269574) (lf 9150593961442522431532) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 9150639029324633423974) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 954846692946640920) (lf 8191246185913173721150) (lf 99516071190675)) (node (lf 11879686315) (lf 7822194192156302082076) (lf 11879686315) (lf 11879686315)) (node (lf 5302214727) (lf 8486529193584326639668) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 6051207673089068548108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 720660063086346376) (lf 1116991672963498036) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 8412724189696705167388) (lf 12550824083) (lf 12550824083)) (node (lf 14295793812) (lf 8265096210403906191418) (lf 14295793812) (lf 14295793812)) (node (lf 17114783959) (lf 7305766418486741418004) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1368199) (lf 3326251) (lf 7305766421785276301338) (lf 1368199)) (node (lf 1335331) (lf 6641584554839210524696) (lf 1335331) (lf 1335331)) (node (lf 860289795624386718) (lf 8412724196293774934056) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140202699612319) (lf 9372026969911710318676) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 7600842271574581133446) (lf 3391851) (lf 7453277330577507614758) (lf 7600842271574581133446)) (node (lf 22542605918217) (lf 9371900836136794882072) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027382921) (lf 8486322028001467220020) (lf 14027382921) (lf 14027382921)) (node (lf 131407143526567) (lf 7453151213295266594824) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7822230220957885309074) (lf 819740903416971292) (lf 1071964470836396100) (lf 7822230220957885309074)) (node (lf 4228243499) (lf 9371756723147742019612) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 8486340043499488362550) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 7674584201973245181964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120409073885339) (lf 1053944576715079738) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 9150666010240467468316) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951430) (lf 9371972912422530613306) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310388927) (lf 1071938082557329428) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 765694405930991638) (lf 548883)) (node (lf 10805813389) (lf 1008923973335646294) (lf 10805813389) (lf 10805813389)) (node (lf 434201) (lf 9150395800859894513704) (lf 434201) (lf 434201)) (node (lf 6107521051) (lf 8855419052257054507084) (lf 6107521051) (lf 6107521051))) (node (node (lf 1155211) (lf 3375425) (lf 7231916398394055458848) (lf 1155211)) (node (lf 88253503491431971867082756) (lf 6715425574329711493144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 8264952087519248678956) (lf 13624729795) (lf 13624729795)) (node (lf 15101313184) (lf 8486511200076538052698) (lf 15101313184) (lf 15101313184))) (node (node (lf 14027202705) (lf 3375481) (lf 909820589123387434) (lf 14027202705)) (node (lf 1400875) (lf 9371954879332323426328) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 8043735278220454035508) (lf 129207314768067) (lf 129207314768067)) (node (lf 16711983273) (lf 765686709349597192) (lf 16711983273) (lf 16711983273))) (node (node (lf 6715326495144419672198) (lf 963862688294420520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7583703081) (lf 7822338307344378200092) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 9150548930943806783542) (lf 16174948497) (lf 16174948497)) (node (lf 132507124760752) (lf 5903633724897170210836) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 1597603) (lf 3195157) (lf 891795195497594902) (lf 1597603)) (node (lf 14966595743) (lf 1117012563684425818) (lf 14966595743) (lf 14966595743)) (node (lf 12819325099) (lf 8264979106917989695528) (lf 12819325099) (lf 12819325099)) (node (lf 794653) (lf 8412679184486756958292) (lf 794653) (lf 794653))) (node (node (lf 7527046280383705464964) (lf 3244363) (lf 7674737335355692335136) (lf 7527046280383705464964)) (node (lf 8412526040113757855906) (lf 8043600154838469885976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377182403) (lf 9150503889449974857772) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 9150639026026098540640) (lf 15772442787) (lf 15772442787))) (node (node (lf 7748434236364146507923) (lf 92368036757515) (lf 8191246178216592326704) (lf 7748434236364146507923)) (node (lf 8633913990596238000266) (lf 7895963154052764991516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 8265123228703135580212) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411765419) (lf 6124985642184786214924) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1677893641) (lf 918833289090400308) (lf 1677893641) (lf 1677893641)) (node (lf 1466419) (lf 9150539909450900865052) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 9371981917422762115126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 6493974571253223391252) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 8781370839695903424538) (lf 11074117765)) (node (lf 88521357631641) (lf 6862891440528599253016) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 9371900844932887904296) (lf 4228341791) (lf 4228341791)) (node (lf 105785658223678075989245982) (lf 8486529211176512684116) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1302673) (lf 3514795) (lf 7674638258362913259556) (lf 1302673)) (node (lf 127005875314855) (lf 8265060162915189489688) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 8855473077860397006892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 9372063010803357253738) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 117110136283283) (lf 1008889888475185176) (lf 8191264200311683235902) (lf 117110136283283)) (node (lf 11611234445) (lf 9371720694350722990108) (lf 11611234445) (lf 11611234445)) (node (lf 7449731143) (lf 9371972909123995729972) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 6051225687487578062860) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 87971199090824) (lf 963870384875814966) (lf 87971199090824) (lf 87971199090824)) (node (lf 3557187605) (lf 9150593952646429409308) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 9150539925943575281722) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 7305793440084505690132) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9739988966106397196292) (lf 3522861) (lf 7674728324857902694426) (lf 9739988966106397196292)) (node (lf 11208532131) (lf 7822176175558769311768) (lf 11208532131) (lf 11208532131)) (node (lf 1144019320927797406) (lf 9150593959243499175976) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8265145767599913156766) (lf 9150566962934502342742) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 5435957261) (lf 3162479) (lf 8781505954281794551846) (lf 5435957261)) (node (lf 3288670245) (lf 8486466127796380549144) (lf 3288670245) (lf 3288670245)) (node (lf 1613961) (lf 9371765743541136310324) (lf 1613961) (lf 1613961)) (node (lf 131407143297191) (lf 6493929528659879837704) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1237015) (lf 963856091224653852) (lf 8191291226307494019142) (lf 1237015)) (node (lf 7449600047) (lf 7896026204447548293148) (lf 7449600047) (lf 7449600047)) (node (lf 12396716465226540220432) (lf 8043699250522946633782) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9372026984762366017742) (lf 7453250294686092181516) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6862900449933387776138) (lf 1008918476045942860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015642742935) (lf 7822194198753371848744) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 9150666026733141884986) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204243271870) (lf 693636811892932630) (lf 140204243271870) (lf 140204243271870))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 7305703369191469744150) (lf 1138821)) (node (lf 2214846487) (lf 1035945571368353878) (lf 2214846487) (lf 2214846487)) (node (lf 335897) (lf 7822239234749645635624) (lf 335897) (lf 335897)) (node (lf 122610245001371) (lf 8634085144969901506636) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 3178821) (lf 792721501253402656) (lf 1155085)) (node (lf 125905424130211) (lf 7896017195049270280216) (lf 125905424130211) (lf 125905424130211)) (node (lf 15235375299) (lf 7822239236948668891180) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 9150612001129799385178) (lf 1859683) (lf 1859683))) (node (node (lf 1812111379) (lf 3473785) (lf 7231979457584931782704) (lf 1812111379)) (node (lf 90068884532267569981440010) (lf 8634112137980363456536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 8634031088580233429044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974441) (lf 7674701293364533772296) (lf 1974441) (lf 1974441))) (node (node (lf 7896026205551422750854) (lf 1053934681110429736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 8486421093999130017820) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 8634058111277509328950) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 7674521155976508391444) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 8781587010278994346006) (lf 1409359877)) (node (lf 12819095703) (lf 1117015862219309152) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 8043699242826365239336) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 9150548947436481200212) (lf 1826911) (lf 1826911))) (node (node (lf 253969) (lf 3244369) (lf 936836689329520672) (lf 253969)) (node (lf 8412526040113757855876) (lf 8633895965198249279512) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369674949) (lf 8412670155297269645356) (lf 15369674949) (lf 15369674949)) (node (lf 195719848542244) (lf 9150621013826612281444) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 46731190509587) (lf 756688302966505483) (lf 999895880608448560) (lf 46731190509587)) (node (lf 26941055131661) (lf 8486258964412544385052) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968260748) (lf 9150566944242804670516) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857655943338) (lf 7231790286609372577804) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 48930482233353) (lf 963869285364187188) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282405043) (lf 8486466129995403804700) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 9150666024534118629430) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 8191075026037589147668) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 747682206444732442) (lf 13221798021)) (node (lf 123705863938201) (lf 8043483061248158040088) (lf 123705863938201) (lf 123705863938201)) (node (lf 96114251522628260181950494) (lf 8855401018067335692328) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195679) (lf 8634112170965712289876) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1433739) (lf 3457381) (lf 855774095059959844) (lf 1433739)) (node (lf 6715398561535624495238) (lf 7896161310237346398232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503843527) (lf 9372062976718496792620) (lf 15503843527) (lf 15503843527)) (node (lf 15504007335) (lf 6272523563778688778248) (lf 15504007335) (lf 15504007335))) (node (node (lf 99516071190661) (lf 1053925885017407512) (lf 999903577189843006) (lf 99516071190661)) (node (lf 11611185293) (lf 7896017197248293535772) (lf 11611185293) (lf 11611185293)) (node (lf 14966989007) (lf 9150639001836842729524) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090831) (lf 7010456379322219577356) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50031738724379) (lf 1035927978913873974) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517816152213) (lf 9150611967044938924060) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 9150548933142830039098) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040054) (lf 8191246162823429537812) (lf 2040054) (lf 2040054)))) (node (node (node (lf 92919001325701) (lf 3375413) (lf 8781541976481743814682) (lf 92919001325701)) (node (lf 11476983971) (lf 8412471985918548705304) (lf 11476983971) (lf 11476983971)) (node (lf 4228259873) (lf 8855473075661373751336) (lf 4228259873) (lf 4228259873)) (node (lf 9371950412022486253726) (lf 8855446079352376918102) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 3288604689) (lf 3342703) (lf 8781650069469870669862) (lf 3288604689)) (node (lf 10920688686960707141640) (lf 9371909843336049639448) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 58829979623499) (lf 9150422829054728552500) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892581) (lf 693629115311538184) (lf 1892581) (lf 1892581))) (node (node (lf 84023517438318590189256710) (lf 1026906486276390940) (lf 8781650087062056714310) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 8486322014807327686684) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595533) (lf 9371864823832450269238) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762097385646) (lf 7305703363693911605260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 8043618172539877081226) (lf 963886877550231636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855784546461073558) (lf 8412490009113151242280) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603545) (lf 8265096220299510841420) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162371) (lf 7674566193072293806102) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 7010501420816051503126) (lf 155653)) (node (lf 18143888187405) (lf 1035944471856726100) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 7896017203845363302440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 9150539935839179931724) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 11342585993) (lf 3359035) (lf 6493992592248802672672) (lf 11342585993)) (node (lf 8338730055520019054755) (lf 6862963498122637312024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 9372026945722454507560) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 8855473100950141190230) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879456909) (lf 3482023) (lf 7305766430581369323562) (lf 11879456909)) (node (lf 11879653543) (lf 9150566928849641881624) (lf 11879653543) (lf 11879653543)) (node (lf 120410416455883) (lf 8412634130898297126964) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040039) (lf 6493992579054663139336) (lf 2040039) (lf 2040039))) (node (node (lf 118207768879251) (lf 774711504212951080) (lf 999913472794493008) (lf 118207768879251)) (node (lf 16040452263) (lf 7822257242551085383708) (lf 16040452263) (lf 16040452263)) (node (lf 16174948557) (lf 8634031089679745056822) (lf 16174948557) (lf 16174948557)) (node (lf 202317723713584) (lf 8781505939988143390732) (lf 202317723713584) (lf 202317723713584)))) (node (node (node (lf 1335431) (lf 3162383) (lf 7231979443291280621590) (lf 1335431)) (node (lf 6375596059) (lf 1117010364661170262) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 8486322021404397453352) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 9150611993433217990732) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 112710479126669) (lf 3211591) (lf 855771896036704288) (lf 112710479126669)) (node (lf 99517145063557) (lf 8633886957998994522136) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940561512599404548) (lf 9371765739143089799212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772459235) (lf 9372026973210245202010) (lf 15772459235) (lf 15772459235))) (node (node (lf 12013707411) (lf 3359103) (lf 8781505959779352690736) (lf 12013707411)) (node (lf 129205167038635) (lf 9372062965723380514840) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167996997) (lf 8265105214304626065460) (lf 5167996997) (lf 5167996997)) (node (lf 58830516477995) (lf 8191246156226359771144) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 18143619768329) (lf 810742500255236140) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030800529) (lf 7896161312436369653788) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916739) (lf 8486511180285328752694) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 6493947549655459119124) (lf 1859763) (lf 1859763)))) (node (node (node (lf 2483200005) (lf 3277083) (lf 6272613645666841002010) (lf 2483200005)) (node (lf 2214846493) (lf 1117024658312331376) (lf 2214846493) (lf 2214846493)) (node (lf 1482925) (lf 8043735271623384268840) (lf 1482925) (lf 1482925)) (node (lf 69825364451415) (lf 9371927890719907987540) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 385031) (lf 3277145) (lf 6494001601647080685604) (lf 385031)) (node (lf 88859811120682653817520134) (lf 7896044216647034552344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 9150548925446248644652) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 9150666049822886068324) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 83417800140907063963435012) (lf 819738704125280280) (lf 7453376422963449479230) (lf 83417800140907063963435012)) (node (lf 1351104630041640972) (lf 6715389547731715719196) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 8855446060660679245876) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 8191020978444014092300) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 88520954929289) (lf 1053941277911760948) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388643) (lf 8855419025868775440412) (lf 12282388643) (lf 12282388643)) (node (lf 14295908500) (lf 9150503897146556252218) (lf 14295908500) (lf 14295908500)) (node (lf 16712130775) (lf 7010555462912068419604) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 581639) (lf 3244331) (lf 8781415875692177211418) (lf 581639)) (node (lf 1008894837821505680) (lf 9150287705672744402968) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551866527) (lf 8855419032465845207080) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 9150639019429028773972) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1433759) (lf 3424615) (lf 999889283538681892) (lf 1433759)) (node (lf 1384489) (lf 8634031073187070640152) (lf 1384489) (lf 1384489)) (node (lf 1630405) (lf 8043600170231632674868) (lf 1630405) (lf 1630405)) (node (lf 16577781927) (lf 5903624711100845686792) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 810733703893778460) (lf 8191291225207982391364) (lf 117110136283269)) (node (lf 4228259887) (lf 8633886960198017777692) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 8043618185729653817398) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 720652912099065868) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120407194837147) (lf 1116992772475125814) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309031) (lf 9371981903129110954012) (lf 4228309031) (lf 4228309031)) (node (lf 122609976533143) (lf 8855446063959214129210) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563509310) (lf 8191291198819703324692) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 8191102048734865047574) (lf 286731)) (node (lf 10537361557) (lf 1144030862913814612) (lf 10537361557) (lf 10537361557)) (node (lf 991287) (lf 8486313014205142695976) (lf 991287) (lf 991287)) (node (lf 12691900407449987481624) (lf 8412697194487219961932) (lf 12691900407449987481624) (lf 12691900407449987481624))) (node (node (lf 221195) (lf 3522875) (lf 6494019613846566944800) (lf 221195)) (node (lf 55528894308389) (lf 8486276976612030644248) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 7822230229749414133804) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 9372026971011221946454) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14026940553) (lf 3473779) (lf 8781532978078582079530) (lf 14026940553)) (node (lf 11342749833) (lf 8634085116382599184408) (lf 11342749833) (lf 11342749833)) (node (lf 129207314784459) (lf 9150503893848021368884) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974501) (lf 747672310840082440) (lf 1974501) (lf 1974501))) (node (node (lf 100615985488019) (lf 819747500486737960) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288703017) (lf 8486340029205837201436) (lf 3288703017) (lf 3288703017)) (node (lf 132505178579089) (lf 8043744286519220420662) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194289) (lf 999876089399148556) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1597579) (lf 3293455) (lf 8191210135125922136086) (lf 1597579)) (node (lf 10805829787) (lf 1008926172627337306) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814629402) (lf 9371765736944066543656) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 745501) (lf 9372062994310682837068) (lf 745501) (lf 745501))) (node (node (lf 112711552966797) (lf 3342663) (lf 882793493800976416) (lf 112711552966797)) (node (lf 125905692565637) (lf 6863008534118911098904) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295802051) (lf 7822338316140471222316) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 8855473106447699329120) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161207443) (lf 3473791) (lf 8191237171017337569328) (lf 14161207443)) (node (lf 6862972516324592599178) (lf 6862945485923151052828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448781) (lf 8855401024664405458996) (lf 5436448781) (lf 5436448781)) (node (lf 1630361895557480490) (lf 5682263784414951669772) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48929945346057) (lf 819754097288069172) (lf 48929945346057) (lf 48929945346057)) (node (lf 1080961229026328720) (lf 8486457122796149047324) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 9150611981338590085174) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 7674539170375017906196) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 7674566195271317061658) (lf 10000343173)) (node (lf 2214797329) (lf 6346382606463792283672) (lf 2214797329) (lf 2214797329)) (node (lf 1564735) (lf 8634031081983163662376) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664186910) (lf 8855446078252865290324) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 81605370723245044590002182) (lf 3277151) (lf 765702102512386084) (lf 81605370723245044590002182)) (node (lf 100616656707747) (lf 9371783742546483036184) (lf 100616656707747) (lf 100616656707747)) (node (lf 12027736546106338197510) (lf 9150611975841031946284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 9150666050922397696102) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117108257235091) (lf 954846693215076376) (lf 8781541996272953114686) (lf 117108257235091)) (node (lf 97318390292621) (lf 8043555121041219354652) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 8634103146174271488052) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833839) (lf 6272568601973985820684) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 87971199107220) (lf 1144013270459334708) (lf 87971199107220) (lf 87971199107220)) (node (lf 6863008549520194945170) (lf 8486511165991677591580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 8412670162993851039802) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 7674701299961603538964) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1630343) (lf 3375405) (lf 855768597501820954) (lf 1630343)) (node (lf 2617548835) (lf 6715371531134182948888) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298414) (lf 8486511172588747358248) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699579599) (lf 9372062998708729348180) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1187857) (lf 3441003) (lf 792724799788285990) (lf 1187857)) (node (lf 3288670247) (lf 8043744270026546003992) (lf 3288670247) (lf 3288670247)) (node (lf 1630345) (lf 8633895980591412068404) (lf 1630345) (lf 1630345)) (node (lf 127008828350631) (lf 7674512142180183867400) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7822230218758660702340) (lf 918820095219302428) (lf 7674755370644922777670) (lf 7822230218758660702340)) (node (lf 7449468971) (lf 6863008536317934354460) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 8633913996089433210934) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 738667310608580620) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120407194820755) (lf 1116994971498381370) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841255) (lf 9372062967922403770396) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917328870719638) (lf 9150620990736868098106) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310257855) (lf 5903651740395191353366) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 548899) (lf 3211529) (lf 8781415873493153955862) (lf 548899)) (node (lf 720662262378037388) (lf 1008923970718318603) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 991285) (lf 9371756729744811786280) (lf 991285) (lf 991285)) (node (lf 52232909840411) (lf 9150566957436944203852) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1269899) (lf 3473729) (lf 7305703374689027883040) (lf 1269899)) (node (lf 88255274378863047984037892) (lf 6862999526919656341528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 8412526040109193527340) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 8634085152666482901082) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 936842186887659562) (lf 7674638256168252833928)) (node (lf 58827831877675) (lf 8486529178191163850776) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 8265096207105371308084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876137) (lf 7010555456314998652936) (lf 1876137) (lf 1876137))) (node (node (lf 7895918115861830975622) (lf 1008898684568207400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7583703057) (lf 7896125283639350624284) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353681) (lf 8265123229802647207990) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 6493929535256949604372) (lf 974947) (lf 974947)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 909809594007109654) (lf 7158066364012550996100)) (node (lf 10671579287) (lf 1144034161180262490) (lf 10671579287) (lf 10671579287)) (node (lf 12819325083) (lf 9150422822457658785832) (lf 12819325083) (lf 12819325083)) (node (lf 696397) (lf 8486466160781729382484) (lf 696397) (lf 696397))) (node (node (lf 7527046286980976582794) (lf 3342667) (lf 891800693055733792) (lf 7527046286980976582794)) (node (lf 8412490009117514285188) (lf 8264961083723387158552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295867589) (lf 7896161321232462676012) (lf 14295867589) (lf 14295867589)) (node (lf 8634112179769926238370) (lf 9150666047623862812768) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1220629) (lf 702645113813434392) (lf 8781541988576371720240) (lf 1220629)) (node (lf 8633913991695749628042) (lf 8043537106642709839900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968260804) (lf 8486484157588052852788) (lf 114362968260804) (lf 114362968260804)) (node (lf 129207851638955) (lf 6272559594774731063308) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 48929945329673) (lf 918833289358835764) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691421747) (lf 9371900838335818137628) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 8855491097756464660534) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 7010483405318030360596) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 6272631660065350516762) (lf 13221601413)) (node (lf 123705863954589) (lf 7526974227183351070744) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341883) (lf 8043744278822639026216) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195735) (lf 8855464092651374805076) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1433745) (lf 3375461) (lf 792723700276658212) (lf 1433745)) (node (lf 100617059360931) (lf 8486421091800106762264) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430036163) (lf 9150620983040286703660) (lf 14430036163) (lf 14430036163)) (node (lf 13208400242012121219110) (lf 9372063014101892137072) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 86321931657349) (lf 1008889888743620632) (lf 936853182003937342) (lf 86321931657349)) (node (lf 11879686309) (lf 6715425576528734748700) (lf 11879686309) (lf 11879686309)) (node (lf 7449862223) (lf 8634112153373526245428) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 6125012663782550487052) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1269787) (lf 981884783385329718) (lf 1269787) (lf 1269787)) (node (lf 1387137825643986964) (lf 9371954881531346681884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470535) (lf 9371900854828492554298) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372063017957162926262) (lf 882786896731209748) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 9740061023700435124228) (lf 3211569) (lf 7674737332057157451802) (lf 9740061023700435124228)) (node (lf 11476967587) (lf 7895963151853741735960) (lf 11476967587) (lf 11476967587)) (node (lf 9371806279240076607646) (lf 9371954888128416448552) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371954918371161194654) (lf 9371927891819419615318) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 2214731785) (lf 3244399) (lf 8191246172719034187814) (lf 2214731785)) (node (lf 26940786647049) (lf 8634040080386325397528) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712265) (lf 7822257255745224917044) (lf 1712265) (lf 1712265)) (node (lf 135805189808295) (lf 7010438362724686807048) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 30238650343447) (lf 963856091493089308) (lf 8781587036667273412678) (lf 30238650343447)) (node (lf 11879702699) (lf 8043600157037493141532) (lf 11879702699) (lf 11879702699)) (node (lf 12396716473473078771728) (lf 8265060179407863906358) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9372026984762366017710) (lf 765688908372852748) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043492070650799079562) (lf 1080976070084001868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505322663) (lf 7895981175048344272936) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 9372062984415078187066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204243140798) (lf 8191048005539336503318) (lf 140204243140798) (lf 140204243140798))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 7674638250666331865110) (lf 1204357)) (node (lf 4228128799) (lf 1080981567373705302) (lf 4228128799) (lf 4228128799)) (node (lf 991273) (lf 7896026211044618059816) (lf 991273) (lf 991273)) (node (lf 122060489244874) (lf 8855446073854818779212) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 42334217805837) (lf 3195205) (lf 8191147090228696973344) (lf 42334217805837)) (node (lf 125905692565667) (lf 8043591147639215128600) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 8043600165833586163756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 9371972930014716657754) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812127763) (lf 3539321) (lf 7305766433879904206896) (lf 1812127763)) (node (lf 96218878664867) (lf 9150620972045170425880) (lf 96218878664867) (lf 96218878664867)) (node (lf 1679437) (lf 8855392017465150701620) (lf 1679437) (lf 1679437)) (node (lf 2039977) (lf 855758701897170952) (lf 2039977) (lf 2039977))) (node (node (lf 1253401) (lf 1080956278606266408) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 8633995046589074866204) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107603027) (lf 8855419040162426601526) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 675621313871790100) (lf 2023651) (lf 2023651)))) (node (node (node (lf 2483101701) (lf 3293463) (lf 999881586957287446) (lf 2483101701)) (node (lf 14966579351) (lf 1144037459715145824) (lf 14966579351) (lf 14966579351)) (node (lf 855786745484361882) (lf 8265060171711282511912) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034775) (lf 9371909876321398472788) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 385041) (lf 3342673) (lf 8781587015776552484896) (lf 385041)) (node (lf 1368103) (lf 8855256894083166552088) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 8486457131592242069548) (lf 14295801989) (lf 14295801989)) (node (lf 1603336999258325028) (lf 9371981942711529554020) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 29139004497941) (lf 756688309610414104) (lf 1071953475720118320) (lf 29139004497941)) (node (lf 24741897609229) (lf 8633832917002489233436) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713499443340) (lf 9371927873127721943092) (lf 112713499443340) (lf 112713499443340)) (node (lf 129207784521898) (lf 7305577262904345001996) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5972959257) (lf 963869285632622644) (lf 5972959257) (lf 5972959257)) (node (lf 12550840499) (lf 9150548916650155622428) (lf 12550840499) (lf 12550840499)) (node (lf 5704818709) (lf 9372026953419035902006) (lf 5704818709) (lf 5704818709)) (node (lf 7986798647) (lf 738671708655091732) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 7231862348606289805445) (lf 3375401) (lf 6494019610548032061466) (lf 7231862348606289805445)) (node (lf 123705863938193) (lf 8264843990133075312664) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015911309487) (lf 9150548923247225389096) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 8855473099850629562452) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1695883) (lf 3506533) (lf 8191210142822503530532) (lf 1695883)) (node (lf 8486285992611741450374) (lf 8043735262827291246616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 6863008549512073887796) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 6493884492663606050824) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235077) (lf 1080947482781679640) (lf 1071961172301512766) (lf 117108257235077)) (node (lf 792728653582860428) (lf 8043591149838238384156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 9371999930721760002100) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090799) (lf 693631314334793740) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50029859659795) (lf 1053942377423388726) (lf 50029859659795) (lf 50029859659795)) (node (lf 12148056213) (lf 9371972895929856196636) (lf 12148056213) (lf 12148056213)) (node (lf 122609976631495) (lf 8265123232001670463546) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089087) (lf 8781541973183208931348) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10268778629) (lf 3391797) (lf 909811793030365210) (lf 10268778629)) (node (lf 12013854883) (lf 8855193843688383250456) (lf 12013854883) (lf 12013854883)) (node (lf 401441) (lf 9150620980841263448104) (lf 401441) (lf 401441)) (node (lf 1843297) (lf 9150593984532266614870) (lf 1843297) (lf 1843297))) (node (node (lf 5436088337) (lf 3375473) (lf 7010555475006696325162) (lf 5436088337)) (node (lf 97318121824421) (lf 8265123213309972791320) (lf 97318121824421) (lf 97318121824421)) (node (lf 99739700883462732043010058) (lf 7822338320538517733428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504023721) (lf 7010483398720960593928) (lf 15504023721) (lf 15504023721))) (node (node (lf 84023517546404981246148614) (lf 1035913685531148316) (lf 8191291228506517274698) (lf 84023517546404981246148614)) (node (lf 11745452199) (lf 8633895967397272535068) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 8043735279319965663286) (lf 15101206735) (lf 15101206735)) (node (lf 9372022478413690945710) (lf 792710506137124876) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 963886877818667092) (lf 1286173) (lf 1286173)) (node (lf 1107989974220161190) (lf 9150359772062875484200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769431) (lf 8412670172889455689804) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 720658409657204758) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 738672808166719510) (lf 286725)) (node (lf 2214830093) (lf 1117009264881107028) (lf 2214830093) (lf 2214830093)) (node (lf 450613) (lf 8043591156435308150824) (lf 450613) (lf 450613)) (node (lf 66526426865689) (lf 9371900864724097204300) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 11342651529) (lf 3391803) (lf 738678305724858400) (lf 11342651529)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 9372062974519473537064) (lf 5033746499) (lf 5033746499)) (node (lf 6510288977) (lf 9150621006130030886998) (lf 6510288977) (lf 6510288977))) (node (node (lf 14026940557) (lf 3359091) (lf 855777393594843178) (lf 14026940557)) (node (lf 11342766217) (lf 9371927857734559154200) (lf 11342766217) (lf 11342766217)) (node (lf 129206509478091) (lf 8486421107193269551156) (lf 129206509478091) (lf 129206509478091)) (node (lf 16711999657) (lf 7231862342004387381256) (lf 16711999657) (lf 16711999657))) (node (node (lf 100615985504407) (lf 810740300963545128) (lf 1071971067906162768) (lf 100615985504407)) (node (lf 16040583343) (lf 8043618171436002656284) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 8855392018564662329398) (lf 14027432081) (lf 14027432081)) (node (lf 1657386792661942320) (lf 7674737324360576057356) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1597575) (lf 3211535) (lf 7305766419586253045782) (lf 1597575)) (node (lf 4228112407) (lf 1144031962157006934) (lf 4228112407) (lf 4228112407)) (node (lf 34638576115755) (lf 8633895973994342301736) (lf 34638576115755) (lf 34638576115755)) (node (lf 794715) (lf 9371972922318135263308) (lf 794715) (lf 794715))) (node (node (lf 112711552868493) (lf 3227975) (lf 8191210140623480274976) (lf 112711552868493)) (node (lf 125906229469349) (lf 8855247886883911794712) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 7822257251347178405932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369789635) (lf 9372063002007264231514) (lf 15369789635) (lf 15369789635))) (node (node (lf 14161191059) (lf 3383707) (lf 7305793455477668479024) (lf 14161191059)) (node (lf 102816082649251) (lf 6346436651858344083484) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 8412679166894570913844) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 936823495189987336) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214797335) (lf 1035922481624170540) (lf 2214797335) (lf 2214797335)) (node (lf 797232803100295312) (lf 8043735265026314502172) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916691) (lf 8634085132875273601078) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7010456383720266088468) (lf 1728691) (lf 1728691)))) (node (node (node (lf 4630683653) (lf 3293467) (lf 6493974574551758274586) (lf 4630683653)) (node (lf 2214830105) (lf 1144050653854679160) (lf 2214830105) (lf 2214830105)) (node (lf 1482909) (lf 8265096200508301541416) (lf 1482909) (lf 1482909)) (node (lf 69825364451407) (lf 8412724220483030745172) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 385055) (lf 3342681) (lf 747687704002871332) (lf 385055)) (node (lf 88859811120685952419553286) (lf 8264979098121896673304) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172895966150788) (lf 8412724198492798189612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 9372026978707803340900) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980732527781374738436) (lf 837753102903230488) (lf 7674737351848366751806) (lf 83418980732527781374738436)) (node (lf 1351106279510409228) (lf 6862963500321660567580) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 9150593965840568942644) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 8781316788803793485836) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954912905) (lf 1053941278180196404) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388627) (lf 9150566931048665137180) (lf 12282388627) (lf 12282388627)) (node (lf 117112082825364) (lf 7896161328929044070458) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130743) (lf 7305703368091958116372) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122439) (lf 3260715) (lf 7305703371390492999706) (lf 1122439)) (node (lf 1008894837821472912) (lf 9371648634557661675544) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551833775) (lf 9150566937645734903848) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612375) (lf 9371999948313946046548) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1695903) (lf 3457383) (lf 1071946878650351652) (lf 1695903)) (node (lf 26940786663461) (lf 8855392002071987912728) (lf 26940786663461) (lf 26940786663461)) (node (lf 13356277897) (lf 8264961099116549947444) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 6124985639985762959368) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 810733704162213916) (lf 8781587035567761784900) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 8855247889082935050268) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8264979114614571089974) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 8781370831999322030092) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 102814874558611) (lf 1144014369970962486) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309015) (lf 9150638988642703196188) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068439) (lf 9150593969139103825978) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884026638398) (lf 8781587009179482718228) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 6494019608349008805910) (lf 548875)) (node (lf 10537361549) (lf 981902375571374166) (lf 10537361549) (lf 10537361549)) (node (lf 8120623145) (lf 8633886966795087544360) (lf 8120623145) (lf 8120623145)) (node (lf 1794139) (lf 8486484170782192386124) (lf 1794139) (lf 1794139))) (node (node (lf 352267) (lf 3277119) (lf 765699903489130528) (lf 352267)) (node (lf 55528894341157) (lf 9150359763266782461976) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 7896017206044386557996) (lf 14161584323) (lf 14161584323)) (node (lf 15101313232) (lf 9372062999808240975958) (lf 15101313232) (lf 15101313232))) (node (node (lf 11879587985) (lf 3539315) (lf 7674737340853250474026) (lf 11879587985)) (node (lf 11879653513) (lf 8855446045267516456984) (lf 11879653513) (lf 11879653513)) (node (lf 120410416439491) (lf 9371864822732938641460) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175112361) (lf 8191102041038283653128) (lf 16175112361) (lf 16175112361))) (node (node (lf 118209782145171) (lf 918826692020633640) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 9150422815860589019164) (lf 62125695672361) (lf 62125695672361)) (node (lf 16175079633) (lf 8486466144289054965814) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 1071933684510818316) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335443) (lf 3326223) (lf 8781505945485701529622) (lf 1335443)) (node (lf 10805829783) (lf 1026940571136852058) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371814563866) (lf 7822257249148155150376) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794709) (lf 8043744303011894837332) (lf 794709) (lf 794709))) (node (node (lf 6346382602072256233604) (lf 3162443) (lf 8191237162221244547104) (lf 6346382602072256233604)) (node (lf 125906229436549) (lf 7527091320773662916632) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543875) (lf 8043699245025388494892) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 9150621011627589025888) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013756563) (lf 3506559) (lf 8781532981377116962864) (lf 12013756563)) (node (lf 8633859947400709554314) (lf 7527028272577902870556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 9150548929844295155764) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962059) (lf 5903624713299868942348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5972893719) (lf 819754097556504628) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026295952) (lf 8634031075386093895708) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569923) (lf 9371972910223507357750) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 693635712381304852) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 720660608680460314) (lf 11074084997)) (node (lf 6509830169) (lf 6641530511643681980440) (lf 6509830169) (lf 6509830169)) (node (lf 4228341815) (lf 8855392010868080934952) (lf 4228341815) (lf 4228341815)) (node (lf 105785658228184424664121374) (lf 9150593983432754987092) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1187979) (lf 3318163) (lf 7010555471708161441828) (lf 1187979)) (node (lf 127004935774371) (lf 7822338305145354944536) (lf 127004935774371) (lf 127004935774371)) (node (lf 12027736550504384708614) (lf 9371972904725949218860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808136231) (lf 9372063008604333998182) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516339626131) (lf 963853892201398296) (lf 7674755366246876266558) (lf 99516339626131)) (node (lf 11611234469) (lf 8264916049926136627228) (lf 11611234469) (lf 11611234469)) (node (lf 7449731147) (lf 8855464075059188760628) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 6493929530858903093260) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84122707067016) (lf 1144013270727770164) (lf 84122707067016) (lf 84122707067016)) (node (lf 1482805) (lf 8634085118581622439964) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 8486457139288823463994) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 855765298966937620) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1122313) (lf 3391789) (lf 8191210137324945391642) (lf 1122313)) (node (lf 2885984291) (lf 6862945483724127797272) (lf 2885984291) (lf 2885984291)) (node (lf 1144019321196298398) (lf 8634085125178692206632) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202699579551) (lf 8265123247394833252438) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1140957193) (lf 3457387) (lf 8191147093527231856678) (lf 1140957193)) (node (lf 26940786663433) (lf 8265105198911463276568) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712325) (lf 8855256909476329340980) (lf 1712325) (lf 1712325)) (node (lf 135805726941383) (lf 666607517547266056) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7822230220957683957892) (lf 954848891969896476) (lf 8781560015069509140550) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 7527091322972686172188) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418129) (lf 9150422830154240180278) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773452495) (lf 7453232280287582666764) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120409073901723) (lf 954875280517398604) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 6641602578033813061672) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568553951382) (lf 9371981919621785370682) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203773386943) (lf 7010456384819777716246) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 7010555464011580047382) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 1008923973604081750) (lf 1302559) (lf 1302559)) (node (lf 8120606761) (lf 6863008542915004121128) (lf 8120606761) (lf 8120606761)) (node (lf 122610245066955) (lf 8412724216084984234060) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1400971) (lf 3522881) (lf 7453277327278972731424) (lf 1400971)) (node (lf 95119098552483) (lf 7527082313574408159256) (lf 95119098552483) (lf 95119098552483)) (node (lf 15235342531) (lf 8633886968994110799916) (lf 15235342531) (lf 15235342531)) (node (lf 123709957996704) (lf 9150593986731289870426) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1204243) (lf 3424633) (lf 999892582073565226) (lf 1204243)) (node (lf 90067113590792198824411146) (lf 8855464059666025971736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 8412670159695316156468) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2040049) (lf 792708307113869320) (lf 2040049) (lf 2040049))) (node (node (lf 7896026202252887867526) (lf 1026913083346157608) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 91882494582086001678942224) (lf 8265060165114212745244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609906966672) (lf 8412697182392592056374) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974899) (lf 7010438369321756573716) (lf 974899) (lf 974899)))) (node (node (node (lf 1089541) (lf 3211543) (lf 936831191771381782) (lf 1089541)) (node (lf 12819095707) (lf 1144034161448697946) (lf 12819095707) (lf 12819095707)) (node (lf 12550824091) (lf 9371783751342576058408) (lf 12550824091) (lf 12550824091)) (node (lf 696349) (lf 8634040113371674230868) (lf 696349) (lf 696349))) (node (node (lf 7527046286980775231620) (lf 3178833) (lf 8781541979780278698016) (lf 7527046286980775231620)) (node (lf 8412526037914533249156) (lf 8412535036313332006936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369609413) (lf 8043735273822407524396) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 9372026976508780085344) (lf 1876069) (lf 1876069))) (node (node (lf 15944596496403) (lf 702645114081869848) (lf 909823887658270768) (lf 15944596496403)) (node (lf 1417261) (lf 8264898035527627112476) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 8634058110177997701172) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857656139978) (lf 6493920523659648335884) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5972893717) (lf 954862086109429812) (lf 5972893717) (lf 5972893717)) (node (lf 3959857203) (lf 8043744272225569259548) (lf 3959857203) (lf 3959857203)) (node (lf 5973385285) (lf 9150639002936354357302) (lf 5973385285) (lf 5973385285)) (node (lf 8523800663) (lf 7674566191972782178324) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 6493992588950267789338) (lf 11074183301)) (node (lf 123705863954585) (lf 7822122132363240767512) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341879) (lf 8265105207707556298792) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195727) (lf 9150611997831264501844) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1695889) (lf 3391845) (lf 8781442902787499622436) (lf 1695889)) (node (lf 127005875298467) (lf 9150503878454858579992) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503777987) (lf 8855491092258906521644) (lf 15503777987) (lf 15503777987)) (node (lf 16040911075) (lf 5460866824533992112136) (lf 16040911075) (lf 16040911075))) (node (node (lf 99516339658901) (lf 1026904287253135384) (lf 8191291221909447508030) (lf 99516339658901)) (node (lf 97318390243469) (lf 7527082315773431414812) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 9150620987438333214772) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 6272586616372495335436) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 32437673631771) (lf 981884783653765174) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170917) (lf 8486529180390187106332) (lf 12148170917) (lf 12148170917)) (node (lf 65427317907527) (lf 8265105217603160948794) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 7674737328758622568468) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740061028098481635332) (lf 3244337) (lf 891797394520850458) (lf 9740061028098481635332)) (node (lf 12013838499) (lf 8043537104443686584344) (lf 12013838499) (lf 12013838499)) (node (lf 516145) (lf 9150611973642008690728) (lf 516145) (lf 516145)) (node (lf 9371954918371161129118) (lf 8412724221582542372950) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 3288473609) (lf 3285391) (lf 999890383050309670) (lf 3288473609)) (node (lf 2751766537) (lf 8855401009271242670104) (lf 2751766537) (lf 2751766537)) (node (lf 114362498449544) (lf 8264979113515059462196) (lf 114362498449544) (lf 114362498449544)) (node (lf 9076870067985174806694) (lf 675614716802023432) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 47832447000599) (lf 981870490002604060) (lf 999907975236354118) (lf 47832447000599)) (node (lf 11879702695) (lf 8264961085922410414108) (lf 11879702695) (lf 11879702695)) (node (lf 14027448525) (lf 8855355989767643299894) (lf 14027448525) (lf 14027448525)) (node (lf 8855513644349823500462) (lf 7010555458514021908492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539944263818) (lf 1117004866834595916) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322647) (lf 8043555127638289121320) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 7896161338824648720460) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203706269886) (lf 6493974572352735019030) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 792716003695263766) (lf 1335429)) (node (lf 6375612447) (lf 1080981565829988363) (lf 6375612447) (lf 6375612447)) (node (lf 991257) (lf 8043600163634562908200) (lf 991257) (lf 991257)) (node (lf 122060489244826) (lf 9150593979034708475980) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 8781442900588476366880) (lf 80999653353768227677749252)) (node (lf 125906229436579) (lf 8264952076524132401176) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 9150621008329054142554) (lf 7181475939) (lf 7181475939))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 7674701315354766327856) (lf 82814444134824463330082835)) (node (lf 129204361732267) (lf 9371981900930087698456) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 9150539922645040398388) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664420122792) (lf 8191210127429340741640) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 18143619768341) (lf 1080956277062172683) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318390276241) (lf 8855355975473992138780) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107619411) (lf 9150566945342316298294) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 8191029990041315360788) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4630585349) (lf 3326231) (lf 1071939182068957206) (lf 4630585349)) (node (lf 14966841503) (lf 1117018061242564708) (lf 14966841503) (lf 14966841503)) (node (lf 1532085) (lf 8412634124301227360296) (lf 1532085) (lf 1532085)) (node (lf 69825498701915) (lf 8265123246295321624660) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 647185) (lf 3490133) (lf 999887084515426336) (lf 647185)) (node (lf 56628540153895) (lf 9150404799263056248856) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369543813) (lf 9150539918246993887276) (lf 15369543813) (lf 15369543813)) (node (lf 195719848296484) (lf 8855491123045232099428) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 46731190542357) (lf 774702708119928856) (lf 7305793463174249873470) (lf 46731190542357)) (node (lf 26941055082509) (lf 8855193845887406506012) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362968211596) (lf 8412724202890844700724) (lf 114362968211596) (lf 114362968211596)) (node (lf 1071985919098699946) (lf 7453151215494289850380) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5972893705) (lf 1008905281637974068) (lf 5972893705) (lf 5972893705)) (node (lf 12148170915) (lf 8265123215508996046876) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 9372062982216054931510) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 7010510426915794632724) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 73735) (lf 3408169) (lf 7305676349792728727578) (lf 73735)) (node (lf 123705863905425) (lf 8412417942723020161048) (lf 123705863905425) (lf 123705863905425)) (node (lf 105015911309471) (lf 9371909852132142661672) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202833862871) (lf 9150621005030519259220) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1302663) (lf 3539301) (lf 8781505953182282924068) (lf 1302663)) (node (lf 8486322021408760414342) (lf 8265096191712208519192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044291) (lf 7527091336166825705524) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911047) (lf 630578720528236552) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136316053) (lf 1116976279532273688) (lf 8781650082664010203198) (lf 117110136316053)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 9150666023434607001652) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735783) (lf 6272613637970259607564) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738740763) (lf 1053942377691824182) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517749035156) (lf 8634112140179386712092) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631447) (lf 9150566947541339553850) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826438225983) (lf 7674755343157132083220) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11342520453) (lf 3424565) (lf 936833390794637338) (lf 11342520453)) (node (lf 15235080355) (lf 9150341748868272947224) (lf 15235080355) (lf 15235080355)) (node (lf 175926021586976) (lf 8855491090059883266088) (lf 175926021586976) (lf 175926021586976)) (node (lf 6510338137) (lf 9371954913417183887446) (lf 6510338137) (lf 6510338137))) (node (node (lf 5436219409) (lf 3408241) (lf 7305703380186586021930) (lf 5436219409)) (node (lf 92919941079177) (lf 8412697165899917639704) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 7896125296833490157620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712081639) (lf 720650713075810312) (lf 16712081639) (lf 16712081639))) (node (node (lf 84023517546408279848181766) (lf 1053928084040663068) (lf 8781587038866296668234) (lf 84023517546408279848181766)) (node (lf 12819226795) (lf 8855256896282189807644) (lf 12819226795) (lf 12819226795)) (node (lf 16174948559) (lf 8265096208204882935862) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 8781442889593360089100) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236565) (lf 981901276328181844) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220161174) (lf 6715425583125804515368) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348761) (lf 8486457149184428113996) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 8191075027137100775446) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7010510428015306260502) (lf 548869)) (node (lf 88521223397525) (lf 1117009265149542484) (lf 88521223397525) (lf 88521223397525)) (node (lf 450601) (lf 8264952085320225423400) (lf 450601) (lf 450601)) (node (lf 66526963769369) (lf 8265105227498765598796) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 6198790635083801870468) (lf 3440955) (lf 8191093047033168429088) (lf 6198790635083801870468)) (node (lf 29140078370853) (lf 7895981166252251250712) (lf 29140078370853) (lf 29140078370853)) (node (lf 5570617411) (lf 6715425585324827770924) (lf 5570617411) (lf 5570617411)) (node (lf 6510223393) (lf 9371981935014948159574) (lf 6510223393) (lf 6510223393))) (node (node (lf 10805715081) (lf 3391859) (lf 8781505956480817807402) (lf 10805715081)) (node (lf 97318121808009) (lf 8412724187497681911832) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410282221763) (lf 8633995059783214399540) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892521) (lf 738665111585325064) (lf 1892521) (lf 1892521))) (node (node (lf 118208171548823) (lf 810740301231980584) (lf 8781650092559614853200) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 8264979100320919928860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353741) (lf 9150539923744552026166) (lf 132506252353741) (lf 132506252353741)) (node (lf 202317723467824) (lf 8781541968785162420236) (lf 202317723467824) (lf 202317723467824)))) (node (node (node (lf 1204363) (lf 3244303) (lf 7674701301061115166742) (lf 1204363)) (node (lf 6375596055) (lf 1144031961552699403) (lf 6375596055) (lf 6375596055)) (node (lf 34638576050203) (lf 8855256902879259574312) (lf 34638576050203) (lf 34638576050203)) (node (lf 745557) (lf 9150621000632472748108) (lf 745557) (lf 745557))) (node (node (lf 112710479093893) (lf 3260743) (lf 8781505950983259668512) (lf 112710479093893)) (node (lf 125905424130181) (lf 9150395792063801491480) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940565911115702276) (lf 8412553061706957799468) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15369789603) (lf 9150612004428334268512) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403111059) (lf 3408255) (lf 7674728336952530599984) (lf 10403111059)) (node (lf 129204361715875) (lf 6641584557038233780252) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436448837) (lf 8486466143189543338036) (lf 5436448837) (lf 5436448837)) (node (lf 1630363545429098538) (lf 999873890375893000) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 48930482233367) (lf 1053936880133685292) (lf 48930482233367) (lf 48930482233367)) (node (lf 1080961229026328744) (lf 8265096193911231774748) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698602707) (lf 8855446061760190873654) (lf 14698602707) (lf 14698602707)) (node (lf 135255098540210) (lf 7231817312605183361044) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 4630814725) (lf 3326235) (lf 7010483408616565243930) (lf 4630814725)) (node (lf 2214830097) (lf 1144050654123114616) (lf 2214830097) (lf 2214830097)) (node (lf 1417373) (lf 8412670153098246389800) (lf 1417373) (lf 1417373)) (node (lf 105785658228184424664186958) (lf 8486511196778003169364) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 647199) (lf 3162463) (lf 7010528450110397169700) (lf 647199)) (node (lf 88859811120685952352403462) (lf 8633913979596758794264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8486511174787770613804) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 9372063007504822370404) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 86321931657363) (lf 918817896196046872) (lf 891817185730150462) (lf 86321931657363)) (node (lf 97318390292645) (lf 7527046286976412385308) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 9371954894725486215220) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 5682272791614206427148) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 720660063086346376) (lf 1116991672695062580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824099) (lf 9371927859933582409756) (lf 12550824099) (lf 12550824099)) (node (lf 117112082825364) (lf 8043735281518988918842) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114783975) (lf 792714904183635988) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1237127) (lf 3309867) (lf 792718202718519322) (lf 1237127)) (node (lf 1008894837687255184) (lf 6346436649659320827928) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 140200551833759) (lf 9371927866530652176424) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612367) (lf 9150666041026793046100) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1695919) (lf 3359083) (lf 7010555472807673069606) (lf 1695919)) (node (lf 2751782949) (lf 9150539907251877609496) (lf 2751782949) (lf 2751782949)) (node (lf 1712327) (lf 8412535051706494795828) (lf 1712327) (lf 1712327)) (node (lf 131407143526599) (lf 7010429355525432049672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822122132367603810436) (lf 819740903148535836) (lf 999906875724726340) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 9150395794262824747036) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8412553067204515938358) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 7010501415318493364236) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407060603027) (lf 963872584167505978) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691307031) (lf 9371999917527620468764) (lf 3691307031) (lf 3691307031)) (node (lf 135804116066455) (lf 9150611983537613340730) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310388959) (lf 999880487445659668) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 7674611229068567592982) (lf 286739)) (node (lf 88521223348365) (lf 981902375839809622) (lf 88521223348365) (lf 88521223348365)) (node (lf 434217) (lf 8855247895680004816936) (lf 434217) (lf 434217)) (node (lf 6376087579) (lf 8634058123372137234508) (lf 6376087579) (lf 6376087579))) (node (node (lf 614411) (lf 3350935) (lf 7010555469509138186272) (lf 614411)) (node (lf 55528357404677) (lf 9371720692151699734552) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235326147) (lf 8043591158634331406380) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 8412724223781565628506) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 14027071633) (lf 3252619) (lf 8781541985277836836906) (lf 14027071633)) (node (lf 792726454291169416) (lf 9150593950447406153752) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314800843) (lf 7896161325630509187124) (lf 129207314800843) (lf 129207314800843)) (node (lf 2040037) (lf 6494019600652427411464) (lf 2040037) (lf 2040037))) (node (node (lf 118209782210711) (lf 954855489039663144) (lf 118209782210711) (lf 118209782210711)) (node (lf 7583703085) (lf 9371783744745506291740) (lf 7583703085) (lf 7583703085)) (node (lf 15101206673) (lf 8634040096878999814198) (lf 15101206673) (lf 15101206673)) (node (lf 16174948529) (lf 5682272796012252938260) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1597587) (lf 3522835) (lf 7674728322658879438870) (lf 1597587)) (node (lf 12819112095) (lf 1035947770391609434) (lf 12819112095) (lf 12819112095)) (node (lf 1414162721943142426) (lf 7896044225443127574568) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794701) (lf 8265105231896812109908) (lf 794701) (lf 794701))) (node (node (lf 7526974222789667537028) (lf 3195211) (lf 8781532972581023940640) (lf 7526974222789667537028)) (node (lf 6641602578041397330052) (lf 7822239225953552613400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289283) (lf 8855355984270085161004) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 9371981940512506298464) (lf 15772442819) (lf 15772442819))) (node (node (lf 14161240211) (lf 3539327) (lf 891809489148756016) (lf 14161240211)) (node (lf 8633913991695816810634) (lf 7822176177757792567324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082829) (lf 9371909858729212428340) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 6051198665889813790732) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214797333) (lf 837768496066019380) (lf 2214797333) (lf 2214797333)) (node (lf 1080961228892078224) (lf 8855392004271011168284) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569875) (lf 9150620988537844842550) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 6272613642368306118676) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 8191075029336124031002) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 6715317487938654404632) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228341807) (lf 9150539916047970631720) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424395685918) (lf 9371954912317672259668) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1187975) (lf 3342687) (lf 7231916400593078714404) (lf 1187975)) (node (lf 100617059377319) (lf 8043699234030272217112) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504854511622) (lf 8634112148975479734316) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 65427854647335) (lf 9150666053121420951658) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117108525670547) (lf 981868290979348504) (lf 909831584239665214) (lf 117108525670547)) (node (lf 95119232770189) (lf 9150359765465805717532) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 9150611980239078457396) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 675616915825278988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87971199107208) (lf 954863185621057590) (lf 87971199107208) (lf 87971199107208)) (node (lf 3557187621) (lf 8855446047466539712540) (lf 3557187621) (lf 3557187621)) (node (lf 52232775720983) (lf 8855392020763685584954) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 8781505944386189901844) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 79790579942186610048679940) (lf 3457325) (lf 8781505947684724785178) (lf 79790579942186610048679940)) (node (lf 2886000675) (lf 7527028270378879615000) (lf 2886000675) (lf 2886000675)) (node (lf 1144019321196232862) (lf 8855446054063609479208) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9371954918371161194702) (lf 8486484176279750525014) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 2214731789) (lf 3539307) (lf 855775194571587622) (lf 2214731789)) (node (lf 2751782921) (lf 8412679151501408124952) (lf 2751782921) (lf 2751782921)) (node (lf 14027366537) (lf 9150404814656219037748) (lf 14027366537) (lf 14027366537)) (node (lf 135805726941351) (lf 5903633718300100444168) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7822230220957885309060) (lf 954848892238331932) (lf 936857580050448454) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 7822239228152575868956) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 7822338321638029361206) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773452463) (lf 7010528436916257636364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120409073868947) (lf 981896878281670732) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617327796375) (lf 6715389554328785485864) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 9150639005135377612858) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204243271902) (lf 7674539171474529533974) (lf 140204243271902) (lf 140204243271902))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 7231916392896497319958) (lf 1106053)) (node (lf 2214846491) (lf 1035945571099918422) (lf 2214846491) (lf 2214846491)) (node (lf 8120606745) (lf 7527091329569755938856) (lf 8120606745) (lf 8120606745)) (node (lf 122610245066907) (lf 8486511192379956658252) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1663115) (lf 3547567) (lf 7674638256163890004000) (lf 1663115)) (node (lf 99517145063587) (lf 7822230218754297856024) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 9150395803058917769260) (lf 14161633475) (lf 14161633475)) (node (lf 15101198496) (lf 9371954915616207143002) (lf 15101198496) (lf 15101198496))) (node (node (lf 1543675923) (lf 3449251) (lf 1071950177185234986) (lf 1543675923)) (node (lf 90068884478223274941366282) (lf 9150611964845915668504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 8486457135990288580660) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712081577) (lf 8191147077034557440008) (lf 16712081577) (lf 16712081577))) (node (node (lf 7896026205551489900678) (lf 1035920282332479528) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 97318524526761) (lf 8412634117704157593628) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 8486484158687564480566) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 7453160227091591118868) (lf 811059) (lf 811059)))) (node (node (node (lf 872488965) (lf 3227927) (lf 8191291199919214952470) (lf 872488965)) (node (lf 14966579355) (lf 1117015861950873696) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276699) (lf 7822338313941447966760) (lf 105015911276699) (lf 105015911276699)) (node (lf 630813) (lf 8855401042256591503444) (lf 630813) (lf 630813))) (node (node (lf 139275) (lf 3211601) (lf 909815091565248544) (lf 139275)) (node (lf 8412526040113556504708) (lf 8486322012608304431128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931077) (lf 8265096202707324796972) (lf 13758931077) (lf 13758931077)) (node (lf 195719848542276) (lf 9372063005305799114848) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 29139004465171) (lf 756688309341978648) (lf 936845485422542896) (lf 29139004465171)) (node (lf 26941055131685) (lf 8412471988117571960860) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 8855419039062914973748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857656139946) (lf 7010429357724455305228) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 2214797321) (lf 954862086377865268) (lf 2214797321) (lf 2214797321)) (node (lf 3959873587) (lf 8265105201110486532124) (lf 3959873587) (lf 3959873587)) (node (lf 5973385237) (lf 9371999931821271629878) (lf 5973385237) (lf 5973385237)) (node (lf 8523800631) (lf 720657310145576980) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 738675007189975066) (lf 13221666949)) (node (lf 88521223381137) (lf 7895909108658213191704) (lf 88521223381137) (lf 88521223381137)) (node (lf 69823216705591) (lf 8486466136592473571368) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 9371972926716181774420) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1302667) (lf 3424613) (lf 7305766427282834440228) (lf 1302667)) (node (lf 127005875364007) (lf 9371864807339775852568) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430101703) (lf 9150666019036560490540) (lf 14430101703) (lf 14430101703)) (node (lf 15504007367) (lf 6051162634893771505672) (lf 15504007367) (lf 15504007367))) (node (node (lf 117108525703317) (lf 1035911486507892760) (lf 8781587032269226901566) (lf 117108525703317)) (node (lf 11879686285) (lf 7822230220953321111580) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 8855491096656953032756) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735787) (lf 6493947545257412608012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437539397651) (lf 1008906381149601846) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148170901) (lf 8855464061865049227292) (lf 12148170901) (lf 12148170901)) (node (lf 52232641372183) (lf 8855401027962940342330) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161176) (lf 891794095985967124) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 9740061028098951421958) (lf 3309873) (lf 8191246166121964421146) (lf 9740061028098951421958)) (node (lf 15235063971) (lf 8264898033328603856920) (lf 15235063971) (lf 15235063971)) (node (lf 516129) (lf 8634112146776456478760) (lf 516129) (lf 516129)) (node (lf 9371954918370892693662) (lf 8634085150467459645526) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 5435957257) (lf 3309935) (lf 1071947978161979430) (lf 5435957257)) (node (lf 3288670217) (lf 9150548914451132366872) (lf 3288670217) (lf 3288670217)) (node (lf 1663051) (lf 8633913994989921583156) (lf 1663051) (lf 1663051)) (node (lf 16711999717) (lf 8191029983444245594120) (lf 16711999717) (lf 16711999717))) (node (node (lf 84022336846697872777953286) (lf 1008892087766876188) (lf 1071965570348023878) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 8412535038512355262492) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 9150503894947532996662) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762365821102) (lf 7231916387398939181068) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618171440365453450) (lf 1117004867103031372) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135801968320663) (lf 8264916056523206393896) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 8043735291414593568844) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148553160883421374) (lf 7010483406417541988374) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 8191147084731138834454) (lf 1597573)) (node (lf 2080595991) (lf 1080981567642140758) (lf 2080595991) (lf 2080595991)) (node (lf 8120508441) (lf 8264961092519480180776) (lf 8120508441) (lf 8120508441)) (node (lf 122060489179290) (lf 9371954907919625748556) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 81000834017446539126980612) (lf 3260741) (lf 7305766425083811184672) (lf 81000834017446539126980612)) (node (lf 95119098552453) (lf 8412526029114077249560) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042086981) (lf 8633895976193365557292) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 9371981937213971415130) (lf 7181492323) (lf 7181492323))) (node (node (lf 10134659219) (lf 3219847) (lf 855780692129726512) (lf 10134659219)) (node (lf 102815948431523) (lf 9150638986443679940632) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436448843) (lf 9371900851529957670964) (lf 5436448843) (lf 5436448843)) (node (lf 1925227) (lf 8781505937789120135176) (lf 1925227) (lf 1925227))) (node (node (lf 13745439023113) (lf 1116985075893731368) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 9150503880653881835548) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 9371927874227233570870) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 6125012668180596998164) (lf 2023603) (lf 2023603)))) (node (node (node (lf 2483134469) (lf 3195163) (lf 8781650060673777647638) (lf 2483134469)) (node (lf 1318945) (lf 1117019160754192486) (lf 1318945) (lf 1318945)) (node (lf 1532077) (lf 8486421100596199784488) (lf 1532077) (lf 1532077)) (node (lf 69825498701911) (lf 8855419056655101018196) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 253963) (lf 3359063) (lf 1071944679627096096) (lf 253963)) (node (lf 88858040197222780681601030) (lf 9371765728147973521432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 9371900847131911159852) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789637) (lf 9150639028225121796196) (lf 15369789637) (lf 15369789637))) (node (node (lf 46732801155093) (lf 810731504870522904) (lf 882809986475393086) (lf 46732801155093)) (node (lf 1351106279510458404) (lf 9150341751067296202780) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 8486511179185817124916) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 1008905281906409524) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 8412697168098940895260) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 8043699252721969889338) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 747678907909849108) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 188423) (lf 3162411) (lf 765696604954247194) (lf 188423)) (node (lf 725166411895472272) (lf 8633778871607937433624) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 140200551866551) (lf 8265123222106065813544) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025162911) (lf 9371981933915436531796) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1433735) (lf 3359079) (lf 882795692824231972) (lf 1433735)) (node (lf 8486322024707362447494) (lf 8412670144302153367576) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466157489704943750) (lf 7822239241346715402292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 5534689829625983565832) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 1116976279800709144) (lf 7674737355146901635140) (lf 117108525670533)) (node (lf 3288719403) (lf 8412526031313100505116) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 9372062981116543303732) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735759) (lf 6493974566855176880140) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590831888008332066826) (lf 1080963975187660854) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499191) (lf 8855473069064303984668) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 9371927876426256826426) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 909808494495481876) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 92919001391241) (lf 3473717) (lf 999883785980543002) (lf 92919001391241)) (node (lf 12013887651) (lf 9371702677753190219800) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 9150638995239772962856) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 8486529212276024311894) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9731940489) (lf 3441009) (lf 792726998811541546) (lf 9731940489)) (node (lf 11342766245) (lf 8634058094784834912280) (lf 11342766245) (lf 11342766245)) (node (lf 99740291233317385788735498) (lf 8043699249423435006004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974503) (lf 6125057697579801018376) (lf 1974503) (lf 1974503))) (node (node (lf 84023517546408279781031942) (lf 1116978478555529244) (lf 999910174259609674) (lf 84023517546408279781031942)) (node (lf 16040452267) (lf 9150404801462079504412) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 8412670160794827784246) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 7305766414088694906892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888236557) (lf 1008922873824018516) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107986125593821334) (lf 7527082322370501181480) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882073) (lf 8634031101774372962380) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227907) (lf 6272631657866327261206) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p42751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121495e524ba496032a910c36724414b7608892d8a5b7228c457c91f115d4b6604a837301d1145e04b8516a4a30f8c163482380ba032c411891d102201cc0029224a3730e8407448a58fba1942413c0cb24a205e2038c0cb1046209c48e890f1022229403880070991320e1f884728a33025c28c4c7da37215ca63ccc7918fa1d2464152d780d20dd407452d18442022c96852d58cf615ca969c3e924694b4608d92cf87d249ea966c58501d14b2e06a83aca59300dc04f52678a82017493352c780ba132a962c0cb1046247445a8570a45b48b406552c380ba001c038482d905a032a960c05d034605e295fc6ff07594af639084fea36f1a0c8db52bb902a22e2400c05d10014ae640384cea56f208c065407780ba01da95ac0cb104624744088072a44b489416052b3835248d2483c921120e1e6260ac45318294ac63c783aca55f0174174803b00dd21d640a8874a55b335403b52ab834603cc176836124694aa602e8070a54f017401e8070a54b1a0c2b952a381a2038c3ee875125431df41d6523580ba497c4668857057e003c0029234a4bf017440c883b24bd492e92582c4911b23d4446529f8f1e0ea291dd25310811ff600a80cb24761ff2433c8cd10cd4a7611c83fa913b243c44e48ab911e22aa94dc78b0759207640e80ca904b209406551b7819615cc8db8822a533040c1d2529780aa09c4157529581a20e92949c815103d0c562138314925b01a44965291811a0c52947c927110b24844424849a4a62122934c57b0d2d208643388cd10410d56048810306aa49a252fca5f027604fc5d64a5f95c6050452f4805919a201292dc37505b1486606880dd24b524b61ba9218922b245c48a482b9056032a460c8c111a224b2946c2cf07f547e616883fa910747e4441528b8f6a18fc3f15289870a11ba943c3b708ae10aa90ec1012439248e4928923117d4a1608381c3010d4a0e11c846ea503156c074484f81fe213a430c0cb2476218242fc91d10bd49fe13786cd058d214e4878852a4fb212440ac90f102949ee02f80cb24a205fa93cc925110521ce4308873072949de8ce88d2a4eb1ae4917c799245e234a934c0510159493e48f8860a497493c4294cd180c249a240ec823123a2072427c091009202b2405c74319a1201e45580cb101620b23fdc84f10ae1fec40388111152492a939c827019520060658823104e1fec4008811114a492e9258072a4e31204937c0cb0996209c936c90f114949ae42b88cd115149a613782c0a4cf12142655265890a175c26852638352487a930c11b249920de02f80f505ee06a40658823104e1fec4008811106e497e037800302ed21ce48f8872a4bb08bc237525b8096021a92cc09724af15540745255a4a2032a926d24d0195494e4878836a4a320dc927c90f104d493641491d102ed21de4038876a497001c265521d8122083c90e4833923a20ca924c05f007603cc0d1921f80de3356065921f1021210e47a8842999f33543a28ccea48f08d4237524586fa11ba918d231109d490e10f8176a4832474427523f80ca021a41fc91f107d4856068921491432474450523d819620fc91dc91f104948e61bb846ea45b48b441541f5812607d291bc11f032120e641c88f510a948d60bb806f246720cc918c91d102120c648f8830a45f24944825223812a488a8e5c097239548b615f922b900e215a914c38107fd489e49388e9924223a2912c8570196201c415522386fa0cba15cc41d17f50ac6158801d057107e604981f8a44309bc15f41f9824e07e290fc91d1045487602780aca43701a41c0921984e20b6290bc069070209c416d490192561e0c406c80d12014856069846ea4271eac3f0919fa33e1f5a908c01f00620aba907c5690a65483604981f8a417158c33c446d8ac61a32235c46d01c611aa904c75d0fe1481e25985c0a40b09ec13e87a6a40706241ff5201814614f245fc7ab0fc521ee490887a901f22fc40789110fad47fe38b83a4a3fb1f143ec4c938826324a8fdc275006547e64078890a3ef1edc3f151f58b3e47ce0ab85c2921324243cc51f18b161e428f7c10d074947b649288bea3d747a43d3487d922e21f28f4c02d005e1aca8f3c28106fe0cb28f2c37d0655478e1bd832ca3c3142c29951df8fbe1e048eec923124a23ea8edc273069a0caa8ecc5e30bb604c28ebc06502120c1c04345f1892217c28eac0970aba124428c51d3914e474647a8838a39f1b5c37087a6a39b036c070803284eb09d413b87a6a397157c28c51c9820e08b40e1825ea38f159c07451c5824a16c27ecc79b0f4217b27cecfe71f3a17447ec51c3846219c2463c91d118d47060df811f02cd099e06780dd04c5098613380d104c146fe3df87d8a37b038c13151bb821a0eaa8dcc8a1236f247445a51b586f21de22f8c0970aba144a2f5c5f10f3a17aa8d8c4e10bd519ce04b848b236119be33980e50cdd46ce118868b0ab219d28d8c52d0aaa144a8d7c2ad053a00ca8d6c5dd039546ae1bf832ea35309e419551a79226235649088d4a34b1e943ce82d107fd468e3789190a34315ec2c780e8a33f24448cec9251245466e09781f2a333466472585f71cf146662fd86011c6d465e2d185a5006546561c78786a3270edc2268428a32309e41bd82e0a31f102c20d8c1f0bf6306a8c6c40b0836309a8c5c38f067d) (q (ReplayFast.packedGroup 6 0x4ef636988e5105d4eee02980ae88b3109c22c53b98a2e1464245853c9fe73fcc10f93b89fe73fcc7f6822720d93fce112822104523fca9b0c10f26c14ee6111822120554ede24293b589964b8e9718072a337158c11585db2336185c12d8670a76708c4087881ca763017c2eb890923a605fa9d7c6a90e694eb601e84cb27574b8c95453a9809202ba9d3c3790f1a4e962ad8774a747049c98853a18b4e186a9cfc233024e07c28cdc61723354a7e184929ea73b0f940bb539b8f160eaa1ddc12d077607c29ccc6c50b8613129cbc5a70ca6186a9cac1d103214e4e090822b040e07c29c8c1f103ea04bc30d4873866e09b4439522d811601841b6822124594c4e1168264a5571ac498946ed8dce1bb43d34f978d661e9a0d9c2ef2555067e7cb819f036640ca7cbcf9703563f7a955c36725554e3e1bb83aaa71b1f2c3f7538b8cba1a3224ac10d04bd124e24a84930f4d4e2645584c8a70f11140b34861811a0da42138860a70b493c18c538387d2045c910883902ed4e061779220a55709bc955537f80924a12955c42707c64aac18c537d8ebe1fba9bdc71907494de613592af24620afa958c11125614bbe1b392eea6ef158c26f537580ce08e407453738f9219743f95371903622ec2b9536f847606429b6c7690fdd4dae00d923ea6d31d5c39c536787c6488297dc06725f54d9634d86baa6c718340f053618d16098a9afc23d08d14d761bb823d25d9471e11e91c6a6b71aa439d53598b3e481a9abc6890add4d5624084c8a6a71d640745351911e21629a7c11f03314c5611c806726294d364088072a697004c26553458ace4d129a4c3f507da1e9a8e3c385238d4d1e351873aa4fb0f9c92188390589093e93e824ea68b1fb499c534387ce490a99fc8d1105a2044455933ea68309d4159533f80e6001c26448498d02173c127884902f14cf62eb817ea677222c3cc5339870a1de20a2c5b902894cde1ef8468a6534ca423453358912137a977c26f2482217c15f92ef06314cce2e586c909bd4cc63f68678a65f09d415b532da456206403b52aba556218a995c46b08d21f24994c3850fdd4c9e24084caa64b1f243f75323823e0642439c35f10e60c5a990c85311714c7e028810106b2084610880aca63b1fb41c28470a6370f9c910883924854bbe1ef92df884611a2968c1b100dd4b2606c8468a58f123c24687a6a58301bc9199242a57b1f2432e87eea56f041c0e2804b247d4aae4299220a54b068c92152a3857e49fe915881900e549ae0cd80768803064c3e883fa87f30fe43cf8400a4cb49ac265524b902a01ca924c5532545027e044809ea44b0184912492580c2492a3fdc0630ff5248610c9248862b023418a491f81ee15ba48ec5452549245e04792bc921f023c96f48a58aa62292486c36d25a1242e031927e9213152c932490580d64bba481c219258123e610c92aa91ef150c96348f581124b22039c05d00e501be02e806e80eb017403a42bf80c20afa18bc08d062d077e04581de83c3022c0f044cd80c61332265c06309950276044809c89fb023c27e44c980c61322268c06309a1133e03184ce8587018416142c780c20b1a160c06105810b1603082c482ff017c0bf417980be05e20bdc05f02f505f602f817c82ef017c0bb44fb811e13ea18cc08d063113fe04784fe810f019c04348f1922e2422471c91711c5235e48b88d690db248443647ff921e1ffa468c91d256d1fe648e87f8915b24744784897923a22b208ec8970239225644b88949117225c4454871912e21c245ec8d1117923b648188ec91cb240c47248d992062362404c9251011239e49288e691bf249446f488f911e23e2467c88f119d231644788c49177223c45d48cd919a23da426c8cd1099232e47a88ca918723d4461488191ea220244dc91f1135212e48f884a8f3324343cc482f92161e62404c9050f310476417811c802b202400a4803900600523ffc7ff00291fe63fc8014a443018491052438236017c921531981fe012491f525b80d2496a942c06525094c5e3e187d8a3cf02548f351e3812a478a8f2c09523c9476e04a91da8a27025c28940b5812202d2058c0910161468e03491a285b301a416c4515812e1452170c06905c10b7603482dc85b701a416d42df80d20b7a199c09506650cae04a832a865b0254196432f812a0cba8d4c09523510cc604a83308323019c0c8419780ce065a0ccc067033102be04880ae815b024405640b3812202ca0cac0670329064e0338192a337024c8cd41f3812607ca0f8c09303e107de04981f6a32301a48c85315870a4a0291bc22d00ce06fc91b53138d5e00ca437c90310dd4c46033822d0386064226fc06b09bd4c3e1188678a5670bb4959530d8b4e1882985c7570fe94ace07a92b2a613087c983c3e7246922ce44788b2a3af01348eb40878096021a982c5830a65215e2ad8538900b00544028856a60700bc2625301812608dc97652ff824200ca97ec06907061b7c16f52fb845a03a297cc18102614bde13882b2a5eb136c2f752f382120c04978c375075921864308318a35702548d55251a5aa0992414c06124a1032e41480caa5df04442ab80e8a5db044440ec55901d1027e40e809e96d711545b552eb8b1a1a5a043c1c1010d4ba61bc929aa5cf1dfc2b852e5811a49ea971c8a110214b8641f88a2a5bf) (ReplayFast.packedGroup 6 0x1ecca124a17aa161efc3e0806700d617ac07080df00d21c54a86877905de43d4879900b21f2174450b8a250e8a286aa86c7bf0f821ea438d87151342266ca128996aa17038406e87d9262e1efc33b4eef835a3bbaa83cf912a0e06bca84c1a51dbd541e0338f9100ca3b8e77781a11dc53e460db81b103523e42a82c2c7107205fa4b6c895125d24ce4b68932aa0701a403383b907fd2616a81841908222612a81c93f081e24daa80c44305654b0e40b88a725861322a7fd23302f953f61b09224a60f06a498347fb8ff60b02a7dc7a10f4a0a0aa7cc333087e0cb2a7bc26b29eb0dbc16054f38b8205aaa78c56f2497492c45c54ef803e0094015803129db465c2e244a189f6128444e88b0a9d71aa439e54e98dca51e2a73ca6308262932641c3811905539606a80d30fda1deaa71c48b0a2553863e587f08c2f185c90654df888202b2a6ec61303c1536e10f811b02fd5366112811703424e72a6bc5a929ab12643d354d3837e064aa68c6190be1533e1b382c6a99b04ac2ef8198a99710642088c10a9931a34a2391a0a98f158439684990a29138632e868d0b3e13842f454c58b4e1e543c9861d0c36074c27b842b20861c92a61c1d309ee187aa60c2d507f524ce4998949028224fa4b6d4c112c604fc4b654c1827a04ec4da54bf80ce064c01380e8a97b01a416d802901d152ee3ae94b98f8e1fbaa5bc7ad0fad52d62cf94b38fa21e9aa58c69d0d6d52be117943aa82b1a8c9a394150e6952b6285853aa9571f442f454118e861a74a088724a9531d0434f8724a94f12b425e8032a607006c981535b812e02549ad54a58d72528e46b88fea4131f1c90454a185121af2a4fc4f10b81527624287fca937160434b5499a33a1f82a4bc09701223d82866c0850399415604281ce9ec3160429c4f578c6e18ac4f74f479eae3d842138f4690ff236443f4f478122024c7a38f609eeb0cec19b8f749ecf3d9c19c90cca0a7025c04885870a713e8634e86b89ebb025c04986570c3d3d5e04a8fa11eae07fc1008fae9eaf3e8404880951e6607f47ae4f518122025404981d901363d447ab83371ea9259604b80931ea5252e4b29053128205044a55053827a04ec4db4965926a259409f896ea0831a7418984f90e553d46048809501263d44829833920a93d4e2d086209e8f3d4c1f48f8f1fd6080c7a349ad806e01ba4b4c969135a009c06b904103311b5636a87a6a0834c5c4c0862b291a28c27a9c091012641047cf82031ea5410e47688889f43024404a80931eaa410c1018fa0a76f15249db5495812e024c2d386650c45524e04b809526d13d8604880931eb33d847ac54899f9a08047c04f61a9123ecc1008f609eb33d6482354918cba1a424b4c0d7004e0664a469491135a102c3158968a923102c4ea548fa0d6428c0ff8f80a91b025c049930c935b26b4a4652c981ae4b224d6c4450816104c4d6548d804e035c0cc8445262e278c20289c8a91723c44944f599f4a080c7ac548983fa07fc79b548784023d8aa42c37b04f20b6aa41d23302ed52061ba827105f60b6aa3fc18928fb167c2e084e30bdd09fe13f82810f4d51ee046835f105551e613882ff05b502c60588447015d4b6e2a4848509a24b6c27f5477822216523fcc06104d61fe2a3ac54d090a1b3426854738d9a133aa38c11b104d51bea0f8518a8db023c2a588d0a8d70ba41358290a8d306ac0be51678cfe193a856d1670cfe1a248565167a2ce1a0c8555467846a10e40f854658f661f82a31c10d28c308bc074545f821a517611880e8a8b70dcc1a3945984e60caaa1ec22f2879515e0179431232e059aa2ac107009a48fa491c9231221514e2698032a88f019ca2353e58b4e4f92a28c69d0d75513e290851d1e7151363c1944b901a24629d5d3ab099151267a081ab1e51511e03585eaa88b15943f75443821e040479f52e38a864b8c2675441911e21a2a1fc6f105c150f61bb8468a5274a4c04e4145808a0512a1dc09506fa03a2a1cc73723a950de08b811b1e55209e02f8826a86b016401954338cba11aaa18c6ab285f1f3c3d3542d81aa034c3f68776a8570d7c1368337062d50a611981270331495610c925502f90ebe11a843906fa11a21d3c3af01a60e9aa13c3130e86441aa12c74523bd40261f29008a8471a6c35c54218da6237c46952758d3649d28fbc45523ed507e2d3861c82df04840f8416982de006c0b4541d8e861f82a0dc4b30b9150662d09206a82f16842e0541586fe476aa09c79d0fb1504635b940f91ae23aa058c105016150362d085c2a817142c9cb54098966171aa03c5a10b8d501615283dca8071f442f9540187724fb29ffc7d107f94ff625c93fb8b3e17129fcc4b90b914fde04281d0a7eb167c2e153f387720f729f8c58123c11a3e12c868ea7df12fc36353ed8fa206241fe53eb8d461cd2216c45308594fa6285861aa7cf1f440c485eca7cb07a430e53e38f561f5a9f0c49d0d6d4f7e0af85c6a7bb1a9c3528032a7b7168430d53d98f3a186a8dcc39923714f5e1298692a7ab1d843af80e904a6164c34953d38ec203a2129c25b04a603a29e8c3850ee94f3e24e8532a79b1e7411a87f289c313842e053cb86461cda9e4c3b5085d245648a88eaa78f1a7439553c58ac21dd29e1c061115249b4915927300160b029e0c091020203a29dfc01b055d))) (q (ReplayFast.packedGroup 6 0x23a447e8780ac2b1ecc3a287de9cc3508c3c182e50da5396672c8e60ac2704441d6561188ba0ff272cc7451cb1583e2078405184d583620784051855582e1b68f749d571d0c3a48eaaac131d0c3a48e5aac0f050409f8a64ac0b47143d356038b561e9ab00c11f07fd57fe603841b1a8957f62d5818d280557ee2028d82abf310146c855f781fa4b12afac40f082631faaf9c41b181157c67f18d58abdf560c0e755ed880a2782af5c7411cbd57a62298428a6771a7c99d4dd788a6375aaf3c8f111d61caaaf2c4531bcd578e9f187d70f5e34baaf0c1710bb1577e2c0868cabbb4dd40e555dba33a5722aecc7432425575e2c0853cabab104c2028daaaba723b449587e085570aac36355d188263b1aae7c413148957361d988f111d5572e20d8c0eab931d14a3255c78456097aae2c22b01d1570e2098e4cab8312d4363525580be4952856c5fb2159245648a94b6ab7f2d9cadec40b16a556ee13c837b066556e627386f50e3956de3df87f2ab6b102c67555b399da102c6ae4ad98bf62b62ad8c5852b5f12dc29e55ad88262ec2ad5d28f0fc156a6553840b1521458e187871ca15b1d1431f919e9f730dfc3bb4fb59f6a19fc34490ad0b723ee27dacfb522c61a0485455a7881626aaad2c40b19e1547611582629fc7106c6064fb58b723f8c3408fb4a9e303dca78539980b24e629cac23b2729212610e884890c30884430530985de4c22403c54f100d4c1e3d9951ca58703dc9614f7585de4c1a7b3cf751ecd568e2d393e6a2cf15148b352e381ee4b8a9d8c227276111661b48458a70708949c152b386c24aca989c10d2625537611194dca9971074a65546b807651aaa39c55128e5518e1bb9462a53f044494f539d844a4e7218ac3690629247607d891c922f153448b490f8a92243a452c2291149242e1b5890a9213018c484555d80b25572aa7c5412a9d552611b9548aa7708dca9d54d3845a534a270c7c909c1320e11c8c82a87f0e0ca1f531d847a4c72058c10501614d86118936091eb03b447a4617846e185aa9fc6d92a7d54e61be9538a3cf1cbc8f351a986f646a2ad0c6cd0ff5567e0f4861eab3b1c64158559b8ace56661bf80e8ab2f07a4aac559587820feaac9c7af0fad56461449422ab1f0dd416f485d91aa2172ac6c02d00360ad2038c071000200349d5552d86ea040ca96421182020842ac5c27105b924de17781a9126d5626209893e942f285c161557d81ea1fea968c481007a0bbc1f3957d1022228492084cb01920b12918c3e703520bbc08b803925a205dc06280b9058a48c403752d180720bbc41d91d12456205c16280bb25a1561e91992a8ab0b1e941ff492d85f624b2ac1c197269e0742ac0c105016555fe2b0837f0e621dd23fdca170ff555f60d48074aaf709ac17382beaaf3159c11e87ed0ce9533e13794ceaaef1994a0f557580aa05b2ab9c41d08262a4aab8c49f28a152262098b68a90f522483542038406521c826556f9f223bd40d08eecaadb1ee43d787b51d9955ae56d862b14a955a60da8ede860f0c1c08483aca52700dc949520b8bb6482aab3c6bd2acb528c3c14617825e185aab1c6890ae5558606480c7057e20e40be53a984d60db415f40ff81fe4ea2aafc04b023e07040b3555d86120d1c362955b84e60acaaacc5a10c39555e11b816eaaab03c42a3809eaaa71e9c96395518d5a00ca8cfc7ab233e1f7aaa7c4830a3a13ea8f1c27923c555361b683e312494a4e076929300dd552e0db80f300dd4e36237938d08d155262af86190ce9551e35785090e695516086825f088e0e92aa1c09700ce0fdc1f792050f4e126401954f3803e122ca6b83b929e5550611c84708ee709c417047718ee2039c3b954218d36508c3a29420aa7f1e6c3d08303240a0dd416d523ba4760782a9ec0530159284677681a91f3527fe2fc85fd0bfe3932403c08b00c61734111880726a927e650889ff0bf627e2508c6010bee2842a7ac6cd29e94abe13592aeaa7718640f955398862476aa9bc21901f2209aa3dd29110ce51eaa9ac3df075d54ce2d887a68407080c0fe8f5aaa63089ca97c5d702f154b61ab83a4aa571f44201420981ba0084104843303e154a63d085c6aa4f0fa447c55258c92548e467883caa43114ca13551f8626464aa8ec7450da1546e3a2845528c9546622081f2aa2f09bc9124cd186ce33429bcc2e926f151fe3e8947ea9fb004426852af85ca53f2127c24f255d5456453926d23a249cc0048178aa271e843cd85eeaa231a84363550f8d361adaa86c36d25a5542e01b921eaa0f00342685471906605da9dac50b0e6943b622988be9e4f087ca384f0d851a1af24c7c0dd019e066c132898e942f004c00293b4931f019c0329506931b1c6ca858f0d142e01a40328f2721ea0bbc2b4806b00ca264c27a8715133615ac4c684b30c5a263a786ca170ad201ac03380651e1a1c6c4c9950b0bd626442fa898f09ea1c54259899b0ad6263278bc7c52a053c3617180df019e01a4032950b1e2e3c3417b90ec9e2f0b8c06f80cf00ca0bbc1758f170e2a0eb2876c715075a43b29d6c481275943e61c889dea1e70b941748f1490eb21d41ca500b80d6019c791c59f0bdd3bde035806700ca3c9c77b85d11e45285e035806900ce0194a8585eb142e3c9c77b8f0d1e460f9c2e891fd13a1285e50b87d89437) (q (ReplayFast.packedGroup 6 0x385670a86291d1d565e8d387d690fb0b5437a443390fa235c1e996cb0d75009621985a10c3a565cb669207004a5b1ab66c4132d995b3e3e687a6ad9b10cc2d0861d2b2e481c01295faa5ff013c29e4025acce14540188025003e4bfab65c49d0266171ab64cd450c622d9ab63d6c7173e18bc5e856c78c6e18c470e56c5ad2a2f82b61d6c30c5e18c45cb56c39c2a18dc5e4565f8f9e554a70fd65f1c3e18dc5e9565f8c5e18c45d055fbabf6340431b8b5cabf718bc3188b54a6f7340c31b8b5ea3ff168402c80550b8d10ceb2f937b1a3210ccb61843f23fe146424b84992bf55b0eb2f937b1cc64decb2f84131a3157eeb5f95faad831d24b4a922728c94dee38a937aad7f0f043e287a6ad7b35ec3128d7cac670a1c623537bac664decb2f96712cd55aeeb5d86250c562e9ab5dce3d0c622e929bdc4332d764decb2f96332d7a3904349862b176209642088ae6ad7b104cb1956bbacbe58cc21984f7082639047358e4d0c7a5ae437f8e5cad0f0f0421d5633886658cc9bd868cac67597c68e96872ce258cab43d65f1a2610cc6888d1f0c7a13dcb4396b9ad2a489cb5a56b78b365a962cc8e70977b18d45de55f58c4e18cc67f55f1abea57c25dec6270c5a2ef2b2fc7150866597c5a6d37b087e2d329bdc5552d492d36349937b0a322d349dc4aa9883a2aa2b5ac7490f661f7ab45c2d12d15597e21996b10c4e18b4b2f56b3881e3192b58c6270c5a34c2b57c41b1809382631386330c5a3822b55c41b18255a962c38516ad1f0404056537b81aa039c9bd9674ab8704f45544b4d803e08423cbc58d0d29118e1e987970d7110d631f87de88671c2c5a695c3086a59c421f95fb08661cfcb38840509ee3264b478d7e83db07b4231861d2d331e743f9568f8d3a0a34392940f1f41570e21a8b4d08661cfca5d843f09ee322c68c8d170d3e1c9447588d72b861c2c68a55c3ace2337ca5d8d172b22300420587171a3910d63858434ab5b18b45ba50d788262dfa21ac435169a1104b38843f0c6a56b486b8b62ab5b10cc39f84412ce213dcad695c30d3a1c9447588d72d3210145a155c3880a2ddaad6c62d172a2d72219c7f50fde1e74219861c969b2d34ae1968f08822d5c38495acad1f570c5a6843f09ee5a3cb55844117662d245d68ba9051a1a7437e86b92d4a2eaab55cb4d2b865a3c20984411761570e3858435172a2d3421f84f72d56570cb5686311c92391465b828d0d3a1bf435c96a51c8d570e5a696ad0c62570ab56c6311a255aae68f84130e2a39aa5a6c70b16995aa61e096a78f9e0ffab51c5a729552d3621a8b9516995896071825e969b589431a8b4d08821c545f24b4dac4a18d421f96a3088213dcad88b4d051a18b45e88bd30d3a1bf435c8bcb2d4b234c4739694969b18b45a656a3888218b45e4569f822e54dab4cc28d1f4158962098635086a2e5422095b18c5a2d7286dc5870d252e562c3868c81430284ad84435886a59c42208b9521b62dbc2028b56ab9b1efc3f750db886a2e5486d96710c6e10146b74dfb8c6e37ea86dcb95200718dc67d4b95886a18d48018b94a1af10145bd5003ace21104319840516d932ae3198b96972b11045c9c63316a910d621f8b95087e11045c98cab16922d5c5d4828d176659b42098bb123fe1454018801f092e126415b96250c3a2e8c21984350f4e1f148018b6e995710fc5ca843f172618dc7028cfb195659b46fd828d0826380c8ff85150062007c24b8499056e589430e8df5086610d43d387c51ade400ea1484552006436c2eb90d697271104319863516aa2e5422086350c662e845cd966d09ee2e5c34e8413173e47fc28a84970932589430e8b93086a16643da87a70f8a1f045b695cd2d3d2e565ca96990a295a8602880b4ad3f2e84b4a8b98a9ab125ca6a51ff81aa47fab4ec1d30c395a6e2fb86011ce92e56018801f17295a6607380d52cea1c341d256978816321ab4ac69f0e921c92b49c11107495a4611f8692ad1f11045ab568d8ac203a2b45c7cf2b2947fe07391ff2ce92e5624c848b0d8e1c341574b91972a5a2c5c8862f174d5a2e31886371bf12e56319862d0c6a2e52b44cbb10c6e380ab34d6892cd23472b44c4132c655a1e37f8d16ad0b21fc1e955bfab7e5a0e2099664ad0310146d456678aaa1a32affd5ff0826599ab3fd65b16cd59f624c86b2ab6b104cada567b880a35dab3cc40f188159de20d8bfeaceb15542b08790ace7155428a567188be1f2c3f9566f8b1a1a32b36c4910aba1452b35c4050826361ab34c4051b0d599e2078c70accb10145bf5663880a3672b30cc11080e33bab2fc4131d2959762fb8bb6acb7103c59f5659870a1e42b2bc52d0aaa17042d185a10a3159563e487a6aca7092485e56518a32155429e564f88222c5ab26c0e508e14bfe04b85c10b86122c97f564b89824f7ab24d3930d21591e2078c80ac8b106c6005643881e3212b20c01f056958fe20a8c66ac7b1044591563b88222c7ab1cc5a9006558de0c485eaac6b1edc22a87e0ac67102c66f56318816338ab17c25101d158b624c8518ac47117cb11562b84b258a620e8aa2ac4f1a342b48780ac4b1f0c2f456238f961fdab10c2e70da558762b0837f2c39587e3e386f4ac3b0ccc0188518ac3716ac01941f38466049c0f95619881633925e0c6251781245648a94a8ac2f) (ReplayFast.packedGroup 6 0x30aac08d44b0c415a962cd96a51c81603e0f1861cb01b59d428b569f811e1534b4f580b8f9e5fbc3d3580991ce1c9a61acc2b089a30d260ac455182959162099644b00f447c86c8337220960162298dd0b0070ffcc00c12b0f4d5ffebf783faaffb3b441898df2aff71f44b0157f988262fb2bfbc73b0eb60caabfac3bd077e00cabf7c3c32fdd5f1603480df2f895fce11d81ceafe3034c06a877aafdf0f1401957ed87060b6ab66c4132d9928ee1ff8a3b07f55fae31f8e70a50718e430d4a3b86fa4a0a512ca3b146618ec51256ab941217d45125643ad56104cb2157e98fa216ac1e287a6afcf465c019814f0b855f960c483f8afc752ac3e8963d8f4a0fea554d63d08262aa2bf0cddd23263672be9d6352fa61f82befc47508ee4262bdbc44d15955d7ebaf8afb0c862bb2b93cb050c762be2890d12108ea11ec8525121a24211dc84d407180c601c2a65d7b729965c9abeed4cb083629a2bedd7db080e102453e57db957a106461457d9883a102c20d8a6aafaf313c2078d1cafab1154be9c4531ad95f462298429251e1f925fed75b17fa102453457cf824604943d357a38f565e8abe6c0d501ca0992be5c3c507f558be12b962ead575aac6af560dac1a304abe4c26f10c15f1e22995c8af8b019c06e846f07f15f0e2d7861c9d0f1eb47435661a7725982b80c40719d95986b809660ae5b35741c88c10a773104cb964af38b5a1452571cae30bee18145794e358bfe2b92280c539277214048e54cb3996617dc3028a86996732cc2ff8a8495c738d42ff8ae28a6b506429a4cc3997a330c2fc8a8caf8322ec2b8536f8bde4dbc2f457bf89ea1c6495b45358966160490385c90b461a5c346820f239614d2bdec2cb29f556a63ea841d2b515eee581862915a95ee63d98e84af6f532c55357b581a6034423857b399a60a346aa563dac7a357abd8c28d05162feabd7c68d0d2e198412957ad8d3a1c92bd5c4131a3551363a1944d27c54f9632993e4af53104468e576185125d82bd3c9290fc55e963da88c10fbd0d16bab8344af471ed43db8d90af43035433c579faf3e189c3148e02af3f39043198e12af3b48bca1153d5a7aa1fbabcdc2592935166e2cd859d1c715e662c4857701d139d658385ff1ce95e562fd9794af2f104c6a857958c0e2bbabc9c5fb1c615e463138d92ad0b0a34b4294509c3318a470c578f88222c3abc6c7cd0f4e55463559550a60b12cc982578b8bee39f2bc4d6df00655e1e20e8afaaf0b17fc5885783895e171a460c8c10bb15c5e2fd860119655c16b829716af035d3cb7056e3adc634e2bbfc7af0f62362abbec297054600caa4cc40b29315dee2058c1caef3102c60c55a588265692bbbc41d16095dd62098d1e91e30ecc3db88f0aee7357c2028dbcaee31f44901576f8b5250c2bb6c4131a795dae205841319cd5da62098d14ad035a046a2569788265a5ab18c4132c6159eeb3d8d0aacc7598c69c547b86be51eabb3c7d7234e3e82bb2c6050bee2bb2a4cc41d156123eea4c88faaec7032c4658648aec30e44ab28fa0ae5f241c1e78fa09d573aacb978eb492db25b423e575f8c7a18fc575575d88222c12ae9d5d32eb15d6e2088405081e29aabacc69d0e4d202e3a4880a86870a341a18fa12eaf21c446e57558c5a189468857538d3e1eec3a09751857a1b4aba7c4b32dd15d3633584d70bd55d2e2af8670ae931584a6a8518a59b15d49664f53806216c20f4c1e91ea55d1e24984de8ceb17b42f785630ce95d1606a86769127203444957438b5246baba0c41b182d5cfe2048c1eae7b1f1c3f8573b8b525952b9cc4f7241d107e20f8b04ae6f0e343c157358b521e9a9e7c4f7279d5cce31f9614ae6310146cf572f8e823abab7cc4b50a6554ae317862d19f5512e2af85149c7b5be4a2594b69c1315ac8ca4df79c1237da6fcc1892a5537de6fc862f0c4a37da6fccdf90c5238f2a17c6a1285d5cb6205841b17f95cae91b91b0ae5318b43138e94ae4f103c53e55a9ae0a56a2b92c5592e47140c29957218abe19da192c06500ce073a011c02305060c94074571f8c4a3902b8ec58b0a715c6e033806503995c6634f87410e4d5c5e553840919dd5c56b8a8d3b0c7634bab8ac63f0c7a3482b89c41d15395c46b888a9d0bfe348ab88c6070bf62a62b87c62f0c4a33fab86ca8d0bfa330ab85c59f2ca95c2606a8670a2ab5c248aa868921495c26340867f21415c1e85191530d0645621e4c3c7079200cab82c413080a104455e570388265c06202840f18515946b28853aadff122c28a56fd8b3e1702930c05f24c150963d59424adf7165c2e056f98e8a1e02b7bc4132d015bd631f85fb233d5bce16583faade30e3c3c156ef8f8e554ab76c6310c5e2e6ab75c04f0159383e31786251c1d325621f8c94978318c45e056e982ae1722b73ce190c6e2f32b65c62f0c4a382a012c71500492d36146828b17ed00960128b4d2d955b9634f8eb8adc7104458156e1adc218a43128e1cadc33a543178e12ad971104b6556df8f9e5b7635687a6ad975b2c01296d6adb7013c08180acadb3190c31e8e7aadaf5b5474a862b17a15b56312863117895b4e74c86251d4d5b4668086291a612a8620e8aa090fb1e843ce887cad9b106c60156cb8882104c0128b4d16b95936073964c96bb5b2c5ae862b1a615b2e312863116b5)))) (q (q (ReplayFast.packedGroup 6 0x592512c413144127e6033806504ce073a4b8c5a10c7e25c48f987c38822626a192c9510f3a2894192898d0f7e1f0c4fc934d23e6626c2fe841113714d3619287c30f7e26344a887c5269a2894b55863f315527e619287bf01be03743e284710f86263431e8a2512a21a04033806504ce27e40e4940d31365aac49985fd314e3eca4fcc26700ce01940108017039e0592192c951144a569c2fd83251293104c4dc432593f2099c4a88a252b4e181c3008021002e0c940b293f5129127e651295a70f3a57b44a886070bf627e48f9894cabdb254451295a70c0e18043e8840b139e47d44a155a7938e2544512806700ca57b413395a7144217f40e7895cabdb28943ce95ed148b2544c4b85fd23e62572512ca25148a26344e398a9307962b63168a04b07b289452298ad01c2172c06e8677131a25443ce80cf0c5a2814318897f23e62574132983cb15b2894522898d2bd929165128951148a57b43df87c50f864d34c55c405137157b64e38a212b4f1f44af64a45944a25442e595a7138e2914c54c7cb2bd9569e4a8863f0f7e1f144e5840513c9289620998a912a2569c3e887cb144a26e2c54c06900ce104c20589ab0f960fe44e5844b1245629e22a89d0b14b15441358f26b1470ed421558a18e3e1dd2c4fc1a9127d6276366919e944b18fc4e5463d92a2289431f863d1419626e4b0863f1299401e035806900ce40b480386cd20492916522863f14414d364e8863f13c9469e0b681cc946f01a403389d78f461e6c1ff4809876a20224dec0df01ba01a403383b9087a0fe41ff87cb08dd1fe601d87f92699264ea1191a7296d25464c98a37137a10744a849bd80ce01940e781cd137a055413349bd932628dc20989bc9327275c38d89929e2f175c6d94e618d36249c494892b11aa238c4068e6093af106c2078407146e26f478b89d6b13312e4a0b58978b9627e450285f5146d62561bf989384fe53e2c46c6f12fd95aeea8082b4900b09ac40293a8a8431ecca1052c38a864b0a22cc22108b14ace1f392b2815702ac29d4bbd977a5aeab0ec7312c39534e08f94d2a8af00c4a2b54f3892e53ca924c3712491493602f924ca7370de49cd424f81e6093aa8ac05f2a29560e1f193a8a75716e42524f278d9a4994a7a4db383464b0c8e889030022000c9d54ab981163c9a4eec7bf0fde0e14adb439b873646fcc4649db89b61dd23f5c7c70ede1fc21cdd1bf1b6a104c20d89db19d630943f5855b15720e6c4ee858d010a36cc0e787c70f92560c07187749b6702142c781cf03a24c540a493730fe6198c0cc49dba57a2ae41cd841b184a0214af781cf0cc608e43fa47eb8d2e0e6e4ee89db07361fac3f787f31b1f08bc1c2868d193f043c94047eb8fd636d432b841d157209645bd862b1b311fae3ec839b93ba276c3df8db50fd6327c6d9841d08362ae4612825904aa09749e987f50cc203a41cd8c9f1b664d843f38790993f1e743d487c90f7e36d46c78919101a1fac20e8413157233ac12c8b7b193e11d43c1862b0e7e366432b87f4993f1e743d487c90f7e36d46c7891b112a08fcc478443193d1fae3df8db50f921ea43ce823f08961facb378db31b1e246c44a988f193e104c2218ceab12316343c84d8f883a1f5c55c8d8f0826170c0ae8ceab11f0e3c23e53d38ebe4f4ac46c41d1b69622e1bc945eb113195c3494d8f9b0617dc6c75887810a06240e6492392464f8ac42c0d301aa1ddac41c73723521bd2c40c091012e14eac3fc093012e1882c3ec18d07fd61eebf797fab0f31f44b8249cd88262732c3bc18107fd61d60c493e70f4a4ffac39c79d0f3e04c2c38c84124a6536ab87c95f082227224a0c41d08262502b68d70f2da161be8658620afbf5f7c88f847b21455bde313863313dd5866b7b9618ae0b56a4b82586d8fa217bac35c7a30f360ff2c34c2cb0505619e167846eb0cb0fec0c2846eaf731eacbdc58638dde1e9a555c4531555618611e846eb0bf49740e357eb878a4832b6cd6d92fd63a52beec3c12ee15cd63e897349d0f55b474354cba996104cbee585d82ae096434882130c2e170ab3cd6791a15616eb598d38b0b30abcc2bc2712ee161561dc9430885b0c4c21658538eb661043c8585186260cfac27c653283d6136688862919f55c36b868cc8b01b145cc1b980caceb60dcb3a584b82ae50326dfcdbf1bb618a46e04dbf8c4a18bc6df582f8eaa1cdab01c7cd2c05431e2038ca09edf3dbc726862f1c053dbe31686331c393d9e7b390fb1ede0cf486350cb812e60ba7b9c62d18a13dae7b590ff1ef60cec8694f6b9ed60cdc19e8f729ed73dac19c90cab093114c2155847afde52cac22c0cd01b20e92be1c1e72f85610e1b9832ea967169ca59583781ce60dac20c37306f21cdac1fc373065560f612690bcb07708cc0c9529581c64a52c1cd21506ee0e92c1bc0d5074960d61398330942328440d881a11de960ce1198127032160c611a920ca77f00b49df582f891600cac16c721062d60ae24b8512b0530ffc1fd823903255d0ec0d97fb2e855e8606897a0b04f31ec2078d54af7355b4bdc582583125dc49ff982387020b6ac10c1712f495c86b908620b03f0e143bd57fdaffa3362c0ecdf3089a36f2c0dc3b9296560662838532b02f109c5365815883629fe20e8a7ea61306a4984440188020fe2c09c41b0816) (q (ReplayFast.packedGroup 6 0x1aa43e383b90f4e1d8c9d787f10fde119cc7b861515f619c4a5a862715b90d0e1fd83ff0472600ca5a819282c364040b08443151108161dc91f882c3254424e98fd160e1a74c7d8b0d0f8e254c562831302c2148c3ca87b10f5e2acc576834311a621ac44886b905120a3453b8a9d05a20ee422283fb14b6112c1c7988f040a0d021a1d27911ce10ba0b0c49d0e3e16d456e94170b82172457d98ff0b4618ac5688a5b2ca2058404c83431539148e24e98fd160e1a74c7d8b0d0fae244c48c88e9101a1cac27b852315a214cc2b4919492a7110452d862b0c6a2beca0b8adc885f0c4c217872b03a61844abb8afa92a363f458394b111b2246446988e724f21a743e39903158a0c4c39584f7321e296c4a98add217a2544a0b85c915f6058430893c9153942f63d283b10b8604cc0b096851539254e3138afb217a2bb4c83959292a3254c4a8991131fe12cc5685911a58e1e9c2e186ad00ae5f9ac87c1fb0c5618d457d8add321b16842e1990b8c426426aab861ab207254c4a8844114b618dc315863515a22bec56e85a1282e170c25784c10792640cb775907aeca64163818b0eb2070544c80c413153902d602780b4b1f763ec3808a76b1f71bf4c7d58ff8c5218cc57d85a115b963f637d86f714ee63ee20d8b0eb1f312fc2e0587bb0f600cac45c567311519b63e4866d0fe563de2b3855f275d63d62d3982ab1e7017407a835f019563c62cf87d1031217ba460c7b511821f8ac77c5990f6a4a2c31f85f51181092e213854d0e4221841258ac6b1db167c9f358eba7ea63a602b85c0b1cf115c1db8428b05f1aa4c1758e58242049430e58e38b0e14ca3aac755275d636e1f198dab1c302541bf8c9eb1bf298c2058a4eb1bb48c459145f99d0a2c6c2fc8e5cb1b70db4162563d8f3a58f2ad0c5512b4163660768072b1af1dc43ba85670fe563561bf8332b1a71a3408786909baf375c74558d19e823eb40ff8fb6b19f3ce47988f3b0aa209ac2408f26b19b28f44d4828d1391632e074802905b162e601d98b8b19300ec95458c7834a06dc0dd8ef49de33bc40dc81a320393bc677881a71e29631608d8178b18709fc19558c1846a10e49c858bf8abe538ac5ec6df05b562ee13f91e49fdb086c7f658b985e601bac5bc12b03315bfe2aa96feb16b0edc21558b3846e07c2c58c23b032d54260d7823f1f225422c57c08d01163d527c2c5470aa23e121e5c031005e0f2c96357078ba2456a8aad1552e0d62b61aa834b050562ae988801b250962a613c837b05b1629e08f92190321627e08492f0b077049cc1d589d8aba124426f589ba786132cc4bc00d00264892c2bd85717a609145885857849a0924532583d8aa61d4ab55c50b0c41599e32b861caca7047c0ca56178caa599c30d560d8816104c66e55ed8f9a136c37a55cf8312073aad3c5410ae155f631c966eaa770ee4c2b9824a91705742e253cb8f421874310849928954e86a4587e2a703157c2894cc38f4a1e7c2f64cb399662a243008a849967181c3028cb68f0b32cc661451f924e24ac474880d2952147c3c2534d8e8a5594a11533da32e1702973c7590e6d4ad6472892aa4af144430d5231ab9249dca115175ac2e1c9287ac059219542f633293a0a1370d84abe4fb9ac1a103c2038cf09f3b08ac049810f24ad3bde11581f0948b03f497348038906011c4014a2580ba4ad2510c2af087a4792504c27105b127e61f393809397153c9aa49b98a8626d62e89354903b042c032823d1039263e0838696931b02541bd80e892e3152424284c885030cbc19582810e692586093953a929b089c99e452f8e623ee2057c1050aaa14bc057801f0a250c9684d90930bae3fd2133c6a30e6d083e4c68961041e25c44a6832500d2019c202826713c12636209896084cf0ffc3d28266930b1d5c39b4971841e25844a884133159083e8df820e92c325844d5820f081646fc4e34961864a01a403383ff0f4a25344b0826713692586316895084cf019c03281cf23e6099a4a6c985129a24fc20e871b138d253620884130e3625724a4c0f500e51f0e40b92a88c7b1aa49e5420f81c2037433b895100ce019410781cd0c7a1f0c4a4895d313626324a4c5fd14211f0e0338065039a263c4a6463d80ce01940e6863d129a181c508463d80ce01940e6806b00d217ec508896131363bdc8ba90f520763e74c4e9230841f18f410789cb0f862634ae747c392a21f0c06e80cf00ce0194522463d841e25443168a08841f038406e867712a2008400b894902da05ac31e863f1dee2634c4b8067207601a487a819b00ca073c17783e7040e083c83f8f8b01da00dc960463d8042005c4a4816b02da038406e8677064a26e431e806900ce01940e782070c3a1e941ff840513a118f631e898d144925264b8863d131a25244b8863d131a038406e867712a2033c03380651dee27e4510895d148b055c9a64a218bfa06a481d49f988263bdc4c6895100ce271c2fd903b13f2258c0ab989e93f325440fd90bc92e3254407080dd0cee168430e8971131a288477b89f9138e17ec5228963217b099cb294a4580ce40ec8f98207217a24fa4fccef7131a168430e8067082627e44bf8a4523e6081c81d895d217b068c85e49f98042005c4fc534d84c6073a510c98d12932524510497192a2008400b863f137225c44fcc1fb13f2) (ReplayFast.packedGroup 6 0x52fc00d8f2b07be0de41c2837f070613cc91f8f351e6e3ccc7988f3f05c603f4137922cb2ff159c7a199718b9a3d02cb5c0f700e54b161b18f3690e765accb88ed48c83154447b9267099e4b1479e864110e63d0aa20c36b062e51043a7597d8abe10bacbdc18507f9139624284831e76139479c5517811a545acbcc2ed1daa65deb7f996f89e63cfab7fc2eb0efe03f42a896ff117265bab7fc6cd0aa249b442984cb002653d2a9cc0fd06de0bb4ad0452d8a5a5bfa957c5490a863cf479f8097103948961b09225255e09bc79795391e6565b69598f28a99b01dc76a52d38332533409486ec92c33ca4a2492d291e7146c10a88f31e6e08841128f2b1e5218644b09385824e110490648f38abe02e406282150fda4d14c0f846f0efa1c7c39884230ae23ccc9c288b690e7150ccb688f3115a49b445a84cb148a11fc00984810a3621cc79c596d86ca1dfc07e85430e9e1d4438f87db32da132c93688b90ae619ecaa48f2b0442087c79b8f2907020fc4aa0596d842a11fc8e586191e56088410f8f371e520e041f88470a6a31f6c33b48738abe025c1b2877f0a8662fca2586190c2a1c7c79593990442085c10f8f2f1e6e3cb479488731e621b34172874f26a20b02439c067042a1dfc07e838107e203a40838ed505ee65c443998a91e654b1600683650efe03f42a18063105a4b1445d996cb2eb11e479b59739e6a65c61b280fd05c65684798877f0a860bfc797803b00e6206c45d996f948a65b63178572b2d70b8c182830b1e626294797596988f63cb2932c8b501f63d04ab1877d060d3e162788f3909d613cc79d8f850d9a120493284071215659e36684810aa21342cb2c431088e4792cb1c54701ee0bdc3bf937100ed1b6e8e3868c8dab1b6c36a596181d24f4c9be85590f21421e344867f210d657e52a8a5b0c02298a589c41d1625652eca58411083a342aae8d5d11aa1657630286071c89656e622915532b331442298c2c9bdb37b42268db0b03b36b42268de89acf11542298d669ad311542298d68af6f176c2f09204a0035edc5554ff99ff219fc7fe4aab95562afa777ceef1dfa06a47fd4eef837a3bba7a6d7d530393d267a4833b066e3d327a4cf4906724002cabd5c315d1655666193feb2a7179c3d35951afde4ffaca7c18f329b1f442f6594b95aa104c54a4fddb2923f742928f3eb29314a428e8f3ca49703dc92595a6b28f068c0be480f8aca6234378803109bd176640785d8b28b08642e8817caac7150cab154eb811a53aaca1c66126f9650641a924f062964fe027816cb27b1474ad38721327722dc45784fcb2730f7c485593780ae05b2ad3c51d2b4d64d68e8881700e94aee07b857325764aa2c99c3fd046a04c2c98c553124164be4139515325b004426458d184aa1a52b03c2550d21570eb0395c316d1093612698d0b25318b43188b2e849b09341228b34b1a329dc1248a48b013142c39c5509825a07c27c8cd89089a374a771cf912a123b8ab67c6350c6e37f250ac59f2d9d26ce20989b2936f104c4db4a018032469a4fdc25925d525ce4b989b69347104c4d149bf882626fa4ddc9bb0bee180450a49bb93f617ec50049878826261a4bbc0d7019a098a4b9c5f7137525be4b2896f012617dc3008973309e25da7b8c41d12793d5620e894e93d30c4c04b8091012a024c04d8f711eaa13e40ec89e88407080cc684a2b897e62024f8c4b92df927be51589f10c4a27ba515c6290c5e28aab7bc4b3310127f63ea94ca93db5bdc4fe862913d905ae4af8a3912ca281c30180d7019a009c00c8265049a60240b3844502d56026048809304263edc09e8980adbb1e8439d54eb86d24932a4ec6330c525b727d8c097012a53aa7afd8510626602443547fd9f623d7c100904483af1524a4e41d583aa075c3fe4edb896a620276cd929133d3b5e76c992d1dae0cdc76d592d86720cec781592b812202547b356ddadba281ac94c40f1391649e04a809308be5a1a970c097012a1cea787d26d09953c0648492e129b93b6676c8f01067a3c3ab6ec965146154a625f952927dd37263e396dc970f37245c3862d1705372631886351b91649601785ad31671884c59861aab2f565ca5851df976218b45e84dc78c6218b45d44b85970a18ac3138b82970b2e1431a8dc69bb7477c6ed86311709477e3158625170d3a4e5e386311d2d19f633e868523bd140e28186550c3538663178637170d383e7078e191d25648e04a8097268d0aae26182aab2431a9c14d93ee97832f045e6862b1d254c963329324b23f0d2c427591d8e32532ac8dd4230da60a1415d830eb233194c3464a9f883a104c54f59178a0a1cd2c8ad23302f5644e11793fe998b045c0bd42c384d60ba41614b4d980e34f41448c90850f2d34662828718d148be91786b6b22314c49dd590f85c20c3ac83c0f7254d641612a865f0d21640e20989bab2030c340e658ff8cd64df2c7ec5932b2563ee723860715c15d7e300860516115d5e5d8813f16cd5d46300860516192bbe3028aeeae4f103c6a756858b1e564e12e8696a3f35d7cb938b10a317507493b8fa0a17b1aa439b4aed8f765d4254ec6a912a71d8c39b495186263e84bab918a91230e0421e84688f2b0a247d0416182c2641224bc467032510be24b86150a3105860b08b0b08262a74205842f1565148ebe78032885f))) (q (ReplayFast.packedGroup 6 0x3cec7a197b73139669e10c83671ee94b7e0cd81a303223ca2948c35f066e4b7c94859a586060c14cb98ed4b197172c2eb98caabfb089c111821d1e523cac79693a328da3b52a72c381005a04b4a7287a72ff61f3417054e5822a00b40b880930b960e0403486e905b60b8417183df334a05ec41e91d11156205ccd38f3b2bfa471ca72872d12e23cf2cd3c2350126159407484eb01d65332cd2cf29334706b47a059a1914220ccccf83df07e23ca40d4817cb33f468c8c88f3b333b1b24267599b87be0fc4a6d8f28b333178c7a151b78a8a46daccbc6210cf166567ba8f30b3271c7c1995991812e3cf42798f3f331f13ac0f98f3a942f285c364878b0ef16636032810901d1662623b8f36a5873d0c0c492c300da0742961c19b2886095c12e8f410cfe17345db92c31186182631a8608b29302341b49272a65b0614033819b07be14fca1a8ed53312652479d85490aa24cb479e8f451e62025c1c180e8b2930624ca4998b89ce3cfabffc4e71e754b761b083671e6a4b747995435838650d479f98cf1e6e13a479d855124a20e147a254358312019c2a185410a8e3cec79e8f45012e1244c4e94350f9e1bc403d97feb3130624cc4808103a16626a2199498a8615042a38f3b1e7a3d1436e989ca65b02f4064853f0a92154479e8f45012e03a41bf83791e663cd413782ed265a0afac67c4771e5950d604b85450a8e3d0c7a28081238d4e169639434a6af01a4c5c806f1e5e00d4138803d00664b1c79c474b837a3d020f9c0fb090a018c2a0808f00ca1d2c79a9985319e22c445c9273042a086c10e8219042e3cdc7a18f291e5607ccab18f4083e7024c2a0877d0efe3d148e3942d0e3e13fc306938503e51d2e07d84850a82019408484f1289e65247a1874b0436086410b8f371e523cac0498f41238e4d5c7a288b924da25c426585cb0d9a50a4cc3c3f11e611d2e2788f3902120c3407d848500c61504047874b099649b445c92732b4e0d74950474b89e2513c084830d1e8203ec24280630a82023c9ab88b7116a22bc46884fd06ba1d2c94d8f44b2ff08ec0c9594989e2513c07d85410d0615bc45c926d3291633e2a080fb00c6023ccc298cf32fe3d0ac67c541090a49b426589710b96214c03298cf0436086410b8f371e523cac049942907be0fc479886cd05d648847a28f330fda471c21c9214b19f6614031808f0a8203ec46888b501f615047a098cf26ad66161ae835f06c20d947998f311e8a09e418298bcb3031f6c327597f843a1a0c46888b50a8615bcc67c4f1289d51b60318f3501fa0bcc01d80731022228492098cf1e620d841359539057e3d141ef85670ac23d0c79e946d12e2089c11185cb1e5250a479558cf9e6a03f4179803b00e6206c45d881910ee204445098cf0d9264b47a285670ac23d0c79e9949b2e225c2c96cf3505e603f41b299730efe52141ca83371e65633e29f80fd24ce3cf42b08f450efe19063208572a76f00ec9db58cb83323ca2ba6cf2d2ac311ec79a52af84e20bf416d51d785e2475a928c54f255e3d0a8ebd1d71e6206b4ab0925106ba03241af836306ca3ccc79b8f4504f225c42678f3d0d921cc42b082e1303e117cadd5561914e22ac8e8881b328a05ec0be8f2d000602e403788731da949468eb8f31035a494476a80f531722044419817b02fa004406384c8a4a306b4928854301fa1324006925510e63cb2928cf3f24a215442a78f451e860e0c95794fd88ea3cda928d35509de3ce28ebc1ad06c20f9c135957b2ac2215442c91d1115664b40bd4bf390e63cc42788f411e720d840d682eb07ce13cc79f89b9114e22a48e8922b02f6003c15f489191564d52439c389103a3d140838065098e0e0c36f8305290a0b6c16f94791e66007401483c31e5e0d6c7a0923f250a0cdc79482f10ba22fcc2f591c727d9207639f997f24a23ca44488f3510e6066c8eb8f31060a65fc39f92511e52224479a88730336475c79883650aa2041c03284f11e724d5445188a724da493c8e888b9103a0f7c1f298a91e6e3ccc11783812436632c16c8f2f06b609a4178833717e64a44ba6842308e52076032817b02fa50dc10a8225044e024c79b8f43070220740748f3f0abe652452251d786ca1544cbc86cd07ce0b1442a885923a222aca7e817a912365fc2a884f11e724d5445388a924da474491588b923ae066c4488f3106de1b341f382c7001e05ea448c4f11e720c34c6783df07ca563c79b8703045e2244b3058cf820e536c0be8f2b042a02e4113809325ae3d0c2af8559313e3cf479f877d2b4d475e278830d020e475c91f8f2f003a633c1ba92bf05b5633e2638f3105ce633a439c10709e23ce4240998109e648fc4398f3eb303041c2788f3932fe1544032801f009a3cbccc08f311e8213cc9aa8f3f114649b43bf80fd249e22e42b885730a363f7433f8f430462157ca25898d33071c7ca158f32b3030b94cb386cd115248aca7b5251b2de3d1408381c309e208b426392511e6a0c348eb92851e5e0064cc080e72a89660603292d725b23cc4c678f851e6549467a2855132fe041c0e184f11e721204264926d117208b43bf80fd24a165fe2e594bf1e5265fc27884811e7165fe083822d0386064c00d84f3247e3cfc439830d1e6948b62e5997f297e3ca4116922ca97f17447a0522d820e070c0c9983b032e) (q (ReplayFast.packedGroup 6 0x3ca41168f2d03763d0292ac2e333ca495476a81a933a9679617180d101c60b6400e99e5033648fcceb8ed4b3cb0b8ccea84eb05c6038c16f86df1e760b8ccea98a91e66023410a8f450aa20dac00a8f2d09e63d0479f85d101f664ba92ad9e50d92005479682e30dbe1b947a28f3b24aa679e0d38f40a4ab13c479c83df002a3cb4cb78551090203ec92a84cb1e6e229c11a823d23a250dc4a68f42b3cb0b8c06880e305b60b7c00e99e387be48fc0cd99df802a3cb427884eb09e63d0479c8f3b1e7e65148e989b8b3ab038c76a99d528f266faceaced500ba085406880e30d921b7c37286e31e8a3cec2a899d51e5208e4119823b045a3cdc7958f431e5a0dc43ee808b01e64eb4412882b1e72493c46687510efa677c16c98a904d23ccc18a8335071a0ea479a59df81ba035c16a82f507de062c9c28f2eb3ab1b7c7a286e51e761544cef99d533c1677e76a80e305b209c4cdf59d59e76175c364821507be677ac46c0e305b6623479d82d907be1b2410a99d51e86153ccc48f290bae677acc4c239045a6622cf0cf4333ab08f41189989b3123cb2c0bced5042a09c4797803b33aa605c79b822f047208d411e8f2d1e5250dc7a180f30b9e01bc9198178b02f3b5413899d504f23ccc13d844b33c23cb41158f2b0876605acf0c44b3311675679782f333aa3cd2cefc17d33bb20f445591acb17b038cc5e81850dbe0b7ac5ec0d101c648fc00e98bcb3b717344e5864f33b3232c45359d7836e3cb41169448a493492479a51ad8bae133a40ec81d045e3cb48d681a32bbb558476a481d9e6e2074aee59c7b38e3cb2c9ac81110664e72aeeced503523b5479b837133123cb411582311e563d0c2a995dd00763cbc17d993101ea3cd2aeec22b286e0b8cc9a939ca35b46b4ab0c3012ac146b611e8f430aa608d47958ed501e657741b299b6859b1cfc1ef80d101c60b64c5482df04e23ccc797808d06d6675c8d682cd1da9675e1f28f36b3ab0344071929aa4ab08541b8855124aa175c7a182371e5650dc045924ca4ab545492a808d001a3ccc26886c929094a969528f2ab3a70d1c1d459c788f23cd2c98c11b011608541f2924cabbb2ae495cc5cf1e8146b6117823d1e5a64c47a142cd859a0e04014801d002a48fc8d68f3b09b257728d6c01d059a0054796923f04f23ccc7a2836b011a0b54016855133a63ca4ce386e309e6481479f91ad01f63d0c10e92b8b3a700540b881cab3a31cdc21759cfa97e3ca2ce6c6df0b9600c4ce594bf1e75672e2b284deb3930dac7a2835f1e6a1b7c96a59c784720662ce2c01533873cb41f89988b3835204cdfc2f51e5d66f608692fa90e70b8c182830305fe1b7c76a8f351e5e00ecc4f8f3b32d6204442f946d1e6a0e0c3ba871f28563ccc8c883df10e63ca4cddc3f129f921ce79a88731e81627e01d86df0ad2138cc4f8f390e3e65ac408885f112e50ac799957f1e7a3f742a0848309f966e63bf99b786063cd2c4fc3830aca1dd2c23c491012e01ac39f877f1e6a1b94a9f94852b1e6274c239438aaf7011c24080fb0a86018c45c88bb24da26e49aa84cb1e52172c2e686c91e86521411d8f33011a09b41b587ff105a0454cd68198a6230054cb4522d89e23ce424083df0702494408480151e5a66440d2821900ca07cc79e84cb114e47440be81770bae50dcc4f83a51e8608dc2af91b8a3af12142654bf387ca3ca2439c5d123ad20761809310802b041c2758f3b103a00547a28f3710e63cd418692e890e766144398f312af62fcc2a1996e97e713c479c88731e6220747a29985245a4d545f988a91e5248accdd557b903a3d141858f2f09e613c41f1957b1e7e3ce442c8543090222ac91684c8802b66e4cdb822f061a0c2c7988f2f04d6005479a83612af62164455881d1e8a0e14928922d26aa13c479c59b9903a3d141c29251245a66dc798810709e23ce49aa88a9245666e479a836117e63ca4cddd8ab03860f7ca2a957b1e5d66e61c2929ab36f0c142758f3b103a21cc7a28f350f16627a9d1c5d1035a05f2988c4751e69005679783df1e6201841f38f2927464c440e18f2b022a065c27884eb09e6022c2e58f391e763cfc023854309024e2400a59b588f23cb2cd9c42703c1003e112805f07d25414939927b10a6003c16355058012002ca8259b187025bfc79852b98b961b2426d8f3b00c64ae2cd7c35d06ea0ddc7988f3704de0fa4163883929b557de3bf95f6b35b086410d99ab9e52669e1f88f36b00304a4c0052d384da0d9c17482c0a547042476a803b02223cfc07580d1019215042a185450a8e3cf479d8f431e8a178cc4e92d30de20f7c17a92a31e614b560848ed50076043479681111e7e03ac06982190346669c79892d50a82150ccd48f3d1e760b6c170989d05c60f7c2e5806f2466651a96ac0eb02123b540868f2d334e3cc40d182190076023406a80d325aa3ceccd582db05c20b8c1ef806f124220441b488331e6e05f41f583f30b965d1a96ac10d1e5a042476a81a30432023402e81111e7e03ac06a80d11b66175cc6485cb1e86204440d881511a222ecca4836b1e6e3d149a287ed0efa4b5433b59ab81d6042476a81111e7e043479699a71e6200c40d1821900ba035426f85cb2f6e3d04c648f430d12204440a8833118e65240be864f1e6e0f7c3ed97b4b35315042a185451e7a) (ReplayFast.packedGroup 6 0x89c66a92a6a9e3151c2b48f3d1fba54543908483327522de01884df313a672c29f85631e7a3d147a188b71e6209e4799872109d6138c7a08ed51e72513c33f84833276247a45bc5631e8614fc27584e31e823b5479c944f0cfe120c01e891f29e222dc17488af1e5e13f4139988d8e423ccac16c3c310fa5b7ac0bc05f00c2661c79457f18a8e15442a68f3f1e763cf404b8904ac5f49240bb560b86d23cca008c225102a017cac399491e6620444508009002223441b683631e623cd4b058ed52c5e0c0ca42562f8d921bc447b8f3aac170c0436f9484901f089402f958703464a7cabd8811102a2284419994702ee172c00480111e1e3d144078f3b0a8623dcca486c9290a3ccaabdd58725514a7e112805f2b0e00040038003007605dc797883d24a6520445586c911ee3cec3788f451e1f151c1b892729293561c17788618e9601da403cf331e6e204492082ef26cd1d1e1b9929e84370bb44a441f98d06087479d854303f21b243668f31061a52047a08f2f33b655ec3a2891c83f31a0c10e823f0c723cec24085432b0e15a40c384cb114e49b446588b9123a3d0434a85cd33b619243a387dd0c1a21844038f37011a284c7958f330bd610e40fc405b9e723cec240854300c6025cac381870abe582c7a2962f1e5a016c0328109331a4b5c96c83771e623ccc79b86cd04363c3cca4405b812e157cb058f452c5e3cb479d8f39030e3b54bf886c90d9a3cc4a40837525ae54fc1818f2f00b65214ac782db1e6600b496a99d12a863ca2bf8c5432b0e06dc9d6562f9e76150cac38187002a043476a92d71e621b341b79362ac17157c2b4818706f2663427a5515ab0e15a479e8fdd0a8215ba940c379250149c607981b9255146b600a8ed51e620bbc79886c9002a3b542a881bd235a636ca7b8cd11e6e3cbc7998377253d46b642c924111562044265800700e931f6ac3855106d646b41148227043a3cdc7948f2d06ee49c43648c7ca4e30ddcac3855124e231f663e82e32b420c0c7984c7d821a561c1d6877d1e82173433f8c7d099d49c63668f3106060fc4ac751adab0e1544031836b011a23444089271235a1b3479894811e5e00ecce08072a35b02341b5855124e2018cac3882b245620b445588d11022061c40088f7235a133c0038f290b964aa4ce0819b1e6264e40cb527180c6561c41688ab11a220440c386c9100223dc8d684cf05c6001c79485cb2552066c0c98197005a006c1e2812b05ea50bc797835305652186ac38063002a13c47968f39043a49c21d4d48505b63ccc134836b30590c5eac381870d92545476a88611e620dd41819481290a52f416d83a91e5e3ccc2b3855f04d20cd401d8f451e7a0dac390831710c6205417a807290c3545476a86c90a86561c03181870d9a3d142b383790eea4d1438f8f372c164b640748f33012609bc4308f2aac170db40338f29044a3dd2a8ac187002a3cb4cc881f31e7a157c96b998d1e620de43668f44885f034c2af87312fe210bc3f39892a54b545426448c5830e0d741b2998d1e69212691594ce8c134a9c79c4187a54a3cfcac38215030e3cb4b058f37047208d411e8f29286e3d0c34181a51e82173c4248179107a2314304560b830e633a9a1c077102220cc9a155dda54e54320c3d2a51e7e561c0c38f31042a0054116822f1daa3ca4b058f36ab0f03dc07d881caac30054796552f89d63b52a86c4e31e714d8e17787faa54b4a942798ed4a54b4a9479b823d1e864d8c11c8f29046a50dc1178f2d01e613b42738f391e7600f4ac39530a54b4a94794822d319d4a96ceb81871e620fa41b682152a1a4a9479680f31ee954360c38f31107648ac17781871e620fa410a80e32a1a4ea491080f51e5e3ccc79a929f868e4a7a9b1c22f04723cb40d18f28a4ab09fc19942cd866614642119362830f0b340c38f2d002a08b4a248ed4830f061caee81b7059b495441982cd1e6e633c1168bf3254951a607c80f5103b3cb400a8ed4859b495441982cd030e085411c823528d23ca4a1b8f3b103a05e47a299cd287d51a610a8239046a08f479494372a5e3d0a92ac18710224954119c2331da949560c3830305fe3cd47978b2b81ea62e2166c18705fe0b3476a83df24aa3cbc01d8075102220cc5958f3707be20ccc6792a5845a08ac79492431e552cae1178239046a3cb49528f28859b061c119c0152ac23cb20c3d98924aa3ca45958f45030e0b3411941879e52005479699e7030e0f7ccef8f2894db1b9416d42339e52495410a8ed533ae29b40798f41046651a4924d1d1102e01da595cf2916566234617cc2f03523b52617cf29002a06947964b2b9e52034400e8b2b33c6061a595cf291daa2cac76a8f29047e068c7a081c9302d2cae0d48a6d9e5a08bc79b82311e8608ac79580e314da0b6c16c988d0d920f7c7a292430aa60dc441d9931119a03d49244a6d9e5a08bc79b822b1e56495407280e301ba035c13d82791e6610ec2138a6d04aa58bc6188631165508ce7a085cf33c1061e92a80d101c60b64c54801d04f613ac91f8f3b030e00540e541879e6608e4119823b030e3cdc795843b1e863d0421385cd185d495610a80e305c649547948239047608b479b8f431e5a6794cea99e905be3d04c5e86811e8a154c3ee84f10dca3ce4ced8f3ab3d30b8ccf299d524aa671479459e5a4aa))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c0f082b30c1a3cbc8e582891e861fdc3ee8de88dd700bc0108027030e14fc2a38515259a3cfa326c08b01760454432924f108620940f085510a9a183479d91d51e791166110844b00c2022c1888427299e10ec6b5885510a62234939874d08b103060c380c103020fc479b864d05a211d423b8f352a8a3cb2326c6eb1e7603041f88f37031a0fdc0938f2b0256008401381870c9a03acac380e91e7e15542ad85591e7a188c7a28f430fee184c3ee99711ce5193601682db05c61bac79d81271e5603041f88f370442022c05d864d1e7e150c23a8f3529020c047978ed500762892326c1271e5603041f88f370dd63cec01682db0c9a3d140108027030e327cc67464d80c6088404580bb0042009c0c385510196210c46599a51e7e1934074944302225d32326cf3f0aa2088408a85550ab23cf47a186130fba077c318864c8de70c0ccb946eb824e3cac06083f11e6e04a409583f70f4e06040c6802f005a1bac16d99cb313a137c7a28f3d0aae158c79f8f430c461fdccdc86130fba3a8c5828717083a3a92060c12b025200b417080c11e7608ce37586f30f4d03060958129005a0b847808f4505b2049c79580bb098e03040618ed5118a08cc1118f430abe156479e8f3f1e2e65ca462c0f5336d0f2627f8423332508ce78080c31daa3d142a882e30d92022c40040c3802a0c34ba640c1805a0b6411980270042061c07480eb025604a401682e11e023d142a882d905c61b240938f2b011602ec40080270042061c0748223042e3d0c796944328be65ca05dc35d07923d1401680c101761b7c17040bb87923d144628f3b018603040648115030e0f7c1e280bb0d921ba43b187651e025fec09585af1e5219e47a199dd129902ee1ef80c1018a02ec1ae8115005a0b6c17183031e6a0d8c79b83f11e524cc49888ed4a66306a4b1743c9818603041ae802d0e7e0d9479a83c9275e48b618182da9e2f3cec17082d9125a1b24171830d1e5e4edc76a43c986ca3cd4060835d005a0f24061836b1e661ccc1b28f3506e23cdc4628f3b0182032406280bb06ba045401683df078a0fc41f987a71e5204bc7958f170d920b449988ed509e648b479f533183524eb40bb8f3923a2557440b98c91e5d3c5e16d948105c60c047978ed5007606a496048c58186030478b8f3d258a3d141b888c51e6d4b16017802d287e1bc439683c5258923161ae80c1005a320c013835d030e0d9479a89051e7e3c5c79e855d0042518c061836b1e661ccc46280c10192031405d811500360f7c1e283f107e65fec3d38f291dc65d1c2d7817705a217c441e98470a365f0278bc0c3018213dc78b83c526623cdc1f895611e8a0d9479a953f0e695586794802f0de2672c2d594e502614cc61e280c3018200bc1b883691e8a3ccc378872f258b5fecce551e388723caa78bc0c106ba00b4641c6e505c10f2618182d8818703041e48f4506d63cccadd83710185211e78b817e879303041ae8115005a211c2b285670ac23cec7a18f3d07920b841ef8c831e52175c4a68f17a3a625c2641c02d01820d741e482e102560fdc1f88f37312a582a1e4c8470aca3cec2b08f3d090a159c7a180c101920454017801b0042009c36484cb114620fc641842307925374780812f1e55320e423876d0d92158479e85671e86159479d80c106ba0454016818706663ccc1b48f3708e6320c1ef93b11e51211e060835d0042009c016818701d2211c1998f3306be3cd436f83a38eea0e8c16d4847804e0d74010818701d20304017801b005a0f244238f0105c21dd416d877b0746117c9628f349e031ba4c314847805e009c010801b0792108c060835d022a00b40c3812b0b5e04bc2d58f290a323cac79e88470d921bc479d8f171e024cc47a14f17887e478c21d484785c21dec22f94f92d0d0306798836d06ce3cdc79984311e620d8479a8187004e0d74060998d1daa0db479b802128c63cb496e8f3f06ce3ccc1b78f45019202ec017802d06661cbc2349245078a5fec3f698930ec63d0c09599cb1e523c5c79d40c19e620db479b835d030e030423783671e660db4061c4311e6d03061b78f450ac23cf42b28f3b090a159c7a1802125ba3cfc1b38f3306c23cd41b68f370192031406180c106ba045401687db0ed20cb41998347084610e47978f2b04d6184ca6e8841108e1ffc467803b0c9a3b543419560a5bb0dbc7a281870ab64b72c49c7e90e5e1e9aa37c5610e5a51ba95dc67f0a8a561c45d88cf0ade146c2f884e30c1a3ce43238648923f3b5433f85452b0e138c79c92a70c8e204440d88c71176192448f860d0a3617c2323c06b0cfe561c1138223043a08a47948f2b1e5a3cdc0498127037a4a9c40d88bb2a2a12442ae94631e6a624c2e584db0aba00f433f85452b0e4a9c95d881110361df43bf88c711763d1448f93390a361f6c2f8860d0c8d624e0c384df03261b740cd99631e89335602e806b0cfe1514ac3818724e6234440a88b5254e247ca8a819b2892146c04b84910aba17c430697630b96137c66a81970dae006c2d7980aa8733ce4ac385691e7613d403185cd002a4d54796926d043a49ca66ac05d0cfe561c0c392732ec620542e792a71e52066c0c948b7916e5edc7a1827d1e8219fc7a282791e660dac04685472b0e138c2758f391daa0174a7894390b4e48142f38f292892) (q (ReplayFast.packedGroup 6 0x9bc910885110a6493c4579273063207742724431830e0b1c2188f369e2f061c094812b058e3cdc48b8d6b1e7a1b2437688c51e7535ae39684310f4d245e27d81df004e00840c383c901d203ac1638f3701823cc40958129024e02ec017981f0eee1b24376877d1e76231479e8f170a2a146c2c5931d1e7e0f7c2a1857126420b12462c1df004e00840c383c901d203ac0608f31024e3cac05d85493136085c79680150ff63b52326c0610116088c49280cb07be210c239842329b913ee0ef80270042061c1e480e901d60b1c79b80c11e6201840938f2b011604ac09480bb022a00bc01687db0fd21fb43d38f43044613ec79e854b0c26032c415882d1086232c91588b329ba194421185cb09ca0ccc79993372441139638f86a909fe672c2428f3a83bf030479881df1e7613ac43241df804e061c1e480c11e62077c7a299791e6a663443241df805e049c094812b0792009c010818701d2030479886d510aa03ac1638f3700c23cac04580bb022a10c43d384e50fda3d0c11180cb105a210c45981df1e7a13ee3968f1689cb1de43c582eb1e6910c63f483f508e1077e11184850c26077a1e4c0c11e6201840938f2b011602ec08a853f08620f2432684e51e7613ec7998f8510c9139632680c11e6210c41e48f330a7e01840938f2b011602ec2b1855d0aca3d0c79e8f450446184c41688b3122e1394432c2ef1da919360608f3108620f24799853f00c2049c795808b0176219479d85630aba15947a18f3d1e8a088c3098721105a22cc326486581823cc421883c91e6614fc03081271e56022c05d811510ca13ee7a285670ac23d0c79e82230c261214065882d108622cc0efc1df0c6e13ea432c26f0a7e049c79580bb29ea1b3442c95171156088c4628f43090a15ee2af8f3c8863030479881271e5604acac384591e7e3d142ab85590aaa3cec7a186231e7a1b3430984311daa03d40798f351e5a3d042e691ad1cde060c2bd93128863561ccb743c98a7e030479881271e5602ec1e48223042e3d0c79685670ac600547a28f3b1daa1b349b143c98a7e03541638f3701823cc403081271e56022c05d80cb105649cc41688432456233493688b307923d14432855d1e761b34462801329ea0b8ccbc8f3508621c7c950874e886300b42188332918b14fc2654865824e3cac04580bb0a7e030479880610196210c41688b307923d14939926d022a00b479e88c50666108ca6e8864918b3cf47a2853f011602ec030882d116649cc936871f0c9a184c432cf430ac63cec36691d68c9b14fc27f84850906543479d43c98a7e045401685650ace158479d8f431e7a184ca6e848507910b1e0608f3100c2049c795808b017604540168221058e11644328843118a14fc2b285670ac220b479d8f431e7a22cc30994dd090a109c32684fe918b0b1c09581290daa009c010818701d2219442182c708b2049c795822101823cc40958129022a00bc016885522ce231479e8d6b29f2472c799860d3365231601782c722ce223479d8459024e3cac04580bb044203047988061025204ac0138021030e03a442a882d116621944218115005a121446294f91e66109c30881e0918b01840c3871f09fe18348ea87a70e5e23128eac7e70bca19e28b3c2c708b2049c795808b017608840608f3100c200bc094812b004e00840c380e910aa20b44598865108604540168f4322ce3cf430994dd084e3ccca7c872f0e3e1e9c27f84851e76179cce551679e5635ac78bc61d0a3135ae030871f0e622316be48f3290ab21547a1854f0a963cec79e88a5b39651bcca94855830e223479d85431e7e21542a48f3c90ab21542c585932896531c3ab87a70bca19da446c5e3339521961638459024e3cac11080c11e620184045812b025202ec06588291e8621942a185411e763cf42f186ed3139219616381271e56088404580bb01823cc403084590196009c01081870a7e03a44148f431e7e510c97699c690ab1dd43bc872d0fce1e9a414c5450a9e1d36cc58f3a88b30084013818701d6561c074855b1e7d0b1e0938f2b01823cc40108027030e3d1416380eb2b0e03a479f85570ab2155479d8f431e7a184ccb884588c9b1c7ca7c8f3288b351d4cec88a4858f3d140938f2b044203047988061011602ec32686eb1056032c939922b119649b416385cb08b23cec36684d1002620a222cc5cb024e3cac1108021004e061c2f18f431e821f7445291670c1a184c79f8f3d259a17c2163c1271e56022c05d822101823cc403086eb105a22cc41588cd24560b1c7a184590d9a3cecc4e84e71e7a138c79f86132a9e3ce222cc7dd01823cc405d802d307a1c7ca7c8f33299e0f7c22c42c781823cc403081271e56022c05d82210dd649cc936882b245600bc9bb8f3b0d9a0f8c9a582c68dd704a409385530aa215347a18f3b1e7a4764c4e464d9e8a03047988061024e008401381870d9219343e687c70f9e1164375853f0aa6151c7a18f3f234219da375c71f0d923d147958221011602ec41580cb119a210c3a987dd1e8663dc1108115030e19e4306845303c111660938f2b01823cc409480bb005a53e479983e308b119363648f45024e3cac110844b01823cc4030808b025604a405d8115005e006c01687a70d521a84a7c8f33087609bc213864d062a0c6419a87211e7a1bac06595171086) (ReplayFast.packedGroup 6 0x3cc2272c4e500c23ca401080270ad2561c3288f4309d63b54a2486e1018e0864112821f1e5a3cdc79594631e6a138c79c92a7103622ec37685710a3653447ee46ed8efa1dfc9a28f448dd700f4ac3924b0ae23cf428d94d08dc300bc27284df00c213ac76a94492b0e172c794811502f2474440b95dc8ca3561c0308f29044e1514a97802f09ca137c2e580611e5202ec08a86e102f2194441346e180c25122304c4391e65139616383df00c23ca401680e705c20f9c79842c780c23ca405d8115058e14fc2b1855d0aae3d0c79e8f3f044e023cac392b924f50b1e03084e523a2205c2758ed50c123cc41638f3528920e8ea3495dc858f009c0168187058e0dd496b89052fe20e8c79f460989d63b5427291d1102e20ec91580bb0daa182479a80bd058d182603084e328921822326c64d00e51b56176821b0c9b001415f44e580c23ca43268f370daa02e406382270432087c1638f431e5a3cac79a8015025a04bc76a84e51e620bb437586e133151bae0308f29022a172ca24817a8dc30b1c79a80bb005e061c26f86c90dda0b147a288590efe22ec44785730ea219ec9a844e581720e0427246d580c23ca408a99a302ed19360308f29022a08946178176858f0184794805f0176045401786d506ea0ddc1b98f311e6e3ccc112808d058e193493946d79072533a36ac0611e5202ec08a8021004e061c074998d01d6043476a8f2d034608640bb924d0ca3474400087c289cb009c010818701d201847948115005e00b41138219043e3d0c7968f2b002a466c0968ed504660b6c26f82e30b965124c8a8076874715047a28f3d0de24b141d1443180c22fca163d25310a605fc99994ce83bf1b747a2412987061bc4093c2e109be0f7c2e594da81832114433884110a609bc1f4831507160afa030c0bb022a00bc093812902563cac04580c1058e077c7a28379070a0dfc1c18f351e6e3ccc7989469084e018427284311e7622347a188a51e7a53742a5923c886303040ef8f4506f23cd41c18f3105d60e1479b837f1e664d9c06081df1e8a0e0c7988061024e3cac1c28f3706fe3ccc213826f06f23cd4a3482c701ce022c05d8115005e2144429924f107e49cc18c81e10a921c7c21844e583be3d1409581290da9077e06081df1e6a0ddc1b983751e6e3ccc79884e510a2194436483e3299d194627288510182077c79a83751e620ddc79b83731e66194479d83e31215194606081df1e6a0dd47988061058e049c795808b0176139437588250c9b561ccc544e5824e3cac06081df1e6a0ddc79b83731e66109c1ba8f3104de0b1c07380bb022a00bc927883f0632078438f87210863183428c8f3c83bf03040ef8f31059b0e04a7e41df83be0bb4cbc83c91da9077ea3481df1e86154c1668ed532ee0f262758f3a859b0b1c03081271e56022c05d927324da20ac9158187059a3cec36694f5124a004c00283df09a2487c2e5819b032d0b3616381271e56022c05d8a25007a54320efc1df0a8e15443a641df80c251a416380c1024e3cac045812b025202ec017882b2456077c79b82cd1daa0054cda42cd858e049c795808b01760304073802f059a3cec366954c859b178c26f86c91045077e073837d1e6609bca7a81df1e750b1e06080e701a6049c795812b025202ec0178021004e02e4111821704423d0c7968f37238e0054a3183811e8a3b5479a8f3105da077cad08f3a8183049c795812b025200bc1e4864d1e7603041118f4303bf178c8e784de8183009c0108187079203a41668f2d288610c47a299bd1e6a151c0ef80eb058e3cdc0608f31024e3cac04586d724490b363268f3b08623d14166854733150b360938f2b042e1b5c2728f3d08623d140ef80270042061c1e480e901d603047988061011602ec08a802f005a032c4158843119a1944a8b87531e661c7c16646d78c9a3cec2728f3d024e3cac045812901761b24c4e91d909c6139c2758f411e863ce479f8cd51da919460938f2b042e022c05d80270042061c1e480e901d603047988061105a22ec3268f3b09ca3cf42188f4502521f6c32886c90e8a62748ec84e71e86247479f465181823cc403081271e56022c05d80270042061c1e480e901d6032c421864d1e76139479e81df058e3cdc0958129022a00bc492951707be3ccc239842303c2183428c87330f4e179c37084de8c9b10c47a281df004e00840c383c901d203ac0608f31024e3cac05d86cd0aa21932272c4311e8a077c0138021030e0f2407480eb01823cc40938f2b017615342728f3b0d9a19363268f2d042e626a326c0eb09f70054ad08ed489cb13941e4812b025200bc27d84df0f8e1b5c3d344fb89ca1f6c2188f450a9a009c0108187079203a407580c11e6201840938f2b011604a405d85cb23b23d0c11186130196232c32844e588623d142a680270042061c1e480e901d60b1c79b80c11e6201840938f2b011604a405d811509ca3cec27d818d23b211cc7a18423044648f4a6e44fb89ca3cec2188f450a9a13dc0ef80270042061c1e480e901d60b1c79b80c11e62049c795812b0176045401784df0d921934ccb8f4289cb10c47a280c11e621b34462443183be009c0108187079203a407582c71e6e03047988061024e3cac045812b025202ec01784fb122e1c7c6b58f3d1e2e10c442a87a70e5e11c479983df031a))) (q (ReplayFast.packedGroup 6 0x1b5c0388f3101963d0c1638f3b00c23ca408a80b92b0e51a479f8f350ca20de41b9817f1e8a3ccc41d86cd1091134636b80711e62018479480bb022a0e141bf8f371e6608941f492e483df1b5c0388f3101963d0c0608f2b00c23ca405d81150c323cf404781ef09a23d141c28f37044a4b3a268c1ef01823cac0658f430c323cf430686d700e23cc41638f3b00c23ca405d86cd001e4b6c79b872106fa3cca0f7c0e70dae032c7a180611e52045405c958728d23cfc79a865106f20dcc0bf8f451e6620d445784d080e301c41ba8f3507023cdc0f799b489a3030479582c71e76183430c890f1e7907be0308f29058e3ceca5f80151daa01c41ba8f3528d2018479483811e6e08941bd8f33011a02ec08a9449104d01c60658f4301823cac097812d00c23ca405d81150042009c016818703ca1b5c0388f451e020ccc2b382e101d20f7c93d82251e6e1fb4a7281ef2f4101c636b807101963d0c0f282c71e7601847948115005a139476a84d10d92133c45388ab23a2206c37982d907be06a40bd46f380c23ca417181a900ed13462728ed5058e3cec01684d08daf0b1c79d8061339d13960608f2b025e00bc00d8021004e00b418282d905b61b64c0541ef83de11ba268c6f305b510c636c87a680e3032c7a181e5058e3cec0308f290042009c0c38f3f2766156479680e90432042c76a81a3297e0b1c79d80bb00e107960108027030e03acac380e90ab23cfa065c02d03ca3cc4218838101960f7c16c84d128d266da268c0c11e5610c406583df005a0794798838105c204bc0968f01075e3ccc0468f450d920b640308f29044e0b1c79d85d700be02ec08a8021104e20b4cd288ab1e7e242479e81a51f3a3cb2065c1e51e6210c41c080611e52089c1638f3b0bae0304795812f025a02ec08a802d129a20f445580cb24f60234047800d1e663cf426884390d9256ec170873307e61e9a065c02d28d2032c36b8f3488630794798802d1e6e10c427294691e6a0dd406586d78d9248b2272cf37058e3cec08a80611e5210c44a6883d1156494c0f28f31044e175c0608f2b025a017c05d802d24f665240068f3309a20dec364833305c23d141fe93ff0f961f7451344598d92541a0f2c75309ca3cd41638f3b03ca3d14366845900c23ca411385d701760454065950524f511661638f3b00c23ca408a837306ee3ccc79b83e90dae25320f2c4e51e6a01847948227058e3cec2eb80c11e5602ec08a818706f21164199882724f61cc40cd83df07d23cb479b810d08d2079412f433381823cac017802d011a023c79983331e791cc62728f3506f211640308f29044e0b1c79d85d7017604543a644e580c23ca411382c71e76175c05d811528d2139476a80151e5a20747a287310e9b06944134731805a02340478f331e7a1d3439898d4903b51a40308f29044e0b1c79d85d701761b34cbc80c28e9b0304795843932e91396a3484e486671584398833303de1462272c0611e5202ec1138f7481874f0cc4b84d0818303042728f4501863cc40308f29043e02ec013818706f211643a6998d1eea3b523a6c4e51e8a0184794821f01160b1c79d805f017614fc2b08567105a3cf47a188ab090a175c26440c180c23ca40618f3107ce3cd406080c31e620b1c79d80611e52008401381870e9a3cdc40e853f0a86494407494431daa23e4796481d9e6a51a4411474d818251a40618f3110460b1c79d80611e52008401381870a7e150c0748f3f0216510c76a95271e590306a3484e51e8a030c798806103a661cc794821f058e3cec05d8115005e061c073838506fe3cdc79983e9084e030441181e10a9e15243068f431e7a14643b586790b5617ba272c0c31e620184794821f058e3cec05d86cd0aa2139440e8f3528d265dc41c8ed507d21d3479b481d89ca0b1c79d80c31e621b340308f2906e63ccca5f99ae89cb0b1c79d80c31e621b340308f2909ca0f9c06544e580c23ca40618f3107ce20e2065c2c71e76018479481150042009c0c380eb2b0e03a479f85590aaa3d0c9d88f3c818700b406180cb28d23cd41ba922c8197032c0308f2909ca0e0479b83e51045139604580611e52087c05d80c301960b1c79d8115005a0b841ef84e481970b1c79d8021004e061c2a8854f0a863d147a18f3f0706327c976974c8187074c1638f3b00c20084013802d030e21041c0884301963cd406182d907be0f1409885af0b56207429f85510a9e03a47a28f430fda5e8240ec0611e52087c04580bb022a493441b81a51039030e0658f3510820e0442180611e52087c04582c71e76017c05d86df1e8a030c2a882ff1daa23447978811035262e2065c02d01960c0c92d40cb81160184794821f017621041c0884300be0b1c79d88451e7e150c06591d1297e666a422c84107020c0c95848438d920b1c79d80611e5204540108027005a061c075958728d203a479f8f350ab21554181925b1e863cf41ef93b0908301840e99873005a2104a348f350606496c1e283fc90833cdc36f8f45086220e61638f3b0aa2208e1638f3b00c23ca4045821f022a02ec272d4bf24f50b1e27282c70dca3cc23e1c5571e7d1d4e03083e71e511d361bb837d1e6a3ccca3482ed2a2d0b1e0308f2907ce0b1a370c2ef1e6119460308f290042009c0c3865089cb1394cc54651a6ba044479b92d707d2) (q (ReplayFast.packedGroup 6 0x4c9a10ecf3b1e620d8403195870a7e5bfc7a285610ace3cf47a1808f090a0874939926d32e2132210ec00f030e08741138f2d1e520054cb88ed512e222a4455922b103601dc326819b08e50dee1c48f450ac23cf42b38f43090a023c13480632b0e14fc0078187057609c413c8f2f1e660d7c19b837b105649cca3d886724da50ac26484cb0e46632c2ea85d30bae4ef47948425334d0deeafe81ef844e08a4cd541b38366159418188b714d906ce32881870365049e0c38563024e0dd432881b2824f158c02e8f3503de137c2e585e32f6e3ca4a2483a31022206c40a883311761b5c171837b05c2049c1ef8f2b02fa031c1128f370dda1baca86437bab0e0e041bd83831e6e3ccc7a28225011a3c3a36bc2dd05b60f7c1c0817d044a3cda0f7d587006211fc24484911e723cf42a081ef05c65214bf68f331e8a1dfcc9e41ef89123ce401e84911e7a158cac3807324961dfc7a2838303dd19ce17a8f2f0dbe5202328c10d1e5a06dc32883032b1d1946a408f2f0076043479681111e7e017407580d3335a0bd40378303102a0b6ca4299a91e66652496a99aa8a3309a49488f32885f3cbc06a80d31e6a10bc3ba957f330510be79a8f2f01d603543be85730ae219fc28d8f430a2a10bccc144fb807603ac93880731e5a0bcc0868f3489cb003c0c385cb0ba23ca41f8819889a30bb41b09469001e061c40a885300ee1b540cd944908e70f7c0c843699e7200f417686ed24963cf4199c81b11760bb41b09469313a138c2e58f3925763d0c2f18f29058e3cdc37692b3018e087c3758f2a858f3ca4112896083df206c45d8811112e15042718f39289e00f49258483148a13f43be98a11e890796112992e82ff1a8c36340bb80760d94a3495a100e63cc4408806910be061c1b2942b2b423ccc4c68f3080e301c479a94690f12156c0c384f309ce13b476a8f3b1e823ce417b81bd00ee12040f2881110be228492081ef021e0b1c79880bb1e660254c7092fb02fe3ca406389b48177043c2ad800f030e48844fc83df1e52066497d85cb01761322163c18700d21b7c4c694790eea3ccc797871f285507be038974c83cb51a41c2837f07063cdc7998f3107c60bac9109241102213cc76a81bd00ed05fe032806732da3b52038c17f0dba3cec36f8f3109e63b5436484ed1e823ce401e8481030e06f417792d100ea3ca44088067114201c405d84ca83670c0ca5e417f8ab61e248da91bf02fe019403380691daa3ca40e694491e62257449b83e70612250c9f9958882ff156c3c491b5237e3d049d3871f06f204440c3807125b2024cc918f331e561c7427984ed05c60c0c76a8f391e6206f401e81b300ea3cdc977881082e701748c887731e663cbc04683690076487a065c37505b20fc479481a901963cec16d86c9030e1b7c7a297f1275a561c096d2b11e7d032e1ba8a6c81830ddc8f740bd90be1cfc0c3838101823ccc39080bd1e761b94a748f2f28563cd418182db005222dc4828f3e818315340658f3506060304a4240cb84f2023c0079469018246441f898171e52234410f8f2b01876594a3340c191421b2437291d71e7502f624288970a9a243c390862909f901c6088928080c33b5405e80c7019201c405d818700c20de497640bb812e3cf42a497fe80e301a4cca40619e5a3cd4cba8f2d1daa02ec798853f030e018407487ed018201c4aa48f3d0a923cec3788591267101c60c3853f0fda19dc2e58061034602f400794371e5601c4211890308e647441f583f3102e0bdc9ab40c1830e468205dc0bd018e03247ba40718fda031c29f86772af2172c306923b120501861c183851e62549c79b400f805e0b1c79d80c11e5604b4097800f0a7e15442a785490a863d147a18f3d1e7e186428c85130e5a1e9c3f385812a91003e0608f2b00c23ca405d81150042009c0c380cb1e861b5c00780c31e8a0ccc2b380e900e23cfca21930102163cb479a8ed5034654da038c00f01963d0c0618f450666079436b80611e5202ec08a80711e5a08643a6407182fe003c0618f450666032c7a181e50dae01c479882c71e760184794805f01760084013801531163b5479a933f03de22a4455922b10361b540b9807683df0b1c79d80711e62009c01080c31e8a032c7a1988b1e6a05fc00a8ed521361b240308f290176017c36b800f03ca0ccc99f856701823cac017897109923cf4009861911e6144a0bfc0c31e8a01c479880cb1e860084013817f1e5a0054c458ed505da3cd20bfc00f01863d1419980cb1e86079436b80611e5202ec08a821933ce209a061c0cb1e86003c0f286d701823cac1638f3b00c23ca405d811500360084013818702fe3cd49808f3f01860b8c0f78f2d043236cc76a998d0212157c91f8f3d0336023c41341ef81860b8c00780cb1e8600840bf8f350dae01c479880bb058e3cec3668027002a517c0868ed50abe60dc1d6947305d23cf43be88a91e5e23341a3988d0e9d030e00780cb1e860b1c79d80711e621b340f286d700c23ca405d80c3043213ec796417f858e3cec0388f310d9a032c7a1800f03ca1b5c0308f2901760084013997901860864796801527663b54a9c8f3e801f1b5c0388f31058e3cec0308f29017607bc0bf84d11e8a1b340078f3706ee0df479a8f3332f266c46688f3f10b222aca3a99671e7a19cc79c417f81ce) (ReplayFast.packedGroup 6 0x214c2e58077057e066c0ba812c817b02ec798826f011a150c00a8ed5023a0d84176946900ba003c0c380bd11a249cc99f881110a6172c03b82bf03360fa4096c1931e5102f62a180151daa047405d8f3106c20bb4a34800f030e089479480bd057e21649208811043601dc003819b0326172c9c440bd81760f8c79840bb81760b3408e40bb80d2047400a8ed5030e04b479f92591e7a02f479d82f7017502f6096998a817704b479f8069023a005476a8187017a3d0c2ac898d01d23ccc0388f450e4202ec79782ff28f23ec44cc40bd8a92023c0968f3f023a51a400a8ed500e23d141b280bd10022894364803b28f23cba05ec0151daa003c0c381ef0452089c79b8f29017a0644408926a825b04741c480151daa04b479d81b30d921b7c7a2997306ca1dfc14982f728d2005476a996b006a001c01e803b11ee3ce479788a90d8a09c443b82b3066a0e52149c77f0a86005476a94691022206c45088bb0c8106ce0968f3b023a0e2400a8ed5030e51e4797803b05e665ac40c8877325a06cc16d837b297906ce0968f3b023a0e24a3c8f2f002a3b54179803b32d6206443b992d1e8a51a4439877d03f206cc79941f986be07e20d9c069023a0e2400a8ed5030e51b44c6412d823a51a400a8ed50dca53a40938f2f1e8600ec1798545025a3d143bf864d1e8104b608e80151daa53a479782f30dca061c2b2989f0e3252f208ec0151daa3cd409682931e7e047479883750dca06ca08ec0151daa0bbc1748f2f062e3ccc79a811d19a2490440882931e7e00544a48ed4862f0c5c1498f3f1e6a04b403580151daa061c96c83a92aba15743be8f391e7a00f492542e985263cfc79a812d00d6047400a8ed5030e0ba218bc2931e7e3cd4096806b023a005476a818705c60c241818f2f1e620ba6174881124824b4ca7b8f331e8a159496c42e9802a3b5401d996a85273cd4273812d825a1e3c1498f3106064bc2149cf3b025a13b479c848100e23d1413285511e4e62941378f2f0e8e3cca096c12d1e76047400a8ed5030e3cfcac38543062e3cf4933926d117215ec799809525ae3cc41b9877d0f1615c47a2944f06de0a4caae82e91e5d15ee18b8f3d1e763cfc09681870af63cc41818375257e52f22bdc11d002a3b5493388a924560bbc66843179e763cfc2a180151daa561c096811d030e025c96b8f31062e0dcc2bd8f3286e7047400a8ed5030e0dcc96c83ab075a019c1a382e31e523cbc1f385d48af70d9c9b143a986e6674a18bc12d030e025c96b8f311e7e3cec00a8ed50f163d141b782ef0527005476a95872b41099600a8864825b047479d812d306e0cd408e812d0a7e039c00a8ed525d24ac41d68f451e7e1df41a483531e663cbc1368c7d28823d0c390857a825b039c07080db002a3b540c382e306120c0c7978f31007604b47a294f710b24904455881132d63cfc97685551e863cf4cb89474825b005476a803b001e061c03885671e7e3d0cac392e331960f7c2ea411d802a3b540078187025a3cc413282e306123cbc01d83a91e761b3436786cb1e8a01c43c5939b1e7e0cd4ac38543062e0a4ccb58f431022204c4509241112e212cac1946b1e6e0f3c32385611e7a023c24289710ff2174c2eb98cb105e1e641ef88ed023a488437946478d9a3d141bc86c9030e1dd438f92ef06923cca1d4d98b025a3cc41d485651e8a0dbc32344fd8ad23f74925848332d61d04408889709f90ea603580151daa09941848f2f007604b4798826b05c6003c0c392d91e6602341b3996b1022490415f89f907be3ca40cc85e307523d0a379d7590c2613fa132c12d1e624ba47a286cd04ca3cea36bd2df1e59193633f937132d509960968f3125d23d141b7818700d6139c2718f3f1e72191c96c82651e663d0c04683a884cb061c03592d91e66005476a803d1e7e561c7a0812d1e621b241328097313a03a42f183772892201c95442659e7e151cac380151daa061c79e8fdd29e2120c390867b0d1213f479688b104ca20540cd92a68c8f158c2ae8f431e7a023c1d4c4e31e723d0400a8ed50c8e3352149c2e904d600eccb5829303b7213440c412d86060dd409686c90606521479981870dae3d141b5808d06ea52f43268f3b002a3b54a408f2f00760b6c134853f00ba003cac38c7d1e86157c79e8485306e0cd41d4843f088e218c434924f03e21ffc45988251e56076c48746d786060dd494d464d86ea005476a81b30f851756161803b24fd11ce90282da8793666479441f9866e0e5202dc36524e500561e4805b1e6a66142ea8f2909e63cfc00a8f2d2b0e3d040f9c5430432069c2e881f3001a64ba0f9c1a708e5016e00a8f2d332207cc02d8f4483e713cc79f80151e5a061c275864d1e7607cc79e405b89e23ce42798f3f002a3cb42758f3b03f207cc7a1805b1e791756cb785d526223cd427886f30dae3d0c2f1805a8de70054796998f1e791b5e9888f35002a3cb4cc881870c9a3d1427593111e6a13c479c801503f23cb2326c56106f266322eac0151e5a003c0c38199032650d47a084eb09e63cec79f85d526223cd418684f1338a3ce479884810c9a3d0c34a85cd1426315426482e7114250e4797835d24c919362798f3f002a13ac79d8f2d03e63cf49888f3509e2016a2eac0151e5a1a247a044cb83e23caa239c219084b174495243a38a86)))) (q (q (ReplayFast.packedGroup 6 0x204400192a8802700140038f2901d6005476a808d00123ccc0bb955d23a23ce440b92a68017001c15d83f8800f001400a8ed5000e043479681b70372004c9208005000e02ec07580d501a6005476a80bd07be1f4408e8f3103660b8c1ce9221025a3ccc1e0800b06de0db47a28f3723ce117c3d38a170bbe3cea005c11d1e62004c92080bd07be06cc17192211e660014003812d01761f440dc810d1e5a03ac00a8ed500ba0afc00588d12b2a085c8f141b3823a3cc400a8ed505de06ca0dcc005000e044479f80bb0a861514ccc8f3a836702f409680bb031210f498b94ca825b04747988013248202f41ef92211e66231c0028007021a3cb40888f3f0176172c07580151daa516c797826b26f24ea495180c506de3cdc7a292150fda1f6c7a186830c9d047605e8005000e0434ce140bd830e003c0c88005002a02f400340139e8202ec00280151daa001c0098f310ca21f34408810d1e5a03ac06780cd001e06e427d92a71e5e3ce4496827107de4e12009c811002a3b541778005000e043479680eb002a3b540db8076800f02ec0038f3b0bc63d0c7a080151daa3cd408e8f3105da001407584d11172004c79f85450cfe15bc2b984e3289e1dfc79c8f3d1e8a082436e833280273cd4002810f32d1001e79a811d1e620d8400a8ed505da02ec2e581b3102222849208007025a0b0400984cc800f3d0405d85cb0366204445089711e7a3cd408e8f3106c2005476a800501d60bb4ad08f45103622ec920885f01a6033c00781871e7e150c9aa909b09923ce436486cf0d9611fc0038013090e0afc21783df21ea09cc79983e107c620bc79b88ed263a4bbc7a194a90c9906ce00a8ed51e6a047479882ed000a05ce0758860823b3cd40c3800f023a66ec0c8411d817600140698189023a3cec2ef85e7240a320a08ec0bb0312066c79a800501d6034c00a8ed5023a2044c5c8f2f04e20b641718076823b228405d818903363cd42e5811d1e86153c0b9836506be3d14ccf8f3282e7005476a8f3505ee217c00280d3030e05cc79b81b30d9251e48c882e10a323cba0d9c54f1142133a0b9c54f1142001407580d3002a3b5402e822911a211640b9411d8176172c00280d3002a003c2ee85e5272a4814a2182e10a86667205dc00f030e066408e8f35017666ec79840bb823a3cd405d8f3b001e061c0cc8193265a066c1ef800501d6035400a8ed500ba0aec176836103661b340968f450226097412b807709a2204492092c3057e19dc00587ed0f9649cc79b95950442132a0d9c11d1e6a0d8400a8ed505da02ec79d800f030e06640c9932d000a03ac3fd40bb801e061c0c98005002a02eca2181d08177003c0c38193000a005405d80bd1e6902ee05d8f45002a3b547a08569001e061c0c9819b000a03ac06a83890226097417b8077103622ec0d9867f1e8619dc3f694fc8367138c79c86dd313a545205dcf41023a3cd41b280ba823b005400781870326001405ec10d03a102ee00a8ed50ad2003c0c3819903264cb40cd800501d603541c4877f0226097417b996300ee19fc4088f43115a19dc3ed87cb08ea1d4479b86c907da5d1a002c0151daa047405e8f3b03ba3cfc00285630aca3d0c7a280bb1e8219fccb140bb802a1d2c76a4005802a3b540029449017a3cec00a8ed501763cc410d80051e52089479b818700d650ec799826f102249044fc4005843a077479f81b3017a3cec035811d01763cc41b080151daa0bb400781870332064c1ef819b04de20449209221057e0b1479980050d920254c4e933501d23cf479c837f09fa3d12137c0151daa047405d8f3105da51a403b421d817a3cec26d821d1e6e086c0ee8f3f017a3cec00a8ed5023a02ec79882ed28d209bc79482271e863d04a24807709c60da2137c5cb03ba3cfc0d980bd1e7602ec798811d28d2005476a85e31e823d0c0de867f123e134479e88b90ade138ca27421d843602f479d822504520f2210dc1dd1e7e06cc05e8f3b00d6047405d8f3106c2005476a82ed28d2061c10d8f33043a3ce401e8209144a2044047800b24823cf415f855d28760f8c79b421d817a138c79d421b8366047405d8f3106c2005476a946900ba023493980151daa047405d84d11e61082601e996a83df086479641dd817a5ffa0d9c0bd1e76662c0ee8f43023a02ec798836128d2005476a82ed03660b1c79b80bd1e7601ac2a385411e8a3cf404b91c683bb047405d8f3106c251a400a8ed505da06cc1638f37017a3cec03581870a8a154c2a58f3f1e8a3cf41c29258836702f479d800f030e07740d9819283bb02f479d800f030e4cb40cc81b38bc620a47a1412d8d9a01c205ec0bd1e7e047405d8f3106c2005476a82ed28d25684038c0711e8902f6263811d01763cc41b080151daa0bb4a3481872a7208742a18f450ff61b2405e8f33012a0dfc07480671e5204b40d9808f12623cf438c957e836701744689273144a4cfc4088853000a01dc0ba82be825b08940d98f36817b02ec79880151daa047417683610a8651a43fd86c92a723d14263821d04de02f479b8385025a06cc79493750126025c7958f3d044612147a187ed303e134438f886311620c640ee84fe83670e140c3821f04323cac7968093041203a2096c0bb1e6209bc0468543002a3b5408e836105da51a402e800f030e2344939933f1022) (q (ReplayFast.packedGroup 6 0x4e3d1879b07f500463a0869f1ebd003e50881ad037a55a2005c38528c1002607c805a800f2aac22a9000800b1dc43bc85610e75000600483df00163cc40038f2900020014007892d1e5e672479983033151003e00a80130002003c0024009802a004c00080050012003e79a811306ca01c2004c00b1e6200040038f29000a033c06680151daa003c32880111e6e002479999c906d63cbc7a2892d04e20bec37783eb00e500260088f3700163cc400480071e52005476a80131e5a068c00280eb001e09e40618f2b258200d401d8f2f05f60d1c5104011800a044479f800b1e6200240038f29002a3b540098f2d0346000406480c501d60dc494f8f4500de20440089470801700240038f29002a3b540098f2d03460004062800501d6034c067800f030e0d8496e836f06da0d9c79a8f3f1e8a3cdc79983e724be48ac0058f2b0872519ca2d81fb1e5e093c22382c30d060cbc3648f4308de1d5c9a2400b800e3ca40028009002a3b540098f2d034603ac9a14009802a3b543708001002a3b540048f3706c60dc479a86731e89002600080c9002a3b54004800b337d004e00080c9000a005476a810d1e6a0d841b18f311e6e004c00482f300163cba009c001000a043479a83631e6e0d7c79983651e8a0d8479880c9018a005476a80131e76018440899a109ca3d02030c005002a05cc76a401380020d8c79b835f1e660d947a283611e62032406280071e52001407580d5019a005476a800f0de2468c1f583f32e8e06a42e5935733422042000c0071e52001407580151daa0004063801300c2510a009c001002a02ec002811300265ffa05dc001018e001c794800501d6005476a81111e7e0186cca80131e76005476a85450a8e3d0c7a286f1024d004e0038f29000a00542a185510a9e3cfca218f4500c23d0a005c00501a609c417182db0f9e033c06680151daa003c1f5938505ee3ce40658f348003001406780cd002a3b54007800b00263cc400082e300120fac1f982f705ea3cd4797827100e702f40658f3880130b8c0038f29000a03ac06980151daa0b7c90d8f2f05e63cd4088810d0dca3cfc7968f3b339e36ca000c0071e52005476a81a9000e3ca400481ef001206e440c88771022228442f80071e52089c7a1821f1e56002c0098f31000202ec79a8005001e510c03983eb07e602fc79d811d1e5e04b47998279018504b600280eb285607e438f877d0efe50b47a2411d800a510c0038f29019e033400780bd1e7226e47a040bf800a510c0038f29044e3d0c10f8f2b002a3b54093919b046501ce00280090372204442f80071e52087c795800b00263cc400080bb1e6a034c0c383af1e6601cc79782ff243501ce13692908013002c0098f310002001c794800501d6005476a805d243e000c01d924d1e5e0f7c0d94001800e3ca400280eb01a6005476a8187011a022c05f800100123ccc795806f08722044419933702ed004e0038f2904ca004c797826b00e6204492083e7057d01ce0098f2f002a3b5401d826500e5004e00a8ed5000e3ca40d4811d1e6a099400580071e52001406980151daa061c0968013043e089c10c8f2b1e863cb4a2181b91022206c92088bb03ba3ceca9c8f45263a1fb41ef846f244218220eec005000e3ca410c8f2d2886089c7a1821f1e56099400580d5019e033400a8ed5001e466c0ee8f390dd61dfc0ef86ec83bb0164244803304d209d416085e10d924cd20dcc00501d60054a66401384ca004c002412d800e3ca400280eb002a3b54046808b017e3ccc7959535246904760038f29000a03ac00a8ed5021a3cb410c8f748177001c7948005021a3cb410c801381d6005476a805d2559002e0038f29000a03ac00a8ed500ba3cdc11280bb1e6a043479681a300163cc41f4937900263cba005c0071e52005476a800501763cd40868f2d0346002c79b80eb125a3cbc01d811d124201bc0049934823b005476a892d1e5e00ec00280071e52043479681a302223cfc11280eb00ba0b8cc548f3332922054abd40bb8016005476a80bb05e60bb40968f2f04e23cc205dc00501d6005476a805d000e3ca479b8225017649cc42988d11022047479883e90da9047600580151daa047401d8f2f036709c400280d305fe0b6208ec0071e523cdc11280151daa017400280eb24c602ee0058f37000e3ca400280cf002a3b54007808d011e00040048f331e7a02ec797827321ea3ce4096811d102220cc0d4939c825b001406980151daa0b8c17682d91e61047600280eb002a3b540078187041201bca2186d681773cdc00a8ed5000e3ca40d480151daa00240038f29044a001407583e50365002e79b800b1e6202ec08e8f39001e02347998279011e3cf400280cf21ea3cbc00483df000e3ca411280eb002a3b540968f35289206ca039c00501d601ca0d9c177246662e2096c0071e52001400a8ed5021a194479682d10346071c17a8938823b02ec004800107be001c7948225000a03ac00a8ed5023a3cd40868f2d0346520c954411d817600240038f29044a001408e9443336904761ef80071e52005476a811d106606a40bb411d802a3b5440882f7041102ee05d80051e7e510c08899c68177001c7948225002a3b541ef80bb106e3cd205ec271270902ee00280151daa001c79483df021a194479682d1101d004e00988d1249a) (ReplayFast.packedGroup 6 0x73c11d840b19d6573c296473d89561702296c40b19d616746ad87650c721d446ab89c3138a1a5c2ac86790b42505c296873d0c42597caab8d530e8e3252398c0850e6117663ea879903a116763ea87651386271433186612be210742058aa319d6201cb15859d08ca03a403f85d91a32203e0ab81d08bb31d9432b86271a691676403840b19d6107455187d52be21d9432b8d350cba34a42ce87af0cc218e43a894e1101658f41fc817123e634642fb85d890170b3c1688774900f1d9432b8d350c562d8a3b2c765154610746ac84090fb21f1467547658eca577c68347538896114c3a94801a82e14b49ed47ff8d362bb23fdc70f1a951fe62ad800a8c8363b49fa859f0c8217023e1d0db0b0e095412e93d30fde1fd43c887cb06ee11a486d8587087e0094c71853900a60404a6f4799810a57c23b2c6370c5218cc5b18d35309634623a9ccf72d16354a3a8c7150e3257c23a7cc6d08363ac23a6c5a123fe4d023a5c3db02d11d1e1c787451202585239ec7a507820f0c0f8986e83931a5c27781c88e6721fc1e9473188263f8a393c38f0de51c8ead98405082636e2379c80b199d1bbe3778ecb0e923b3a377c7430e8a3b22376d5a52ee51bae7668ed30e823b42374c08900ba03b4a8546e18d3e1d2436946d78cd2187c30d82350f3a1fda36ac0e90cce1da430f861b27221e743d096230fee0ebc39e46cf8ec64eba24bc7cb07f6125c1ff46cb8a16642c2d7816700ae013ca5646739c76181457c46518d36585495a93068c9f1cec39a837f0ef1193647d87808c8f1d1409344cb89963d247a546418d1a5cac34846098bde047c9b7432986520a0a1e9c3b507a511ce1fe83ff070211ca301c38105c117a6aed88d289cb1d1427245e187725d0a2efc18924220994bf798588abb1a6c2ae45d58c7258522bdc6652b4515c633285a727d11576493892911aa238cc8d455591c64c1a231c28d11aa21ec231454f81761e84b5545198bf65d9a27fc313279113f6229928a89f74aac39d44e592021f9226ec58f0d2d01c635180bb02fe52b41398051069e01c2268c7c70cc21db43f744cfb29a52ac0c69452899b3f347e38f9b1dda3edca938fbe899702647a48fff067a4032020c037007e010478244c9803a00b40b3448787024d7a22cc0d32c4910e62948525229910be08080b2883f1d0cbac430186020b6a1f9c107295d0fb699487f287d717c40eb84f487c308e41c0846883af1554289408f811e075a1e4c3132e310ea635a871c872b0494b1c437b8cb61a542ab85ea86e705742e187a50b461694bbe83dc86e31c9c821842886d70ee4c2a978886d3642498643658b5e16b48d74347afea1e9a03cc7cd05a2480cbf281892fba1e943d185ed0bde48542b1823d09ba03a4c05837700f2099418743458eae1f243f84333ac325a02196d7d51b790c8e2269193110611f218cd6d91d6d0c5e32c980e85f700c4195833106fe551a174c50b26d10b36016801b05650b1e1a286b8858b1d5c3f842c3830a0f04b0842c18eb64d4a15fc4c10b8d09be1dc815907b9081620d826f040a4af43d787b11b161ea43f887ef0cc6283c506866108ca03a462984131a421074575844504ba01fc5da82bf0c6a38b215fc15d03a109be3d787ad0f621eac3d48a331d2e39cc6cf8e9f146a09bc69d82bf160a062420a8c6705a246949f385ef2ee20fe432d84dd2fde01e413281cf28c60c3a15fc7ab04de105c69d426f8f561eb474f87b11b3e1ebc739826f2eed0a4e42e8fa084df086c16b826b87724fb421e990508dd099602a804d0399086e1dc9770840b1eac1028e970f56086c69d963f0f561eb43838e9e84371eac3d68e9f04ca3a8c3d88d9f146a1ebc7398a330e02319c20f83b90312086cbb8825d05aa1ba40e59735029209aa134c43d242909963d887ab1b3e0ee451a87ad1d3e1ebc7398a330f5209943b387650d525cd4bfd826f04d2319c16883fb07fe10f490a937484df0ee40c4821b2ee2097416a81cb04d7056401942698f56107a132c7ab14661ebc73987b11b3e1eb474f8a350efa6214bbb821b87720624bb893ed0de2471c2f542058436081413295790f62364c3d78e6d082634c41dc841d27da0582132c7af0436081473684db0f62364cb1b9786840b1db43b787b10f5208144ea89d32efe19749b984db0bd617a411c93750b5646841278190840b1dbc3b682050cba4dcc26d85eb0312634c7aa9374840b1dbc3b687af141a283c10287ed08ce03a48d0824f083a2baa127c25d0d2908761c7988f11261e0a102c7b10f5e362c3d48413083634841028c5284371ebc3d687b1145e365c7488e6f26e60e149b984670cba5322104c209174a04ec6884209827a04fc5ad41b993fe06e430286071c5d07e604b806907065a320f7d75f31f5077e52f8aa283bb025c2af945c837327fc73d89ff0c0638e20c3c187161e2b9c2fa8af6836708dcba541a387825faa0c3c1872eca2b720c3c60115b105ce3ce87a507f904b607182da824f1a6c3c094a30d6d0476ca198fd01d102f603480bc81972044c6c40c9b18e3bba063c1d3084e188427b96c0818b0c4cc7340c391aa1a74b9740bf86461cea05dc50b0e7501ce122838f212a4274390908a80e302b4069810523c20cb2030d1df0c6a18c4726405bae525c7c72640358a6614ec00ac1050159))) (q (q (ReplayFast.packedGroup 6 0xb9622684cd209a3fc4835905f20ae419c82c819d05ca4e0a266c08b03fa04647fd90a3216e421484c90ab2112017c241804307d20b94402444d9f6e3f3423c8fc6842b05a40328069126613320efc443088e05a412389ff114a172c21f89c30d1a1a444fc845901ca08b41178215129a022c0ef9029290e017c08d8823015e0d441ac884323a2453c88290d9227e09b440141df887e091c4e1868d088e1a4422c89f901ca08b41178443114a27fc10a894d1fb2330c2f581690fb6001c1ef87d1080611344e991891fce08047c580af06a245fc39a91150e42077a4e9c8a50b96111c3ee8fe9207a080408b8cc51f1a20d40578351107e460488b842729b9253666185eb0fb641fc83587dd000e42043e88403089b1bc42c68778842b1a444fc822d02d208547f881a11f59085634889f9045a17ac11782150d1a05a42e5844d03b208242298fcc889b240c7e68f9b089a046c0f0845530e1240e09d813d19e511367f386131fbe16042f8424793fe19ec45285cb088e110c21f8a0d048e270c346869113f20854116822f0cda17ac66189030276274c0b48fad1f9a3e6c7f3844d1bbe184c7ef864babbe17c2226c44d03b2536ca91864a92072c1456581d920d64ffc8004247941a27fc45285cb088e110c21f865f0cba07d450886971442284c1228b0503b2091cb7e8169129a3eb2123c24709de210c77c82031eb600dc02b8165022a047c7f8890323a2205c207806e94272884508843f114a111c32f81f50cba28344ff8a132099288621f865d14422832508c8a5087e1974223865f141a27fc12f810d142228862088aca942f150404f4a118cbe197422c846f03ea28448358a1383b25d72508d75d03b2283e23a9066941b27fc4528443141e19745064a0f93fe229422384430d2227e4117866d141b18ac69d49ff888e110c4ea49f9b1a6097c34849d5a62e23e24e9c59f236217023fcd38b0ff252424e5c41d1a71271620e8a969387111cc6995c70d2126d64da9757027a04ec68e49b595ce298c0a08aa6914b10fc4a084471149266644193f4929b04eccab4941929a25024c6c63111f125c667c841115912586bc78d44929b111c221841312c224744a649618826111c221891d2bf618c49ac8b56929b57ec9ac8d1292934a3cc244941a62e111cb63935900c124e66f28631171924de922835a926318bc31b8bce924b1134c5a4921976618c4727491f88a611345c0491d8c6a56c248bd19d28c9243ea8491eb03e1242e734862d1d6924262858538920b104caf94901ac8e357247cd4e711f210745b348f98822539a47bd72718e923ce2099676919b3ab475896b51d6d22b6363817f2795224e3d188ac8dcf104c68144998fa2169c33293252aee1fcc449846508ce186c2b0939f09321cb40f89403005a1b9c359870b0ee904fe4668b83027e2942466c14102762b02038c4b500e1231e3298b94918b10142058cf891835aac29648b78b4e1994abb87c9273e17b2119c23307fd22ce0548164916308d41f648afac1a59ea456c3ff07fa619c23948a99d6609245f448a5b09e194c346939f112f139c2f548938b4e1994abb87c90fe6595411a9508911f1074552488d9ace6072441d84f0ca6592243fc757264921de54f887690f7114cc514877962e10446a748738f3e1e9492a466b8cd65112434c8650b85219eb6c8ea490cb052c0ad80328ff3043c3fc46e18f661b823e6c7cd25e907ce07d81f2834f069cca2486381f6558a21ac7b50869141e283992490c30234c79485f8a8e2912127c58f049d0fce03283f2840b19ec10243e187e20f82180c375060121760e098a690b30ddc92e452f8ac214ba42ac5cd1395214e034898c90a31f6cbdc48378faa20da426c7c931fd212604498ae908b167cc754843820a6442420c02b28ad0f1e3e894f280470f1c011483b878a600a41cc9412e1d20de3d58e868cd35f64bed41ed8cd207b2417c3c32dbd20b639a873b0aca5662415d6312cc506ce30c81b2905301548fd482786ea517a412c16502d2015ca0b4823843e631240ec2dd05b60f7c1ae924c90331e74ac248118b025be2403c38105bd1d4e0ae93f48e63055c9fc452d8a5a3504398852d1a821d4c4038b6310223564ba79628902b131c15d97e2902314b46a087530a5a20446a0871b181a1cc4ba78419154520465b188078a5a18c46a047fb8cce4df23ccc7450c991d962cb95e102e51d4e3178d068ea30b5414147318c5a3462296c52d1ab21f643a88d570eca18e42968d590f7e356c3e08d530f521cc460685d90ff51cc6296871b1ab117663a28e612c29167634c86b68abb62dc9a785c28a5b58a42ce87d5138627142968d292be2102c6758079010a1572296c7310a5a34642fb85990faa57c42ec817120a91cc62968d1904b218d45b145d9881633ac3ea95f10b3a356c3a88d570eca18e4bd288c10e8a1d4a296c52d02b612ec2e4452d8e6214b42058ceb0faa57c44e189c50f32201c2e181c50bb1201e3ce87a5232e0b2c1ff4799881633ac3ea95f10eca08c42ce8d5b0c721d446ab89c3138a534ca0685c3261e465c90580e70ace60b41658d532c7a1d1c64a846e8e63102ca3f8cea8bb31f54af887070abb16746ad87ab0ea2355c3b286391aa61d14b0a892b0e2620346a5878307121572296c7650bb2055c0a5815b0e62) (ReplayFast.packedGroup 6 0x4c5c09f81d5088e0414c82808f03121f440e187a5078a330c2f7865d0cb603a40ef80af025207320efc1890396573c025816c83ab097434b810b2b9d070e9f69771070211bc3fc92bc811f06243e8859f108a4fd427096fd2016052c0479551112504feab98970811f5fa4a5a81652fde1224c78406f8ece4eba01bc43f006e6414047938b00de050409f419d8be260ac2f7414183121f44034806b01be17bc23787a51bf104fe01b9905011e1a3434b938b0cb60974037843f28fe048e05781890fa207340918129027317bc09bc17307022062094c4d3031201ec076412383121f44237817309d617ba082c9af082627aa076c0d92fde04a2057c43f2f8a111c22180af10b211bc92283812ee20f14c9f957506b502be0c48447088661acbf297e910a605b4c9f95750032209c1ad406f914a111c221843f262e20ac03780af03b256fa065d0d716a502be4628cdb082635b204fc91f16d501be01b843f320a032c452844703ea41ac0378353141d01be01b843f114a111cc8281f5019641ac0378f5b06ae283a037c037087e641406588a5088e07d483590570886023c98b907d2cc20b8c41586970336172c078803f0c4e59a49fa81c5037e3be47f8806f07ca0894a7f408f887e22942238037320a07d4221808f013e02bc98b810526c203b4995937320d61bb4bea845308aa104c66d4105a922413491c847720d503b60c49361288e17ac7ec98750aae5fa4a3184e9140102be04f843f114a111c01b990503ea066c33d85cb20ce02bc1ef81891fe211d423d906b209a4d8483f85eb1986089cbb8864b02fa0e0483d883d08de152c4679980815f00dcc82809f087e229422381f5015e419a065d433265502be23a847b20d641349b0932a813f00dc0cd88a5088e110c06598d30d22511cb03813903fa4dcc076818903864c5c082809f2272447c89a8f15045202bc92c966110561bb47bd835d05c6048a082c037019603b498b818902722294221809f026e44e204fc037019603b498b818912d2581ca648443013d03b60fe8139006e032cb0398d3011e066c33d88a50b96111c22183350bd6192c0a0834906ae0d4c104835d020a13a40764105833a453a076c1d31fe607540ef826d027e208c81d8f4f1dea03b4082413f906a20f492788cf062a04fc8ac42098bd6155ca2380e90032009c0b699010b1a0eb20fec139006e032cb0394470d22634c0cd867b114a172c21f81fd265617ac7ec93e70aae192ca57873b028221641bb92bd274e1e348d29612828344e489a8141203904e601b80cb31a610fc09c889703fb06244b49315257a11aa0ead1152022050611181d4827300dc0658691033619ec45285cb088e04e4057835108ea05020efd0e3200a0756309854b2a4a208a0ced11121c240cc1369941104505068ac914f220a088c309854b0c922324465925310c2208c78d91c9205104e601b80cb0d22074c0cd867b114a172c19a847522b2088c09c90290bd6208c325883d229e233c09fc6130a96192209ccf810336062491b81c3290e3c6c17b9292826f184c4154135852a0a7c01941238c8a1ba2082c08b0c26152cbb18ab900ba3bd2065c68b0cb6197432f808f006e111c2219317020a072c0e780650096042c0b68027005e048c0748129087e11ac22180cb2cc104a63e8922932a104162219317114a0624b3486271055032e1cb97de811f00dc2238443087e167c9fa86412dfa052c32f8843011e019c0c485e512d20f2c98b8865105209fc1ad92ed013f0e5cb30408fadfa190434584ef039d011e06c846e808703b44d64037806e111c22193f5108a059408f96fd09c64c5cc3c8f22806f091c3ed89ff114a111c221843f066a05a40ef865f0cb607d406580670bc6010c7d68fd70116018c01b869704063edc057835106b20d5c42182171fbe3f047dd8fc71fa61524242835f04da011c07c81d528f500de031843f088e07d47d68067066a1164345825f23924f042378fe101d6043477694870002150c7e3803704420d8c125809f05ca3f7a021c43f088e07d422181690fb604fc09481d920ea010c22c93c1089a11bca43404380c610fc2218447027e04a40ec894b03ea05a434b8203015e0d441ac8357020a03a41ae904d20f6419c82f905701f2010c1368137048204d4047413780c604dc54b82430272023a09bc063026e090c047412984122b6c0a08a9a819710fc452844703be197c0fa844302d2091c3ed89ff0b96032c235921508de49141bb83df04be0d741c28697040602bc39c8129027e06740ec81fd04122bfc84690bf0e4242da094cfb71f5a3e6c7e38fe91fbe022c10b811b01f2153493d40cb887e229422381df0cbe07d432d844302d2091c3ed89ff0b960cd410a869704be03ac0838101021a521c2268fad1f363f1c7768001025200dc7df83e905da536c41980ca889b114c09fc903027e2a4a094cfad1f363f1c7f08eed0002088402f8363006e092c7ef82e52aaa027c47a8fe90a86207c7eb92532f6e124409442e58a3614a4a718fd28497148450b4215887e229422381f5088605a42e591b304060244057835106b20d5c4218105042a03a41ae82e507061ce42268fb71f5a3f347cd8fe91f763f7c7e0805f04da092a226c19d03fa428c85b908d217e109c3908903158d06768268ff120f6419c840819d2d3d)) (q (ReplayFast.packedGroup 6 0x12c29143e98b4e17b21e9c28d24610f2eb4486350c662e7a1cfcd2f0bee347a1b1cccb19ae33649188cd286bf16842d7816686a7151cafb4349888a0d6442742e58dde1baa0fec38b05120b1a0cfc5cd0b9e4092099c5392a7a14ca061c44701862ec40308627178a04cc0cf8bd88267110c2238001177610fc5c680c3176204cc5cf81fd0b322d9c1da897f130223e4a4d95df04ba095431c86570caa03a45f5845327421a6434e8be5063a02ea0fec7b517d6077e32b95de833f110c223819f16cd04ce22380c30c662ec2061c0c3088e110c5b3897f130217042e487a10f4a168c2d2840511f22dfc432965b026a0214165828306920c3a061c44708862d9cb2d844701862e7c3148447178a50342238bc50b42077c0fe897f130210fc5c6844316ce00045dd813300ae10145bf835305ca21e41e988f9050a052cc59848b21965fbc19086b130d10d4e225845317d60d363e586570fe50b9693c919d0b42628c0e996672ab22fac31c87b50fc5077e223844316ce599422380c3173e10fc0ef802f0b46122cc59835e83bf111c5f2844311f2111c0618b9f03fa110c5b3843f171a25fc4c0800117760d340ef8be10f720b941a985a106bf18a45e243538f960d342e187a710ca09f400983ff08ce11948d094d30d2d0b9634f83b517d6114c3a496c106e21f8427c8927178a22142d080c710f5077e223843f05a21f3c1fd83ff0302061409a82e503be48549dd42e589a20b921a6c7a5078621a2172c7cf05a20fec1ff846708ca06040748135073a01fc18740c383fa111c4bf898108862d9c0008bbb080a103c47c8b7f167e030c3d487b90f6a2f845f582d1069a134417284c1095e5fbc1fd846708ca03a4bcc95928187110c22388f916ce103c59f840516fe25fc4c080c317ca12cc2e085c90b461694432813506425ef21a6c2d10f9e1aa441d83530b8217243d285a3069a21921a9c4c1095e5fbc019834d826a090e19082828187111c1218bd9088623e45b3840f167e1c645f4840516fe25fc4c0871f01860b4425982e5a82e17042e487a10f4a168c2d288652ca204d41a8828281871a745f087410186238447e86d10f02131c2b484b3010a13d2061c0c309665bea150c50b275d092e2d28164848f16944594243888e110c5b3840f167e0a84111d8f90f424fba0fec44703fa2f44a0c96d483fb111cb6341c386421ac4141419f8e26596a000c00112810676279853c82d3101c60341418ad61e1a09dc59f27ea63c443284890b81048e3138b56820f062482a40eb90960a42057d7ef00661ac4a5a405d896a05fa000c001262e2294223844300ba10140fe405d881600062218001088e229498b805c811f338c3158b5280bb20ac31580ca80831f2432e87f3292200de11783ec8043197cca74001824616340918001088610fc346938b0cbe082437e802103125f94372824680431c04a654001a62e048c000818908866472000c1230fa259bc32f947d087e111c01b812305ca050422c822326e6110c0b480af00421f4445285cb066a27e40e1825f011e18e432d936100d6067406680eb02020434201879107621e8c08384e30e7e1dec39d8311069a5f44121813b000201041a98451089e01747758ee51dd23b7c2a0890c80bb01740d5819f04963e621a9cee703563e52172d2eb0245090e53281d91609050609181410b1a6414091868d0d2e196c12e8243033a0e0c3c84141b20a048c223843f028259bc32e9361048308241fc41c382461f4422385eb0bde19749b08240828310fc2218447320a52440a081c2815f10fc05785eb0cbe1974123c7d10bde05cc082846e84870e7c1ba94bc848310fc0b9820988de0ddcb2c40af815e138cb7e40af848e1a5c120843f088e1f44091966f0cbe197431c80af0412097c90a840307624c5c1214209848e0904091966f0cba197c21f82090f224a2412097e484131a5c21f865d10b25f92057c037048e1a5c120843f114a111c091966f0cbe07d432e822900d600841ef8443066a0b9498b825d015e138c7d3835310b246e47d2845304110d4e7cf8fab03361df47d1835309d63b821a9c36101fa641c176887485cb111c221843f04be023c0b480eb242a04347708f8f1f463e7c7d281ab05da0db42289234848f163409142438042111c22189b5027625248764241824659bc221819d07320b3c1c187910d1613a498b95cf29950676091966f0cba197c21f846f033908a62ab846c844708bc23782158b1a4e2a0cec1230fa205cc902871905b5048e0ce947f024508264e68a46824710fc0ce9905041219740a084470886048c0e141df887e48e449b41c383be009c1e281c2824710fc0ce9905041219740a0865b04ba048a104c43f114a0674c8281890d1a634ca2385eb19863f642ab864b0412070c06c846f27d908263e887f3257a1194a1d873b13b504ee223844304121974ae19957176604ec68f4209888e08220cec443088e229498b819c84131a444fc818f045e65520fecd390c562d9a0eacae70c6a298a0cec19d08261044581862b14c506760ce8a4d0c562a6a0cec9d50c56272a09cc02f003e05b2094c7a30f42063409841078fa2067424897ef096e02a429e41058fa204e2047c447020e097a010c447088610fc98b8105027e64140c4808f0252005e00b802100ca469a094c43f0886) (ReplayFast.packedGroup 6 0x490c27984eb0e1e1c2c23f81cb087a1114154834904c614f43468679094e451488d910320d23dfc3bf8619067210e465744a7a9b24e747d481151ded11fe13897ed290a562cb5d8267304605160b985c505ca57c4b2196450e921d0c2fb8e82808b13cc41e88bb106a226c413856d072609c417e88052fda521402682db01a648fcb5d82670d6a066c073982306020e8c2758045228a446c7e480fd0efe217c45995a70a3611fc28a9142808b20d444d86b509d61c3c38582e5028a3f542dc80451166129c23f84830a3614548b54145844a20d4418889b24a6017c2a388291f8a43f408b85b9008a65240a284a701e207ec28d80ff1ef120a641e88bb24a603f43bf871f1e1e17ec50e4827872609c417e88052fda5214ac5804d05b6034c91f96bb04ce1ad40cd835d01ce0f7cc118301074613c427984eb104e45cc8998fdb2296443c8b080fd022e16e402282250dde05dc2a08835113622cc253847f0a361452413c5d11052209c8a0912d2216459411280fd011a150cc974829998a05f41128fce904f120441a883d113622ac45989b91fc915b613882fd100a562c02682db01b20e8c0b8806509d6128e3e885ef2a261e940dc439384e20bf440297ed290a562c02682db01a648fcb5d82670d6a066c1ef8301074613c427984eb0e1e1c2c25182e50726209a251d7ed304652148c2913b22b63fa488b91770a8603f41128117011a20721c9d823290a20a44298551044a128c7f091372226045c04683931039128e2a894850efe43fc7e39129011a045c0228481103a05dc2b688351136128a429d1530efe447a414d16f0efe44ba413c41b18f11f768e993a28e4344ac4dc91308d130e2c1c88cd6825f224c097468181e203ec7b1467f9d160e4462e40638902018a0dcd73530f5061e0dc81868b9f209c84e412f825e4832110c67f0ba208842e7913122e21dfc8bc467f80be1a042eb918320fe462433f91388d0345bc83a9177225e19fe04583528a2f145c2eb85cf228d145e8a485d122b10be633f840b080e316a149c3e50cfe11d428b8c291b6a0a4c17c45178f5e145c20d85f72ece309233fcc1b0836364228bc41b1831018e031855124dd0fbe3e7880287470e8c385882887470bf4138880505b6039c1d1867b01c6562c34487cb0fa219dc3e2879b0f3e1e741f7835d01b25fb4c1194850602216427584f309e2145ca0b88988a2f1c74133867b0cee216c017849b0a42483428b8ff30a3663e443a88790d02225c390808d0cfe4adc3ee467f8cfe40f4429903090b719ec032885b113321e444b847510e9225e80d867f2039216e43285c48d130fbc1d182fd04e2201416d97ed3046562c27586890cf6039c07181050fe219da390d00f20261c84808468985fa09c40268859100a562cc1183ef10060abc1d1867b05b6038c180808109e61a2422382628d131a04344915508f23ff2401c3b907f90fde38783fd07720ad21f7c3a305fa09c440282db01ce038c06c97ed30465214ac5830110b213cc278804d00ca4a140e083f707de06040c496bb27ba00cc387889329de20cc29087f722aa19ecbef8fb532b6106cc028e6a87470bf4138880505b6039c07180d92fda608ca42958b0602216427984f1009a0a1415d806d00ca225cb5d870f04ce1b0438583a3250a0fdc1f781810312224c019852129de20cc34a87f72fbe0884401995b18aa17dc638480387220be442d919d08360c6446643a390b20bf4402958b009a09c444b96bb0e165fb4a4282670d6a608c16d830109d613cc0cd84f1026e1714401889d203240747c990172042011424085b9094a226444f88a111860e8c305841b189a1d04625489d81fa229444e88b90e3e11d481648a588ea2292459c5b9008a1292452cf95204a40a4811804509024eaa44bc2fd04e22014c11830110b24adc0e0889708ee11ec80a48979fea11d47fb480585fa013440246818c72225c3408ff8912f225c81a45198f5e1462344d01b1fea1a2480e48978d063fea3eed039206a3fbc817900f1f321f742dc84271ba5224e3d388698b5e21a2447c7cd0b52586a43cd03b206e407c390903e90eb409c80a90290e4240b2434c5ad006521864308dab08363082430c40b080e31d21a3c347080e106c5bf43479652102c59f412f805e04bc1a34859809a0bf491f80d3255e201613886f91009214e0318352908711ec85a48338fe219e2414c2fd009a207a2a0c5430a8e15048b6482783e644ca411d9970d29207e1388805a5ee110c15a4803a03611d481347f9883629223c6cc81071e2fea390c77f04411c7e2a3877f0ae51bbe11294ea8dd7070408f921903251ba617a954a84631a5c118868c8c9701bc32746498b7e4712322d2eb0b1a5efa320c7f31b1e1a42309d575326e1b1a2f8d20709661604aef85a326ee13d22f1c0e50a25172e209888e8aaf2c842088d5c844346647598e890bea399a10fc6b106421cda0d5c1f320cd05e60d5924902f1085e10b821f0432089482342178aae085c1108ff68aaf3fb47f5454ba3221cda2a4c1a903423b9a291cf9503623bca290d519087514768d4922307f513a62fb8e34899b24c45ce86311c35124604a959a886f08d421b9508891318d4622409f813e247c5c74485a1923da419c90d088db351c3218d2288a31abc3588864889f1474392444d80ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c87340cfa37e033a06ec43d07d9033e381871b0e2a037498b80ce81bb277c203899a819f033c4f284071341033e06f80e10ef2037423880cf075a01ac033817b13b227444c4874521f2408489985d1227505ee0358455080e265c4c88745200e5c1c8a5417785d63c0a09cc819146e5afc8df97c4825f1d043c04115a76a1e849f440ff85e63c2a07ec517205103ee2d0940881f31cd439d837f318502e62278780816f119c336408bae2e33042fb8cb68113503cbd6405f850e2d32022c0932b890036b8a846d1a61002643898508007000c1ae8805255d000e00182fd04e201340048045304500261d1817105fa09c40268009290a62a437c83ef0569002627982fd00064adc42c80090c721a5427583a302e217ac0cd84f1009a09c4032800d0e061b8c37c86d90dbe1fdc15a815d02aa0f641f7843d125a0b6406c80e3112604bc02f808901160f948a2405f8116017c05b868306320d1c2068488816f0f9484f408b8bae0be2006c85909d60e8c004822709e6000c0cd82fd256e13c4138804d00ca0c04ac582db2fda0f7c06c80e3022a02242a2805f0bae00340be80fd01f620f484c817b2121017e02f80fd03c1017e2a2822700be022c83c81ab209241743bf808d236d02260cd82930552022423d90b08113154c11385d7001a05f405b80f9107a494c85c88ab0691002627584f3000621640cd82fd256e0e8c27882710012146c04488050602562ca4282db304602e407f82a901f211d48504115841604e207fc0ff022a068c0bb847b226d068e23b914482ef15442e8800db25e00349524115a17242a485885510902109207fc219044a428205cc171020a04dc07380e301b21cfc95b804d01fe02e410c8225042e05dc85281210c32068a07fc3df256e03fc07e80fb2132424c84887dd137103fe95b8171020a039c07180d9009a03fc0aa8447055d03fe0cd854707be022c0b8805f009a019407f8139109206ac468924d0efe22d408a85730cf6079433b86710f96505c401957483cb413c83f886320ed04e609081a302de00cca0b843d0271022e0459260834f18542af982a8113002428d84eb09e621640cd82fd00064adc1d184f1009a09c404486e30df21b6436f82b502aa0f6407f81a7230e46148b990bb22ca3e243d385d1043212040778525254a45f429f86153055069e0d381e503e645a42948f8c83cb45842948f86834f42bc2948f64811313ac279800310b20bf495b83a302e213c402682710602562ca4282db30465fb406c80e301ce04dc08281a705250026279800305fa4adc138804d001208840f2808930465fb4149d15708ee42ea110c00310b20bf41d18171009a09c414282bb00da019497e98a905b2486cac580d901c6039c38186e30df21b6444782b5217a05741ec843d112620cc8ae87f7052622320f2c00903ca13ac279800310b20bf495b83a302e213c402682710112521416d98232fda036407180e7026e04140d3c221034e456c23c90be834f03f41ef819b02ee069c09081a30c3243040f991788347068c290920c834f03f40b8821706a6069c2a18842834f017c92692730236494c83c81a720a10d4e046808b20c505de0b8986b07be066c032849b0a82113401987cb022a048410b8823249a19dc0bb42218b9e44ea0f2d48106ea1bfc18341e181f6424a004c00305fa09c402680450e7e13cc13883010f2200220bbc08d01164182004c04d04e20bf41d1817110b2562cc1181e1000661ac95b830109d60b6c082813701ce038c06c83df290a1cfc279819b09e205dc3e587f710061134419849b3032183430c8009044259e2004c171042e0aa4004847b209507863e283f682ef000c42c82fd2b160e8c0b884eb04e20b6c082813701ce038c06c83df30465214180873f09e6066c95b84f1009a1c7413382e502ee079434a86790c1a186410b82210552002483e907320e2412c2e88551090203e4952400980be022c08d9243106a20f4929883f115607841a985510692002485c4353a21a109c8a2434980be15442e89355001242a2154d09708ee4472110d82302e2085c02f8547044206ac045811b2486207441e80fb1156426484989b9212106ae83281ab208908861a9877f083626720f2c677224105de0b8986b256e0f7c39f819b00ca126c4328033022a0484b438217104605dc33b81e5107a08848aa88ab1bae0aa48b8884722f50aa63bf872122710796755874e82f722ac42a414581ae10f423740f188162fba044c271008b1be41ed82b4800709c417e88052b16608cbf694e104e20bf440297ed290a562c02682db01a648fcb5d82670d6a066c1ef982306020e8c1c98827008a17442a884f30e1e1c2c172808909024d5445188a724da226c8e888b9116605ec0be8003017208942528fcb1f86180438f408985fa2014026827105b6034c91f96bb0e161c3c2798827008a15441d183930ba215b4bf6948504ce066c1ae9823060213c40a282a9069210e47bb91272232022407881e4887319fc39386f3071631e20a2d58b04e2608c0b88144808b209c17e88052b16013413882db01a648fc0cd83df3046521418083a309e2011427984eb22be449489e8fd12212151c07e81170ddd0116413856d07260bf4402958b009a09c416d80d3247e5aec0cd80e701c60f7cc11948506020e8c0b884f1008a) (q (ReplayFast.packedGroup 6 0x5214bf68736942f06342394a138d4e0b6c0094a11830a11741fc4a0fa4ba0fe2506ce4f0bf638ea502d65d174d2806c4e853693ff072c0e6807f2a39162eb9286768af3162c2bc80e893eb0354072826293cb47a4be748438f96119c42140678882019a467c8cf15de38c24f0c9e11c6617fc57049e18c0a17dc57849df8c662e624edc4131a09276630385fb15e127568f497e8919b5034466941693a72c1c3008ade93a312ac33649cf883a2c224e6c4131541272e20e8b1c938f104c69349c3a81a5564c72939f1dee073a4dec63f224126e6018801f056526d6aac855f082d0a061408738882f1684c85400da3f2105c00649b18c5a18cc61d49af81a25d124d6c7a10b8526ae23384650af916462d087a68afb15f42c880e893435e4c722499d830a0fe24cdc46501d1265e16685b088b7116c22e80e88a8b007c2a2490382c6240a4c8c9890b861704257881c9313168c244881d098217224b8c6ad12e125fe33b82370c4125c63d086ab12cf20742e146f18de217aa4b1d8e90b8525764ae8a970bfe343a4aec5f70c0a2a62339c6730bee17fc574494d929a39f43038af8929b17ecbc2480f84b2203a4a5d2f71075252626887eb11e9250e09081f69283190c876493f8f4a171425d93de926f24dc73c85ff161924de30385fb15e924ce12e800a9263021412c95ce923f1974320490d8ca65a8a481c151006523d64498879894a21e2468c6970d22196425248cf8bfe17dc56f48cd89562072465d7a1049d23261e2987688db11b444984a4918b107458a476d8eda03a245cc4131a4922d62098b5e9167104c6a6483b907660a2455c2a304dd229e6e38635179122962098d488b5316a439348a38242059a1f4c65307d122862c38696913f0c4cae9489d8c725e9a44dc15d2819107e189841e9133613c329939f07d109fe13f833083471d5c0d182c4912f0c4caf348938cc6581a1a4c72107b9068e1a481a2911f635c3f8488d91a6239cbac4879ab2603a243ac59f0e4d21a624485c28c8319043f748658b425034b3386572c91218ec72882490bf1f1c3a787a690b705749f9439d872e0e74074485981a646f242ac7f5045e4e32429c22d032d212606a80e504bd211ec18920d1087198c3f941e98a1607a2420cef121311fae23287ea907f1efc32095cc906b15a429c482da356488c3fb425183a207341288198905313c41874531859600ca033d85d23e6055c12c85c90d2e1a4402985310c2e019a059c1030165209e34d81fd813607f200bc01729d9124600b8490808b005c02244a3802e128a411c0171125208600b88688c83005c32041b9802e06e2228c01708a104ee00b813a815f005c0574135802e04d240ec01710c903b600b80ec900b005c41645df802e177a3e1c0170f8513ee00b84fa86e7005c1b94365802e0d920eec01703b90e5600b83948fbb005c9eb474f802e5542393c0172f19133e00b84ce80f3005c03c436b802e0daa08ec01702390b0600b82c08e43005c9c2471f802e43d2005c01700151b6e00b86da8de7005ccb046ef802e602a371c01727b91b5e00b933c8dab005c7ce4683802e4f4a33fc0172195178600b85e08cdb005cbf34619802e4f522e8c0172fe9173e00b97988b8b005cbf74573802e4b322b6c0172ef9154e00b96ee8aa3005caa94547802e529a2a2c0171081150600b943a8a53005ca314525802e4f02129c01704a5148600b91c6894f005c8d740e9802e03a2252c017234100ce00b80328913005c8cb44818d5e5cea23fc3c108be4fb223cc65727d111b600b97ae85d3195cb338af30c3d06ae00b87572926142c17481ab089e1b5c18e91b923e21b52227c7570a160ba49da82810f3610e61be82c48357005c07380d501ca06aa213c0170f961fcc23393d4884b1d5c32b81e5044e4c2c3ce87cb130a0ebcb33440d8d361ee4bce43f7a722187a1f2c2590d2d0eb63cf87a3077a0b148f289848747161c5ca86970a0204041088133003e472a1c9c6a9310500260048fa086bb014c1084353850a0f72004c00911b90d261be828105fa62ea0d1d3690346261218ac79b05890c060168f5285fb1e74c1581a726d90bcec20810307550aa628580bb0e721aa49a242938a1602ecc60861e850f005c43492570065089e32b87a10f36186c39681e4844b083c3d34221882614b2107c0172555082e00b86571eba19040f241f384ba62220f2c6570fdd078600b82972efa1abc44941ab8a1e1b520d1c6af270105f63b194b882f7195c348409d895e170201fc03f067609b404e8821062904e608f819281c360040c940cf8e92574a058c7412de101ae3ba87ee80d31e942e340678162084a032c5172055005e067840b0826005c4d58065088a259a032c017019e102c07084131356019431a89ce80cb0574b8d401781c2019c034881900d6033c2098065039e04e4a81801682731f2cbe2843d00ca038403381cf00d2206403580cf0826005e107801704b2481c4b186371361033e07080cf00d2019c09c89c7080a278440c806b041e005c90391f313ea18dc4bf406b80d6019cc364139819e0384b8d815d02aa281431a897e81c3033c0708139083a10444de89c68273033c070895d082626f449f401780ce01940e78259002d0386070840b083a250a070c9e108122572067c06900ce04e406740dfa02a) (ReplayFast.packedGroup 6 0x45d25e6c7d523ea032c31b93592c192ab63d8840b149e1f545e696690c6a2ab40654bcd8faa2f3406586370c565834a0c96309ad748740568d698b121a5a6b3c3830fe132761ee81592bae0844a4d4bd589ea1c1cc4e8532963b32643168c9c8f631ec42058a4f163a33d42228adc963b1ec42058a4f0faa2e9419986312e9e032a3d8c40b163a11143ea83330c5e583217cc7af0faa0be438387b080d301a41ee4bcd8faa2f54b304bad975a18b431a8bcc897f28ac0ae84be99eb0574a0d40dd8cba03742c698d081bb1f2432e80dc875f0ebc3fa49ef92ca27ba5e4ce8f0c562f22679c6f9096a20442c095d7313a31f642784f496e7322c3168c9096ab2d543148b5a96d731f468785fb1a252bfe679862d19e917c604287070be1293652684f10b912b3e24e9406956328acc90898931f12abec4e84f4949b170c0e881cd0b4a09540cc49e18d3a48ba25fc4bf149a278457f85c6955b1f54b30825917aa0214b3481cf2bde08ec34a86330b0222ba52dc5a130225562527c41d0816293c5578b7316d5293e205841d16e6293c31b862b155a50645584a5394a618dc3158ace94a729643148a5294af296c2fd8a5695cb10f40204a618d4228522e8cae50c6a2982258c4b10ba1356e31a8b7c93cb27940b34d59923e036c6354b73888a56a257ac63515e92db62c085c10a6665f43464af395e62db43148b72863f122418f94fa9aaf1f5420e98de949b4fbc5158a4d2a510afe3d282be923f1f2448f45d98f6617626a9c55f33a110de3cf8436919b25944664d4b8b0e14f2324c65f31a1123624686489a830ddc8dd46e980761ba2335c7c90cd527862d197828a3f1d0428f43c7805e0f1a011c02900450da62d383688bf327842fc4cff87726092561c62b19fd281650286010bf62e8a560cac10bee18145614ac1958217fc6e24d358952575a698ce0f29625b2c70a49b5882e1454072816f136910de3d284372ccd34be02b84c49a53033406c83aa9a471e942d285a30ada0f72661ccc30b811c9e2cf93f5108a05443934d218b1a4bac629868d10924c3a586cda70c5a3612580cb010c4a2c325ebce530c6a2f5a355c6ab2e75051606c81449a332f6c3158e9a975b39243188bac9a0f395c3168ea897a73a4c312862b17a52efe3128631177d2dbe5b786350c4e2dca5b7cd7b0c562dba681c7a52f060afa458c5a10cae599c45887f29a0335fc3168da0857f0ef448182bf0ba133de22995d899d75af4316979099b735fc31a8b7699b3399431a8be699ab2dec31a8d8299a3195cc448037806e1fca667c03301d2095462c4cc5adda5b9a661c4bb0956240c4344ab3881610745278631156532dea0b89ef0b8217242d18902995f5e5473a44358e8610d261bce250c6e2f6a56fcadf0c6a29724d8c9b1188a18bc61b4cab9a7e18b468b4acd959a17fc6fa4c9f9a0a18cc68b4c958b46129a641c1952ca616942e14c53a82e50642d09617321a12ac28a4aef805e1452423caef0c6e211a57ac63314a513a62748e370c0a2bd2612c7c704152f2e68b85f71a4d2dc65b785f716e12e4e5c9862d0c6a2f2a5c9ce470c622eaa4efcc252d9e277a5abcc5317262d5a629c63520052e6e6298bad0c662e6a629c6350c6e37fa576caed18a531f630085f71a4530f659b863718792f3e5e78baf0c62392a5e7c62d0c6a2f3a635d37327a24af262cc1d1023e073a629ce010c6e2eba61fc4b30a7930be25d80550b912076244873d02ca00cc25580168e7b170c39e881c941b2834300978a975335a46f64b4d969a2ea24d0d69b13411ec63d687b0975337ec5d44c25ad9e2eaa5f1cbe30c6a397a606c63516f1274ecae89d297e712ec25585d097ab56a4128c08523ea055c8f985a504a12f46a958d130c6634025d3cba71ae618cc6be4bb59b4a18b46c14ba78c5e18b46b74ba5acd22e8631683328bd71e941df936e847b08f411c85ea973b102c58ecb1d0c6218dc6b94b97972e2ecc3198ba0972f18d431b8e049707102c5324b75883a102c5578b6b8c6a293a5b1c40b15bb2b746be863116dd2d7e318862f16592d3631a8caa967318dcade4b1d96da18bc5ba4b1584ca0ada584c413190d29965328d6f0c6e2dba532c6350c662db252fca650c6a297a453cdc7114e3912575caeb3252311244bc3b7112d2c1e59c8637187d2c165ea86371c411ec63d787b11b192c0e314862f1d212bfe2d284a695f32be45ce862917852be631b862b1c2110de32b84370fe52bce31b862b1ae12bbe5df8629172d211e3158e0a83c7211c0f1865707d92bb631a863317392bae31a862d16692b8631a862d17a52b7631a95ac95b709c416d4ad9882657ea565c7290f96210c08e4ac788ce65ea55cc7690a252aaebe7816686b312d41ac95d6954f04ac1fe4aa591ea1984320491d923a5ab45ab4aa38f96223c3f8838308052a863d184728e5311943b094e08533169414c44ff862613fca618728921b4e5cb36890c854f5d44725860715c90a66153829900652a5e244896694db31342fb8c5894cb30dc31b8b2e94bf18cc5964a5183822062526c6a50d4e240a509c79b0f461e84239811f0326038c11c8a12948b31ac3168c48946f31bc3168c4c938b104c4e24a358c5618dc7064a338b3e00820e3c255038d289e2c9857f26e9289630085f71c0d28862298cf4943b))) (q (ReplayFast.packedGroup 6 0x6c4b298fce9c930f743d183bd0e5b364cc20872c9b8b5fccaf7472d9b8a152e2a5830e8a5f1cdc8d48e49061d130e39682c91b8912c626184b0859314bc00282c9050526663d383e70fa626646b74777819e036406d87769c9b348c2e3406f8d5201bca2c873a802b52b400a91e09c97385c2e34df588d637d2724d8411c8f5b6c1d581110a791cbe107872f012a0bb21f3c0e701aa0f9c1d58279061d38d624991cd2e8d152671a8abd08aa2c8a291c5490a4506a681681a91e3d38fe32982869b8b35f471f8dc507060c3a564cb1f15922c5c591889f15191dde3bb809508d629044d489eb148e290c7a694269c8b398c72e87491cd52e067318b811ba138ee71d96091cb1390e7288e570e8a394a6bdcfc31f963b9c7de8fc92a723f3a17dc2fb1af5390632780e71b2535f606980d50ef11cbe3b8820f0e5e03646be4e3f86f20eaa710ce21000d38ee73495eb1cc901fe03f8bb184ba073a5b7c40b16dd212e288849a852300ec03a881310960a44a35826d21e24644883409f813e18d471d4b7d96fa39043158bb09c773e4422984551ac138e63cd8dfa86ff1cec1bf87349c6f26a418989ea96eb05fc33f80f8885718e4b4e842a83ab2dd40ea4e119c2238d65908b1b31ba2c5a708c40b1c2138c6735863517d538be067877105ca456c0d6902c95eb2c7c5648b21151a509c5914acd95ea2e5c1e58acd124538b622c91bb061e1c1c1704a85950a18b45444e2594c618c458746058c0a07bc4e98607054e48c47274c99a09a42247fd8c9921312c460c397de94ab18b452a486790ce657c71292310c622c42712c1ef1635388620e8f4c9c37038c0688dc49c3312246614e178f424b842444e15a3f24482709d2e105820bb20bac66f1cf60c640ba902a9c232aec55b8ab524622afa707ce0f205206a478d4e0f835a06f477944cb9dae06a42654e0d9e3606dc8514e0b819e5b1a703c62b1c25381670281b7034a3bca702cff703523bea700d48f31bd37fe58b840b156937eebfb87349bf300bc6c74df5800e371a6f6c0e301a20eaa6efc41d1baf10245bf4dc78cde47e48ac4dc58756643a6e0c6df0e6d36ce39b91a9061d369e84790a70efe42826d2cae70c662b526d0c511082d28a626f84f49417282c2fb8a289b330b943c145f59376281c51c85f51445364e19583e69b1f1444c594d8b969a2bb44ef9231172d2966ab586350c4e2962392d7ad2dca1c926c1c30b09e91e663d987989aff4b840dc4d7d8d5e0bb48e687789af7142439d4d71ae42187258ccbe10c6a3972433c2a7164118eebb3942316310c66b6c831910ce18ec74646818bfe181c70341ff998a1334b63944d1c3d05e69ad8d708237046c0bc403f9df23c6c7928edd1e223c1c77e868103fe00fa6b9d2bd0ab631aa6b8c6a90b53580c2d480329adf538c3274a158d522852688c6a11425336e35386c699ab4b9c2894cad81b22b6a64cc36124f930eeaad82ec83b7076ca3543e7800a1cda1bfc37f06550bb639b8739012e083a07fc0ff21e63c1c17690d281ff43ac07f90c487c7015c555436f86de0bac1778f1486df3c2c17b90ea86db0db41f383e320510db680490ee80c71b34031436786ce0dbc1b6910697ab00bc00f8166979b48747b54baf81ce20ca5d1c2f705ea0bbc861408981123e825ccc7430c9905d658781751b512e061898cbc96fb18d43138bc487d31f440c483e8959b2b3431b8a550bfe2e8a5bdce3f0c562eba5bbc7cb0415279e4f385ff12892c0e5818e0d0c4a385a51aca3517312a5654a862915352dc65d9862b1c852db634f87492d6a17343684b698b9217042c6966f0c8a08c49054b5ba83224325aac0850b022f5208ec8430f96414c394811c95872d5431b8ac2968f2d1c31b862916952d1e5a3862b19590ba642187cb149e195c0f283f70ac21454174802f03e1048e5b4812316b52da631a862b1a212b965b486351a3d2ab65998627165d293e22f834c8fd71f2c0f245cf91aa23a4a5893cf2f5907ce42184d10fd6173c0f980e8945b12cc5b6497992ca25e43158a2c8f6330ec31b8b348a9b38646e044a1966a18ac62f4483a8621d3c37742f9a78e5d64241854d0941093eb4a96b509ee4a0a067c40b019e0be45bd8a4f049e3354315889b1b310be6222824fab6a033e0678b7108161ec452782f9155a1c4c25a85812bae19245728b6f0ca6613c1278b77015a006c0f88b79887a4ee25bbc71308864ee25b8c40b15ca2ab45324b4388ea1e0a17ccaad019e1ec420582f915ca29942218cf295cb111417c4aad819e293c17c88c782ba4fe217cc7d52cc21c4c067c40b149e2ab45e680cf03bf35fc31a844516ed033e3d88aad149e077c572840b179a11145328b6f118e4e5c27b82f90886033c31a8b7d16860e3ca0885b52899033e527840b0f622ab45e681df088a106c572844305f21eac21e80ce85f3362431a8b8083bf293c2058aad179a35bc66d8a4f08161ec45568bcd1ade0be420d81df1ae210f4067863516e22e04594809f24261c1c3a48b78819f293c2058aad179a32646c48c191ac21c1c1898453019e36026b8c4431559077e5b781df14c935be2228aac979b226c0ae844528362bca556d76b0f62102c52787d50d3a2ab45e696690c66189c31a960d2c62032c3299397118e523434784f70e46247c2b486ed0e86) (q (ReplayFast.packedGroup 6 0x1e38c843d08d6110c22283cd05c6001c079819b010a1c1c38d829103a207349cf8183019e1dc41728f4d1e3e3f3c8378039023201d44098831028608041ae8f82830710f422280f309de021414881cd273e074412a82170e0e1c4c003844303520a5c151931f0a5e4c0c0c1812b0b0214e4b55868d0a0a19e2148c0f309de5a1438d80850e0e066c003843d08d6110c22283cd05c60f5c1ed8057029202b41f380cf0ee20b947a68f1f21ba3e0c148833b067a441cc21912287cf395c72983e70c9e3944164854a89df03cc04282170e0e001c21e8443088a1c6c18584ef07b60a5c151852f03a207349cf822d030604ac28bcd71177913be21e844508861c1c0798085042e1c6c389830b000e06a402b81491cae394c01883e70c9e13142858bbc842f05749fa81d1039a06d6116855c81e7001c21e846b08861114079871b02361c1c10b81b5019e1dc41728f4d1e3e13bc14283db054a15240d88fce89df12541de84c907b9125608d8e2d03ab13b434b41b5842e1c1c222800701e6046c38d8443087a1c4c27783db052e0a8c1ea809f0a5e4c0c2c0868d036a62c40ea41b58b02130c6be868d04620a1404f846b2936502c98f8459092a07d48ec87731af638440da85168a5f1c7c7298e4089df1c4c10b8707088a001c079811b088606a402b8bd509921314716949a842f1c1c222800701e6046c38d843d08d612cc10b80cf0ee20b946298f4d22b63c7c0de97ba842f001c25d821707b60a5c13fce170b85085e00384bb09661c1c22280f302361c6c221843d03520f5c0a885bf1ca6266472b411b810613bc26140f38e36111408d830b02361c1c21e846b088611143898e2101e606a41428e1104c2085c28b884f1c19085e30280608353001c278821681e710f4222811b0e263884003846b00ae2f5426286cb01e606a40c38dc68353001c38383db02361114264843d0e262f5402b84c50d96059c092811f088613c470d872d0f3619d2079c445023610f4003805702ce047c710826101e506864b48d230b85046e222800709662e74b6340f388d613c470240078e36001a01ec03d035e06947ca403d9f6606847fb4007887a110c22280f30e0e001c067803d109e0214aeb83cb019e3d342358c532dfa320c71797ba807b1c1c0038771087a11ac0678f4d05ca45042218777007a0f6cc1a8e4d1f9e441c5c085b922b500f638380070ee210f423580cf1e9a0b948a08f1f007a03cc33d82e30236066c03a915b102e230c2da860a82371c1c00380cf05ca10f47a6846b0ee23c7c221811b07ba3f3c3d2879f036209fc57a411b887a001c0678f4d0e0e0b943b8871308d6110c22281a909920cc470d8e2d15ea4c8c7024007887a111438980f30e0e001c1ed811b0a5e575c98f949a8a5f0a1404f8d8a800f1c1c0798445000e14bc10b400781e61114003852f810a020c27984c38462097c34b400787ae1c1c0798443088a10f42f287d30a5e001c0a48159193a395c01480310d620f9c32787a72e8e130c289861509ea1cdcb0383270949001eb2984c91c3638b44fc8697019218e42c08007159914be1eb87070886111421e816302a21704a0b8e570f42168c1f3864f098614bc28945e587ae1c1c0798443088a10f4b7e88830bca05240ac8c9d1cae00c435883e707d6193a2f2c4c91c5a1cb434b87a10f36139c30445179f9a06846ef90293066521a0eac46b0a460752186c1631c3103ce389843d0886111438380f3019e1dc43bb82e506165bf4726843d019e3d342358443088a05440ae819504c240b48539857034a5e8c564430b819e01820d4d6fd02ba06a458d8b230f662b22079c43d08d61114079811b0a2e0214130830b0bca0c3458841ad837606b47fb45e5810a0f743cf84eb0bd5145e38380f302361c4c21e846b088a085c14283d5013e145c3e985e527ee07344bb89f510b24becba3810f1b05179613081870bc9145e38380f3042e0a8c14b8443088a10f428b93f7039a25dc42c8183041e364a28bc43d088a1c4c38380f30236085c142809f08d609842f285170192219c6ff451788861c1c079811b087a11ac3898217050a111404f82610bca60cc28b87a1177a5aacb508f591bbe657a2f2ce0d1c21145ec198445087a110c38380f30236085c1ea82971b26038c0c885ab0f4e1794a0f8bbc842f110c21e8e48823701a42e382970546385a079c43d08d6110c22280f3013e046c10b884f00fa02144518261030e3804a478dde842f1c1c08d87d301e60f6c1eb8443088a10f410b814902b2395c01886b107ce1e9c26f864f238a13d426193b528ee36ca10bc2610992594c0c3872d1c3603246fa87a102de35c208dc445023603cc221884f09e605d629e8b90823710f422284430e0e03cc1ed8175003a05643968e1b0f421e6c991811a82eb03cc1ed83d70e0e110c222843d02ea052472b86b107ce193c26182ed0a5e46a419398f5061e46ec3d39477039e179c27a41758992059c3968e1b023e04943cd811b8cea1b2c5c840f387b61c1c21e846b08861114b7e816302ba1704a0b82612ca61e842d18e17128603cc0418e511c4219bc13084f322aa385420e817481e711ac10b866f05c603241f380071bea47e426f90a5205641b478e80f30a2e046a72bc72f0e59394e358872e9ca361041d54e4f82c61b5a0d4cf1f0352) (ReplayFast.packedGroup 6 0x1332295c41709ee314c70f8cc50e865eb21a0c60b002a4fcc0ae815102c6152c22283b91ca652d4970852b068223669f9815d07720bec48182cb06861e749034341906e1f5c48c880d15f22d1cb78873f05da0c4420e83408a57152c305801507724fcc0a881631ca652d441b87d725c205742228da1082e240c28582c905960bb4188832710da14ac266486d8b42170408d88d123760c3a295c911233a10741a08a8f15065f1c545434192322034489886d2de20e3c8ca83410a562b5c3a28ad28a9710f430587cb002a11141dc88d9145e0a1414b82a31326272c52984890f4e1a6435c822709c22f046ed841d0a9625445804a5380561acca5a897912f61a6c11343499a46005c3d391e90691272e2d0859114a659f4c854993850a11143e583b902ba294c4c989ca94a725942c8940723d21c82517c60b0f960ee446c851d002a4fcc0ae8a2f0122033406c83ab1ed63dc2517c8d90c160ee400a844527e605440ae8921145e292e9f9815d02a2058c3e58445077212bc48182cb26b2125a257c4af29aa00d2517c41d14a524863e588b70b22105c24b82cb2cf9236646c8921050a00542228a4b132725e44c9897b92f618ac5174a4b8c162364490828514960a8c14b8015088a1f2c1dc891b091205443d3869927ea089c35cc41d15fa18ac52e4227844e1ae2525c8130029272e3e58489002e1c840c092f907fa119c0fa49578f5e1eb473f48d992420a8c30587cb002a11141dc89650b420d746fc81511c9a03ec9cc422791b2246411387d69243182c3e58015088a0ee49f9816302a205741ae891b012a025c176873b0e7e1a644bc8921296e10744ab49219226246446a880d0d6e1274c408b472de22be248dc7cb041e1e9c1a182cb09110d764b2835c802b111400a4915af8e1d14b788ca68da73aec7628de9199a0f24760463b85521eb43d589ca85531f5c48988d5083a18ea113c7ad0f5e107457840158e0e0052102c3b90d96142c1ee829706fe1e843cd96ab27d24e7c154986a802b10f400a8353044e08143d687ab17c5081630582270fae24448ce82050da61f4444c46d3844e1f5c00a89150da62f8c2e8c5d11222467448c880d149618d45748ac88da7245400a82270fae246c48988d52a1e127436989210ba310742e849219222467448c880d025e292c66c86352f8e2b2248ac60b002a1f5c48d891311aa0ee448a89df0d96142c1ee8285052e1ae434c837e9237107456f4915844e182c3eb891311aa0054a11828527e61b2c369cacd15d9089e383843d002a089c1a9c41d14b1089e3058499044e1ebc3d68bb90c6a38ca113c0150c161f5c489891911aa2394406822711462eb45c98b91114e565c24e8bcf025f04bcb9c8914844f089c45382931699089e3e583b906a61fac11382930e7e20ec4ef82bb08fb1a6c369435397262e44a1186cb06a5005621e8014822b159c32740158e0e005408a8bbd170a17ac4618119071e4f8c22989191236248c40688950c72465423e85692d21045600a860b0772250c41b87d71226244446a919d12422b345768bd715c239a472d8dcf08a643b4a3286390e7e045471d4ae18c6a2f7ca11950f050a127464e4acd906e1f5c488919d123220345668ae10c6a390cb788cb895c32f6c5748b88959b20dc3eb8911233a24644068913159a18d44cc8af52f8e114c8768a4b15c2277a57ac8d517c62e5c65f950f1496465424e856923c126664cc8dd3155e3732566c8370fae24448ce8919101a244c5648acd15d333dcbe3845321da277c5ee8ae18362484a566c8e911aa2f8c5cb8b512a1e46541e4849d0ad247845f34ac993322e3c5c58aaf8e8a5bc2490c8370fae24448ce8205979e2e4c5c397c715c2248200ac707155e00545de94b70fae0814315862717552abe00a8bbd0c16246c44a8919101a17ac46196f1232a1cfc2b494e10896623c11f8696802b182c455801510cf219c4514015802a2e444538bcf17262eb4a5b87ad122a565c48c84f7093a2034907812e802b182c4558b91114e2e4ca5b891311aa0054a87411996e218d408c4a4b9c765bc46528cbb2f8e32fa4cccb450c6a32924a1d4010436169c167986127cd24963c085690b9d230e5bd86350c4e2f0a2f5c5eb0c6a18ac65a48a3869a210c32b87eb08ca4f141fb487f8a160a5c1bf88ab07720784410818130d64fa4154d8bb0551219e3e583b91086195c3f58f5d044e0fdc411957f052e61a200ac49d0029182e21e84450c1520c655785328c17001c067860b1062204c6ab88650c565262418c60b16de001c06782931705204e1b9815d012a025cb6e85c28fa7001c32b820b116e581c3ce9667285205bc8664777886e05ec10583dd0ee71e749c996668c171114305472da3522a72305c60b16c519d649285492325182e2228ab3042f021410b4609896603aa0d1c7570f9221fc0d146058eae068e0d187ee8bd72d243138b4a8527195c113847905265a622f3c62d1bc117966f1862d1b9d16e629391948a972a243188a4a8a930c440e9854e89df167c04e890327e90f9e2c684c286bb083c2c8433d8b0630fa148c6311b5108068ee96f0836318e439f811483532b5c3198ae88307015c02795d68287395431a8bd88233189c5e340f38956240a075d8811c9901d603a8ee7036e3eca03ac1b1035e3bea01cc0eb1025)))) (q (q (ReplayFast.packedGroup 6 0x506c7ab8af9168e02c44be401f8e0e007a08cc3b907f64fcc21e92390551007e21e84450232007c305801503de0c241dc8373050a0a5c0d483530a0e1acca5941a98352243443343738c16005400f81ef06121f4408c83b927e613245ea86b30f4e52cc5de83730cbe1774905810530c24ffa1b9c9f90d22063cc894309887a08020f7c43d0c1622ac00f83b903de1f44a00821b0312137c0a282cb0946124c01941ef83de0dcc0668097088a2ef4184858102650c2608c801f06122ef21b9c60b003e11140f78bbd0a1a0a1443388ab088a232c1b980ad0b0212a45008d8286e70a5c455803307b60dca286c60b0232007c22281ef177a22ac1dc93f30d72052401988cb061202b469a430991860c242b4868d0c722e5c46285ea86831a5c34684f50ac64c3a184c837172e2e145cd8453173107be3058445003e0d040f78027012e0514c5982ff2c7907be08c8341306a0a5c142801f0c16250c22288ab0ee200541dc88210f0a15b428381ef31661c7cb3694d50a1a360c2c782ff06120f6c15390cd07ea0e1a3c2c14906e7060486643418c16007c4a181191156111400a83b927e6052435c83730126025c0a28a0b12de61fc4dd83410c3e05cc31c81bf0d2e15a42c094250c6e27ca35cc2cb0d7213a66f698432472004c1414373904200ccc59850709ee2d345cb8b9b13be2bb4a0896952d8216d4474845311fa2662153c0e904aa234200fc43d054e182c3e58119002a0ee43ea84e9003a006c00f84450d661e9c1b985b10a5f35645de44e9888a0a9c30587cb023200541dc87d506e627941ee8285177a35643ea8ac115c6233c3c2895109d10a9e21e860b0f96137c22283b902320a9c29780290056036c35987a70b6231ac4bb81068bf312946c1452f8c161f2c1dc82a7088a133c5528bbc89bf0ee40a484df07b9133e3e5846525190a9e305844511561f2c08c801507721f54451857b134246642fa81ff0a0e0a9c14b86b310450a9e45584450a0e228c3e583b90a3a4fcc0a48033059653ec1fd82a9050662cc2328e470d3213dc24e86b711a6239c5d694a9172507fe2228b90823310f408c41ef941a2684502919901160e3c9a68637144a37f208cc44503de182c00a81ff0a5e08041dc8119052e0a8c6bf86af0f422ef401081f51ca618ec09441ef888a182c00a81ff0a5e08041dc8119052e0a8c6bf87a1050a08140d4865330fe133a0d4c2a7196607bc4e9838f269a10740d441198c1600540ff852f04020ee49f9844509922f542fc8bbd0c76059c3d487a1004227e431c81830bd6230c08c88c58e8e277a3d4d81b1b2604dc07186738bba27e231dc027003604940c684cf27fe03b4c3045f98c164fcc222801503fe14bc100820511062e42100c7d50ce62b043c284e90bf25f1c3a282008a5f14bc1ed87a88a5f1ea414b82850a5e182c455844503fe18ec72992e10ada0bec433cb850232114c6c547a98a5e182c455844503fe4fcc0a48e530da6364c165854b17791b4e16798410d730214187452f8c1607fc29783db052e22ac222863b1ca64b8414b88211b1e15b231dc18109be07343cd80031b260fe42dcc38506fa1cda297c60b03fe111445583b927e6052472992e10a5e1e74c59850b0a2200cc1658283064e2e442a5c0852d0a0eac187452f90460b2c51d828283ff07fc00a860b0faa11141b98352898b210c32e89f886e71f2c1058499030d07fe305801511561f540ff8373052e0f6c3e583b909be089c04a809705da1cec26287a128021fb49f344df8302232400181cc86e722ac3e583b927e605241b994010436062416591a9044e0bb404b87ed1fb21cea1b9c7cb06e613164dd949713d90dce10782270f4e00c48e24341940617dc50c42a987fe557c1874227841e00cca6a87350e761dac19541ff915611143e583b910ce12642fa81ff052e07844108149030227fc97c41ff810a22ac1dc93f30292083c411803105960c3c1798e5101aa044426f84f51212131200ac707087a005430581ff052e152c15182a9044e0a141a084450c761ae21a0c0150a9607fc1548285088a1d4c41b87d7122623541b98979284625ea113c285088a0ee41a0852f02a2089c295ce532969089e41b87d71222467448c880d1226235429586bd044e508c34c897b12060bec57c8b470b7228d2297c341050a1114725849d27ea20dc3eb89131232244446a880d233a1af4295c52b1a310d0670b844507720574725852f03024be40fa80e3046a61ac6c942a983fe0a5c142860b002a11142a583b90682272c3d487d71226246448888e9101a467444d82a90da614ae589891511890d0600a85a112ca07fc15182970a96182c22283b91bf2240c1a0850b2d564fa41bf939f0f360ffc1fe82cf30c10d0672585a11bf24e620ffc60b002a11142a583b927e605741a0852b03fe28b45e98bc11bb633dc20e8b0094671274a874a2f895e1acc01987a70b7e62020ffc7d5016a28bc3e894b50a3a2be45a3838f03fe5bf451992c71ed61acc91c96f2945f1f5441b87d712322be45a3880d071e46540ff856913271a34bd084c28a570d04305801527e605740a8854b088a0ee44b2852b0a0e240c165935930521e6c141832f2446038c200452b882e13dc4da94d50f521f5c4898919122223a4406919d0a5630dc58289152d2a3af2295c52b18a6) (q (ReplayFast.packedGroup 6 0x9fe38d827f0d750aa666a8dfa84ff1c64039800704fe05740b181510612083c15483eb852e3862154c15d02a2001c22183b901060aa40188283064e158c3bc80e508de100213fc073000e4fcc14b82a304fd0d26af28ec681070b2c1678d9280e7020c03984e1002a4c5c1e542178eae21b416240738e3601cc10b815d0d75085e03983eb042e0d2444d82e917210d2603982170f960ee4267801507d6110c38d811b154a22ac9f98297172250142218015237e046c1a44495892a36aa288c5610fdd085e00a82170e360f2a24acebf1bce547c66543eb87d601cc409801523fa0f2a01bc9f5006d0fae10b8b9100e61f4c03982170e26110c04293f7219a097412a8969033200b401783bf26060f741f584950f36242432087390cc21dac47a4495900a1cd43b585f8842f085c03944178e761cd43b5945880fb26d4a6a841680e71c6c00a96c700e601f400a8c53079506863e583fd32fe1fca08dca41130227ac4d489f713d228c2039c07301071c6c00a96c680e71c6c00a979f0e32110c03e8713237e0054039816307ae0c34041868505963862041d1bf2f76102457940738e2601f400a808307724fcc3e58843052e0a8cc1a8349012e01ca041c0152f7617240d0811b001d01a61ee8069077a1252039c0cd04be01ca03ec08307ae1efc04183bf077206541de87a5002a219421b98b3012e1444019871b00fa2312432c9430f7f020c3df896507aa0f5c5f980688f7f020c1eb8083077a1e8c3cf87a5088623441ea80f90e6e01a43b494e28d7700541e540838e3600541e58083002a1aec0a8816306ba1efc43296c68d77020c2d08df907ba4e64a0340838106250a186c9810c6e27da041d1bf002a1aec46796c702a2058c1078443061a089c3d38031091a0bf44a686410e6a0c9c33193770922129404184f4929b0bb455c873a861b1e740a88163041e0c342e08031105313b4414868c8d771aec4a1c71b002a5e7a35dc3dd05460a5c35d91bf002a5b8235dc5c909da386406684c2875725a435d4073819a03641d580728d774b244c089eb1e8e278a301c6bb28a21a6c7644037a38600da170c2e10c06359a49bcaef1ded24863ce85c292371e74b334915a356488c3f8432386260c8a039c0d901b626044af89a91482290c3ba8072921b31ac9b9865d01ca4caa468c32b23ca038c073876b11a1242619591e523ce038c07388d190661fda467c9810c5628c2462c261030e55bc6d248c383ea08d411b87f2875f0ebc30e45e3a3ca0df423480310bc50056221801490db4d7c3f7486789625c2a425d2c72a6520de3d2879f01f2122c21b8513317e03941f640158e260052414c7e727021cd23d4d3f313aa15b23c2c8430d051e0634c93e08d5f52ccb3e93968d0b1f2c24b91e91075197ea59967d06d1191e0a2882103dd182e35996048a1b0c2428645eb85460a5c1dc87d11afe0ffc1fd86af031a05142b645ab828a004a277c2c10e6d04c61dc94010436062427782cf029216ac098843d248d1776410884a8b1f063ca894119877211141ff929d023115369f9815102c6083c1dc8445087a16846fc890305960a0c193854c8ac71cd49c0851301ca4e34200454d83de10041fc823b273e5562295c7a103de61ac9cf8521b2fe1872286c20f05f600ca277c8ab0772500410d81450596083c0dc44e9af4219e4290899c83df491cc30861c803f1d5c00f86050f221e6cc1f8984803f18140eb8e38802b1c64383860b003e07bc00a81a90b3e0f6c2e1448f82a2058c1dc852a8353167c2e1815102c60ee421e94b50b82394c24786b3059613a4414401583de06a430583b9002a13bc01380d7028a0bfc20044ef802a0a8c14b8e19003d0c2606b814525c2064cc3540158352182c00f844503de0ee49f9843d02a2005416484df0612035c06d8145032619e40b989f9240e27ba26fc2cb09d260a4187879d293d0c26305801f061a4fca164c5a1282e62cc24584b313690056305801f27e605440b1843d03de06a41dc8e5325c2236400a82a905960d0c141879d0b8235bc072924508010aa60b181511ca64b8418640158c16007c21e93f302c605440f78e5325c2236400a81a9088a0ee42d0941731660aa424e82c905960bb4193886d126e32bc4a683092a1e191c4698685233a5f1c2a6430993b2273a0f7c1a90c16007c1dc87cb03de138428682970546137c277830913aa1c8465b44df89c2137a286c01f0c160ee40f7859f09c206a422293f3087a058c0a884990b82127426f8a4b123634c446988e71bb62c0c5e08af907922d1a26fd35913dd07be30583b90f9606a400f81ef09be143417f83428a1b1f2c8f4837289bf07bc00a81a90c16007c22283b9099e1f2c9f9843d02c605444909829111e0b2c2338a2f0926033406d89e70eea1fbc33884c30ad2143426f88fd11d23d5c5a3896b12fa25d482088468a1b287c2ff895a89bf46543c089a70e822692249c15102c600cc9638e4e83df06a4305801f0f960ee40f7829705460c24013837385fe60a2184c3b9123612240a885c285532594a068da1120507be0d4860b003e11143e583b927e6058c0a8891b012a025c06b87390e7604e43d083fd240e4d144fc89ee8353182c00f8445077222ac0ae83dd050a0a5c2e485c3093a1e842d28d230cfe025439d8979281a1af446a897b11fa) (ReplayFast.packedGroup 6 0x116418543099bd62e344138dc285f73a9c1248bd885932ab43158635188503ae95b84dd247d0306a498757092a083c39b989d0bc64c2c2c698bf09e902ce1c687410f0623f447f88e911c60f24ba98d6c813707841ee80b30182026c5b1806081371394a0d80072b160a1444d8439019e60341a383eb01360c52060c70b01660f7414281e1000e030425f80eb054a07f417d82c9002b005473342c98722101c6508daf1ada00446da41fd880e36a43128d9c81d7033c17d8bbc818302cc0f080c111362e42060c0b327f237da059c3dd03c2001c16482cd09ca02cc2c380c119a20c24c4440c181820e8a059c3dd0592139400389b9059a02cc32b8425091e03acc5940b383c20b2427280070182033c1f58315149a0c3405981fd05791396003871c85931c2c1ee81e109ca33cc164800709f23d7432b83650c361874a1481cb0d1a3bdc017967289f3033c1428af907d60e4420382bd1b5e00446b642c9b2465054164841b27f22df2164c65706ca143c164876b054d1396679800727f2297a26fcc710c622cfa24ac75726d21cd43cd827e891f59d428a44598eae160c3c89837252a19c49858377271910e63ab86050f36261439a85e32616157c9c086710062038c19541fd8d3a0a241c5800903fa370a18acc650c562cfa060c00729261d5c21c85870f2260dca4d88f501820c54c2044398eae001c302879b0b1a614c3c896850749026e067838b01360af4c28831310d649e48c997e10c4a36a215ec4071b690a966278635167d02ce5e28b9f17762e345f08b7f17ca166c27c87b90549026e6f58d6d1bba370c6f782bd09f2026c87480b31ed90fae8638bfa875f12e4a45435f859a30ea184cef712350bee285941485930ebc13342a58d3e225a151c2a31f42234c47382a5158a2a24568904115f50a9634085ff198237548208e6c854739dc2ff8b0a852f3a543148e1c85232efc5e44017853a0ab425c8016840b001c0fac0cf2fb507ce27a898f0985078600397db0353001cbec418b82c621d20c1cbe50c623ac2098cf5d0fd607cc3b182e8825304e44d640078e0e001a07dc5a101f625946e48902800f1c6c21e80068107398c31a8be480e72d3c3188cc880d3114c44f40158c5a3aca003c4450e3204a41ed8131025201a40418771000e0ee42218073002a06a428381830292056435c8033066205144d48a4713d6290ca908a40830738c40308b190306059c0c598e5197a399cc028639071e13920d4c1310871062e0b3835f31ca642c31c84f7163218d4b5c8be4826304a40a88083059200540418073145a5b5a094c08300d2001c221801527e60a1415283eb0521020e0348007088601cc10281290fa204c424781a901060b3c1dc818b0032015c027853d09ce163c2b9418b89922f5431d81668253001c3e883b927e6078414b82a31afe1e843978129031607d2102c07300d2001c2218015040a0c2422c814902b2394c970808305f615b4369854b00c111663658b7c861301cc003844302ba05440b183091ca6143414b88d8840b01a4003844300e64fcc14b83eb08b20814285837f0f421e6cc3f887e88b30fac21cc01516f90fae30480728317062cc9943b78f962b1a1d5cbd50992182a1b9c13907fd0b861de82e11a050c366f38eb91caa36ac24a8ebf2d6e1eec1db933a85c30b841d540698e32110c034416f82ba01820b5c84b0d8d01a60b7828502d61c4c039801500d20184149829185220c3431a8bd917d22d3c4a88be4861b32f472a8e6712a2398a148cb8d0c6a3742034c89b00d105be0b5806900e633d400a877700c105ae00a8b7d00d233d403940eb87ee4f3430f406980e601a4075871302d605bc2b88507291a0c343d4416f802a2df40b5c16f01d701a43e583b900e600541488297054a0a8c0758b7d040a141c45186b302d6208a075c29100d20ee43e58073096603ac0a88372852301a4039801505222df410288a300c10a4600a806900e6292c4b288ce82df4d640394069802a01a47128dd708120a42034c01500e601a42c08b7d0cae0a4c0b7406980e601a4151836986d2506a034c07300d2058c1b4c4b31ad6575a13fc9150872085a0b7d8890233212422c877510a903ce105865702f61e744fc822b0c3901ce222843d00e6001c079871b023209fc1dc85a70fa200541b494d702de0fac1e54119802a04641e542a7ad0a0a9a0b7d90b0a2a512c072816f0c39046607980150232314cb63411989be0f6c26f8073000e0ee422180f307d616e408c82cf0bd60ff42b1811f0772642c3d3954304de14aa2f5c443059e07bc2b1c7a10ac516e626f83db09be01cc07983eb000e110c3ce990b0a1e1e6c2a6856307f24e7c08f955f0c3a0c3ccbf823b0cee1c64c20854a8ac71c64041454d8f361e742dc81ee89bf03cca0686ba87d7001c2d0896502ba37e40a8856d0a990c361dc84c90cbd09fe00383b92966169c9f98297054a07844ea967d31650786003948d27e60a8c14b87d1077217ac0f082cf031a191c9ff40f38e3603cc35d41a9800e0f6c08c40f380e609fc00a871b061a5bf438980070b3e170c22180f3052e1c640d4427f8e3600541e5801504fe110c08d856302c60fac38c8073000e158c0b1815d02a2005413f844302360ee426f8e188ac71c6c00a83cb002a01cc003844327e609fc08d82a307d5))) (q (ReplayFast.packedGroup 6 0x129c0bf412b800e4d02035c007142500be21e8443005e1bfc01b83230f4200bc39487cb0772001c126402f86460bf42d7812b006e1f2c151802f2836061c13083b902c2080c1928007006e1f2c19187a100d60ee4028894a82c304ac151802f283600dc0c3816106461e8415182610f960674ab780e10476119c3f9419d800e06720b0ca5502c10bf60038323054601aca0d82fc80d71be4017c0070e3a0a8c19187a12b8200bc76d8364805f0c8c3d082a32b820ab409583d5006e1f2c1eb83d9005e0fac05680d301aa0e6c03543eb896a59421ecc02b0f425704156829d006e1f2c1dc85b1109638d4a6a83d901c22a8c232857318fa14da1ecc7cb01c6119c44743d78646001c3d082a32b820a7401b87cb0772287441d402b804e00ac2d843d5a8360a8e22182a302562e42101c203273e185c0f884670fee1b7c201412b854604ac1918037000e2ddc17e42a3806e0c8c09587a10f960f549f940c1995e030431882a287ab0ee4003883b25ee01642e4412b8df200dc19187a10f960ee4003812b0e5209361268324875b0a0c244412b8256139219bc4bf2e19093656d883a82570c8c3d080370f960ee40038325053a20ec12692170256068217ec3251372265a08cc1190d290ae617e9346849b1e841dc8007107604dc16d419da63213c40ce40ff830e098407f824d057242148468337213106ae0d584588647110c1918037075a0c941dc8007059a125c1ea83e103410f561dc87cb0f4e1b641ff43bd873619c41d280db0de50eb61918325088600dc3e583b9000e0b3438e872915b660a200fc00713721acc00f871c871b001c1c642b98572299a1cdc0d12e110e3678097ec868b10bcac08696864b4fcc01b4323806e0ee43e587a70d824fca0bec17d0c2a1b3a185c0950a7614f4b0e857308ce5382184c7cb3176630c3b594e085f7176c27a42e1892a29f462d85fd18e100de21e8036857b0bec7408ccb07160c9213fc78902261a0a11ac7570afa1e42109d1ef0425085e0a48159006507d64468fa081bb09d47cb40418ed61da40744037888a00dc3e480410cca1fcc1f68235283d0106020803703ea037410b80cf2dad07d601b88b7000e07d410bc041006e1f2410b83450eae09fc1bb85830f2109fe3e480b388861812020c0b3006e01041708060816702cc01b8007019e1aa43b195ed0ec662a485e40b3888600dc003827f121a033c0598cd71b7237c464088a91d9e0e2c19140b3800e00dc13f890d019e137c06790c7057a101c0598dae85c3001c170427f808209fc01b83090ae25b5a184c27f00825b1a170c7532fb509fe20d8037116e001c1648041006e1d4c55941f78b3e1a8cc9188672caa05fc1ec93f48083010401bc443006d07660ec8bc50c522e7a0ecc6371c0d00de01b86ff03b207dc01b8061019e1d8c06786a9177a4ed45c841d9800e00dc3e3820b0f8e0b8448a80cf074e230c18581d9068e431c1c68407073635b41848d9c83b3335c6f88be91d9e3a8418981d90716416a0fbc0370dfe07dc00381e104fd0e464b286a10962164213fc27f03ee5b5a13fc0370f8e09fc48a84d103ee001c45888c306160e44bed815d112615742e185c907da1e840e4825d075a5cf424384e30de90eb639f876f01d2290c52089a92ec228f21c8c6f9006d0c2e1d38bfb18fe30cc59f878d18ca0c2618981d920b509fe01b81f70f8e1d8c35480070e5a1bd427183ad0b9107de06780370f8e07dc13f982e83ef00dc3b187c70d521cb437a83090d92001c1d384e309d6505c4a988d104e600b40fb85c90616463c07f430b800e0574b298261049a12540648c988613033c170c17d0cc61d8cb9e846906fa42f2060ca570c0e030215fcb5f0f6100de221803683fb2fcca4540c18bfe2eda04dc09b1b221ee46d7409b8f761ef4742403781361e9418481fd077a00dc283987f057e0c2a01bc09b000e1e7c060830903fa0ef427280cf072200dc1eb82e0877b07f4184809b086e0e8c06084e486130c240fe8e0a875b0574bed43098182026c003843703fa033c184884683fb026c0608007075a1c72060c09b01820f543d195c08183026c1ea80c1013607f418580cf0f461b1c2588965023507f61df83bd0f461e7c3d2817f097a2dd2060c0c107aa026a060c09b03fa10dc06084f883fb1e8c41b817e81830ef43d280c1019e046c66140c1b24612c40bf409b8182001c0fe809b07d60184067844f08365de42058633182d0fae272809b03fa030403080cf00e22e4204dc09b061b057400397db02ba06a20fec0c1000e0c341f583910872033c0fe831487d70c34060809b000e05741f5845903e90fae21c8e0a861b0c340608bbc861b001c38e809b0972057400381f507b605fa0f0c89b2fb5030604d80c101e705ec3b9820a8183026c0f0814902ba056407980070a561634975868d256e19840609053074623d410798528183001c06080cf061a0c2618a83eb07160a241848009057914ae07984e4840b106cbbc40f399e6026c079815d040a13e2286cf5d02f61ddc9c983652ccd13e606783ca840b026c27c83db0eed03ce04d800701e60f6c02e81f481e7081407984f981360f6c351817f091a1e9c256882889bb32bc14484bf897e181c2fd8a86897f2a242ff8cc0892b125430385fb14e5125662a85ff14ed123e3128b328723) (q (ReplayFast.packedGroup 6 0xee401783ff016a07040ac88c901f6143407f829d1c6a0a7401b87cb07721b04362882309ea033406d8edb0b2903fe01b802f016a1f2c1dc83ff01f614340e0815d076e23240f883fb08ca03fc4568edb0ae620c207fc4b5172103ee01780b502b200dc3e588c9077203fc14e8e3502ba03ec1fd846507fe07041db86c10f4e13d401584a5177903fe01b802f0f960ee405a815902ba23240b586a30dc61a9404886bf2ca227b205ac007016a1c72060c6e3104502d601b80ff07721f2c01788c908864fcc14e82ad0182228c05a86c10d8a208cc408b9081ff00dc1dc87cb005e4fcc05a83fb08ca2ef401b87cb07721b043d3802b154903ee361884a8183648c11340b5800e4fe438e406bad7600a43e58aa4805f10f40178037093201ac07d407d8db22aaa035c03700fa01ac01783b90db252d203ec443018200bc03580b500fa02de45b8bbc80fb00dc3e583b914c2167c095816300f902d60178037093202d4192802f00d602dc01b83b90d565a9c0c68167009e015cb288124816f1aa43b195ec816b110c01b802f00d60ee4a5a86ad142a1aac0038325120652549ac811b0836107449d406b806e001c03580b504e2485cbf694e0816b00dc05a806b0f96001c19284c930465fb43f840b5800e01ac01780370f960ee4a5a859f04fa0e34c1187f080d701ac05a84c917aa042c01b80ff005e1f2c08889e50d6600640258057009e606cb1e811904c202dc3e5827f13560bec3f74119805e085407f40b58886044401b810b01fe00bc45b884d077252d4b1684e10e5201ac00380b5074a4a64089d71d2d8e106c15f40b5805e4d6401b87cb07720fec01784e104c2167ca5a884d016e02d42e08113258e00a435941138e5203a44d584f10225044638580fe821700dc01780ff109a1ca405b806b0f960ee40038481292603a408584c9046a0e8494c983f0222068c9b483b90a7a02841ff818d0cfd042e1dc94b50d62240a07fc06b07b6001c01788b70e3a03fc017811902162ef208cc65d1ae60462085c9f1005d03fe03584e5005e00dc3e581f7033901ae0358037005e126407dcbbd018300dc262802e81670c4c0fa406b888600bc01b83b9296a001c192827700d60acc03ec05927f501ae9fe802f887a00bc1ed803700d61ca4017800700fa132405986ff05b502ce017803700d61f2c1dc80b32412119c1b940b3888607cc017807d006e01ac3e580070166160c38581ab13ca015c97f40b3806e0ee43e5802f00fa13240b081f300d6001c05980c1058a261423387a1027211ca060c02f17aa34bc01b87290f960ee400389e50756012c3fd80ff2e8e0e9408884f4816700bc01b87cb0772001c688883a80fb00dc0358729005e1f2c1dc800702a2058c03e8443095e125c0d091a908ce0f8405980c1297603ec1de40c1888600dc1dc87cb02c612bc394800708e60b6c0d585a10b7e00a4b288579109e20c2059c443006e0ee43e584af20a600cc13e8591130a0e8a03ec02f02c6054401b806b0f960ee4059807d018252ec904854508ce0c8c16a8903239a03341f38670818300bc01b83b90f9601ac059807d02a21ca40038323290a0b6c01492050b7e110c66d80b5065e09841a9846707c20ef49be87ef2e8e52f413f998d02160d94170833701820af414b8289210e12121b2cf6b168d09fe3c5827e86a70ee40d0432f8f960ee4ca197470c890c8e01b83b90f9600bc0a898288183137406042fd875a1e9a151d2b725d502ce0b1815106ba02ca035c02f07b601aa092c353079501ae0358007024a080e030841b15d504961018125006e0a8c36f87ea854700bc01b83b90f9601ac092820317aa0a8a0f9c03703e600ba151d1c50861093602580ea8407110c01b8125005e01ac26487cb0772001c1d38161040603fc37596a68407210c09c96a682c30cac8f2816083e71f2c1dc884306e505860b08402833b1a8c1f1817e824b00dc017806b09921f2c1dc8007024a0b6cc1180e302720ff2092c02f000e00dc3e583b9033a049408f8472833b00dc3e583b9305101ae221806a82c3038c09c406b805e058c01b87cb0772001c035819d240e1e844a580370f960ee401781610a8a067407d81f30406481c2df87a10ea2620448141f3806e05840ce92070f42254c8d483b90f9620ea0cec037077200bc0b0819d0f9607cc3d085bf196e0b5441d4203a3560cbc911882d01c62eba0f9c161033a00dc017816302a20ee44f7885e82c31394035c037033a098401781510f960ee40f9806b0a8a50bc35085a10b7e058410184a71076035c00181930192251c49e8959126a253c4f48944840700bc0a88037077207cc035942f0b7e54420f9d8f9044628ac64a406b805e058c0a880370f960ee4035835d00f901ae0178151006e1f2c1dc800700d61e9c2d181f3094e32b441d41f3805e00dc1dc87cb00d61e9c24686c680d700dc035802e833b00bc0b18369006e2ddc01783b90f96210c0a88193033a1514101848d0f42001c0b180eb13f20e9c126891507b620ec3a886e5120607cc34580c9128e24f449a894f1ea22512126c03716ee0ee40178545108627e433085130d9d080e0b181510b82154c06684ed09850676003871d006e1f2c42183b9005e05440c98b77000e080c3d0848d0b460584551819d0d8d080e25c85c0833b485c41d4161b246) (ReplayFast.packedGroup 6 0x2d620d843127721f54205898b016910e618895e88863104c3ea8007167222ba217c41308163382201c69b11ae238cb10942287ef038c1be84ee81731a7447088e311aa23a447f80b929610fb6b0a85cd260d0fae9f18ac307c2244ca0b869b11aa4f821f0cd050c6e2d821d5c3ab07c218e4469919d2c290f86a069417104a12742ce97ce84d70ef413543298d620ca21ecc5a11bf10f5e0038cfe87ab001ca9d41c98d5a072204ec5a301390ef68df801e8737414c3e1412b82564cba119c7cf04650a1e1cd8286875b23ccb3c43ab90c650321d1cb410c6e32221d0d41716d10e6e04980970c3d07f62c69918821701743ea810b03f90e462099712871b104cb68410b871a1cc4085438d8e2601741004373882657d21b5c7d506c90da62098d1684030804b224365ac8a18b4aff435388262f421a6c465059e5f9219bc9650b421fac1a68657066e186c232856104a50cde3f5834d311211949d2432f9eba195c30c4325a9a665fc34843238caa143c9ed430d8faa07f215ed6cd0bf657fa085c10b05790c2667e863716b10bee20d898685c3104c56142438596090a15fcc891a122abc68242bd80ba080a15cc41312b90a5e4e2827f8c6a23e213ac7852579089e635865d0cd658da10ac7af0f5a271a101c41316ad080631988f283fb1c4ca6541f7ac8a17dcb6641f58f422a820f9d90d281a505c24589b483c3297c20a8b5683930f0c3a841c1abf6105415f41a9a73e11ca0d0c23b2ab1067668f8d1b1a1e5ccc689419989da1a320bec4f103a23164c9b417589e6371205fc50b276a02fc327856701ca0fda0b0c25504ba0b02098c1d1039a08b40cc41258a164ed43278d7d0ab604ca02ec443088a1be402e410f85aa1d44b53963d01f70614922405d883610f400387d5003e0174085810f01f60492089c7d5003e001c62885f718b9043e02e80070faa007c098810b0e16044c08782010fa22bac44c82c88263001c08586a3024b570452f411b84365004ae780ff24b9044e3ea801f000e29fa07dc6a70d4a001c9f9826f0292085c07d85aa821f001c3ea801f27c61744164410b89721b1c3d085c0816f1f5400f8007302901763ea80b7016a017406740b7b246033a05ac0b5079602d400381e103b102d65c181a9016a1e940fe40b5816a0f2c5c180b5861a0f72045c41b14bd01ae1c590fa806f0954b03823b0391007e222801e805f106c53c402b97ee18b45f8401f887a00ac37f8007006e00bc00f875319fe0ee40c487cb08e600a42d3891f1779007e01586ff088600dc00f808b000e01ac3e58b770e9a080a050c41b000e2baa035c0370f9600bc00f93f3041605740038202803f022c0158037005e1f2c1dc800701420b344dc806b016a16c43d3827501ba116400f40b5805e00ac04580a100d600dc3e583b9000e1ca4a2c83b702ba170c3d08985077a17243f7937d00b25d24159802901d202040e8931f022501ae00380370e522b2c00c806a814300dc3e583b9005600bc9f9810b07fe06fc975812481171c2c015c037016a00bc015821b0ea6062405b92bd0cba1bc2015c443006e1f2c01780b5023600ac0f98007074e04c414283b9034202840ac92f72ab65a9c54e81c100c22f3c5d68b8715d6229c4a8808b06dd028608d80b5006e00bc05080030dbe0672050c037005e0ee40be83b70236001c0d082cd03e21f2c05a802b03e604c41fd846502c22a7405087a1021e01ec27580810566587c014876c821f074498f8263021e05d20d1c6890f1902863d3812b0c3a61fc9e58667014203a20bec037077200bc1db811b000e068416681f10f9602d401581f302620a1402c84e325ee068c159887d07f605f439f87ed0c3e13dc5d68089114d07ce003815d0e9a0e44a03402b8886046c0158003006e02d4003802f0dbe06740ac81ab8df24bda0ced4e107c20732015c11b016a00bc01b87cb005605740ac81a3033a47120d1c3b9285e04aa0cec0b50236001c37c89b88057046c05a80370772001c0ce81a300520064015942f2d75068e05a8037005e06744a48bbc83431be405a419d800e046c05a819d0052006437c96ba833b00dc01783b902361f2c1fd844b119202d44a4941b0b86172427884e30e42074443e823f0e7e133410e8b4682d720841b5411b806e00bc22183b9016a09bc9f9815d0236001c1d3816b05aa46a409887cb0db21b7c41187a70fde354c0488b910a7613b429c416b806e00bc098844327e605240ae826f0f960ee400383fb2d4e07040b0816b012217d41b78f6b130505ae1dc874f06d60a0c4104161a44605f4184411b805e00dc9f9815d177a00dc017811b016a4fcc0ae80370f960ee436c87a70056252208dc037077200bc05a93f302ba5a9c0df811b005e00dc9f9812582ba2ef208dc949293627b208cc5730a790446427921d2b9d02d60038037005e02d43a9953b04361f2c1dc818908e633fc38e85a704fa5214ae082b90a5d02d600380b50e39042e9f9815d0f96001c08583e10fe25fb4180920482170ee4003880308e60c04c1140b5816a00dc1dc802f076e1f2c003810b242e0a7456d82ad10065fb406c80e703021fdc25386e3106616b43d3410b806e00bc05a83b90f96001c9f9826f02ba052407d95c102d614345c840ff81b20b4c10b40fb84fa1b8c06c82da816b001c38e80370f96))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3ca0d84b3240e62043d28989087e072413c831b06425a9c27781190dd615cc052851f898603a228cc079088e02d220acaeb082a247203cc00d00f2110c1b545118c5a591203cc00d0d6a1f5438e8079050a506c903815d02b61e843d296cd2bfe0ad421f851904e60b54af88a9d0e6e1b74286c7cf2d4e0fec37a8185251113e6319964480f3110c3ea8047875a18bcaff402185a21f440c497e52fba46942f680210cba011c03c44ef81c6061443983fe87ef164c1fb8a2689db1e944b144e58e86249224ac4132bc50fb6508818507f249740e741c7830a071a1a5d5470065041607684d302090036223800c861733ec68d8d1f0a4e38f2182c8e1124e0fb214bd87f0a0603a20bec08506165f74bf29239061d0036000800c8247104c24a400d800e00343ea8297000e1c64383800d0696139427682cf09de0b2c182821516aa12740be84b70952097427c87d72b2e244c46a86b70d32104c09180bf0a5913e6209812312e620842818cce89df1f5414b87cb292e2a92276c007001a1f5414b87190e0e00341a584e509de16040038215010a2d5424e817d0952095412e84ed061e13e4acb843f247258f41fc939f0826230409144f9887e001c91c963d0826048c4b98503073913b60038215050a13b401388c903021e743cd83f909f2116c28184fb8826048a27cc44b248a1b6c39b841315ca12848c5852c89df001c3ea829710861f2c2c080851192526c5aa868d04ba12a433084ed07c20774292853889db0a5438f8135012214e2272c00d000e1376209891c86970034003820286171f440039887119255d2181c41316d50036223800c85fb00b41e182cb3051092e4e886d68487481c125941a838712cca0b82428243122439e400d83865064003870703864d6410a81210faa1c6417e82430b962734554800d0e8a467c33e8390848712ccc4080852836170404e814b0f421e944c481350596090c18798ad2ca10bf617e87cb096662049ac80070b820274a0d87a10f4a169441d84cf02ca04d418180a9087e0c2c1ad42fd8f9612ccc4080852836170404e814b02b61e843d28989026a090c16582fd2ca20d2c18744d988265c420e1c121000e2b62090c7070e32001c3ea812105fe20e42e589cd0756127427884bb095624fc33682cb052a0c3c0e1838904421d04ab2950e87570bfc2e085c90f3a1e843d285a50b46057c298834285ff021440741218e0e1c6400387d5048e02d426c8295053e0bfc5bb8965282e5034466881d095604842e589cd1552047c52d83ab087e15341fc4247800e4d6425992072836575c5aa824689b3001c17040a7814e56ba0f3c50b0caa196429c80a301d2192c3d0820f03ce5aaa08ac1150e6903e62d081e90a16592cb5593e903ce083c9da87e701f11346b5897551a250a1ebe18286899b14142ad8532898b077428844c38e3a136427a44b181d215ccb9140b98062590204fc4ed0b81023e05c84c3013e12fc04787d5003e0ccca0c84b089871f5404f84bf003e2e94047c40b0172033c04f84bf05261f5400f808e897f1f54c0980070dd90d5e0209916813f0d5c00380b92fb233d404f8b6e89631894b1844af889648c21abc40b013e023e209808e813f02e404f8b7928321f5400396691742001c3ea9669019e027c05c940b085e10fc2fb93e31226102c1ab8b08894f0baca1044a196ca18d468d409f8172033c285990d0faa027c00383470c6a081204fc0cf0fb602e43ea96690c5a0ccca05842f0bee027c0d8435791aa18d45a98f0d0b76118a0d8d2130362248a1a8c053090907aeb1a81b123ed014e82985870a16478429c8053014a0d5c1a887910a9e13ec0f582c08933189463144978b0212cc34685c10b921a5ccbe921d0a6d125668d85f71a55123e25983a0891b142c2d0935909664f6cb5582370b15122e2508631091d12162c3850b0a724784099810103a902e624280b9000e121e2059740890b1f5405c80070c6e0d1a240d423122e234a05cd60d08262ce205ac10b016a02e4003841b18791196209937a805f10740174451b08a64aa05cc413016a042c9bd40b785965dc205ac0b5016e02e400383eb10b6022a1f5c41d083629ba05cc0b7016a1f54479994b13662b6410182e10b422ddca0b849d010a1c1c39e871905960c3c1c484131a1a3414684950f0e8a559205bc0b715b218bc31b800708362cd205bc0b50faa02e431b8633016e0fac00f885b17650fae1708b77291102de3ea80b711f10f8623282cf29c20de418743d98f962a9406983088747133c552430990861f2c02087ef29c219844cd40b9816a02e4003830910b618dc194c41d0ff10c8eb7e878129690c2605c826b800e022a0f9d40104d60e0410d40b98f5602d43ea832304060b8431b89650b422d6c47c85c30296056c0f994170782127424180b92be25b34acb94b111a6467446f8b6d07c2103c58340b984060c8c17087d50c6e23e40f985a112ca170c0a580b502b60f042418b5b0f560214466871905960c3c1c4841306120fac1f0852d16ca1d2428f80b916d90c8e05a87d507460f0410182e10c6e259419188f9119a0ca416982a6874702d43ea82030826106c170863712ca16841ec88f9164e170c4b38451105e0f0c12183e10746021438c89c316ca18e43a344738b4220bc46644598d521bba218c7450ffd) (q (ReplayFast.packedGroup 6 0x2a4285806e81ff11141dc87d5003e001c35a843d27e609bc2838149042e35ac08785812d0a526c118868d0a7247040ee80ff04821c72043c103010e1f5c48988d50836011c08e80a1088a001c00682c90b02067414297670d7a12748f0812e833b16043eb891311aa11141dc87d5003e001c21e93f3193a09bcb4285070292085c24e8133021e565ca87850b18ed04be05486351675043e241874f021d028622280a0823b040c67a80468207047402381032d9a07dc0ce96450f5e104c3eb8919101a244c46a841b042a05cca87849d0b021f5431a8627164e30144fd91e1181e04bcaf84215801a59143d7841308362fb43eb8919101a1f542c089490dfe590c60786350c4e5bc45938c050e861a3c05381e72be10676081811d06d504963e583a2824716044184103823a011c09187cb0206160410583e509f5040e38c8707042a047418187d7123220344898413008e003409281030a5a18b46558c910162350a081c00d023a1c1c2098303042a1f5c48988d5052e011c48c880d024a095c24e828502465ac43e580850a164784a56858502060b3c16584b1030a119c161986b06fd040e081830e824b235420983691a26322cbd5950f0162465424e852d0ad24784baa412388261c1c042811d008e00340ce85810e3204940918bcb073e1a6c11e88d504d6543a11ec74511fa0c14b788c8c824b00342c08413092a244c48c88d5101a08f4092852d296209ae24e8830824b1604418849d0d6e09ac34c850b024a0454347426baa1e189c699423d88260da4bba8c8b155e5eaa0cec11d06061254488919d08261c1c11e819d0a5a18b465584dd1a8e11043a48a2128c9067608e870708260c0c24a8913008e08f412b849d057a06742c191e0847b0c0c24a8911233a104c6878d1309ba110411e419d808e04740428707001a104c18184951226235414b828504d60b3c488919d033a095c24e82bd0a16478415a85750f36193a15ec4132d610ad628591e10aea15cc3bc82c305010a5ea118caa84d70c0c24a8911233a244c209800d061e1c640ce8257093a040ca5696b08207040c179938f0025095e46a950f195506760ce8368847b104c3168aff09fa5dd20ccc7d712262354acb8f0d0a590476023800d03320474a0d833d0966027442796eb0dfe07fa08ec7d50d6a08f438e8047240e1e744c883c309665064006823d0d6a0ac40cc87d505aa0724b5383fb026e0df40c285730986150408e8949119508f60068199008e506ca0c84b3010a264404e920702b60b2c3d0963d1032061438381ff271e02b418782732ca21cdc1c2811883ff03542c28a2883335d3c023c047033211141354199808e080c023819904020034383825903fe05ec4fd8413193e1a6c11e8123073e1d1409385b51916343c3a396f10b9a155447f41278e8a543c09388d30ad246742ea868e847b327c24a891312322354406950f061618cc15f8d0c83ff0dcc209984c833307fc1a94047801a1f5435a8047047a001c00f83b910b610f40ae889b059a170c2e4879d017a00dc1fd846f01ce19e40cc423d808e003403384492d0a0b8405a8c2f024209c411e85a1282e585c22d83f9037e075211ed40d05c1011e0238007088a226c08e4047808e003435a959d008e1bfc10a800d0faa02d40ab823d0e320af211ec7d7047a2b3c1c6423d92262354a8786bd13b618bc663828d1a7d011e3ea800d047a02d4b7484bb0242011c04282cb052e0c3a11ec00d0d6a0ac411e8c2f010a085415b802d059609dc1398ad902ae5ba48f9984b0882074424e85972c7a095c15a822113c25b441da8dbe856b0bb439d856100150a5e0ab91f303a23504b1e423d8e0e0ac2043c7d5003e001c04341738826106c60541378b8229442e4411d8836122a089c41316b90036221800c81735fb4a408790801b0c6c000800c80f706243e684db02e6206409b9637047a0b5432d84a301d201ec5d8400d88860032054c41b189501e620d8112801b0034b6680b903ee047437f800d2d9a02e40fb811d2c8a16643d782fb00f21f543eb863312260eb44a4964301520a5c15a844706410ad64a485810f9e0ad4a60831c86431f54b2187d712322034b228633075a244caf8869d09ca5d9c48383cf09410c7605489490b021f3c15a83fd07f6060436f834a856b112c49192130c721cfc34a90bd0c7a0c7492e42978f4a0ec43d185c5120e1354254869d09361424af840a9815212dcaeb411d801a59143d780790faa1ad438e858d13f60474b2193e30c6624441d691ed172a228411886391246467c12e844b0e7e1d943c88399052e13ea08ec0790d6a1f54006871d023a09e631983ac8173003417d80790d6a0ad437f87d50172111c13c80b4817325244b880b9185e2a5c2e282d508e610fc28684e309ce13ac1a042b580f2003417d87d50d6a1c745658067087e4bac1d0848f016a095412e84bb2b1a0ad413b82731c26314c1704079888601e20e0d21707fd021e3d587af0836317203cc00d0faa532c00087d5001a0d94006807905f61bfc3ea800d00f20704a0d84b3240e160c982833d0f3a1e94c4e80a509ea021c1fe83ff026e5b34aff8215089617ec3eb8911233a4a2cb2183b72a5a1bca0e0c00d088e070203cc44300f20c6e00689fc80f3000422186b50faa003403c851904f2111c20a42798e3a) (ReplayFast.packedGroup 6 0x11c0488707002a18b402d41c388822f8202dc0071a3a32f472e828d00b6508a058c71b0161052e3a2814a836349dca8740b18122011c003800d03861c1c058800d00c218b46a28ead0d36543c469919d036239ec2cc87b9101211046f240b19cba543c02dc8dd11aa21c447e80071a3a018402d80b1088e32f2058c28d071e02c419f96f11cc60c4439f98088387011c00ac00d002906c6756805b0af6568c2ea8eb682972d0cae44091801a1c6c7b780478e32052c023974f0385011e0a5804701221f2c0428aa503ee0a7c1f04091808e47f4006814b088e021409a815b02420a54165830f072e0fb41ce81b1012217020d8c5bf2c2e076209ac5c30b9216942d184bb026a06c454b414b808e052c4c880a90be1052e006804703d2056c0a581f7824a0f0c090414b801a011c03391fd029607640f4815b02420b2c042830f04ee0a14033870723fa1ad42d09417093a1af446e88950402112c9a48363039e08fcc4781f68297011c00691fd00ce07641c48047001a07a40ad81210786052c38391fd00ce1684a0b849d04064e3c03f83f526920d7434c82e50d6e55940fb4203801a011c100c1e902b6048416583f9037e0754a0b41f797d218dc71441e9a83650348fe806703b106c61658091863e0242023c1b1008e0034a0c871b2dad07769f493b501765aac4d78237092106c638d800d008e5b1a089cd5f1a8a34b427e8cf881f716846b84047ae9e011a050cddd1a7239c474e83b5051a1032048c2cb29f658f407d8818808f003438d984b2dc1003635a87d5001a011c0148019004e024405082b30226532c0ccd38727e5044e35a800d008e006401480a10566044c22296f70169044e050809113f9028604880470faa001c41c4091808e0064014800d0d6a044c15980a105f6025c04884451ec202d2050c6b5001a011c00c802902260acc17d885b0141044e35a800d008e00640148007056e009c0898199136e06c42fb9903126205b4c4341b193461ad400c8029056e024404a81b1016a414c6948f6a836326dcbcd86331365066603380b526b2019c2f880b48227011c00389bf022618b44db4113808e2594089974f13dd053e0d88a48828f1e7417e41058a0a0a02057cf7318e5011e0238105000e051c194814f083a106c0cc819d000e4fd40a880af036318ac53a4199800e107420d83290332067631a8a708333001c006832907721ad40cc82cd185e4bdcc14879d240e18dc1f541998faa007c05a94190b02264a0beca710c5a29da0a7c047020a001c0a38329083a106c3188a76828f111408240a38b26028c280411d8a061f2c4218437149e0a4c3f59667121e4e7c3ae880b2d4d04162098047083a1f5408288f90c6a27143158a9b0c6e5064ca5411bad4e047cc1440afa7ea21145ad9397078e02ba082c41d0826011c08d811d020a003454089c5083a104c3ea86330c4e652c54d940b27ca4e5cc278221027e13dc0e9869d06261cac477891f111610b45544105938a0034209841d15021f5415c8a990f5e18cc31387d732962a6c48c880d020a2aa43e588430fd60cbc39f96f10b95041620e8413020a1f54a658453242606c41108cf70e92172c38089cc823b00342098047083a2a0408d87d5023a4fd427096fd029e2aa424e814704422d6ca588a9b11a611048ce9279027e10b430790ec828f21140578031013a38fc54a411d801a104c023841d02361f54a65811d0756127425584bb096624fc1258a95005a0b2c2d08b7709060c5c55489cd08021a6ca87844b11a623548ce823d117e55f42e5411d882610740238a990f5e046c3ea87d71226244446a919d023a051c0be8aa9145a011c3ea94cb0e0e0c244e68589146648020bec413083a2a6c54c89410209051e02387d5028e2ddc55441478b4223a43ea94cb028e0884220824f027e273467b87010b95051e3ea81e90362114c09f411d882610740238a990f5e1f5c48988d5001a2a0408d87d529962a542d083ab12c61274255950f033211644e6411b808e0e4408e804702360e443ea93590c5e652a08dc04702360e443ea898c8237011c1c8811b023b18b44e2411b808e0e44209841d0236189454d411b808e1f541c8811b082610740068a8109b22a643d787d7122618bcca588e90b66183422080f9027e08840cc976706260a3c17c411b808e13641c887d515521254488919d0826107454c84fd020b110454940878612089a023c0470faa021c00f940104360e0421e846f320a003404380470836001c35a8079088a2baa081d63709d6046a043c6b5001a011c03c810307d213ec0438103008e062412c837b2b9e072c02585810102041432480e88207040c3ea95ff0d6a003402380790a22040e35a800d008e01e4081811d123e04be0c4807f020e09540be82cf01d2196c26b9636823b040c35a800d008e01e426e4103808e02a407fc1890fa2621c0a3815300660e5426985ee816f351c3168d1e810f1ad4006804700f2080400686b5008e01e410180471262021a054c3c3016d021e209800d0d6a011c5e88079a6b2167c8fa81890fa202d4132812a808f021c20d811d0206111400382c9008e17dc31a8b30808f040c003800d008e0474050808700f203fc22287d5003e10f4142841b32b204bc624848124621d245368485015104be20d8c2d17e20a1437f8a6d12a2))) (q (ReplayFast.packedGroup 6 0x3400a91fd0142044cb2d81b303df123c0f3c6370759044e0e086b5002a47f4006965b0e3a044c0d9c6352fad044e8fe8015001a11cc31596b281430284223800d23fa5b24050844703dd028600a91fd2bfe079c0e0800d0402044cb6484411822325c1c582892d9233e4004852d03660282089cc11192e57fcb648441014247d40ab8113124e189446a8d39159e52820d9d1f502ae1ca43e581b2840300548fe800d0402103c0f44201802a47f40e095ff040207ba0d9c757058a1fbc1408467046a06cc94c821283bb18ac63241a98a160774b5587550f461e6c0d442018c5e5d3c1d641ef802a47f4aff800d0c62596a0f3c1e723fa003400a95ff0c5a5f5a0f4cc710c5a313a0f3d1fd001a1ad400a81c10e3a11ccbc096d683875b5ca0c96c6838347f400a94ca8343110c09c4193832631143138c5e832718943168c4282ef0ee40e0880282bf1ecc3a2840311fe1e0c17884a682971ecc3da8c56825f350c3168d1a80571ad402f862d00560a24097402b80560a2c5b941398772111409c83dd028f0b3409fd829242e2b6c1fe80e3032504e6264812d825a608cb009828825b0ff41fd812d027104be1468c008253433c17b8f04808f011c08ecba302ee3bfa023c2f105ce0bd47844015800e0054023871b107103eeb5593e9273e08dca8483fc818f0f14c3e40a781aa14142bb8132814760ec0d080fa808f1c6c02380a7123e011c0068007002a028c09780a7002a001c554800d023a070c38382030c4e18d4b7188f90b4e4f94063411d801a001c00a86333296502c09440a78e32029a070d21526ea20640f740a7801a001c00a80a3025e011c38380a701c22ddc09440e1801a001c00a8557025e038400a80070c6a0802070c00d000e0054097820303861d0455486272dc604fc08e82bb01c21e74b718aa9040604bc31a80c711f1047637088e512565f1a053c00d000e0054051812f008e029c421830901a6129408e81298c4e5b8a08ec30901aa034c0068007002a04bc32b87dd04fd029e0068007002a028c09780470c4e5b8c00386330c6a652c47c8581014e079c9f48147050d03860068007002a04fc10a8aa90f6a070c09780e10896574c189814b0c6a07a2070d63d044d028e38c804701465bf424e8015000e1384554800d0aae1c1c101869b0f661d14a8788d3233a237cae49615260e11f422586391029028e023801501460f0408e87cb1086117c21f94e107fa60ec07091e70875047638c80a3023a003400380150aae080c1278046823b00541e087cf05a25a2cb54834308ba04a2051c00d000e005402386b504421f2c42182fd0e0e057c11e8729328603a408e96e30c5618a447c994b0146109a08ec8430f961684197811d05d108f611e83371145057e00a8007001a092cb71862b0c5223e40af994a8497005400385a108f2092cca54221801a001c00a80470e0e080c00a8007001a0884127c015000e003412796e30c5618a447c994b09660eaa127c015000e2aa42d09419329618dc12588f9005a0f0c16583170b82100424e844b0bd2543a125c63711f2258c125423dadc618ac31488f90a6a652a113d7cb07f260ec29041e9888e23e2023c00d002a07a4003804684431c642ab42159a5a104457b40c78e921ecc09f845328ca574c4938313018e2214223887b192d080e58d84111aa9080622088f883d30034003801512c218bc312994b28325b8a0afc09d0cda13040af85c8838758ec296414b951a104464b412faf522b9a023c0470822048e6a280a18c5a3472023cb0f0c5a2b9a00ac719008e47f400a800d0e0e28fc00389c9148602844f583b5025e0fa45188931024504be51f869b14461ee40978a070b3248bca4e849d16aa27da097c96505fe233a091c62b1301011e38d8015001a011a050c09501261ad421f83c1324e10ecc6684af148d011e51c8625146225943168a06802b005405083c1008e210cb3884cf0cc221e2023c007008e005405080850e0e02ec38c843f0245049e46988d5233a23f40a54123801a47f40938635025e048c24e81c32a1e235447e8441169e2fa45578bea825f11041e541279cd639747338d1d197a1a6c3a296f1051a5292050c01523fa011c00680a10f96082cbcf979b16f9028602380150e0e47f400680bb0142049c31a80c2824f1c640038e6b1cba399c68e8dd1300a214434d8745076a193410a849d0a4e2d5470140bb926204ba050c085000e1c64100863303d2048c24e82030b3255b431a80bb0142357c6aa812716cd0286ab68599014216dc110869b2a1e48bc46a83b5060a37ca110cdeb19a65ecc3998f0c83d332c47148e2b1c4e342c0f48dc28403080468e42158d6e48bc46985972d4a467493c842b0fc5080e7448dd91d1a3a140d897c6817735746f880bb1d9502860508cd3195202ee34d83b5245d0286313828d1e1a028446988db24f222f42de83d113c248bc93a8ec90d323b346f58e27087202ea100ce6b1cba399c65e8dd103d3114c1e940b191f65bc200ac719002902461db84cf0ae5005638d801480b718fc3284015808e003400a80a901fe018200ac047002a00342238060802b001c023809101621c1c00a849d001a016c0f48d451d5a39ec664869b0b321ee41c7828d058e508c04c88d311aa467440488fd1bca052c1e08eb7076e133c08c41e9801a) (q (ReplayFast.packedGroup 6 0x521450e873b06020b4c28782a6808f01ec222807b088601a402387cf001201ec1dc91fd002a003435a80b9087a5dbc03980570e960b3403e851d014602cc028805901c2169c329984f273e08cc2f940b38f9e0ee440f812b01d65a9a051ca7d167e31fc6278c33062a091409e8313309e3bdc7d7407d80f60ee400691fd0d5252cc5be4057801a00548fe807b07720024023806901725dbc9f980a300fa013c02b80b301c20c52059c43d110501f6023807b077201a405c93f3099216a40b3807d031a275a051c01500f60024023806901724fcc264800d23fa0ee4039976f087a1f3c00f86a902f252ccc0d844d07c6013c18a80eb051202cc9ff95d73072028c24f812881730ee4393406980f6111403d844323fa003403d80470f9e00241dc80150d6a01a415280b301720b34c1480bd25ee0144aeb80dc81c302ccb2880dd8c66028a05cc00d23fa01ec1dc93f3023601f402780572bae0f2a03ec07b27e61f3c03e4069802a01a402387cf00f60ee435a843d0a3a02e41ed82cd305202f42e440b987724fcc0e48545120501a603d844300f60ee402387cf0d5220ec21e91a91b81011e03d8445002a01ec00480690fa20ee435a80b9008e110c07089b901ba03ac40c921727fd03ae0c7867281c31ad4006801523fa01ec38e83b913aa10f43e893f303322f542648057009e1abcb288101189e18cc620404780f6110c006801523fa01ec004806900e621149fa80b90fa20ee400f843d07b603aca5a84930a3a09f41fd826930725bac0238ed71ed606f453e40b980f60ee400480690fa2038435a801523fa007c22180a1087a02e408082cd0232007408983ff07f6063c90a98390582624208cc81f041e0ffc1fd83f702dd0406006801523fa01cc144807b0772007c9f984c9022604041fd804b30720472070d3f502a2167c4228224817300548fe800d18f62cfc0048069017232040fe81dc817300548fe807b003e003464283b9024e18d41918c4e80d301ec2228068816710645734069801202cc05c807b08861ad4006801523fa01ec00f871d00e610f41ed806901c21324089810100ae013c6a583ca82275fb416d83753121038600f843d0d6a348438e4069990a31ec0a58c7f18661d2403440b980f6110c006801523fa02cc004807b0772007c35a843d07b60ea405c80e1027213243cd8a1d0202006c025816f0f1e011a080c00d002a47f4039828900f6007c0cc811f07f24854c1c923f0239038600a91fd00f6007c00480b3087a0ea41dc815102c6083c070858d02dd038600a800d23fa01ec00f83db0752054403980b9290a1cdc151878b07ce4bac2478101064a028c265863714c502e659f862b18ca121431b8c408167002403d83b923fa007c00a800d0d6a10f41ee8443050a01cc16680e10166062c3ca88d511fa044c08c83cb0b0e05bc13880b882df060c0d480e30411044e08981a31b3102ce6428c7b18fe30cc3a480b281c300548fe807b08860ee41ee86b5059a10f4004801f02de04e43cd871d01c20074138835f0eb616340d4c18324ba6184349418388020fe4116823b0d2503864dc82cd0566287402880591a961634c2991db0e6e0aa43ac80e108020fe411686590d2505be03d83b907ba005435a844323fa007c38e8119823209dc13889210685046615980590741002603d84430011028e20c8ad480e704645fd4009a3fa01ec00f80150d6a05bc0e089b90012500410d83d504e2000c10b843d036500268fe807b088a003400a80a3038201841428445003e10f426f89392d8e5b5c039838b001216840d48182838347f4006807b02de111442d80608317106458f416f80f611148fe8015001a137c20c8e248233106454640a380f6111405141139902106459040a3802a47f403d83a90146044c1dc811923fa0034030411982a2062a089c00d23fa4fd403040a380f6111403d844300f6044c1ed91fd001a1ad400a81a3074e044c05080a300f6007c1dc843d023248540b7804d03665a9c11c826303a106ce16b83f130bd05be90a82cd25ee1d3cb53850d0472098c27581d0823301ec1dc91fd001a1ad400a81a3074e044c05080a30f9e0b341f783fb030a4bdc16b80bd00a20464b6340a38f9e005435a82cd23fa003403d83b9003e0984c14800325ee0b5c0288055087a028c1f892471dc62c3c53182490ff9028e03d83b90f9e09848fe801f001a0ff4cbf806101460c648904113802a0e9c00691fd034601ec9f980a1022605bc9f9801f04d25bac21e83b904c2151408d91a907e20b540d989030096061c4208f6b1509046e3e7811a83670ee42a287cf05aa240c03e411380f64fcc8fe800d02de0ee43e783fd29a60fec16a854512062c42050c01523fa0ea203dd1fd002a003476c801523fa0704050807b0f961ad408999430e5223d2089c9490e3901ee05081c123fa005400681131822357c0d989fb1aba057c6aa87cf00f634b43da84471abe30444fd8d5d02be3554b9686b504b20ac464b8067074e0a2468e90d3210616d423b9567219e462c220873f09c60e4c29641b3a3fa00340898b67002a02840ea81ef036507568fe800d02262d9c6af8015182207046ae815f1aaa18ac69c8473036718d468e41138226111c8fe8015001a02840e089fb04b21ad415897b1074e068c86980672fae16d40ea90ce8227) (ReplayFast.packedGroup 6 0xc1a783f908961b6c13396c12be102463cd81f480df241447b4035897a12b401a854680c30184223801480c30054037802100c20a6c03e870f097212d4048409dac8a5f5a043c09d30b50186010806f0e1e021c030409182165f5c31a967e810f01fc037801500f61cf2041c173304d011e023890080ff0084a65870f00dd00ce3d086a50065018620a806080671f442e28a17006500d60c6803501da0b6a03ec6a705361b1a03dc7a105561222037c021000a24148fe8021000a23da010c0210002005201ac7d1018d0086389800523fa008403e806f006a18cc3734035800a47f403e86331c450086002802100f647f403f80352ba101fe002802123fa005403787db088e04d40ad8121052a02d4711863717b101f6bb48e5480f70054223806f000a5b0a037c021002a001438d806f16aa12cc2238143010622d2037c015088e00140374029954e1e9a010c713000a1c6c43b4015800a00a403d8091002a01f4482401580f602440c48015015201fc09d802104ea02ea010c015012201ec054813b031201fc0108087017502460148091000a241403d80a111e6028c39884f8814700a404880a103c20014482989905c1028603d80150052024400289050b020f94679409d88265aba048c7190e26024403d801500520014373809d05fe18ccbb4409d80520014232409180f6021400a8029000a1c4c2c088b311722d5425984b709520244bb487070b8a22d42fb8599114a049412c868f2f2e073c31c87453041024625980838c6a5da203dc029000a0c3454f40798b021a3424b8231014e19e2014c029002a01ec8fe807900ce5f5c13c801500f25e6c03dc029010501e60148079010602748fe807b0121027603c8015005247f4679809183ce59fa041d1fd299501e6014800523fa23da014c713002a001401493171a9e593c054813b123e02ea014c005002a00a438d8d4f1996593c12c80850e0e07440a9807908da04941f083c3056d01e60028e811d721ee4b2789fb1d8600147638745016211041a44029800a1c6c0148bd8806b049427681f6805318d431586371caa3a64a0c8e22802b001400a8079120a1c2c00a807923fa57fc023851100f200548fe95ff29960014482807d2d9a17ec3d787d71232203401480351c120eb203ec07b0bbe042a03dc4b50df21f440c481f50bbe1b1a03cc01523fa001447b95ff299601e431687312fad015e351817f0a16105a01ac7310972088ca0d86f9013a4efc6179297006a015c09b9657106101e60e1806080af506c2e0899102b604dcb1e881904e60bb40ff931510610056389801500ae0014bb6406fad8601ec14840158e321c4c037807900ae001454f8c93002a02a40c4834d020e621c07f847f0c020cac8dd8b1502223daa037c71300f2015c0028c930e0e00144598a9f12ae104c692838f0bf61f5c48c880d02821b9c037862d2ed101eea0c88a680f31c4c38c8057000a18b43838015082635346a88d25215a352202bd1fd000a015c3898ea680df0214259899110620f0c04840578e2647f4002862f0c5a5b4c71194191ca9011e20995ca8053106cbfc401980a25a3a00ac005153e01e4bb44013813a088c14c98f8801b1a8c9da40099a221b1a002c6b5001a00548fe807b000a00a400c9501087a27ac00f8a47028a110c22984511351001603d8009008e07cc03d8443000a011c004807b23fa0054006801300ae11141dc806f0796226c0ec406f8d6a0b343e796852936160498f868d026614f4cbe84b70aa1015e37f83db0d6a26e416687cf07721aa43d3843d00de015c0d3807d0b62143c153868d05ae1d9cadc407d9136075c34640578a16506c2d84013a3fa01ec0238445001a00141dc801f087a4fcc42d826f0292043c0b58b7c800b01ec221800500f60f6c002807b088a00248fe80150d6a1c74009989106aa01f2009c6b5002a00148fe807b003e0024166843d0026003438e806900ae039c0718445050a1cfc1c2963d0b86028433c98b309ee022404140a18f121a3203ec6b5002a47f403d801f00120014166843d0026003438e806900ae039c071844513720a14c4892392c7a170c03e98b309ee14546a5849d0c06234c47380830e4a4f1c72297fd0c6a5b1203ec6b50e3a19e4b37406984e2044a009c07b087a00140238445001247f400f8015001a01f4050806901c61d6cc48923900266102034c01f088a10f403e91db01461e6c034873681470ee4c32817680fb1ad413892f7242e287402c87a10f36171c5be80fb07950016023800923fa01ec00f80150d6a10f49f98443000a1c7402b80e300fa4bac2c681bf048101f6169811280af015cc48877b0ace156c3464057a3de4baa002c04700f64fcc0a48443087a111400491fd003e005435a80570f3a001403e80a31b1e62cc2878217064e0a9a051c0a300620c9c38e80b300d20a04c4898370a2502ce0538b9509d25e841d298908147479419583f901c6039ca6986790d2101f68fe807b0012011c002826f27e605241078443087a0ee400f82ed0e760a0cc4e867f0ac200cc2ee84e900fa0e141fc94d30d2101f66c981610f2d001603d804704de4fcc0a4820f001247f400f8015290a287417682d3000a01a60b092ea80af4fcc0a4826f10b610f41dc801f044a015c1fd83ff04d2534c0c28697248a4c541764057841e)))) (q (q (ReplayFast.packedGroup 6 0x33bc1da80350d9e15c407c8daf013636446c3859924e900d69f88da9091a01ca019c50b00d600cc5bf84b50882142c0558056806707ec038402f83625852013c32d1b7a35b40fd844519de009c0178639006636a431f8d910b4e4fa401a402f805e111467783b503f65f443f28311124e221443d81d30a9e00d601a80c31941009e6bb80653096009cbed4037a7b2082a01acdb5006a35dc0308dab083e0164475862911ae00dc6ce4035806a36a403480738c5a361a034c0351b5236d403493591b56364420f9227086900d601a8d87004201be0148b7e806b36d43a18423066a18cc31a86271aee2dfc6ce844519de00d401940618c5e01846d440658c66361a030c6331b0e12e40308064805300a46ce86352832361a035c4b50d461c2c37c864f099a4faa034c4b500520196a0b8d9c80c312e44f1807b2dfa18a46bb802119e50166146828919de001c6144047851a4d9201bd57128a2361c24e9416806b328432b8dbd006a249c01b84411ad900de44283b5062657a201ac6390ca65e8c3ef40298c4a00a46d44031af8600d46dc80311b6a142c9f484450c3e1e7467781e3006636f201ac587088a00d2018c0311b7a160400f80358d1e5c12018cd6d005e00cc0188cef124e110c474841f194100ce6b6802f0066249c01897d31b6a502cbd14033876a2214474887b2bd2074c188854f1b6a13fc2238ca0806311046b697d52fa61f94bd18639298900be39f87430e8a36d41508dae8053189c3158d8716fe00860338020804f001cb824021888a5c1200cc581187d005e0cf8064802b305461a400981ce4b2a002c19d149100060008009002a001498b9401003e0512002c009002a1114000843d000e001401083bd23fa051400c99230886005c67988c70115005ec228095133e291c4f589a9002e114c0354021802a0ef40008015000e001401080270df20062013c7030043000406d80d70cee00540a28009088a0ee400380d9019a025c0498005297a0fecb1e87c50c4600641d78bbc8033265420d8a3c802f38dc52040158002001400a80170e1e0bec76c40179382103c4ca40158e26000400289c108261c6c51e40098012005437c83b9000e000406d80d901ae033401394bd08020ef40a24015800220e43878009800200144aa84110832270400389948003005c37c800900020ee400b976f002a500410d82d5262e085c21e801f07ba000c0d940178012000400b801907ae0f54a00821b03121a9c169843d0d8e4c5c00f925d09e2073a00cc001002e002400c870b0051006600c800700aa0082014c0010012005c2218007074e006421e844500ba00a400f8073034627c4264803502fe1b1c19882e50ee200cc86a9101009e0cec7be40298e1e005a010c29d0066178200cc3b9000e0f7414e82ad006606e200bc0090002005c1eb83d52802086c01882d3087a4fcc98b801f30c2040a00bc0610002001c0028715004100560028001000e008498b8009802a1bfc004401580121be40008017003205742228007000a005401740198002002400c8703003d006600083b907ba11140028019005200dc02880592bae2d3201bc0170002111400a801900120ee401b87cf07f610f4b53818508de0e141ee9215000a001c22182cd2d761d3c056982d2b72138c29e8b4c806f000400b8445002a006401483b9000e110c1ee82cd00121f3c16b8003017a071cb4284a50a3d00a600288a6803300041dc800708860f74166843d002e00243e785c912e202f4271850c802f0014000800700420056381800980021114000800907b6005a004c017000200dc00a805d00320f2c003885b0972002200cc001002a005c00c815902921b8cae04019800e3444ae04017802e00041dc801507ba0ab414e803710d20ee41ee8443000e00a404584b5003100a636283cb0033575c2c080190d2d005e0008037003e00a400b83b907ba10f40e581cd10b2000c507401780020054023879d006e007c0148017087a06149cf8516808f000400a8029002e0ee41ee82ad053a001c0bb818101822ef2014c001077200541ee82ad087a00dc00f8443000e005c01481870e160e9c023806907f2485491f836f001e05f2034c3a704c2485cbef4047874e061c13083f52fbd00a61dc83dd0d82001c1dc83dd005204fa00bc3b9002e0f72014c83b242e00a201bc70f002b0014000800723fa0054017c0470836050a00ac061000247f400f8015000e10f442d815d088600bc03485c30b9258f401b858d041100be002802f00de106c5ec8ec71d020d24753838b251609244b6406f98d218c459b40618002001c8fe871c808f2cdc31a8c46805f2fe420d8cca802b001c0028015004300bc63a8419162d00561dc80070f8a068400a812d02a260a413e94130f4d00561dc800707ba110c0a34001802a111c00a800523fa008403786f90002011c03f802123fa0054002806f00f601841d6407b80fa01ec2e0407f804247f402383ad000a01bc25c80618c660272023c02100c201fc8fe8015000a01bc4088581096a20c402387cb0c822ddc1ac83d90cc258b436340478042018403f91fd000a01bc00a8ab1013a12d438595d7014a204427b8581008e18e40488694808f590c02380832c2a249c47494a92be21a8c05f8627010d024603091fd000a008403780152c86020c9bf80910d8e) (q (ReplayFast.packedGroup 6 0x8e00880e300b20074016802303360644007803902c9008e01d975b005a0074001801101c60164032846b2f6a5934011403b805a0074001801106ee0dbc071805900ca11acbda964d14d2008e98b81310fb21e743cd8023007205b42e086c5087e0ac201cc44108d500ae98b95ee802301642389541045e073c03540038022000c38188068007004404d800331520164015803b079a10f400a90d9300e110c5f784092fbe299c01c84451e362c9401f884f256e0b641ee948701c60eea01dc02b0022026c00198a900b23ee401d980700a21f643e092fd05ba456c10f805f0e2a31e201dc00300b2005402e803a81333dac028405d8056004404d80033152110421f8051003a3dac05687d901a61f0416f405197da10145f7403b80221c0c16e402b81420046b30844300b2000cc549661012a10f400a8011125a447cac5910501320ce47c080510355004602c80033152598404a843d002a015c0cd9703088a01741a3802b1e3600e492d8375005a110ca96929523de0044a47403980764414136911f300e00e4595402bacc2016400198a9012a10f400a802b300e110c04cc0f117f500fe13d83dd038a5f7a015c3750212110c1d24003b15201640159661012a10f4001892d24b60dd402e802d05ea110ca969295074a5a4c8f78011021200fa001c0590056598404a843d0006562c02e82f505e2028a001c0590056598404a843d0132028c178800300bb598402c90d9014e3d3402e8860800762a402c802b2cc2025421e8a0900060e0c78d8f4d217a033a053c44521b2023c7a640a380b2598404a843d1e2a447c0018f4d088a01740478860813301640159661012a10f417b911f08363d32015c09b0146029c38180a905e213ac897800300b20b7416f8807003a09ec06984f3247e13c438a913703361c3c04c8407081e5f7c95b928507ba3f1c80e8fb919da339c674811700561762054c00321a61c0c403847521b1029e78a82f101423c1a051c2f705ea026c86980a18e06562a04dc7032b1d026604c8f2105ee0bd4894892d21bd026600190df05e244a4ac786fd25e5025621e846a80b346fc02c406b81925d6c03540918002101c643408b84a6021e32b81e5070a1fca02fc7450e8631da01ac97f0cdd00ae2a195310bae224441e40278096071495b800702c90046222843d03e100360458445001a00442038405004e1c5c0538010801b022c04a800d0882004401a8407080a009c57f812f0a5a0e3ca8f888910de23b4c2883c919561bdc382802a806b001c1e6808b012a00342208011080e02e405d8027146e547c44488ed07921c0c522402780220f7c00680cf0246001c0f4400d811600342228011081610148df8122801b022c220803500220254013809b00be02746838675001a222439f880d2de21c2c485405f8136022c01a80270166026438686fb010d009e04d8011006a025428580270eaa024404e805f0cea221c46b84052b2202dc00380ae8123004404c80070151009e0088027000e028405480110122101405b4091802200d4048873f0e8a0a842028caa8143004401a85e51216027633a928f03d5009e0088099004e101c51b40998022101c05c40278022009c20380ae804f004401a80910e7e1d141508407148900460458001017e0004209840f004e028c00887111a010046000840f0146104c0138095051a0044382809c8023025400080a1161a0e3c045803519d6110405a94230d36004446a82c7176a23f404c850b106a1e1a050c00101160284051840f017f111405f40a18002001c05f84130e2e009a04ec0011b0218b46d140878a161a8c08a864f0c3e0834043405f9d5e18b472f4035813a26c4050841b1edd00ae04a83350056017c3168034817f33943168cde817b1d0c214837111161e4c497941c817731b43168c4a817330c43168c2c816b35843168d648167179c6e540ab800259a40038204814f029c20281688153101457f40a78c5a101c052c4051801028e60c862d183d02860508001174d028638d8407136102760008007174e10145e8409b813600042028cea8137134400381930002101c67540958116111c04a8001163902560458447088a10145b940918f6e115c3f08927110a639c2a492868117000456e808b080a2472045c00115ba001c2038aea810f141442b93ea80df1edc03740838002218203fc00700ad01f60009668802f005c07e407b80025daa039c001085e57e4696407182ba504c2e1406f818a115cad5406b9522101c534406980024ee2032c0012cc1018660184051835016600f966080af00043344053833606ec0d78053247e012c7e6405381a2066c00081a5037606bc81493231f99011e0cb819501a24daa01accb92c663452019c001011d00c60009704805309cc15b80072ab5009e0148d86804301bc0138db908820084223844e804311046b681fb0a16009c6dc87551b5e36f438587b31b561a6c19680c31942111402c8cef076a00846c385a127b610cc44e4021804200a63168da88043142c0138db90eaa36bca05805331c60d446c8809b088a328424e8021088233bc6c38d6d0b321c2c6d580470d3620244694027806636ac0148b7f006a110401386570061009e0148b7f0882009a01ac0351b5218b42598d86806b00cc0148b7f1b56142c4f180ab194201642208d6d088a) (ReplayFast.packedGroup 6 0x33c4676815f0e1e339a034c2e300d1017620d805d0e2a101c00080b11b2a103c67183bd00fe106c02e8d9b02be1c0c6cb40b18836017437b80b3080e00042078ce3077a01fc3d9841b00ba10f46b184530e12366c3a280b10886326a059c001080e365a057c07301130ef48df807880e701fc0398d3a80ff00040038c67080e367a039c0012e610096012800c806b0004222808e804b000404784450002023c3ea8031004a47cc3ea85a10c4a01e2013c02700fe02bc01383350faa0004018808f019e47d4222802508821f5403996f50c5e189439f808900f2168401a80e7020902be000808f088a1f54012862d00f9009e3ea83bd0002023c0188027015e0224319807d0c4a612c03c40af8002023c00687d500a75d3c0184027877a009a024c0530e360122029c0010336014a042c07b010a353a056d1f5006102a612e8d68814f10642038aba8147010c55f40a1ab22528cb9b40358a1600d49f4409b81362cb43148b32813718ac31b8c38800b02442228005149218dc0a7941914dd015e01d8057181d00ee0008c27013600ec637862d189a226c24c409b881229ea01dc001184e102401d8a7a81330004065405d881e017202cc00100b102460008bfc811b0004243408b80020d1a044c0012c19021e0008fb8810b0004aea40139456004a03fc001097d008e0118d5c80f30004415406d809e35aa01dc06d18c600ec3158b3c80db00ec59e8057181e226c31a8c4c80af0004b07403b80ae29ec204803a80af09640358057190101ae98b804480af00048c64045a3fa1a5c0ba8690807700046134037804a00dc3818d3e806f009401b8d470e2a350c0008ce52a3624a4471870f1a7a10c438d8c06806f46fc012402b8f761d1422a80b0804f1f54012c0010665007e00f8001183e1014603401f8002101c2078ce4801f4d6401d400b984a05ec7ae86570016003c12d82072cce187c3ce8087098a022a007c00b01e6002c007801f0cae63940138f5d03da082c3ce879b0c36599c34698d30daa11843fa806b005601040fc88010c2655d48b1400f8cae3d7441f400b80023d7432b883f0016003c012800f006e002a012c22f003e109432b81e50f3a186cb33802508d2039c01880250736096449b40379eba1d7c4998030801f002c32b87f30fea1e743af87612cce015c022400b806e3d7432b8079001656dc3f987f526e61e7439f861b2cce13dca14822b00da01040fc807f019e1c74279830f039a003c1428b1f01122c5a03fc6570d1901b600586572b6e015a005c65731a608bc7ae865700fe002c1c287e90ac201b4234407f8cae573401892bd03ca1e74b3394290cae573400f81cd010a019203ccf5d021a01aca1e852906ee01e40f2879d2c2d01e61178f5d0cae1fa42b0806dab3e2a9412f406b821a195c3f987f50f3a0de430d856100f100de32b80370cae01b4ae6806a80db195c2b0806d31a601e67ae8657008a002cb4c966680db195c4ee806b803e018e389806480bf0004457405d880e012a02bc25d006101560ae803080a710645fe404b800233bc0248001157a000402580010c6e18d46bb8cf51b0d012e2228b7e8093066c018402180423672021c001082210646788007185500fe18980bc8077506403c403180fe00c2015d30b0049008e3ea801180021c8a001c43d0022016401580150076000c91b8e0f088a008a001c059087a00ac00a801100763c6c00190a3036e008c0aa814d00ae29ac01f836c8077016421e802b002a004400192b710ba428c1b6805314d60554011c0110006016421e802b002a43bc01d8f1b256e2174011836d20522ca45358149008607c42219294808741aca47931b323e441201dc0110006016421e802b002a43bc01d911f00925f7a01dc02b0022000c01d923706da2ca4535815d0c6a306201dc06d0022000c02c843d0056005487783cd2146012c01d87d52fb20d1c0e7939f291d00ee0158059087a005400883cd000643bc851804b1f02010c40b888100760db4210403b80b200540088f81273e523c01d9293262e0cd494a934e80970d54b6d90d9066a076c374404981ea0d8491b939320524c2483540238022008a01fd317032900ae0088003005610f40088003007e4adc42e8109009648fc0aa804921de428c81482e704324364a2d835509d613c497491051f02451c89f915b06ce023407780628093042420d800300b23d3423b870321122ea427592e921661b3485f403f800600fc78582f507b6431201fc2e705de0f6c783403b802201641a38f4d291d00ae1b78023a56e5f7a00dcdbb1b621d046db401180b211ac21e80650e2a006c008805900ca593422580030e064ce401180591f7200ac01c87452b9242fc495880d08f61e0a01ccc0b080a308a011c023081e01647dc80390e8a0194203870319d100e6b079700804743dc17380228057583c6074023a1ca008c1bb8306804743dc175913a8037016402a801100b259341f9822f08e20ddc011806500361c3c158803a80470124026835b1ed6006e028840f01210046032805908d6000c008837d06ee0dbc0118bfd005600e401f801b262e04c201fc03f00b2015621f846a807f00441be837700060dbc011802b055e014401dc2111ed500e601c843f055e2f34028402b800600441bb836f17fa038c015806480730154027835b0131))) (q (q (ReplayFast.packedGroup 6 0x17407280332bde14fc01d80250c5a18cc2b740438036023a01fc00100a100ae0108019005500de2e9863f006e307c47889292a3500f6be6815713e900ee04b81b480171c540054035808a002a019d317001500c63ec800a8053006c00080608047025c0ab96e923e616942788130802700c4009800300420094014806702ae008c00f40298036000c019840500522c9a019c01b00022ca431b800f182d008e31280228063002c01884050032006c0018021182611543818c0b0e2a1e6402b40318026006c00080210b66003431a83e51651009600d8001004900b604398ef003d004e00580030025009e013949e8057000c0434029800200a4001800f0c6e3372014c00f00060084203863717fd00960528c18803346fc00540118f661ed402540038002000a003c7030015001678f8f130efe3c62001c00b0006001c00d801100d20012008c01b0006001c0cd8019081218c42228b28800710f400380010056002c0038001004a000c3ec87c12b1611143ce8071262e1c54387802d006a013404084f3006201143468231002208fc036844301d20e9c01483870e7e006c01d821d006500c60058003088a01c400d8007006100d600580030e1e002c98b8001004a001c22182cd07b604c2018c6270c562cba016c0010085000e00083bd012a00040058025262e001c02c8003005a011c42980748007594c001402d8a46515401e4003800e000c70792b7035900960059317077a001c21e87d923fa11ac3cf83dd005a00c400d8035004a383c00240358016110c00391fd087a0ef42358715005a0e9c3ec879f07ba006c02b844500be01ac03881bf00663d9c8d48035183218d45944035871e037a019c007164a18d45f840318016001c12681c500d500b6003843d00570ef40164025832a594c1df83dc80431c6c005401d8e1e002a008c0930055002e019800b000200c4222825100c9002e01980010882002c1e6807d0132002c1e68011001601e40108025013a111c202807f00c600fc3138633003a026a012c00b079a024403e4021806a002e005844100a60232005c4450846026404280890c4e0034005805500e6013c012802081331c640328445006501be037864e812f4c5c0568032811f30242028c2080a7001c029402b812e00aa011c0270b85008601180208117183433c402b8c4200aa041c623005501be285802a80db19540154003800e000a01dc0070075017e036834480ab111c0194041801e0032010c021011a01cc0378001011100ce041803301160102019c63700be020c05080330b4201542e1408b800e022a020c041080a0262041c00f00670004041966b0065020e01986352d0500ce00d8033000e010431a80848067023c31a803280a7006c0294079876a0ecc03c4035880a01e2010c0010106006c2028035000e14b200ec01d0041028600e81d8813b00747a6409b803a35da047c01d167d023600e8cf8811300746774085803a3472041c01d1b6901fe00e8dbc80f300746b64073803a357a031c01d1941014e00e8c32809f007464b4041803a2d9a01ac01d18fd00ce00e8c4e804700746af80a30045009e2d0802a803b009c3ea801d00c600cc01387d5003a00c4003808b118e18d40554033888a1f5401380630039009e0138001088e023a013c035004e01040194035806a0004b4b40418faa00c403380ab009e18cc020404f8faa5e6c01840258c4e18cc015809d00bd007604180070109002e005802a8033006cb9f800480271c6c02e400f801e504c903400f80620064a0d815d001e009400980648033014ca0c96d7001f006425985c10f42506c029801d02ba003c12380648033506c00c804f00a6090c1de8443001d007651692e1003901063ea805f000e0232016c01b002900ae03f8079011201cc04d80a1005a00ac0538d368057006c03c808900820284003807300ae00ac3818c60808300b40038040814f323c01587031a65028e3a1852c805b111c01640a18e2a01e204dc40500ff000400d8c1d0e3601e203dc49d005d01e600d800100f601e4003977a80f701ec03c402d80fe026c202802c80ff1c6c03f409b80fe000400d871b183901fe03f8078805b00b403fc01b00fe001c164407f80fe1e74903801b013501fe3ec807e8137001c04d407b800e01ea03fc00700f60004003801b2ef501ee00d8c648083006c5fa402d8036301200ec9910d6200b400e889301520d5c020807f01d10096012807a8123003400587db0c4e02ba010c0211b6901fe19382ec80bb006c048405980360012025c059000e012c69340598036315a025c001080a3632021c3bd0129006e203840f0036106c025401b8002006c021805900d2006c00080590e2a01c46c2805d0b020f946ad406980e2003202ec05900ba01c400d80010e2a35d43198d8480bb006c00080438e2a029a00dc70f0036000402c807f008601c40ef40438002006c03f870300b201c40af8d81088a303200dc059077a00043878dad0036000402c83bd0e0636c405080a28037000402c83bd0efa010c55f870300e236240348d790e7e006c02e93b50f361f6202ec62700b9028e2218ca280d31c3c02c83bd000201a4051807f8e0601fc000815f08322ad203fc00108322ada034c0590a3601c4000800d14ca09640354059881e0b8c000806919de1c0c02c8ce90e2a) (ReplayFast.packedGroup 4 0xc0108007002a00cc014801b0056004402b801d00861a6c00b84c7000a007c01b8a1b005e15a424e84f5001a189401340058042000c02e80310f361e7400380150036015c0158745003200cc002801d0086004401a825504b2008c346863901161f7c0178927093a170401280090c6a01bc2e78b3a804700c43ce8581013e002200bc69b0e8a016c328801f0da218e447188ff2c4d005600d803880130084001805d003600cc52f82590069001621f8021000a002c00440058032006c0108015000659340728033005200ac00285650ace158400b9429316e020c32191510c2241b2002c02101ca000c02e8033000a1e44279857f004657ba016c01b17fe101460b400580320084b2680e501ce036c0018033005200ac00284a50ab2007c01189bc800b008400d8057003200540728003006600a4002803b02e21bacc5598b724d200b42e180248077006c00c8021002a000cb268033005200ec01884eb09e21e7400b85c100da189c012403b8026006c00c8021002a000cb26801f00461a1c6d340238006008407280d500ba098c011800c800b004c010801b00ae006400a80032c9a0394019805d009257bc00280f700ee206c45d803b039a011400f803d0c5a0092022c0210a7e000c01980290cf608a42b780170c5201b201dc0210006)) (q (ReplayFast.packedGroup 2 0xc000801b0052005400f80570c7e286a002c007000a00ac0108003001600040048031003a1e7400d805d007e0054021805707ca00340168633004a1a342e0863900f5003600d95df001e18e40129615005e16ec31a892708c62c9a004c0010016004c01080030036007c02b856b008200b2002c0010016) (ReplayFast.packedGroup 0 0xa008c0058007000a15a4019802b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42751 : (runProg 6 (evenMask 217) (s42751,get4 s42751 0) p42751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h94 h96 h100 h108 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s42751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3322,Z7204,(R u1 Z4 1)⟩,⟨Z657,Z4564,Z657,Z657⟩,⟨(R Z1392 u92 92),Z5078,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2254,Z5714,Z2254,Z2254⟩⟩,⟨⟨(R u100 Z185 100),Z3585,(R Z7394 u108 108),(R u100 Z185 100)⟩,⟨(R u65 Z856 65),Z4768,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z5190,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z5805,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z362 71),Z3829,Z7642,(R u71 Z362 71)⟩,⟨Z1002,Z4880,Z1002,Z1002⟩,⟨Z1898,Z5366,Z1898,Z1898⟩,⟨(R u116 Z2699 116),Z6794,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z522,Z4116,(R Z7839 u108 108),Z522⟩,⟨(R u71 Z1172 71),Z4965,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2067 100),Z5468,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7005 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3378,Z7247,(R u65 Z25 65)⟩,⟨(R u7 Z719 7),Z4614,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1418 28),Z5096,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5738,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z286,Z3642,Z7456,Z286⟩,⟨Z903,Z4794,Z903,Z903⟩,⟨(R Z1734 u36 36),Z5220,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2535 121),Z5835,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,Z7702,(R u65 Z418 65)⟩,⟨Z1056,Z4901,Z1056,Z1056⟩,⟨Z1928,Z5382,Z1928,Z1928⟩,⟨Z2735,(R Z6859 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u28 Z549 28),Z4186,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1224,Z5011,Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z5488,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z7056,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3445,Z7294,(R u1 Z42 1)⟩,⟨Z759,Z4716,Z759,Z759⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5146,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2408,Z5766,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z309 7),Z3722,Z7487,(R u7 Z309 7)⟩,⟨Z940,Z4816,Z940,Z940⟩,⟨Z1756,Z5278,Z1756,Z1756⟩,⟨(R u116 Z2590 116),Z5859,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z459,Z3988,Z7775,Z459⟩,⟨(R (R Z1100 u30 30) u54 54),Z4921,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5399,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,(R Z6897 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z574,Z4292,Z574,Z574⟩,⟨(R u121 Z1274 121),Z5032,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5535,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3046 121),(R Z7114 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,Z7340,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z807 u96 96),Z4748,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1594,Z5167,Z1594,Z1594⟩,⟨Z2435,Z5783,Z2435,Z2435⟩⟩,⟨⟨(R u71 Z329 71),Z3786,(R Z7553 u108 108),(R u71 Z329 71)⟩,⟨Z969,Z4863,Z969,Z969⟩,⟨(R u100 Z1845 100),Z5318,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2647 116),Z6732,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z485,Z4046,Z7802,Z485⟩,⟨(R u7 Z1135 7),Z4947,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5421,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2860,Z6937,Z2860,Z2860⟩⟩,⟨⟨Z625,Z4362,Z625,Z625⟩,⟨(R u28 Z1343 28),Z5049,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2232,Z5566,Z2232,Z2232⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7163 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R Z7223 u108 108),(R u1 Z12 1)⟩,⟨(R u94 Z681 94),Z4586,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5082,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2264 u36 36),Z5725,(R Z2264 u36 36),(R Z2264 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3594,(R Z7419 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z877,Z4777,Z877,Z877⟩,⟨(R u65 Z1689 65),Z5197,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z5814,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z366 71),Z3837,Z7660,(R u71 Z366 71)⟩,⟨(R u116 Z1009 116),Z4884,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1903,Z5370,Z1903,Z1903⟩,⟨(R u116 Z2703 116),Z6807,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z529,Z4130,(R Z7850 u108 108),Z529⟩,⟨Z1182,Z4973,Z1182,Z1182⟩,⟨Z2071,Z5472,Z2071,Z2071⟩,⟨(R u116 Z2910 116),Z7030,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3386,(R Z7261 u108 108),(R u65 Z29 65)⟩,⟨(R u7 Z725 7),Z4620,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5100,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5750,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨Z292,Z3649,Z7463,Z292⟩,⟨Z908,Z4798,Z908,Z908⟩,⟨(R u100 Z1739 100),Z5233,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2544 121),Z5842,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3883,(R Z7708 u108 108),(R u65 Z427 65)⟩,⟨Z1067,Z4906,Z1067,Z1067⟩,⟨Z1937,Z5386,Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),Z6884,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z554 28),Z4248,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1231,Z5015,Z1231,Z1231⟩,⟨(R u121 Z2123 121),Z5492,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z7061,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3471,Z7300,(R u65 Z62 65)⟩,⟨(R u32 Z774 32),Z4733,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5152,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2423,Z5770,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z316 7),Z3753,Z7507,(R u7 Z316 7)⟩,⟨Z944,Z4824,Z944,Z944⟩,⟨(R Z1787 u36 36),Z5296,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2613,Z5864,Z2613,Z2613⟩⟩,⟨⟨Z469,Z4010,Z7779,Z469⟩,⟨(R u94 Z1104 94),Z4927,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1990 7),Z5403,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z6903,Z2836,Z2836⟩⟩,⟨⟨(R Z594 u108 108),Z4308,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1280 121),Z5036,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5544,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3056 121),Z7138,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3525,Z7363,(R u71 (R u65 Z126 65) 71)⟩,⟨Z811,Z4752,Z811,Z811⟩,⟨(R Z1600 u96 96),Z5172,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2443,Z5787,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z333 71),Z3803,Z7582,(R u71 Z333 71)⟩,⟨Z973,Z4867,Z973,Z973⟩,⟨(R u100 Z1851 100),Z5322,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2652,Z6742,Z2652,Z2652⟩⟩,⟨⟨Z489,Z4064,(R Z7814 u108 108),Z489⟩,⟨(R u7 Z1143 7),Z4951,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z5426,Z2030,Z2030⟩,⟨Z2865,Z6954,Z2865,Z2865⟩⟩,⟨⟨Z635,Z4408,Z635,Z635⟩,⟨Z1358,Z5054,Z1358,Z1358⟩,⟨(R Z2236 u108 108),Z5576,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3255,(R Z7169 u108 108),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R Z7234 u108 108),(R u1 Z16 1)⟩,⟨(R u94 Z692 94),Z4594,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5086,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u46 Z2304 46),Z5729,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3614,Z7436,(R u71 (R u65 Z221 65) 71)⟩,⟨Z885,Z4784,Z885,Z885⟩,⟨(R u65 Z1698 65),Z5201,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5818,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z3858,(R Z7674 u108 108),(R u71 Z370 71)⟩,⟨Z1023,Z4888,Z1023,Z1023⟩,⟨Z1914,Z5374,Z1914,Z1914⟩,⟨(R u116 Z2707 116),(R Z6825 u108 108),(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z540,Z4154,Z540,Z540⟩,⟨(R u32 Z1200 32),Z5002,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u100 Z2075 100),Z5479,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7038,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,(R Z7274 u108 108),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),Z4644,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u94 Z1475 94),Z5108,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5755,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨Z296,Z3665,Z7469,Z296⟩,⟨Z912,Z4805,Z912,Z912⟩,⟨Z1746,Z5266,Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z5848,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z436,Z3903,Z7715,Z436⟩,⟨Z1074,Z4912,Z1074,Z1074⟩,⟨Z1963,Z5390,Z1963,Z1963⟩,⟨Z2761,Z6888,Z2761,Z2761⟩⟩,⟨⟨(R u28 Z560 28),Z4270,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1235,Z5019,Z1235,Z1235⟩,⟨Z2131,Z5502,Z2131,Z2131⟩,⟨(R u57 Z3022 57),Z7071,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,Z7306,(R u65 Z67 65)⟩,⟨Z785,Z4737,Z785,Z785⟩,⟨(R u32 Z1556 32),Z5156,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2427,Z5774,Z2427,Z2427⟩⟩,⟨⟨(R u71 Z320 71),Z3763,Z7517,(R u71 Z320 71)⟩,⟨Z952,Z4852,Z952,Z952⟩,⟨Z1791,Z5304,Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z5871,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z476,Z4022,Z7784,Z476⟩,⟨(R u94 Z1110 94),Z4936,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1996 7),Z5407,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,Z6918,Z2850,Z2850⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4334,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u28 Z1291 28),Z5040,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,Z5549,Z2198,Z2198⟩,⟨(R u121 Z3060 121),Z7145,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3534,Z7372,(R Z163 u36 36)⟩,⟨(R u65 Z840 65),Z4758,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1604 u96 96),Z5176,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2449,Z5794,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z338 7),Z3818,Z7604,(R u7 Z338 7)⟩,⟨(R u28 Z981 28),Z4871,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5326,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2658,Z6753,Z2658,Z2658⟩⟩,⟨⟨Z493,Z4086,Z7824,Z493⟩,⟨(R u7 Z1149 7),Z4957,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u36 36),Z5456,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2872,Z6976,Z2872,Z2872⟩⟩,⟨⟨Z646,Z4528,Z646,Z646⟩,⟨Z1384,Z5063,Z1384,Z1384⟩,⟨(R Z2240 u108 108),Z5584,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7184 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7241,(R u65 Z20 65)⟩,⟨(R u7 Z710 7),Z4604,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5092,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2336,Z5734,Z2336,Z2336⟩⟩,⟨⟨Z247,Z3632,(R Z7440 u108 108),Z247⟩,⟨Z894,Z4790,Z894,Z894⟩,⟨(R u65 Z1704 65),Z5212,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z5826,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z392 1),Z3862,Z7697,(R u1 Z392 1)⟩,⟨Z1049,Z4894,Z1049,Z1049⟩,⟨Z1923,Z5378,Z1923,Z1923⟩,⟨(R u116 (R u100 Z2711 100) 116),Z6851,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨Z545,Z4176,Z545,Z545⟩,⟨Z1212,Z5007,Z1212,Z1212⟩,⟨(R u57 Z2086 57),Z5484,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7048,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,Z7286,(R u1 Z37 1)⟩,⟨(R u71 Z748 71),Z4668,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1487,Z5140,Z1487,Z1487⟩,⟨Z2401,Z5759,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z304 7),Z3691,(R Z7479 u108 108),(R u7 Z304 7)⟩,⟨Z916,Z4809,Z916,Z916⟩,⟨(R u100 Z1752 100),Z5271,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5855,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z447,Z3979,(R Z7727 u108 108),Z447⟩,⟨Z1079,Z4916,Z1079,Z1079⟩,⟨(R (R Z1974 u110 110) u118 118),Z5395,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6893,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z564,Z4278,Z564,Z564⟩,⟨(R u121 Z1265 121),Z5024,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z5506,Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z7079,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R Z7328 u108 108),(R u65 Z71 65)⟩,⟨Z797,Z4743,Z797,Z797⟩,⟨Z1579,Z5162,Z1579,Z1579⟩,⟨Z2431,Z5779,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z325 71),Z3780,(R Z7535 u108 108),(R u71 Z325 71)⟩,⟨Z964,Z4859,Z964,Z964⟩,⟨(R u100 Z1797 100),Z5312,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2643 116),Z6719,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z480,Z4036,(R Z7791 u108 108),Z480⟩,⟨(R u94 Z1119 94),Z4943,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2012 71),Z5413,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2854,Z6923,Z2854,Z2854⟩⟩,⟨⟨Z609,Z4350,Z609,Z609⟩,⟨Z1322,Z5045,Z1322,Z1322⟩,⟨Z2212,Z5557,Z2212,Z2212⟩,⟨(R (R (R (R Z3120 u92 92) u108 108) u122 122) u128 128),Z7155,(R (R (R (R Z3120 u92 92) u108 108) u122 122) u128 128),(R (R (R (R Z3120 u92 92) u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z181,Z3563,Z7382,Z181⟩,⟨(R u65 Z849 65),Z4762,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1614 32),Z5184,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2453,Z5799,Z2453,Z2453⟩⟩,⟨⟨(R u7 Z342 7),Z3825,Z7631,(R u7 Z342 7)⟩,⟨(R Z993 u52 52),Z4875,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1879,Z5338,Z1879,Z1879⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6775 u108 108),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z515,Z4100,Z7831,Z515⟩,⟨(R u71 Z1165 71),Z4961,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2059,Z5463,Z2059,Z2059⟩,⟨Z2876,Z6985,Z2876,Z2876⟩⟩,⟨⟨Z651,Z4554,Z651,Z651⟩,⟨(R Z1388 u92 92),Z5067,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2246,Z5710,Z2246,Z2246⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,Z7206,(R u1 Z5 1)⟩,⟨Z663,Z4572,Z663,Z663⟩,⟨Z1393,Z5079,Z1393,Z1393⟩,⟨Z2255,Z5715,Z2255,Z2255⟩⟩,⟨⟨(R u100 Z186 100),Z3589,Z7400,(R u100 Z186 100)⟩,⟨Z859,Z4770,Z859,Z859⟩,⟨(R u1 Z1666 1),Z5191,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z5808,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z363 71),Z3830,Z7653,(R u71 Z363 71)⟩,⟨(R u116 Z1003 116),Z4881,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1899,Z5367,Z1899,Z1899⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6795,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z523,Z4124,(R Z7843 u108 108),Z523⟩,⟨(R u71 Z1174 71),Z4969,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2068 100),Z5469,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7008,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3382,Z7257,(R u65 Z26 65)⟩,⟨(R u7 Z720 7),Z4616,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1447,Z5097,Z1447,Z1447⟩,⟨(R Z2347 u125 125),Z5741,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z288,Z3644,(R Z7457 u108 108),Z288⟩,⟨Z904,Z4795,Z904,Z904⟩,⟨(R Z1735 u36 36),Z5221,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2538 121),Z5836,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3880,Z7704,(R u65 Z421 65)⟩,⟨Z1058,Z4903,Z1058,Z1058⟩,⟨(R u46 Z1929 46),Z5383,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2738,Z6866,Z2738,Z2738⟩⟩,⟨⟨Z551,Z4192,Z551,Z551⟩,⟨Z1227,Z5012,Z1227,Z1227⟩,⟨(R u121 Z2117 121),Z5489,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z7057,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3446,Z7295,(R u1 Z43 1)⟩,⟨(R u32 Z761 32),Z4724,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5149,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2413,Z5767,Z2413,Z2413⟩⟩,⟨⟨(R u7 Z312 7),Z3729,Z7490,(R u7 Z312 7)⟩,⟨Z941,Z4817,Z941,Z941⟩,⟨Z1758,Z5283,Z1758,Z1758⟩,⟨Z2596,Z5860,Z2596,Z2596⟩⟩,⟨⟨Z461,Z3990,Z7776,Z461⟩,⟨(R (R Z1101 u30 30) u54 54),Z4922,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5400,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,Z6898,Z2827,Z2827⟩⟩,⟨⟨Z577,Z4298,Z577,Z577⟩,⟨(R u121 Z1276 121),Z5033,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5540,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3047 121),Z7119,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,Z7342,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z808 u96 96),Z4749,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1595,Z5169,Z1595,Z1595⟩,⟨Z2437,Z5784,Z2437,Z2437⟩⟩,⟨⟨(R u71 Z330 71),Z3787,(R Z7561 u108 108),(R u71 Z330 71)⟩,⟨Z970,Z4864,Z970,Z970⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5319,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2648 116),Z6733,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z486,Z4058,Z7809,Z486⟩,⟨(R u7 Z1137 7),Z4948,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z5423,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2862,(R Z6942 u108 108),Z2862,Z2862⟩⟩,⟨⟨Z629,Z4364,Z629,Z629⟩,⟨(R u28 Z1346 28),Z5050,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2233,Z5569,Z2233,Z2233⟩,⟨(R (R Z3234 u61 61) u64 64),Z7164,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3328,Z7224,(R u1 Z13 1)⟩,⟨(R u94 Z684 94),Z4588,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5083,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2268 u36 36),Z5726,(R Z2268 u36 36),(R Z2268 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3596,Z7423,(R u7 (R u1 Z205 1) 7)⟩,⟨Z879,Z4779,Z879,Z879⟩,⟨(R u65 Z1692 65),Z5198,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z5815,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z367 71),Z3839,Z7666,(R u71 Z367 71)⟩,⟨(R u116 Z1012 116),Z4885,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1905,Z5371,Z1905,Z1905⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6814 u108 108),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z531,Z4132,Z531,Z531⟩,⟨(R u32 Z1193 32),Z4974,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2072,Z5473,Z2072,Z2072⟩,⟨(R u116 Z2911 116),(R Z7031 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3388,Z7262,(R u65 Z30 65)⟩,⟨(R u71 Z733 71),Z4624,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5101,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5752,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨Z293,Z3651,(R Z7464 u108 108),Z293⟩,⟨Z909,Z4799,Z909,Z909⟩,⟨(R u100 Z1740 100),Z5258,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2547 121),Z5844,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3884,Z7709,(R u65 Z428 65)⟩,⟨Z1070,Z4907,Z1070,Z1070⟩,⟨(R u46 Z1939 46),Z5387,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6885,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z555,Z4254,Z555,Z555⟩,⟨(R Z1232 u96 96),Z5016,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2125 121),Z5497,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3019 57),Z7063,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,Z7302,(R u65 Z63 65)⟩,⟨(R u32 Z775 32),Z4734,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1553,Z5153,Z1553,Z1553⟩,⟨Z2424,Z5771,Z2424,Z2424⟩⟩,⟨⟨(R u7 Z317 7),Z3754,(R Z7508 u108 108),(R u7 Z317 7)⟩,⟨Z945,Z4825,Z945,Z945⟩,⟨(R Z1788 u36 36),Z5301,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2629,Z5866,Z2629,Z2629⟩⟩,⟨⟨Z470,Z4012,Z7781,Z470⟩,⟨Z1105,Z4929,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5404,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,Z6905,Z2838,Z2838⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4310,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1282,Z5037,Z1282,Z1282⟩,⟨Z2189,Z5545,Z2189,Z2189⟩,⟨(R u121 Z3057 121),Z7140,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3527,(R Z7366 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),Z4753,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1601 u96 96),Z5173,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2444,Z5788,Z2444,Z2444⟩⟩,⟨⟨Z334,Z3805,(R Z7584 u108 108),Z334⟩,⟨(R u28 Z975 28),Z4868,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5323,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2655,Z6743,Z2655,Z2655⟩⟩,⟨⟨Z490,Z4080,Z7818,Z490⟩,⟨(R u7 Z1145 7),Z4952,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z5427,Z2044,Z2044⟩,⟨Z2866,(R Z6955 u108 108),Z2866,Z2866⟩⟩,⟨⟨Z638,Z4416,Z638,Z638⟩,⟨Z1378,Z5056,Z1378,Z1378⟩,⟨(R Z2237 u108 108),Z5579,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3256,Z7173,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,Z7237,(R u1 Z17 1)⟩,⟨(R Z700 u110 110),Z4595,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5087,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2310,Z5730,Z2310,Z2310⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3617,Z7437,(R u71 (R u65 Z231 65) 71)⟩,⟨Z887,Z4785,Z887,Z887⟩,⟨(R u65 Z1700 65),Z5202,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5819,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z386,Z3859,(R Z7678 u108 108),Z386⟩,⟨Z1032,Z4889,Z1032,Z1032⟩,⟨Z1919,Z5375,Z1919,Z1919⟩,⟨(R u116 (R u100 Z2708 100) 116),Z6830,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,⟨(R u32 Z1202 32),Z5003,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2076,Z5481,Z2076,Z2076⟩,⟨(R u57 Z2939 57),Z7042,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R Z7279 u108 108),(R u65 Z34 65)⟩,⟨(R u71 Z742 71),Z4646,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u94 Z1476 94),Z5113,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5756,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨Z297,Z3670,(R Z7470 u108 108),Z297⟩,⟨Z913,Z4806,Z913,Z913⟩,⟨(R u100 Z1749 100),Z5268,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2556,Z5850,Z2556,Z2556⟩⟩,⟨⟨Z440,Z3974,Z7717,Z440⟩,⟨Z1075,Z4913,Z1075,Z1075⟩,⟨(R (R Z1971 u110 110) u118 118),Z5392,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2764,Z6889,Z2764,Z2764⟩⟩,⟨⟨Z561,Z4272,Z561,Z561⟩,⟨(R u57 Z1239 57),Z5020,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5503,Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z7073,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,Z7308,(R u65 Z68 65)⟩,⟨Z788,Z4740,Z788,Z788⟩,⟨(R u32 Z1557 32),Z5157,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2428,Z5776,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z321 71),Z3775,(R Z7518 u108 108),(R u71 Z321 71)⟩,⟨Z954,Z4854,Z954,Z954⟩,⟨(R u100 Z1793 100),Z5305,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2635 u52 52),Z5872,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z477,Z4024,(R Z7787 u108 108),Z477⟩,⟨(R u94 Z1113 94),Z4937,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1997 7),Z5408,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z6919,Z2851,Z2851⟩⟩,⟨⟨Z599,Z4338,Z599,Z599⟩,⟨(R (R Z1313 u30 30) u58 58),Z5041,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2200,Z5550,Z2200,Z2200⟩,⟨Z3069,(R Z7148 u108 108),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3546,Z7378,(R Z164 u36 36)⟩,⟨(R u65 Z843 65),Z4759,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1605,Z5177,Z1605,Z1605⟩,⟨Z2450,Z5795,Z2450,Z2450⟩⟩,⟨⟨(R u7 Z339 7),Z3821,Z7615,(R u7 Z339 7)⟩,⟨Z982,Z4872,Z982,Z982⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5330,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2659,Z6755,Z2659,Z2659⟩⟩,⟨⟨Z499,Z4088,Z7826,Z499⟩,⟨(R u71 Z1158 71),Z4958,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u36 36),Z5457,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2873,(R Z6978 u108 108),Z2873,Z2873⟩⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨Z1385,Z5064,Z1385,Z1385⟩,⟨Z2241,Z5586,Z2241,Z2241⟩,⟨(R (R Z3260 u125 125) u128 128),Z7185,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7243,(R u65 Z21 65)⟩,⟨(R u7 Z713 7),Z4610,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5093,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5735,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z267,Z3633,Z7441,Z267⟩,⟨Z897,Z4791,Z897,Z897⟩,⟨Z1706,Z5214,Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z5827,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3864,Z7698,(R u1 Z398 1)⟩,⟨Z1050,Z4896,Z1050,Z1050⟩,⟨Z1924,Z5379,Z1924,Z1924⟩,⟨(R u116 (R u100 Z2712 100) 116),(R Z6852 u108 108),(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨Z546,Z4178,Z546,Z546⟩,⟨Z1215,Z5008,Z1215,Z1215⟩,⟨(R u57 Z2089 57),Z5485,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),(R Z7049 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3428,(R Z7287 u108 108),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),Z4670,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1499 u125 125),Z5141,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2402,Z5760,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z305 7),Z3696,Z7482,(R u7 Z305 7)⟩,⟨Z917,Z4810,Z917,Z917⟩,⟨(R u100 Z1753 100),Z5272,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5856,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z452,Z3980,(R Z7729 u108 108),Z452⟩,⟨Z1082,Z4917,Z1082,Z1082⟩,⟨(R (R Z1975 u110 110) u118 118),Z5396,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6894,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z565 28),Z4280,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1268 121),Z5027,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2154 46),Z5507,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3033 57),(R Z7091 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z87,Z3508,Z7332,Z87⟩,⟨Z799,Z4744,Z799,Z799⟩,⟨Z1590,Z5163,Z1590,Z1590⟩,⟨Z2432,Z5780,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z326 71),Z3782,Z7536,(R u71 Z326 71)⟩,⟨Z966,Z4860,Z966,Z966⟩,⟨(R u100 Z1799 100),Z5313,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2644 116),Z6720,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z481,Z4040,(R Z7793 u108 108),Z481⟩,⟨(R Z1125 u118 118),Z4944,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),Z5414,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2855,(R Z6928 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z612,Z4354,Z612,Z612⟩,⟨(R u94 Z1331 94),Z5046,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2226,Z5559,Z2226,Z2226⟩,⟨Z3211,Z7157,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3564,(R Z7384 u108 108),(R u100 Z182 100)⟩,⟨(R u65 Z851 65),Z4765,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5185,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2454,Z5800,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z343 7),Z3826,Z7634,(R u7 Z343 7)⟩,⟨Z997,Z4876,Z997,Z997⟩,⟨Z1893,Z5363,Z1893,Z1893⟩,⟨(R u116 Z2696 116),Z6784,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z517,Z4104,Z7834,Z517⟩,⟨(R u71 Z1167 71),Z4962,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2061 100),Z5465,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2877,(R Z6988 u108 108),Z2877,Z2877⟩⟩,⟨⟨Z652,Z4556,Z652,Z652⟩,⟨(R Z1389 u92 92),Z5071,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2248,Z5711,Z2248,Z2248⟩,⟨Z3318,(R Z7198 u108 108),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R Z7211 u108 108),(R u1 Z6 1)⟩,⟨(R u46 Z667 46),Z4582,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5080,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2258,Z5716,Z2258,Z2258⟩⟩,⟨⟨(R u100 Z187 100),Z3591,(R Z7407 u108 108),(R u100 Z187 100)⟩,⟨Z864,Z4774,Z864,Z864⟩,⟨(R u1 Z1672 1),Z5192,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u46 Z2465 46),Z5809,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u71 Z364 71),Z3833,(R Z7656 u108 108),(R u71 Z364 71)⟩,⟨(R u116 Z1006 116),Z4882,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1900,Z5368,Z1900,Z1900⟩,⟨(R u116 Z2701 116),Z6798,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z525,Z4126,(R Z7845 u108 108),Z525⟩,⟨(R u71 Z1175 71),Z4971,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2069 100),Z5470,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7017,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3384,Z7258,(R u65 Z27 65)⟩,⟨(R u7 Z722 7),Z4618,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1458,Z5098,Z1458,Z1458⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5742,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨Z289,Z3645,Z7458,Z289⟩,⟨Z905,Z4796,Z905,Z905⟩,⟨(R Z1736 u36 36),Z5225,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2541 121),Z5837,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3881,Z7705,(R u65 Z422 65)⟩,⟨Z1060,Z4904,Z1060,Z1060⟩,⟨Z1931,Z5384,Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6874 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z552 28),Z4236,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1229 u96 96),Z5013,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2119 121),Z5490,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z7059,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3447,Z7296,(R u1 Z44 1)⟩,⟨(R u32 Z770 32),Z4730,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5150,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2415,Z5768,Z2415,Z2415⟩⟩,⟨⟨(R u7 Z314 7),Z3732,(R Z7497 u108 108),(R u7 Z314 7)⟩,⟨Z942,Z4819,Z942,Z942⟩,⟨Z1763,Z5292,Z1763,Z1763⟩,⟨(R u116 Z2602 116),Z5861,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z462,Z3996,Z7777,Z462⟩,⟨(R (R Z1102 u30 30) u54 54),Z4923,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5401,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z6900,Z2830,Z2830⟩⟩,⟨⟨Z583,Z4300,Z583,Z583⟩,⟨(R u121 Z1277 121),Z5034,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5542,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z3048 121),Z7121,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3522,Z7346,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z809 u96 96),Z4750,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1597,Z5170,Z1597,Z1597⟩,⟨Z2439,Z5785,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z331 71),Z3789,(R Z7563 u108 108),(R u71 Z331 71)⟩,⟨Z971,Z4865,Z971,Z971⟩,⟨(R u100 Z1848 100),Z5320,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2649 116),Z6735,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z487,Z4060,Z7811,Z487⟩,⟨(R u7 Z1139 7),Z4949,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z5424,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,Z6945,Z2863,Z2863⟩⟩,⟨⟨Z631,Z4366,Z631,Z631⟩,⟨(R u28 Z1347 28),Z5052,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2234,Z5570,Z2234,Z2234⟩,⟨(R (R Z3235 u61 61) u64 64),Z7166,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3335,Z7227,(R u1 Z14 1)⟩,⟨(R u94 Z686 94),Z4590,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u28 Z1403 28),Z5084,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2295,Z5727,Z2295,Z2295⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3610,(R Z7430 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z882,Z4782,Z882,Z882⟩,⟨(R u65 Z1694 65),Z5199,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5816,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z3841,Z7668,(R u71 Z368 71)⟩,⟨(R u116 Z1015 116),Z4886,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1908,Z5372,Z1908,Z1908⟩,⟨(R u116 Z2705 116),Z6815,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z535,Z4146,Z535,Z535⟩,⟨Z1195,Z4977,Z1195,Z1195⟩,⟨(R u100 Z2073 100),Z5476,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2914,(R Z7033 u108 108),Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,Z7264,(R u65 Z31 65)⟩,⟨(R u71 Z736 71),Z4628,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5105,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5753,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨Z294,Z3661,Z7465,Z294⟩,⟨Z910,Z4802,Z910,Z910⟩,⟨(R u100 Z1741 100),Z5260,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2548 121),Z5845,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3885,Z7711,(R u65 Z430 65)⟩,⟨Z1072,Z4910,Z1072,Z1072⟩,⟨Z1951,Z5388,Z1951,Z1951⟩,⟨Z2757,Z6886,Z2757,Z2757⟩⟩,⟨⟨(R u28 Z556 28),Z4256,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1233 u96 96),Z5017,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2126 121),Z5498,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R Z7064 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7303 u108 108),(R u65 Z64 65)⟩,⟨(R u32 Z777 32),Z4735,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1554 32),Z5154,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2425,Z5772,Z2425,Z2425⟩⟩,⟨⟨(R u71 Z318 71),Z3756,Z7513,(R u71 Z318 71)⟩,⟨Z947,Z4849,Z947,Z947⟩,⟨(R Z1789 u36 36),Z5302,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2632,Z5868,Z2632,Z2632⟩⟩,⟨⟨Z472,Z4014,Z7782,Z472⟩,⟨(R u94 Z1107 94),Z4930,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1993 7),Z5405,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z6906,Z2839,Z2839⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4312,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1288,Z5038,Z1288,Z1288⟩,⟨Z2194,Z5546,Z2194,Z2194⟩,⟨(R u121 Z3058 121),(R Z7141 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨Z141,Z3528,Z7367,Z141⟩,⟨(R u1 Z817 1),Z4754,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1602 u96 96),Z5174,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2446,Z5789,Z2446,Z2446⟩⟩,⟨⟨(R u7 Z335 7),Z3806,Z7585,(R u7 Z335 7)⟩,⟨Z976,Z4869,Z976,Z976⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5324,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2656,(R Z6744 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z491,Z4082,Z7822,Z491⟩,⟨(R u7 Z1146 7),Z4955,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2046,Z5429,Z2046,Z2046⟩,⟨Z2868,Z6965,Z2868,Z2868⟩⟩,⟨⟨Z641,Z4516,Z641,Z641⟩,⟨Z1379,Z5057,Z1379,Z1379⟩,⟨(R Z2238 u108 108),Z5580,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3257,Z7179,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7239,(R u1 Z18 1)⟩,⟨Z705,Z4596,Z705,Z705⟩,⟨(R u28 Z1409 28),Z5088,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2332,Z5732,Z2332,Z2332⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3619,Z7438,(R u71 (R u65 Z232 65) 71)⟩,⟨Z891,Z4788,Z891,Z891⟩,⟨(R u65 Z1701 65),Z5204,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5821,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z387,Z3860,(R Z7682 u108 108),Z387⟩,⟨Z1044,Z4891,Z1044,Z1044⟩,⟨Z1920,Z5376,Z1920,Z1920⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6835 u108 108),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z543,Z4168,Z543,Z543⟩,⟨Z1205,Z5005,Z1205,Z1205⟩,⟨Z2080,Z5482,Z2080,Z2080⟩,⟨(R u57 Z2941 57),Z7044,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨Z35,Z3424,(R Z7283 u108 108),Z35⟩,⟨(R u71 Z745 71),Z4648,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u94 Z1479 94),Z5114,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5757,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨Z298,Z3689,Z7473,Z298⟩,⟨Z914,Z4807,Z914,Z914⟩,⟨(R u100 Z1750 100),Z5269,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2560,Z5851,Z2560,Z2560⟩⟩,⟨⟨Z441,Z3976,(R Z7719 u108 108),Z441⟩,⟨Z1076,Z4914,Z1076,Z1076⟩,⟨(R Z1972 u110 110),Z5393,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6890,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z562 28),Z4274,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u57 Z1242 57),Z5021,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2147 46),Z5504,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3030 57),Z7077,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,Z7309,(R u65 Z69 65)⟩,⟨Z791,Z4741,Z791,Z791⟩,⟨(R u32 Z1560 32),Z5158,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2429,Z5777,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z322 71),Z3776,Z7521,(R u71 Z322 71)⟩,⟨Z958,Z4857,Z958,Z958⟩,⟨(R u100 Z1794 100),Z5307,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2640 116),Z6713,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z478,Z4028,Z7788,Z478⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5410,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,Z6920,Z2852,Z2852⟩⟩,⟨⟨Z602,Z4340,Z602,Z602⟩,⟨(R u94 Z1319 94),Z5042,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2206,Z5552,Z2206,Z2206⟩,⟨Z3071,Z7153,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3547,(R Z7379 u108 108),(R Z165 u36 36)⟩,⟨(R u65 Z845 65),Z4760,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5181,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2451,Z5796,Z2451,Z2451⟩⟩,⟨⟨(R u7 Z340 7),Z3823,(R Z7627 u108 108),(R u7 Z340 7)⟩,⟨(R u28 Z984 28),Z4873,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5333,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2665,(R Z6760 u108 108),Z2665,Z2665⟩⟩,⟨⟨Z503,Z4092,(R Z7827 u108 108),Z503⟩,⟨(R u71 Z1161 71),Z4959,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2057 100),Z5461,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2874,Z6983,Z2874,Z2874⟩⟩,⟨⟨Z649,Z4546,Z649,Z649⟩,⟨Z1386,Z5065,Z1386,Z1386⟩,⟨Z2243,Z5708,Z2243,Z2243⟩,⟨(R (R Z3261 u125 125) u128 128),Z7191,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R Z7244 u108 108),(R u65 Z22 65)⟩,⟨(R u7 Z714 7),Z4611,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5094,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5736,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z268,Z3635,Z7443,Z268⟩,⟨Z899,Z4792,Z899,Z899⟩,⟨Z1712,Z5215,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z5830,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z410,Z3866,Z7700,Z410⟩,⟨Z1053,Z4897,Z1053,Z1053⟩,⟨Z1925,Z5380,Z1925,Z1925⟩,⟨(R u116 Z2714 116),Z6853,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z547,Z4179,Z547,Z547⟩,⟨Z1220,Z5009,Z1220,Z1220⟩,⟨(R u57 Z2095 57),Z5486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z7050,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3430,(R Z7289 u108 108),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),Z4688,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5142,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2404,Z5761,Z2404,Z2404⟩⟩,⟨⟨(R u7 Z306 7),Z3713,(R Z7483 u108 108),(R u7 Z306 7)⟩,⟨Z926,Z4811,Z926,Z926⟩,⟨(R u100 Z1754 100),Z5275,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5857,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z453,Z3984,Z7769,Z453⟩,⟨Z1088,Z4918,Z1088,Z1088⟩,⟨(R (R Z1976 u110 110) u118 118),Z5397,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z6895,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u28 Z566 28),Z4286,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1270 121),Z5029,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2160 u58 58),Z5508,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3034 57),Z7098,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3509,Z7336,(R u7 (R u1 Z89 1) 7)⟩,⟨Z802,Z4745,Z802,Z802⟩,⟨Z1591,Z5164,Z1591,Z1591⟩,⟨Z2433,Z5781,Z2433,Z2433⟩⟩,⟨⟨(R u71 Z327 71),Z3783,Z7538,(R u71 Z327 71)⟩,⟨Z967,Z4861,Z967,Z967⟩,⟨Z1805,Z5316,Z1805,Z1805⟩,⟨(R u116 Z2645 116),(R Z6727 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z482,Z4042,Z7795,Z482⟩,⟨Z1129,Z4945,Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5415,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2856,Z6934,Z2856,Z2856⟩⟩,⟨⟨Z615,Z4356,Z615,Z615⟩,⟨(R (R Z1338 u92 92) u122 122),Z5047,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2228,Z5564,Z2228,Z2228⟩,⟨Z3231,Z7158,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3566,(R Z7388 u108 108),(R u100 Z183 100)⟩,⟨(R u65 Z853 65),Z4766,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5187,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u46 Z2455 46),Z5801,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u7 Z344 7),Z3827,Z7636,(R u7 Z344 7)⟩,⟨Z999,Z4877,Z999,Z999⟩,⟨Z1894,Z5364,Z1894,Z1894⟩,⟨(R u116 Z2697 116),(R Z6789 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z518,Z4108,Z7836,Z518⟩,⟨(R u71 Z1169 71),Z4963,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2062 100),Z5466,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2878,Z6991,Z2878,Z2878⟩⟩,⟨⟨Z653,Z4560,Z653,Z653⟩,⟨(R Z1390 u92 92),Z5073,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2249,Z5712,Z2249,Z2249⟩,⟨Z3319,Z7199,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3326,Z7218,(R u1 Z7 1)⟩,⟨Z679,Z4584,Z679,Z679⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5081,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2261,Z5718,Z2261,Z2261⟩⟩,⟨⟨Z188,Z3593,Z7408,Z188⟩,⟨Z875,Z4775,Z875,Z875⟩,⟨(R u1 Z1674 1),Z5193,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u46 Z2469 46),Z5810,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z365 71),Z3835,Z7659,(R u71 Z365 71)⟩,⟨Z1008,Z4883,Z1008,Z1008⟩,⟨Z1902,Z5369,Z1902,Z1902⟩,⟨(R u116 (R u100 Z2702 100) 116),(R Z6802 u108 108),(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨Z526,Z4128,Z7847,Z526⟩,⟨Z1177,Z4972,Z1177,Z1177⟩,⟨Z2070,Z5471,Z2070,Z2070⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7021,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,Z7260,(R u65 Z28 65)⟩,⟨(R u7 Z723 7),Z4619,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1461,Z5099,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5745,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨Z291,Z3647,Z7460,Z291⟩,⟨Z906,Z4797,Z906,Z906⟩,⟨(R Z1738 u36 36),Z5229,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2542 121),Z5841,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3882,Z7707,(R u65 Z424 65)⟩,⟨Z1062,Z4905,Z1062,Z1062⟩,⟨(R u46 Z1935 46),Z5385,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6878 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z553,Z4240,Z553,Z553⟩,⟨(R Z1230 u96 96),Z5014,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2121 121),Z5491,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7060,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3449,Z7298,(R u1 Z45 1)⟩,⟨(R u32 Z772 32),Z4732,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5151,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2422,Z5769,Z2422,Z2422⟩⟩,⟨⟨(R u7 Z315 7),Z3750,Z7503,(R u7 Z315 7)⟩,⟨Z943,Z4822,Z943,Z943⟩,⟨Z1765,Z5293,Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),Z5862,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z467,Z4008,(R Z7778 u108 108),Z467⟩,⟨Z1103,Z4926,Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5402,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,Z6901,Z2834,Z2834⟩⟩,⟨⟨(R Z593 u92 92),Z4306,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u121 Z1279 121),Z5035,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5543,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3055 121),(R Z7124 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R Z7349 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z810 u96 96),Z4751,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1598,Z5171,Z1598,Z1598⟩,⟨Z2441,Z5786,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z332 71),Z3801,Z7579,(R u71 Z332 71)⟩,⟨(R u28 Z972 28),Z4866,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5321,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2651,Z6739,Z2651,Z2651⟩⟩,⟨⟨Z488,Z4062,(R Z7812 u108 108),Z488⟩,⟨(R u7 Z1141 7),Z4950,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5425,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,Z6950,Z2864,Z2864⟩⟩,⟨⟨Z632,Z4388,Z632,Z632⟩,⟨(R u28 Z1349 28),Z5053,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2235,Z5575,Z2235,Z2235⟩,⟨Z3254,(R Z7167 u108 108),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7233,(R u1 Z15 1)⟩,⟨Z689,Z4592,Z689,Z689⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5085,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u46 Z2299 46),Z5728,(R u46 Z2299 46),(R u46 Z2299 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3613,Z7435,(R u7 (R u1 Z207 1) 7)⟩,⟨Z883,Z4783,Z883,Z883⟩,⟨(R u65 Z1695 65),Z5200,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5817,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z369 71),Z3854,Z7672,(R u71 Z369 71)⟩,⟨(R Z1017 u92 92),Z4887,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1911,Z5373,Z1911,Z1911⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6818,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z538,Z4150,Z538,Z538⟩,⟨(R u32 Z1197 32),Z4978,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 Z2074 100),Z5477,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u116 Z2923 116),Z7037,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3410,Z7267,(R u65 Z32 65)⟩,⟨(R u71 Z739 71),Z4632,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5106,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5754,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨Z295,Z3663,Z7467,Z295⟩,⟨Z911,Z4803,Z911,Z911⟩,⟨Z1743,Z5265,Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z5846,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3886,(R Z7714 u108 108),(R u65 Z431 65)⟩,⟨Z1073,Z4911,Z1073,Z1073⟩,⟨Z1954,Z5389,Z1954,Z1954⟩,⟨Z2758,Z6887,Z2758,Z2758⟩⟩,⟨⟨(R u28 Z558 28),Z4260,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1234 u96 96),Z5018,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2128 121),Z5501,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z7070,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z7304,(R u65 Z66 65)⟩,⟨Z780,Z4736,Z780,Z780⟩,⟨(R u32 Z1555 32),Z5155,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2426,Z5773,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z319 71),Z3757,Z7514,(R u71 Z319 71)⟩,⟨Z948,Z4851,Z948,Z948⟩,⟨(R Z1790 u36 36),Z5303,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2633,Z5869,Z2633,Z2633⟩⟩,⟨⟨Z473,Z4020,(R Z7783 u108 108),Z473⟩,⟨Z1108,Z4935,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5406,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,(R Z6913 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4330,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u28 Z1290 28),Z5039,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2196,Z5548,Z2196,Z2196⟩,⟨(R u121 Z3059 121),Z7144,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨Z162,Z3531,Z7369,Z162⟩,⟨(R u1 Z823 1),Z4757,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1603 u96 96),Z5175,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2448,Z5791,Z2448,Z2448⟩⟩,⟨⟨(R u7 Z336 7),Z3809,(R Z7601 u108 108),(R u7 Z336 7)⟩,⟨(R u28 Z978 28),Z4870,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z1857 100),Z5325,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2657,Z6749,Z2657,Z2657⟩⟩,⟨⟨Z492,Z4084,(R Z7823 u108 108),Z492⟩,⟨(R u7 Z1148 7),Z4956,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u36 36),Z5454,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2869,Z6973,Z2869,Z2869⟩⟩,⟨⟨Z644,Z4524,Z644,Z644⟩,⟨Z1381,Z5058,Z1381,Z1381⟩,⟨(R Z2239 u108 108),Z5582,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7183,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,Z7240,(R u65 Z19 65)⟩,⟨(R u7 Z707 7),Z4602,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1410 28),Z5091,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2334,Z5733,Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3620,Z7439,(R u71 (R u65 Z233 65) 71)⟩,⟨Z892,Z4789,Z892,Z892⟩,⟨(R u65 Z1703 65),Z5206,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5822,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R Z7684 u108 108),(R u1 Z389 1)⟩,⟨Z1046,Z4892,Z1046,Z1046⟩,⟨Z1921,Z5377,Z1921,Z1921⟩,⟨(R u116 Z2710 116),Z6836,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z544,Z4170,Z544,Z544⟩,⟨Z1209,Z5006,Z1209,Z1209⟩,⟨Z2083,Z5483,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z7047,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3425,Z7284,(R u1 Z36 1)⟩,⟨(R u71 Z746 71),Z4666,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1485,Z5138,Z1485,Z1485⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5758,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z3690,(R Z7475 u108 108),(R u7 Z302 7)⟩,⟨Z915,Z4808,Z915,Z915⟩,⟨(R u100 Z1751 100),Z5270,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5852,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z446,Z3978,(R Z7723 u108 108),Z446⟩,⟨Z1077,Z4915,Z1077,Z1077⟩,⟨(R Z1973 u118 118),Z5394,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6892,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z563 28),Z4276,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u57 Z1248 57),Z5022,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2149 46),Z5505,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3031 57),(R Z7078 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R Z7316 u108 108),(R u65 Z70 65)⟩,⟨Z795,Z4742,Z795,Z795⟩,⟨Z1566,Z5160,Z1566,Z1566⟩,⟨Z2430,Z5778,Z2430,Z2430⟩⟩,⟨⟨(R u71 Z324 71),Z3778,Z7532,(R u71 Z324 71)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨(R u100 Z1796 100),Z5310,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2642 116),Z6717,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z479,Z4032,Z7790,Z479⟩,⟨(R u94 Z1116 94),Z4942,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2010 71),Z5412,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2853,Z6921,Z2853,Z2853⟩⟩,⟨⟨Z605,Z4342,Z605,Z605⟩,⟨(R u94 Z1320 94),Z5044,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2207,Z5556,Z2207,Z2207⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7154 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3550,Z7380,(R Z166 u36 36)⟩,⟨(R u65 Z847 65),Z4761,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5183,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2452,Z5798,Z2452,Z2452⟩⟩,⟨⟨(R u7 Z341 7),Z3824,(R Z7629 u108 108),(R u7 Z341 7)⟩,⟨(R u28 Z987 28),Z4874,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1871,Z5336,Z1871,Z1871⟩,⟨(R u116 Z2694 116),Z6761,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z514,Z4096,(R Z7829 u108 108),Z514⟩,⟨(R u71 Z1163 71),Z4960,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,Z5462,Z2058,Z2058⟩,⟨Z2875,Z6984,Z2875,Z2875⟩⟩,⟨⟨Z650,Z4548,Z650,Z650⟩,⟨Z1387,Z5066,Z1387,Z1387⟩,⟨Z2245,Z5709,Z2245,Z2245⟩,⟨(R Z3263 u125 125),Z7193,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z7245,(R u65 Z23 65)⟩,⟨(R u7 Z716 7),Z4612,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1414 28),Z5095,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5737,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z270,Z3637,Z7454,Z270⟩,⟨Z902,Z4793,Z902,Z902⟩,⟨Z1729,Z5218,Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z5831,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R Z7701 u108 108),(R u65 Z415 65)⟩,⟨Z1054,Z4899,Z1054,Z1054⟩,⟨(R u46 Z1926 46),Z5381,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2719,Z6855,Z2719,Z2719⟩⟩,⟨⟨Z548,Z4184,Z548,Z548⟩,⟨Z1221,Z5010,Z1221,Z1221⟩,⟨(R u121 Z2112 121),Z5487,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z7055,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3443,Z7291,(R u1 Z41 1)⟩,⟨Z758,Z4704,Z758,Z758⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5143,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2407,Z5765,Z2407,Z2407⟩⟩,⟨⟨(R u7 Z308 7),Z3716,(R Z7485 u108 108),(R u7 Z308 7)⟩,⟨Z938,Z4812,Z938,Z938⟩,⟨Z1755,Z5276,Z1755,Z1755⟩,⟨(R u116 Z2589 116),Z5858,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z456,Z3986,(R Z7772 u108 108),Z456⟩,⟨(R (R Z1098 u30 30) u54 54),Z4919,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z5398,Z1977,Z1977⟩,⟨Z2825,Z6896,Z2825,Z2825⟩⟩,⟨⟨Z573,Z4288,Z573,Z573⟩,⟨(R u121 Z1271 121),Z5030,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z5534,Z2171,Z2171⟩,⟨(R u121 Z3045 121),(R Z7103 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3517,(R Z7339 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z805 u96 96),Z4747,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1592,Z5165,Z1592,Z1592⟩,⟨Z2434,Z5782,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z328 71),Z3784,(R Z7542 u108 108),(R u71 Z328 71)⟩,⟨Z968,Z4862,Z968,Z968⟩,⟨Z1817,Z5317,Z1817,Z1817⟩,⟨(R u116 Z2646 116),Z6731,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z484,Z4044,Z7798,Z484⟩,⟨(R u7 Z1132 7),Z4946,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5417,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2859,Z6935,Z2859,Z2859⟩⟩,⟨⟨Z621,Z4358,Z621,Z621⟩,⟨Z1341,Z5048,Z1341,Z1341⟩,⟨Z2230,Z5565,Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7159 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z184,Z3568,(R Z7392 u108 108),Z184⟩,⟨(R u65 Z854 65),Z4767,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5188,Z1659,Z1659⟩,⟨Z2459,Z5802,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z361 71),Z3828,(R Z7639 u108 108),(R u71 Z361 71)⟩,⟨(R u116 Z1000 116),Z4879,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1897,Z5365,Z1897,Z1897⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6793,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z519,Z4114,(R Z7837 u108 108),Z519⟩,⟨(R u71 Z1171 71),Z4964,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,Z5467,Z2064,Z2064⟩,⟨Z2888,Z7002,Z2888,Z2888⟩⟩,⟨⟨Z654,Z4562,Z654,Z654⟩,⟨(R Z1391 u92 92),Z5077,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2252,Z5713,Z2252,Z2252⟩,⟨Z3321,Z7203,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42751 ok42751)
