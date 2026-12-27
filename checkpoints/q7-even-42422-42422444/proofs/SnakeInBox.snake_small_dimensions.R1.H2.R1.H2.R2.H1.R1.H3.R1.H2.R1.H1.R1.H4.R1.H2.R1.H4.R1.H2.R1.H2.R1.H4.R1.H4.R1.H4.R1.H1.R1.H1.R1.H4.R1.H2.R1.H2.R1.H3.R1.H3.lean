import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s36942 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473785) (lf 8781541996272953114686) (lf 155653)) (node (lf 35736342700049) (lf 8633995046589074866204) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 7896125300132025040954) (lf 35738356162593) (lf 35738356162593)) (node (lf 127558718603460) (lf 8191246156226359771144) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1663115) (lf 1053941277911760948) (lf 1663115) (lf 1663115)) (node (lf 12282355879) (lf 918828887084367916) (lf 12282355879) (lf 12282355879)) (node (lf 7047094281) (lf 1035947767908483136) (lf 7047094281) (lf 7047094281)) (node (lf 69826438291535) (lf 8560081966206000955414) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269907) (lf 702645109048705048) (lf 1269907) (lf 1269907)) (node (lf 3288719403) (lf 7822257255745224917044) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 981902372954128470) (lf 6510223437) (lf 6510223437)) (node (lf 3547567) (lf 8191237162221244547104) (lf 3547567) (lf 3547567))) (node (node (lf 10805780617) (lf 83570937561112) (lf 10805780617) (lf 10805780617)) (node (lf 101717107957927) (lf 7527109351664846848054) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 972862191034384392) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 972886382572257322) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 117656804573195) (lf 1044953873959944260) (lf 1335431)) (node (lf 3422855203) (lf 8486484144393913319452) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 8634040099078023069754) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 8781650052977196253192) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046280383705464964) (lf 963872584167505978) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879620745) (lf 918828890439909420) (lf 11879620745) (lf 11879620745)) (node (lf 129207314800843) (lf 128650914381888) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908913) (lf 8560172038198548529174) (lf 1908913) (lf 1908913))) (node (node (lf 12147957893) (lf 7527082313574408159256) (lf 12147957893) (lf 12147957893)) (node (lf 12819226791) (lf 98964100087860) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1035947767908532314) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 891813892295540772) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 8486276978811053899804) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653868811560468630) (lf 1053942375476887606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 972867688592605192) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490125) (lf 7674737344151785357360) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122437) (lf 810733703893778460) (lf 999917878491463760) (lf 1122437)) (node (lf 55528894275619) (lf 6715425585324827770924) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311429) (lf 1026922978078392378) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 855785093665898508) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433759) (lf 9060483136) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 8412697176895033917484) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1035940071327137868) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 8560054946807259938842) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 8043618169236979400728) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 8634031088580233429044) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 128650914381920) (lf 1761367) (lf 1761367)) (node (lf 3178785) (lf 882806693175001126) (lf 3178785) (lf 3178785))) (node (node (lf 10805813403) (lf 810733703289798684) (lf 10805813403) (lf 10805813403)) (node (lf 104466155389082) (lf 8412679167994082541622) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610177917086) (lf 7010555456314998652936) (lf 122610177917086) (lf 122610177917086)) (node (lf 3318163) (lf 936856486981271620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 1053936880133685292) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 7822239236948668891180) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 981901273039798336) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 828747003898052630) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715085) (lf 119856096346202) (lf 10805715085) (lf 10805715085)) (node (lf 8633913991695749628042) (lf 1053936879261270060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 981901273442500692) (lf 6375989319) (lf 6375989319)) (node (lf 135805122822326) (lf 972868789714862112) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 6715326495144419672198) (lf 7822338305145354944536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187621) (lf 1026919677798645812) (lf 3557187621) (lf 3557187621)) (node (lf 135804653068487) (lf 6124994647185017716744) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244337) (lf 8191246172719034187814) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 8412553052910864777244) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956087) (lf 8634112154473037873206) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 7231979435594699227144) (lf 15369789603) (lf 15369789603)) (node (lf 3441003) (lf 1044949475108126800) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 8781587032269226901566) (lf 548875)) (node (lf 87045020344130017658339344) (lf 8412670146501176623132) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 8633995063081749282874) (lf 4765294659) (lf 4765294659)) (node (lf 127558718357668) (lf 972888579313844232) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 81000834017446539126980612) (lf 98965375664180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 94564442964012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 125351037239360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943847) (lf 909828289865531414) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013723795) (lf 8412417942723020161048) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 8486340042399976734772) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 981902374564741206) (lf 14027448525) (lf 14027448525)) (node (lf 3227913) (lf 8560181050895361425440) (lf 3227913) (lf 3227913))) (node (node (lf 14563877001) (lf 1053925883742339096) (lf 14563877001) (lf 14563877001)) (node (lf 135802505339063) (lf 837769592691966006) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275530) (lf 7010483398720960593928) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293511) (lf 882806693846089776) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 702645114081869848) (lf 972888583474593862) (lf 1597579)) (node (lf 11208532131) (lf 1053928081825988636) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 8412697184591615311930) (lf 6778560579) (lf 6778560579)) (node (lf 135805324288199) (lf 828750301761896460) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590002182) (lf 102263910301754) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637717129) (lf 8412670155297269645356) (lf 15637717129) (lf 15637717129)) (node (lf 8634058124478226456714) (lf 954875277631717452) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974947) (lf 8560181045397803286550) (lf 974947) (lf 974947))) (node (node (lf 14295474309) (lf 8486313005409049673752) (lf 14295474309) (lf 14295474309)) (node (lf 1450033) (lf 8043699249423435006004) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 7305793448880598712356) (lf 3162391) (lf 3162391))) (node (node (lf 120409073885339) (lf 6715425576528734748700) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 8043699250522946633782) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 828753600028393480) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424597) (lf 999917876343980080) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 837755301926486044) (lf 1071978771601277022) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 7822230229749414133804) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878448541828) (lf 1053944575440011322) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 936849886958714892) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 128652189450304) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 981879285223211052) (lf 102816082665643) (lf 102816082665643)) (node (lf 936861435992506508) (lf 1026932873280389196) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 936849887898239002) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 837753101628162072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 92484965266054652776169490) (lf 963869282746941492) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104419007622332438) (lf 1053967665184194660) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195173) (lf 118759605190694) (lf 3195173) (lf 3195173))) (node (node (lf 87971467575436) (lf 7822239228152575868956) (lf 87971467575436) (lf 87971467575436)) (node (lf 483373) (lf 963870384271835190) (lf 483373) (lf 483373)) (node (lf 193520556818464) (lf 972874285662470152) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490145) (lf 1071964475802632260) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9739988966106397196292) (lf 837768496066019380) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 8633895976193365557292) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 1053958868151468096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411962059) (lf 828750302432985110) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 128651921014880) (lf 11879456905) (lf 11879456905)) (node (lf 3020251173) (lf 7527091336166825705524) (lf 3020251173) (lf 3020251173)) (node (lf 14027448519) (lf 1053958868151566420) (lf 14027448519) (lf 14027448519)) (node (lf 25233924200) (lf 855785095008075808) (lf 25233924200) (lf 25233924200))) (node (node (lf 7896026205551422750854) (lf 8634031073187070640152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622757) (lf 98964503003188) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061571270) (lf 7453160220494521352200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391797) (lf 1044953871946678310) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 918820090991345692) (lf 10671579287) (lf 10671579287)) (node (lf 69823216672799) (lf 100064014827574) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772442819) (lf 8191210127429340741640) (lf 15772442819) (lf 15772442819)) (node (lf 3309935) (lf 1044957171689521246) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 7674737355146901635140) (lf 77978150488493595035746308)) (node (lf 725166411895472272) (lf 954848891365916700) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6644359235) (lf 954865382027067450) (lf 6644359235) (lf 6644359235)) (node (lf 57731273252903) (lf 972891877848776712) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479126669) (lf 954863182198259723) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637733541) (lf 94566053576748) (lf 15637733541) (lf 15637733541)) (node (lf 113813212455107) (lf 8456503360) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911023) (lf 1044936278686892054) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957907) (lf 702645113209454616) (lf 12147957907) (lf 12147957907)) (node (lf 7449600047) (lf 918833285130879028) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 117656200675414) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 1044953871544025120) (lf 3178765) (lf 3178765))) (node (node (lf 119309428072601) (lf 6862963500321660567580) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015642742935) (lf 837769594705231926) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 972865489569316872) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195211) (lf 1044936280431722544) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 918817895927611416) (lf 1044953874094161990) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8634103132980131954716) (lf 11476983971) (lf 11476983971)) (node (lf 6778560517) (lf 1026922976333529146) (lf 6778560517) (lf 6778560517)) (node (lf 131407143526567) (lf 8560027917512914272268) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 112155286831111) (lf 1433745) (lf 1433745)) (node (lf 15637880969) (lf 954857687458938924) (lf 15637880969) (lf 15637880969)) (node (lf 44535388921925) (lf 954875279242330188) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 1044953870872936470) (lf 811059) (lf 811059))) (node (node (lf 954848893111255172) (lf 6863008534118911098904) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1369129474381430800) (lf 8633995059783214399540) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647172) (lf 1035947769116541018) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293463) (lf 972886382169604132) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 7822230220953321111580) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 8043735279319965663286) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 7674593206973476683784) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424599) (lf 891817192172601406) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 85770967449628) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927599370608644) (lf 8412526040109193527340) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1630279) (lf 981896874993221696) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 972885281047347212) (lf 8121032805) (lf 8121032805))) (node (node (lf 5435957261) (lf 112159246516300) (lf 5435957261) (lf 5435957261)) (node (lf 129205167038635) (lf 94566053838892) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 1053954471044661324) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 972886381498515482) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 963853888912883736) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 963869284357554228) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 128651317149802) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211559) (lf 7231979452087373643814) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 8486322014807327686684) (lf 4228128799) (lf 4228128799)) (node (lf 532509) (lf 1026920777310273590) (lf 532509) (lf 532509)) (node (lf 6913040483) (lf 882806691161735176) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 999907981276201030) (lf 3424613) (lf 3424613)))) (node (node (node (lf 684626317392527492) (lf 98965375156276) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368103) (lf 7527109346167288709164) (lf 1368103) (lf 1368103)) (node (lf 7047012421) (lf 117654187327552) (lf 7047012421) (lf 7047012421)) (node (lf 130857656139978) (lf 972867689532129302) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14027202705) (lf 1035953267681312868) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292621) (lf 819754094670823476) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 8634103163766457532500) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563509310) (lf 118759605141536) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 153933305790472) (lf 963853889584152600) (lf 153933305790472) (lf 153933305790472)) (node (lf 34638307581975) (lf 1026919679543509044) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 8559964864919107715080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3391803) (lf 8781695105466144456742) (lf 3391803) (lf 3391803))) (node (node (lf 14966579351) (lf 85768349941788) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 981886979388473402) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139018789) (lf 7453367386077380771848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391859) (lf 7674728344649111994430) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 83571943604235) (lf 972888583340376132) (lf 1335429)) (node (lf 88521156264080) (lf 8634040082585348653084) (lf 88521156264080) (lf 88521156264080)) (node (lf 15235326147) (lf 954865384040333370) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 999917873659625480) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835717) (lf 102258876825607) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416508041) (lf 918828888426643500) (lf 12416508041) (lf 12416508041)) (node (lf 129206375243971) (lf 125352782102592) (lf 129206375243971) (lf 129206375243971)) (node (lf 1958097) (lf 8560145016600784257046) (lf 1958097) (lf 1958097))) (node (node (lf 14295670931) (lf 774702706844860440) (lf 14295670931) (lf 14295670931)) (node (lf 16040468655) (lf 98962489475124) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 8634112172065223917654) (lf 5839151123) (lf 5839151123)) (node (lf 3293453) (lf 8560054952304818077732) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 7895981168451274506268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925158) (lf 981884780365217846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 828752500516749320) (lf 122060489244874) (lf 122060489244874)) (node (lf 3342667) (lf 7305793455477668479024) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 1035911486239457304) (lf 8781695123058330501190) (lf 2483134469)) (node (lf 15235113123) (lf 1035913684256079900) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 102263037886522) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 972870987395973132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 116557561364544) (lf 1695883) (lf 1695883)) (node (lf 1044936279761125512) (lf 8634040091381441675308) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1495239061920104516) (lf 8412679180088710447180) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 828750302701420570) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519273092) (lf 819738703521300504) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11879686289) (lf 8043735278220454035508) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 125352379449440) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195163) (lf 828755801064947750) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539877081226) (lf 8412526031313100505116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 8634031089679745056822) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099679) (lf 8781397851398063046664) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440987) (lf 1044939579503476798) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 94567328645164) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 810742499382820908) (lf 125905692565667) (lf 125905692565667)) (node (lf 6912925767) (lf 1053954470104891456) (lf 6912925767) (lf 6912925767)) (node (lf 1908965) (lf 999917873928060940) (lf 1908965) (lf 1908965))) (node (node (lf 3288604689) (lf 1053958870366240852) (lf 3288604689) (lf 3288604689)) (node (lf 6862972516324592599178) (lf 1026915281496997932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 963886874932985940) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 828752502127362080) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 1035911484024553496) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 8486484157588052852788) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 7674476113383164837896) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195179) (lf 972885282792177702) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 7527109337371195686940) (lf 6375596059) (lf 6375596059)) (node (lf 11658630516849915559964) (lf 8486529194683838267446) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 7181459523) (lf 118759604944904) (lf 7181459523) (lf 7181459523)) (node (lf 3408231) (lf 118760813297738) (lf 3408231) (lf 3408231)))) (node (node (node (lf 614411) (lf 98965375418420) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 8412553061706957799468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047012361) (lf 117655797940288) (lf 7047012361) (lf 7047012361)) (node (lf 1071985919098699946) (lf 8781397859094644441110) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3422740499) (lf 6346382606463792283672) (lf 3422740499) (lf 3422740499)) (node (lf 96768634470564) (lf 819754096281436212) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040845519) (lf 1035944470581657684) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 972881983854592032) (lf 3318163) (lf 3318163))) (node (node (lf 10268893321) (lf 981868290106933272) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578646) (lf 1053941276905127988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311374647448) (lf 7231817306008113594376) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277119) (lf 1044936280029069354) (lf 3277119) (lf 3277119))) (node (node (lf 53330676293663) (lf 85769960554524) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015575691422) (lf 1053944574500143162) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603338648727093284) (lf 8560172030501967134728) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375481) (lf 8781532989073698357310) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 972888582937722942) (lf 286725)) (node (lf 53328528744465) (lf 918820094346887196) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362477601) (lf 8043699252721969889338) (lf 4362477601) (lf 4362477601)) (node (lf 127558718603428) (lf 8560181037701221892104) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1155085) (lf 1053941275965161483) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 954857684640202796) (lf 15503581351) (lf 15503581351)) (node (lf 1477237857751449668) (lf 1053962166686400576) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 69826438291503) (lf 855785094336987158) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1466515) (lf 7526974227183351070744) (lf 1466515) (lf 1466515)) (node (lf 3288719399) (lf 8043618184630142189620) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395921) (lf 8412697199984778100822) (lf 53331750395921) (lf 53331750395921)) (node (lf 3383707) (lf 8560172043696106668064) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 83571340214296) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957911) (lf 7822257256844736544822) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905995) (lf 8191047997842755108872) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162439) (lf 999917875941326890) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 9060483083) (lf 1071975471724216388) (lf 1597575)) (node (lf 2886000675) (lf 981870489130188828) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 963872582892437562) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 8781695088973470040072) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046286980976582794) (lf 981886979388424203) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15637815461) (lf 7896161321232462676012) (lf 15637815461) (lf 15637815461)) (node (lf 129207314768067) (lf 128651317035072) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638077617) (lf 8781532967083465801750) (lf 15638077617) (lf 15638077617))) (node (node (lf 14295441541) (lf 8043591147639215128600) (lf 14295441541) (lf 14295441541)) (node (lf 16040452263) (lf 98964502741044) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1053962166686449754) (lf 14698602707) (lf 14698602707)) (node (lf 3260687) (lf 936849888569327652) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 8633850931400998748188) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 100063611715638) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 8560027915313891016712) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 972886382974910512) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 810733704162213916) (lf 1044953874765250640) (lf 11074084997)) (node (lf 55528894341157) (lf 6862999537914772619308) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 8634112156672061128762) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076843046387410583718) (lf 882806691430170636) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695903) (lf 6442975243) (lf 1695903) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 8486484153190006341676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1053954470105055308) (lf 112713566560397) (lf 112713566560397)) (node (lf 135255098540210) (lf 855785094605422618) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47832447000599) (lf 837753100017549336) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 954862085102796852) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 8456700000) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 891813892429758502) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 6863008536317934354460) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 8486466144289054965814) (lf 102816283967642) (lf 102816283967642)) (node (lf 122609909481630) (lf 7231916385199915925512) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375457) (lf 118760410644548) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 94567060668460) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 8043600165833586163756) (lf 12148056197) (lf 12148056197)) (node (lf 127008023109831) (lf 116554675683392) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098538) (lf 7010456384819777716246) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456909) (lf 119856096591962) (lf 11879456909) (lf 11879456909)) (node (lf 1417261) (lf 94566456688684) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 8634058127770183745620) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 7010555469509138186272) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7895918115861830975622) (lf 7896161310237346398232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 169328347856932) (lf 1035926877187604532) (lf 169328347856932) (lf 169328347856932)) (node (lf 122609976533143) (lf 828744803935240200) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260721) (lf 8560181054193896308774) (lf 3260721) (lf 3260721))) (node (node (lf 10805829783) (lf 8633913981795782049820) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956079) (lf 1035927977907241014) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772475619) (lf 7305766411889671651336) (lf 15772475619) (lf 15772475619)) (node (lf 3457387) (lf 122060287705182) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 999917877283504190) (lf 286739)) (node (lf 87046200935750735069642768) (lf 8486457122796149047324) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 918836587021303866) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 8191264170624869285896) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 837769595577647158) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879637157) (lf 1026915279751872556) (lf 11879637157) (lf 11879637157)) (node (lf 99740291179273090748661770) (lf 126450683084864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 936849887629803542) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 8486204919017992585240) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 8633913994989921583156) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 1026938369496318038) (lf 14027432081) (lf 14027432081)) (node (lf 3260681) (lf 972888580924456992) (lf 3260681) (lf 3260681))) (node (node (lf 14564139161) (lf 83571340410904) (lf 14564139161) (lf 14564139161)) (node (lf 101717107859607) (lf 8412553067204515938358) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 7231844327605877866504) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342663) (lf 891813893100847152) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 810731505138958360) (lf 972891882009526342) (lf 1335443)) (node (lf 11476967587) (lf 85769960816668) (lf 11476967587) (lf 11476967587)) (node (lf 5704884293) (lf 8486484160886587736122) (lf 5704884293) (lf 5704884293)) (node (lf 135805324288167) (lf 972865489837752332) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187979) (lf 1026922978950807610) (lf 1187979) (lf 1187979)) (node (lf 12416589961) (lf 8486457131592242069548) (lf 12416589961) (lf 12416589961)) (node (lf 8634058123378647646346) (lf 8412670172889455689804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974931) (lf 972891878788300822) (lf 974931) (lf 974931))) (node (node (lf 14295670941) (lf 8633886957998994522136) (lf 14295670941) (lf 14295670941)) (node (lf 11215908654132681342992) (lf 918833286473154612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 8634103167064992415834) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 7674728330355460833316) (lf 3211543) (lf 3211543))) (node (node (lf 102815008776339) (lf 6862999529118679597084) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717040857240) (lf 918834385984782390) (lf 101717040857240) (lf 101717040857240)) (node (lf 69825498701903) (lf 7231871349203642138632) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473749) (lf 1044953872617766960) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221601413) (lf 85770967187484) (lf 1071984269159415912) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 7896017206044386557996) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026937276495052932) (lf 102263038083130) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 118759604977676) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 9329115200) (lf 1140957193) (lf 1140957193)) (node (lf 129204361732267) (lf 1026915279752134700) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 1026932873683042380) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147479) (lf 118759605092378) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 837753102030815256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 8412679166894570913844) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248573974) (lf 125352782266468) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227941) (lf 999900283486847014) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 7896026204447548293148) (lf 1302559) (lf 1302559)) (node (lf 483357) (lf 981884780768084022) (lf 483357) (lf 483357)) (node (lf 1585320401457250336) (lf 8560081958509419560968) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3514795) (lf 909835988728627270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9731907717) (lf 98960341893127) (lf 9731907717) (lf 9731907717)) (node (lf 125905692565637) (lf 819749698234925100) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575865442438) (lf 116556286296128) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962027) (lf 972865490508840982) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 9060679776) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 7822239241346715402292) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 116556286394452) (lf 14966989007) (lf 14966989007)) (node (lf 69826438225983) (lf 882806692772347936) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1253401) (lf 954846691940007960) (lf 1253401) (lf 1253401)) (node (lf 101167217918116) (lf 8486529193584326639668) (lf 101167217918116) (lf 101167217918116)) (node (lf 8191327264458147414166) (lf 7674521149379438624776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3359031) (lf 1071975469710950438) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 954848888547180572) (lf 12819095707) (lf 12819095707)) (node (lf 96114251522628260181950494) (lf 918836583665762362) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442787) (lf 8560145008904202862600) (lf 15772442787) (lf 15772442787)) (node (lf 3342703) (lf 1071984267011932264) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 972886384317087812) (lf 1106053)) (node (lf 88521290514584) (lf 963856088607408156) (lf 88521290514584) (lf 88521290514584)) (node (lf 13356277955) (lf 8412670162993851039802) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 8191291192222633558024) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552868493) (lf 100064618610742) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589991) (lf 94566456229932) (lf 12416589991) (lf 12416589991)) (node (lf 120410416455883) (lf 1035953265466703936) (lf 120410416455883) (lf 120410416455883)) (node (lf 1076488969238724782) (lf 1071957876451164182) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295441555) (lf 6641602569237720039448) (lf 14295441555) (lf 14295441555)) (node (lf 11879702699) (lf 954862082686713908) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 8486529212276024311894) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 8781695102167609573408) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007049) (lf 774704902110019612) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505322647) (lf 918834384642506806) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 8560009900915381501960) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244363) (lf 7231979457584931782704) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 954846692946640920) (lf 1071975471858434118) (lf 872488965)) (node (lf 12013854883) (lf 1026906485001322524) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 1035930175722487866) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 828753600296828940) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 112159246352448) (lf 1695889) (lf 1695889)) (node (lf 828759099600830600) (lf 8043744281021662281772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 954875279644983372) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 8781695096670051434518) (lf 679987) (lf 679987))) (node (node (lf 954862087519273106) (lf 819738699360550936) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11879702701) (lf 918833288083767348) (lf 11879702701) (lf 11879702701)) (node (lf 22817710162) (lf 1035947769519194202) (lf 22817710162) (lf 22817710162)) (node (lf 3424537) (lf 972891879727824932) (lf 3424537) (lf 3424537))) (node (node (lf 6862900449933387776138) (lf 7896017197248293535772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11584834533905444192282) (lf 954863183003811894) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364418639) (lf 972868788104249352) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490135) (lf 909831590682116158) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 1035913685262712860) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 8486313016404165951532) (lf 11611185315) (lf 11611185315)) (node (lf 5839052867) (lf 112156629106752) (lf 5839052867) (lf 5839052867)) (node (lf 15638257893) (lf 8560172032700990390284) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731785) (lf 116557293027412) (lf 2214731785) (lf 2214731785)) (node (lf 102816082649251) (lf 94566456492076) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 1053954471447314508) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 7674755346455666966554) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985504407) (lf 981868287690801176) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 963869284760207412) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 828739306377019400) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227943) (lf 972881984257245222) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 8633895967397272535068) (lf 6375612447) (lf 6375612447)) (node (lf 434221) (lf 1053942375477149750) (lf 434221) (lf 434221)) (node (lf 7181475939) (lf 891813890416492552) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 1044943977549987910) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106507) (lf 918833289090400308) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 7822257251347178405932) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294601) (lf 1026938369496236096) (lf 4765294601) (lf 4765294601)) (node (lf 130857656139946) (lf 8560027923010472411158) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7674638256168252833928) (lf 125353386246244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 95119232770189) (lf 8412535051706494795828) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1026937271326900308) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884026638398) (lf 999900283084193824) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1261025489527685128) (lf 8412679151501408124952) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 65424633159703) (lf 8634112153373526245428) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 8781325793804024987656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178813) (lf 972874287944171562) (lf 3178813) (lf 3178813))) (node (node (lf 14966841503) (lf 1026906483658850332) (lf 14966841503) (lf 14966841503)) (node (lf 105015844192430) (lf 102261024358458) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603338648727339076) (lf 7674728314962298044424) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424627) (lf 972885284402790462) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 85770966892555) (lf 972891881875308612) (lf 1597573)) (node (lf 1335331) (lf 963856090620674076) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 8043744288718243676218) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1044953869933412360) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552966797) (lf 102258876825611) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637880999) (lf 8412634126500250615852) (lf 15637880999) (lf 15637880999)) (node (lf 129207314784459) (lf 1053968763756265536) (lf 129207314784459) (lf 129207314784459)) (node (lf 1958065) (lf 7305793441184017317910) (lf 1958065) (lf 1958065))) (node (node (lf 10537345157) (lf 6715425574329711493144) (lf 10537345157) (lf 10537345157)) (node (lf 11745452199) (lf 1026919677798383668) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1035945570495938646) (lf 14430150867) (lf 14430150867)) (node (lf 3326221) (lf 7010555471708161441828) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 8043555121041219354652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 100062001102902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 7231862342004387381256) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375437) (lf 7674728336952530599984) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 83571944390680) (lf 8191291228506517274698) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1035913684658733084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 8486529196882861523002) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 8560054939110678544396) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 117657073008704) (lf 1302663) (lf 1302663)) (node (lf 1044936280432230536) (lf 963864886311043116) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1495237412451287052) (lf 8634040108973627719756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 828752501724708890) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 837753097870065688) (lf 1237015) (lf 1237015)) (node (lf 1450157) (lf 954862083492184116) (lf 1450157) (lf 1450157)) (node (lf 14564368595) (lf 125352782102624) (lf 14564368595) (lf 14564368595)) (node (lf 3244315) (lf 828759099599880230) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 8486313007608072929308) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 954863184614424630) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177982670) (lf 8191120055436793167880) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473755) (lf 1071961177267748926) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 963864887586111532) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 6863008545114027376684) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 112158239719488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1044953870201847820) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 117656804655190) (lf 5436088337) (lf 5436088337)) (node (lf 8633859947400709554314) (lf 1035922480349102124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 8412679184486756958292) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 972867690203217952) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 1053925882802470936) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 8634058110177997701172) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 972854494452875272) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309867) (lf 8560172046994641551398) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 7822257242551085383708) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 8634103147273783115830) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 999900281473581064) (lf 15504023779) (lf 15504023779)) (node (lf 3457383) (lf 1044946176573243466) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1155211) (lf 1026919680147488820) (lf 1155211) (lf 1155211)) (node (lf 11745419427) (lf 8486340038001930223660) (lf 11745419427) (lf 11745419427)) (node (lf 7047094341) (lf 117656200593472) (lf 7047094341) (lf 7047094341)) (node (lf 1957999) (lf 828759098526138390) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 6641530511643681980440) (lf 5570224147) (lf 5570224147)) (node (lf 96768634470540) (lf 819754096684089396) (lf 96768634470540) (lf 96768634470540)) (node (lf 8781650092566125297862) (lf 1053958869091172436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935))) (node (node (lf 12416393367) (lf 1026904284635856920) (lf 12416393367) (lf 12416393367)) (node (lf 11437512780695877238806) (lf 1053941277307781172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311374647448) (lf 7305604282303086018568) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326271) (lf 7231979454286396899370) (lf 3326271) (lf 3326271))) (node (node (lf 35736342732825) (lf 85770363207708) (lf 35736342732825) (lf 35736342732825)) (node (lf 860289795624386718) (lf 102262634971194) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474425541) (lf 8781532959386884407304) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408249) (lf 7674737351848366751806) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 972891881472655422) (lf 155659)) (node (lf 53330676293657) (lf 7896161312436369653788) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 918836585008037946) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1044961022799544484) (lf 8781541966586139164680) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 80999653353768227677749252) (lf 98965107179572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 963864884029161516) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 119854821228608) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 882806692101259286) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1728659) (lf 7822122132363240767512) (lf 1728659) (lf 1728659)) (node (lf 4228259887) (lf 837768493180338228) (lf 4228259887) (lf 4228259887)) (node (lf 6510223377) (lf 8486484176279750525014) (lf 6510223377) (lf 6510223377)) (node (lf 3178761) (lf 7674737335355692335136) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 8486529178191163850776) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 7896044233139708969014) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 6125039683181291503624) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211591) (lf 1044953872215113770) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 126452897726475) (lf 8560289157077627813956) (lf 1204363)) (node (lf 3422871587) (lf 1026906483659112476) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 963872583295090746) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 828744804203675660) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046286980775231620) (lf 981886982677020730) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416491657) (lf 8043735273822407524396) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 8456699968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1712305) (lf 7674737329858134196246) (lf 1712305) (lf 1712305))) (node (node (lf 14295670937) (lf 810731502253277208) (lf 14295670937) (lf 14295670937)) (node (lf 16040583343) (lf 7822338320538517733428) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 119854821277786) (lf 14430134467) (lf 14430134467)) (node (lf 3293455) (lf 1044936279626416164) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 774704905868115996) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107974297) (lf 100064014368822) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690034775) (lf 8781388844198808289288) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375445) (lf 8560181059691454447664) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 837755296490422279) (lf 8781695128555888640080) (lf 13221568645)) (node (lf 55528357404677) (lf 810742495222071340) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026937276964839618) (lf 1035930176930496570) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870068535266164902) (lf 891813890684928012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 125353654517824) (lf 1695919) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 8634058105779951190060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 112158239883340) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 882806692369694746) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 8412553050711841521688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 954862085505450036) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 1035953266674679908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244321) (lf 909828290939273254) (lf 3244321) (lf 3244321))) (node (node (lf 10537361549) (lf 819740898383806492) (lf 10537361549) (lf 10537361549)) (node (lf 532539) (lf 8634040096878999814198) (lf 532539) (lf 532539)) (node (lf 53332689952801) (lf 7305703361494888349704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408225) (lf 999906881764573252) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 819754091852234759) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 819749696624312364) (lf 15369412773) (lf 15369412773)) (node (lf 963883583311200390) (lf 1026937269984591936) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630361895557480490) (lf 8191048005539336503318) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940557) (lf 125353386082400) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131685) (lf 6863008549512073887796) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 981901275053113428) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 972874287273082912) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7896026202252887867526) (lf 954846690329395224) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622771) (lf 1053941275965521972) (lf 12416622771) (lf 12416622771)) (node (lf 135804653068439) (lf 7231799291609604079624) (lf 135804653068439) (lf 135804653068439)) (node (lf 3309873) (lf 972891879862042662) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 837755300651417628) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705591) (lf 1035927978309894198) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 7674701293364533772296) (lf 15504007363) (lf 15504007363)) (node (lf 3506539) (lf 127557845844072) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 1044953873557291070) (lf 548883)) (node (lf 88521357631641) (lf 8634031075386093895708) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033746499) (lf 7896161328929044070458) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 8560199052099731406856) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112709673787525) (lf 100064886784054) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416508069) (lf 1035922479140831276) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385855918090) (lf 128649974775872) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040943791) (lf 118759605059606) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 8633778871607937433624) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 837768494790950964) (lf 4228243495) (lf 4228243495)) (node (lf 114912791199888) (lf 1035945568885276758) (lf 114912791199888) (lf 114912791199888)) (node (lf 3293449) (lf 972891879459389472) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349897) (lf 6641602571436743295004) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642841239) (lf 8486340043499488362550) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224209946) (lf 7305631303900850290696) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457353) (lf 936849889374634032) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 837753102903230488) (lf 8560226107782356140102) (lf 1597587)) (node (lf 12013838499) (lf 85770363469852) (lf 12013838499) (lf 12013838499)) (node (lf 6778626117) (lf 8634058113476532584506) (lf 6778626117) (lf 6778626117)) (node (lf 128108608413863) (lf 828752500785184780) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187975) (lf 102263910498362) (lf 1187975) (lf 1187975)) (node (lf 15637881009) (lf 8634031084182186917932) (lf 15637881009) (lf 15637881009)) (node (lf 8634058124478159274122) (lf 8486457149184428113996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 8560226081394077073430) (lf 974899) (lf 974899))) (node (node (lf 14295670917) (lf 810731503863889944) (lf 14295670917) (lf 14295670917)) (node (lf 1369129474381430828) (lf 8412634130898297126964) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8043744303020015894674) (lf 1026940569861783642) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227927) (lf 972885282657959972) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 810733699129049116) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 8633995060882726027318) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 7305658325498614562824) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490133) (lf 8781695110963702595632) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1351813) (lf 85766202163211) (lf 8781695136252470034526) (lf 1351813)) (node (lf 10773348923200854310916) (lf 8043591158634331406380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 954875276826345536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274597) (lf 1044936278015803404) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731789) (lf 8456241163) (lf 2214731789) (lf 2214731789)) (node (lf 102815948431523) (lf 1035922479141093420) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 8634112166567665778764) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147447) (lf 8191210137324945391642) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 918817891968090136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 8486466143189543338036) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 1053968765098475622) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260709) (lf 1044936279760633894) (lf 3260709) (lf 3260709))) (node (node (lf 2214846491) (lf 819740900531290140) (lf 2214846491) (lf 2214846491)) (node (lf 532533) (lf 8412697182392592056374) (lf 532533) (lf 532533)) (node (lf 193520556703776) (lf 8781442887394336833544) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375461) (lf 936857586492899398) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10268778629) (lf 98965106720820) (lf 10268778629) (lf 10268778629)) (node (lf 125906229436549) (lf 819749698637578284) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 116556688949312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 8560009908611962896406) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 9060728928) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 7896026217641687826484) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 116556689047636) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563640414) (lf 891813892027105312) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619768329) (lf 954846692342661144) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 8634103146174271488052) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 972859992011096072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424567) (lf 8560289140584953397286) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 963856087936139292) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 954865381221597242) (lf 105015911309487) (lf 105015911309487)) (node (lf 8634112179769926238370) (lf 8781505937789120135176) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3482023) (lf 7305793463174249873470) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 8191246189211708604484) (lf 1138821)) (node (lf 88521290514576) (lf 8412679153700431380508) (lf 88521290514576) (lf 88521290514576)) (node (lf 13624713411) (lf 8634031091878768312378) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 8560226073697495678984) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 1035927978913873974) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637129) (lf 7822338316140471222316) (lf 11879637129) (lf 11879637129)) (node (lf 129206509478091) (lf 1053967664244621376) (lf 129206509478091) (lf 129206509478091)) (node (lf 1958121) (lf 972881983183503382) (lf 1958121) (lf 1958121))) (node (node (lf 12147990675) (lf 774702703086764056) (lf 12147990675) (lf 12147990675)) (node (lf 11879702695) (lf 963869282075672628) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 8634103164865969160278) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 828753601907441700) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576584) (lf 7527046286976412385308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135801968320663) (lf 954863182198341686) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 8781370829800298774536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260747) (lf 972881984928333872) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 83571944194072) (lf 8560289158177139441734) (lf 2483101701)) (node (lf 15235080355) (lf 1026906485403975708) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150469) (lf 1053944574500405306) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941383) (lf 7453232280287582666764) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 116553870213127) (lf 1302667) (lf 1302667)) (node (lf 1044936280432230564) (lf 963864884700430380) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 42336231399437) (lf 8043744298613848326220) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 6051252716781923729434) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954862087250788484) (lf 7822239225953552613400) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11879702701) (lf 918833288486420532) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647172) (lf 119855224127578) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490073) (lf 999917875538673700) (lf 3490073) (lf 3490073))) (node (node (lf 8043492070650799079562) (lf 8043591149838238384156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 8412670160794827784246) (lf 105015911276715) (lf 105015911276715)) (node (lf 105784551419033653416149022) (lf 8191102041038283653128) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359067) (lf 936853188446388286) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 1035913685531148316) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 8633886968994110799916) (lf 12148056227) (lf 12148056227)) (node (lf 6912794691) (lf 1026932871938015296) (lf 6912794691) (lf 6912794691)) (node (lf 15638257893) (lf 972886380558991372) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 129205167055019) (lf 8486529189186280128556) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 112158642733132) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 999917874867585050) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171548823) (lf 83569326686232) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 981883681256456244) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 7231754255613330292744) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309863) (lf 7305793449980110340134) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 819740902544556060) (lf 2080595991) (lf 2080595991)) (node (lf 434205) (lf 100063611977782) (lf 434205) (lf 434205)) (node (lf 6778806339) (lf 909828288926007304) (lf 6778806339) (lf 6778806339)) (node (lf 3506533) (lf 1071965575314260038) (lf 3506533) (lf 3506533)))) (node (node (node (lf 221195) (lf 981883683873701940) (lf 221195) (lf 221195)) (node (lf 10846928735012479320070) (lf 7896044227642150830124) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047094343) (lf 1035945568885194816) (lf 7047094343) (lf 7047094343)) (node (lf 130857655943338) (lf 828753600967917590) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1204243) (lf 126452897874022) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 8486322028001467220020) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1026937271729553492) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 1044936279357980704) (lf 3195139) (lf 3195139))) (node (node (lf 153933775577096) (lf 963853891597418520) (lf 153933775577096) (lf 153933775577096)) (node (lf 11437260579116744491030) (lf 1035926878395613236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441764505) (lf 5903651732698609958920) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277117) (lf 8560081977201117233194) (lf 3277117) (lf 3277117))) (node (node (lf 8191210140627843104918) (lf 1035913683047809052) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015844192414) (lf 1026922976333267002) (lf 105015844192414) (lf 105015844192414)) (node (lf 1603338648727339044) (lf 972885280778911752) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506547) (lf 8191237178713918963774) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138823) (lf 100064618266635) (lf 8560226106682844512324) (lf 1138823)) (node (lf 2617548835) (lf 981870487116922908) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 963872581281824826) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 1071975467697684488) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 6346382602072256233604) (lf 102263910039610) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637733513) (lf 8486421102795223040044) (lf 15637733513) (lf 15637733513)) (node (lf 120410416439491) (lf 126451891093568) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040730801) (lf 7674728322658879438870) (lf 16040730801) (lf 16040730801))) (node (node (lf 12147990681) (lf 6862999526919656341528) (lf 12147990681) (lf 12147990681)) (node (lf 12819226795) (lf 1035926877187342388) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 117656200872022) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 972874287541518372) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 774704904257503260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076626847213796245654) (lf 1026920777310011446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 7305649318299359805448) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391821) (lf 972885283463266352) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 83571944439832) (lf 999917878088810570) (lf 4630814725)) (node (lf 1351717) (lf 1053928082765594652) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 8634103149472806371386) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 972874285930905612) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 119856096297024) (lf 1433735) (lf 1433735)) (node (lf 1044936280432214152) (lf 963864886713696300) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1495239061920055308) (lf 981896875395989580) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859795) (lf 828753601236353050) (lf 1859795) (lf 1859795))) (node (node (lf 30238247673875) (lf 7822257240352062128152) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686289) (lf 8412670159695316156468) (lf 11879686289) (lf 11879686289)) (node (lf 14564368581) (lf 126451891093600) (lf 14564368581) (lf 14564368581)) (node (lf 3277083) (lf 972874287675736102) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 8633886960198017777692) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 954863185017077814) (lf 104466155454634) (lf 104466155454634)) (node (lf 1004422578034032798) (lf 8560054936911655288840) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490139) (lf 891820490707484740) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 1026915282369413164) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 819749694476828716) (lf 12148121765) (lf 12148121765)) (node (lf 118211393151171) (lf 112158642372672) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076801099) (lf 8781695091172493295628) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436219409) (lf 1035945571099918422) (lf 5436219409) (lf 5436219409)) (node (lf 8633913991695816810634) (lf 1035922480751755308) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989323) (lf 8634040113371674230868) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 8560027928508030550048) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 83570937298968) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 981883682867068980) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 5682272789415183171592) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178801) (lf 7674737338654227218470) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 7896044218846057807900) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 1026920778652483638) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 1044936277747367944) (lf 15772459235) (lf 15772459235)) (node (lf 3359083) (lf 118761215950928) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1269899) (lf 1026919680415924276) (lf 1269899) (lf 1269899)) (node (lf 12282290339) (lf 8633913990591875072044) (lf 12282290339) (lf 12282290339)) (node (lf 5436383241) (lf 119853210615872) (lf 5436383241) (lf 5436383241)) (node (lf 69826438324327) (lf 7010555464011580047382) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3422773267) (lf 6715317487938654404632) (lf 3422773267) (lf 3422773267)) (node (lf 95119165653132) (lf 837768491032854580) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712209) (lf 1053958869493825620) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 7674728328156437577760) (lf 3449251) (lf 3449251))) (node (node (lf 14563877015) (lf 1035911484024815640) (lf 14563877015) (lf 14563877015)) (node (lf 11437512784544503480342) (lf 98964503199796) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564376728) (lf 7453178234893030866952) (lf 14564376728) (lf 14564376728)) (node (lf 3350935) (lf 972881984525680682) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 918820092333621276) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592305) (lf 102263037624378) (lf 4362592305) (lf 4362592305)) (node (lf 125909316706469) (lf 7674737322161552801800) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424633) (lf 972886383914434622) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286731) (lf 3187075) (lf 8560226103384309628990) (lf 286731)) (node (lf 53330676293649) (lf 954848889352650780) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 8486421110491804434490) (lf 1597507) (lf 1597507)) (node (lf 125909249589412) (lf 7674755336560062316552) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81000833945388945089052676) (lf 98965375615028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 981879282807078956) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 119855223881792) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 891813891356016662) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403111059) (lf 7895909108658213191704) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 8412553066105004310580) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502292496) (lf 8634058128869695373398) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3211529) (lf 972886381901168672) (lf 3211529) (lf 3211529))) (node (node (lf 12416393353) (lf 1026904285978066968) (lf 12416393353) (lf 12416393353)) (node (lf 105015777091735) (lf 8043618185729653817398) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 828750301493461000) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227975) (lf 855785096081817648) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 702645113813434392) (lf 8781695121958818873412) (lf 1335435)) (node (lf 6644097059) (lf 1035913683048071196) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 981886979791339578) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 972859992279531532) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647179) (lf 102263641866298) (lf 647179) (lf 647179)) (node (lf 15637880997) (lf 954857685445673004) (lf 15637880997) (lf 15637880997)) (node (lf 8634004080183119200394) (lf 7896161338824648720460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857454665904) (lf 972886381230080022) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12147990661) (lf 8412526029114077249560) (lf 12147990661) (lf 12147990661)) (node (lf 8781505959783715651750) (lf 7896125296833490157620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 119855223930970) (lf 14430134419) (lf 14430134419)) (node (lf 3326223) (lf 972881984123027492) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 774704906270769180) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 7896125297933001785398) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701915) (lf 6494001586253917896712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391829) (lf 972891880533131312) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155205) (lf 837755296490422283) (lf 1044957173837004894) (lf 1155205)) (node (lf 55528894275589) (lf 7527082324569524437036) (lf 55528894275589) (lf 55528894275589)) (node (lf 954875284410613892) (lf 1035930177333149754) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 909828289194442764) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 126452897726528) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884532267569981440010) (lf 981879284820557868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260804) (lf 8486529206778466173004) (lf 114362968260804) (lf 114362968260804)) (node (lf 8523817079) (lf 891813891624452122) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517438318590189256710) (lf 8633913979596758794264) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 8043744285419708792884) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248672278) (lf 1035953267077333092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277089) (lf 936849888703545382) (lf 3277089) (lf 3277089))) (node (node (lf 10805813389) (lf 7527091322972686172188) (lf 10805813389) (lf 10805813389)) (node (lf 483381) (lf 963870383869182006) (lf 483381) (lf 483381)) (node (lf 193520556818512) (lf 7674638242969750470664) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440993) (lf 1044942878038360132) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1677795333) (lf 819754091852234763) (lf 1677795333) (lf 1677795333)) (node (lf 15369281669) (lf 8412535047308448284716) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 1035944469373550656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164155175485482) (lf 6125039690877872898070) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10805715081) (lf 126452897726560) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 819754092523339828) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1026937269984690260) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 8781442900588476366880) (lf 25233924214) (lf 25233924214))) (node (node (lf 7896026205551489900678) (lf 8412670144302153367576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170917) (lf 98964100350004) (lf 12148170917) (lf 12148170917)) (node (lf 135804116066455) (lf 7305586267904576503816) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309875) (lf 999917875672891430) (lf 3309875) (lf 3309875))) (node (node (lf 14966595743) (lf 837755301054070812) (lf 14966595743) (lf 14966595743)) (node (lf 69823216672815) (lf 1053942376819408950) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007331) (lf 972881982243979272) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 130856380727406) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 8781695118660283990078) (lf 548899)) (node (lf 88521223381137) (lf 954848890963263516) (lf 88521223381137) (lf 88521223381137)) (node (lf 5570617411) (lf 8043735281518988918842) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616103) (lf 8781559980984648679432) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293082253) (lf 954863182198259719) (lf 95118293082253) (lf 95118293082253)) (node (lf 11208532105) (lf 1053936877918748716) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 8053850176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 999900282413105174) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537345171) (lf 702645112806801432) (lf 10537345171) (lf 10537345171)) (node (lf 7449468967) (lf 837768495193604148) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 117655798022230) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 999917875270238240) (lf 3326217) (lf 3326217))) (node (node (lf 119307817394313) (lf 6715389547731715719196) (lf 119307817394313) (lf 119307817394313)) (node (lf 100617327796375) (lf 837769594302578742) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 7674566185375712411656) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162443) (lf 118759605272624) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 83571943931928) (lf 999917877820375110) (lf 1597603)) (node (lf 15235063971) (lf 8486529180390187106332) (lf 15235063971) (lf 15235063971)) (node (lf 6778691653) (lf 981886981401952314) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526599) (lf 972867688861040652) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 102263910547514) (lf 1302673) (lf 1302673)) (node (lf 15637815433) (lf 954857687056285740) (lf 15637815433) (lf 15637815433)) (node (lf 1679437) (lf 8634031101774372962380) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 999917874599149590) (lf 811091) (lf 811091))) (node (node (lf 810733705035399300) (lf 810731504266543128) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1369121227842879504) (lf 8486421107193269551156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 1026940570264436826) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 7674737337554715590692) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 7527082315773431414812) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341803) (lf 7896161326730020814902) (lf 4228341803) (lf 4228341803)) (node (lf 52232909938767) (lf 7453232278088559411208) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359063) (lf 882809992917844030) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 85771235622940) (lf 1613957) (lf 1613957)) (node (lf 10773348927598900822020) (lf 810742497369554988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276964839556) (lf 963882476215304256) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121032807) (lf 7231979437793722482700) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473613) (lf 9329164352) (lf 3288473613) (lf 3288473613)) (node (lf 129204227498147) (lf 1053936877919010860) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968211596) (lf 1035940072535146572) (lf 114362968211596) (lf 114362968211596)) (node (lf 8523800679) (lf 7453376403172240179226) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615582834835) (lf 954846689523925016) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 8634040095779488186420) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 126452293894246) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162407) (lf 1071957877524906022) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 8412535038512355262492) (lf 2214846487) (lf 2214846487)) (node (lf 532525) (lf 981884782378696758) (lf 532525) (lf 532525)) (node (lf 1859683) (lf 855785093397463048) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 118760544862278) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10268844169) (lf 98960341893131) (lf 10268844169) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 837764092986343468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436399685) (lf 981902372551442496) (lf 5436399685) (lf 5436399685)) (node (lf 129207851638955) (lf 828752501456273430) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 9329164384) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292645) (lf 8043600170231632674868) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 8486529211176512684116) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640382) (lf 936849888300892192) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 153933775577110) (lf 8043744270026546003992) (lf 153933775577110) (lf 153933775577110)) (node (lf 30239992635415) (lf 1026919679140855860) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 8191029983444245594120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522871) (lf 8781650069469870669862) (lf 3522871) (lf 3522871))) (node (node (lf 12819095703) (lf 981870486714056732) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 963872580610555962) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069)) (node (lf 3359091) (lf 7453367415764194721854) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 8560181070686570725444) (lf 1204357)) (node (lf 88521290481808) (lf 8486466129995403804700) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161584323) (lf 954865383637680186) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 8781587002582412951560) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112710479093893) (lf 100064887291958) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637815463) (lf 8043699245025388494892) (lf 15637815463) (lf 15637815463)) (node (lf 120410282221763) (lf 125352379449408) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040927441) (lf 8191210135125922136086) (lf 16040927441) (lf 16040927441))) (node (node (lf 14295474323) (lf 7822194189957278826520) (lf 14295474323) (lf 14295474323)) (node (lf 12819243183) (lf 981883680853590068) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 1026938371241181270) (lf 5839151171) (lf 5839151171)) (node (lf 3260685) (lf 972870989006585892) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 963870381587300406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 6125057697579801018376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293515) (lf 8560145030894435418160) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 1026904286984699928) (lf 8781650087062056714310) (lf 4630585349)) (node (lf 12013887651) (lf 8634112140179386712092) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 102262635233338) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 8560036924712169029644) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 116557292929088) (lf 1433739) (lf 1433739)) (node (lf 1044931881714614408) (lf 8486466138791496826924) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388872717) (lf 963882476886474828) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 6125039693076896153626) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519223940) (lf 819738703118647320) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1450159) (lf 7896161325630509187124) (lf 1450159) (lf 1450159)) (node (lf 22817710148) (lf 1035953265466703968) (lf 22817710148) (lf 22817710148)) (node (lf 3162395) (lf 8781695104366632828964) (lf 3162395) (lf 3162395))) (node (node (lf 8043618171440365453450) (lf 810733701276532764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 8486457137089800208438) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099727) (lf 8560036922513145774088) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391835) (lf 118760007991358) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 94567060209708) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 810742498980167724) (lf 15369281699) (lf 15369281699)) (node (lf 6912860231) (lf 1035940071326974016) (lf 6912860231) (lf 6912860231)) (node (lf 1908967) (lf 8560181039900245147660) (lf 1908967) (lf 1908967))) (node (node (lf 5435957257) (lf 1035944471856726100) (lf 5435957257) (lf 5435957257)) (node (lf 129205167022243) (lf 1026915281094344748) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 8043744303011894837332) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 1044953871141371930) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782161559) (lf 1026904284635594776) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 8412697181293080428596) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 7453115184498247565320) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162411) (lf 7674728331454972461094) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 837755296893321244) (lf 4228112411) (lf 4228112411)) (node (lf 368669) (lf 100064014630966) (lf 368669) (lf 368669)) (node (lf 7181492323) (lf 936849886690279432) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 936859785516154954) (lf 3359079) (lf 3359079)))) (node (node (node (lf 352267) (lf 98965106982964) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 8043618180232095678508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436399625) (lf 1053959967663112256) (lf 5436399625) (lf 5436399625)) (node (lf 129207784521898) (lf 7231871356900223533078) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812127763) (lf 9060728952) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 8633895980591412068404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 8634112170965712289876) (lf 16040714439) (lf 16040714439)) (node (lf 3293443) (lf 1071957877122252832) (lf 3293443) (lf 3293443))) (node (node (lf 10805780631) (lf 981868288093667352) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578662) (lf 1035926878798266420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564376788) (lf 828747002958528520) (lf 14564376788) (lf 14564376788)) (node (lf 3211583) (lf 118759605223466) (lf 3211583) (lf 3211583))) (node (node (lf 1318945) (lf 1053928081825726492) (lf 1318945) (lf 1318945)) (node (lf 105015844126878) (lf 1035930175722225722) (lf 105015844126878) (lf 105015844126878)) (node (lf 1603336999258325028) (lf 8191237149027105013768) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3252619) (lf 8560172060188781084734) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 112159246352395) (lf 999917877686157380) (lf 1204359)) (node (lf 2885984291) (lf 8412697168098940895260) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 8412679170193105797178) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 8560289124092278980616) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7526974222789667537028) (lf 963872580610506763) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416589989) (lf 918828890037256236) (lf 12416589989) (lf 12416589989)) (node (lf 129206509461699) (lf 126452293746752) (lf 129206509461699) (lf 129206509461699)) (node (lf 1908945) (lf 972885281718435862) (lf 1908945) (lf 1908945))) (node (node (lf 14295474329) (lf 810731500105793560) (lf 14295474329) (lf 14295474329)) (node (lf 16040452267) (lf 1053941275965259828) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1026940568519573594) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 8560081973902582349860) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 1035927976698970166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 7674584199774221926408) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457357) (lf 8560172052492199690288) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 774704907143184412) (lf 1044953874362597450) (lf 9463472261)) (node (lf 55528357404707) (lf 1053928083168247836) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747289221) (lf 1026922977675739194) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 8560081960708442816524) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 6442975239) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 981879283209945132) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 8634058123372137234508) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 8781397861293667696666) (lf 1859763) (lf 1859763))) (node (node (lf 47830433718291) (lf 7896044216647034552344) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450129) (lf 8486457135990288580660) (lf 1450129) (lf 1450129)) (node (lf 118761551708356) (lf 126452293746784) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293467) (lf 855785095410728998) (lf 3293467) (lf 3293467))) (node (node (lf 2214830107) (lf 810733702887145500) (lf 2214830107) (lf 2214830107)) (node (lf 104466155454618) (lf 963870382258569270) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177982622) (lf 828759097586614280) (lf 122610177982622) (lf 122610177982622)) (node (lf 3277151) (lf 909834889216999492) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 1035922481355735084) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 7527091331768779194412) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 963886874261880896) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076604459) (lf 6125012669280108625942) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 117656804851798) (lf 9731940489) (lf 9731940489)) (node (lf 8633913990596238000266) (lf 1053936878858616876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731147) (lf 963886876543598676) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 828753601639006240) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 83571339952152) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 981883683269722164) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 5903633718300100444168) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211569) (lf 972886382303821862) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 837755299040804892) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 1026920779055136822) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1071957875511640072) (lf 15369789635) (lf 15369789635)) (node (lf 3391851) (lf 999913478834339920) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1400971) (lf 1053941275965161479) (lf 1400971) (lf 1400971)) (node (lf 15503515811) (lf 837764096744439852) (lf 15503515811) (lf 15503515811)) (node (lf 7046995977) (lf 1026940568519524416) (lf 7046995977) (lf 7046995977)) (node (lf 61030076833839) (lf 972874286601994262) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1237139) (lf 6862891440528599253016) (lf 1237139) (lf 1237139)) (node (lf 96768634421388) (lf 7527109350565335220276) (lf 96768634421388) (lf 96768634421388)) (node (lf 6510223439) (lf 116556689244244) (lf 6510223439) (lf 6510223439)) (node (lf 3514795) (lf 972885282389524512) (lf 3514795) (lf 3514795))) (node (node (lf 119307280507017) (lf 1053925882802733080) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091763) (lf 837769590544482358) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564360344) (lf 7674539163777948139528) (lf 14564360344) (lf 14564360344)) (node (lf 3522881) (lf 8781505956480817807402) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293661) (lf 8486421093999130017820) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592289) (lf 7822338323837052616762) (lf 4362592289) (lf 4362592289)) (node (lf 128108474179749) (lf 972886380290555912) (lf 128108474179749) (lf 128108474179749)) (node (lf 3449251) (lf 8560181067388035842110) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc16f446780c6119a0b0c05f02c1059e02f816682d3017c0b4409f80f6027a04ec07b0139028e03d80a282cb017c0b2416380be058a0dac07d036906ce03e81b2836f01f40db446980c611a2235c06308d511960318464a10b106c842505180c241428c6c5df0849452e8a58068a31717a4018518982ee078c881c05f2205454e18280d908020caa874c03f00ba43a22d7c5b10b5e454c1f5446d80c611b28c3c5c10b864616291859e9d133d141b88e88a30716a455947998efa1e628c0cc83078a30b239bc8070e6d1d5603980cf05da00e404246f780221bdc3aa517f805a11328bec02d002e112a8bdc101006141b6022906ca1e30c7c34940a9a1e202a28bcc2ed019e43d213bc05904ed45de1e489d680e3017403847238e4602a20a2c059028945d6078917389d6031a8b8d125011145be4e183e113ad45b619b80c6a2c701548b147d98fe21f6238fc0a90f221c7a8acc40d22b143de18490f6a2d71e143c8c8090f2112a604084a8a2d30cf4063476581521d940a344ad810212b28b3c1d700ea459a398c3710e61459e07b8371222d45960198088a2c70cc484890f6a2c30ec42a18c1a8e4f1c9c054515f8dd60faa8aec53d02fa15fa8adc05502da051a8acc65f091d1c7638e80a8a1e343c419850f9a1f209da8a9d15301511fc640587f10d69455e29e8446a2ab015401a8068a23705b406983030e6143be02a90eea2031004198473180aa1cc43e0875504ea002c00191008e63015438687312235454e39187798fce1de20a2c0f703aa01dc1d88371033205148a8c72d0e75441600880a9220a1bd23adc7c10eb5442e03f910aa29f08ac17d478b8efa1e2a892d1250151453638f80a8a20f0ec405491070331452e3a282088e2b1c2438a414581ee0512161c3b10585452628a85a50b15451e2d28d3aa28b0c5c1fb514380ee0b0a8a0c3c7079a2fe23b8c80b0ee144fe3d1877d0e351c663ad87c10e3144b603d80e305ea44b237dc6fb0f451bde3e086f6a27b144c87146ff8dfe1eb289dd0a90b9144e636386e4a26f20443dbc80b0f6d1ff63ff87fc8e4b1c9405447a790161e9a89ac6d10b521bc21fdc1eb07f544ce3259064a1db0384876480d901e203486b513189f21702891c0df224544be02f81ef070e05823abc8070ead1d4e3fb87528e8b1d14384c7f70e11445e02b80a90eca05323acc759222e0cba389c8090e2543ce879832ea25b012404e512b8ea244a64048758a23f016488f5127839a06f40548087224b1c744038710a24701ec01f809c8df702a437d87268e431c8405447878fee1e1a890c5c10ad1447e1118276a23b10342a1845aa11b0104846511b80d200040a251198e26445e404875ea22b020427380c6a2271d94054472d8fee1cb23b2c72d0fee1c8237cc6f90ec943b603d81c721d91ca64038728a223015c01a80d302da43be03480a921de1c1239ec7e70e79443e0ea8144a21b0c841ce474f900e1d3a39cc8090e71442e11582e08f07201c3c151098152441e39c910590121c7a3cac73d0fce1e523a0c7410415440e07f8160a203051403490ff8e52201c38250838102420a87ec6f90ea943ee40887df90161f7a87cc75501521be439241b980fa06e287bc22304e906e608381b8a1eb0cac879c0a921e31d74877c8070e3943b6023809ca1d702bc05883faa1d3037c03850e7a0b61b8a872c4fd098d417e03e81b88edf15b42b784f50b7d0fd6363905e87e70fd406083f28e03030c1fb42358e021dba119c233046a1b0a871c53321c31eb437386ff8dfe200a381c7031019437e0fe85c8a1bb055c1ce50db8122133a86cc6c90c9e1b8a86bc6c70de11da640587688e071c0c3fc86e6a1ab03bc10a50d38daa11642a250d183e60fdc06285c294f32a2c1e28a78a19f1b1c37350cd845e00c2865c7a90a65432636986f08ed7203c3b550c78b8e1e9c40587c4a18b14542c550c388b240ca860c14306f11fce3f986b48f531ffc3d447358dfe1cd285fc7a50f6b203c3da476d8f6a203c3fc46fd8dfa1db41bc50bd8a8a1e943d7c80f0f5d42ee1df83c106b20b6a85cc02b005a17b285bc6d9216b050c2a350b3863a0b62858c31b05b542be21e84c6a15b1b8c855c5c721531ff43ff87c6a14f1b4c1f08376a14b144429850a3802e00b422350a19ca20bb47ce509f845a08ac1e1509d877e0f0c03f822b063a0b6a84dc367020604ba2b8c41b0ae1426604084ef083612b284bcf0708ea3c3284ace1108ea37fa849c32f21231d3c403875ca11f018c23386db08c9423602e80e7030201c2397c7e70e5d422e31086290d8542261a6836aa10f02e405f8030845f08b411786c2a10b018c2778464a10713c4256508186d204ba83fc4f9018d14b6082852ca0fb1adc35e856c831f039c02e818f00e141ee0c2857e843303fc0984213843202bc1095079818208522b8c08109de12922b5c5710d7215aa83bc2650c1141d62b6856b0db641ca835c081082a41aa839c4e90b7f018c20984668b7716fc06185baa0e3079c837c4eb0b8141b602e80eb00e141ae25f84e7094941a6274846484b709b412d8030a0cf08c416c50658dca17d4831c7fb0f9f202c3e75061890e163a82fc6e520bb1bbc82dc7f920b3203c40650578d961b9a82ac6cd0dcd414e28f852100614146118831b0511413e2d285150b11) (ReplayFast.packedGroup 6 0x7ac1dc81b2a54b1b3c37752a381da4a860f280c6a53f03b494ec1e7018d4a6e7e1847d1fb94a6627b846aa52f0c4c177822b05b14a5664983cf15a94a4e64e83cf15b5203640687f8a523193c8258f690c2a40c2947c5130b154a3683186e4a5172b8c944c3cf194949ee93d8c84a50f321c1e78ac8a50b2abc1e78c6aa50714942b0841f0d850df602f837ca503148c903527f8ba617da93ed26d018e01f41e14aad98d20f3c556527b879e2b1a93cc7fb24ef1e9c29952758f521f82939caf7079a2e82356d1370b150df6031856a86eb0dd4356837ca4e3161c244471985ce1c6274fc47d1d3d450e02681348e33021438c9142a4df075407b81988e2b1c54042526d80fe0c74063410d821a417a3b2c0570ec949ae0288030a4d3179436e86c2a4cf024c17d52658602087c17282c4a2334464197526383d2041c0b4526189ea11aa91cc4ef2471444e0e79113029542ce1dc90b2a4bf171c3e287c70f4e1ff429b853308e21aac371525d8cc6496e1ed82bf077949661a983bca4af41643765255879a2c3a4edc9db07a22fb2929c5d10be9494628885328f7f1efc3e6524b8a22492a927c5c9249b1f2440b524ba26a14cc924c7a91025491e1e68bf6a48b09741b552438d8e44f2920c5230b3504e608081b2826704e400b8132a47f1af4300523d863a0fe291dc51d0a7d48e620d8466a46f192491ac5f30f3a1f823cdc7a90a6d113e3cd84ba888b111400d844ea467039405052318096130c917c415088d48b62d385c8a4570d341e152298f4e1f3c2f986af0a6116462d88590a44f19ec37652258f1e1f12911c15724431b7c2b9521f8dbe0e6a90ec7a90a61486e3ed8664a4331af4301860100a2105c2235217887a181a90ac6df02ae0e6a909c2d1078548462ee8670a41f0f6c1df47c1893616623cdc7c10f3548363d385a924171f142e352098dbe055c2ba856ca40f06a42cd52058bc200c2901c5a70b19480628990cba1961ee28ffc31d07ed47f63fd86e6a3f708142e651f98bc2177c01851f789fa171a8fac4fd0b9947ce28e8598a2d30cd48b451f184ca0daa8f7c2d10ce547b62ee8602a3d70b441de51e98f3e1eea8f3c2d123cb0d341de51e384560b6a8f0c07900ee1e228efc7fd0fc147768a491db8f7247663fe86e68f13174c332458f8a26163a1fdc31d07720fea003c0590f121e1c87e8721000e09da766c07909be1c7274bc07b01c2031a3ecc41308c91d0e3ec861a841308243a180849ccb012c04f43eb87620faa731ce6303aa3a5a731ce651cc607747664e6583b6075c0ef8e649d2f07640eb8e968f0b1c4c3c2517383ce03bc8b951d78bc619c28eac03f013d474e2db85230b3147460f481070365473e2a88598a39b05ec0b051cb8d8608bc01885df04dd472608081e1038206ca8e3c09b0391471601981bd010d462e2f5918aa38718bc31a86c2a333156c8cc51c18bda1b0a8dfc41f083a1b0a883c0770616441a744ce891f6546f687f8446a37713a423351b98a3614fa8dbc7cb0f7216228dac5a5041546ce1a5836aa363135c38e51af83e205828d6c5dd0c0108460bb8210a357032c0198068a353031428651a78762075c0cc51a587ee468e1fc8353078541fe0f9907ea343178c33b519f8d16031a8cec0ff02d1466e0288446a333058c01684648e871c4c3a14393a1fe112a1c6c393071a1b0a83fc32520fd465e2ee86768e8b1d1410551958826154c27a8464a32713a428651918826111a8c7c02f08911d0638e8740a2f3045412a8030a2e306ec09b51678cee17742f5826ea2cb04ac2bf516389ee16fa108c1c70421010e0218070a2b707bc88151598ba241923acc3010eb20b12893c32507ed44762ff844aa237104c224511181ca1314050510f8bfe4406209844aa1ff106420b86c2a1f301a487f910e901f0c941fc480b8f92171a1cfc0ef0a190e5e1cb86bb073d20260399178900f01cc8b847ff80b243e23fbc0cd224d1fd602080708fe70c0c8b147ef839e4442161c07705851fb618291008fd701e48ac47e9861a459a3f3c4dd22391f8e0e7915a8fbb073c88d47d180e64592034c05500d1066603a819884eb016413a408980e60222162c0770589066e03a819a833f01d40cf408580e60212245c0790915116e02d845a833b01d40ce427980b209e20a6c0570299051e02b81468293015c0a4414b80ae052a244c0790911123603c848c810f01cc04342c780ee0b1a247c079091d1f2e3ff87f28f631ffc3d847338ffe1cca3cec7ff0fa11e3e405879c8e971fdc3a5471d900e1c723c0c8070f1d1dfe3c0877e8f931f2c3e447bd8f961ef23d9c7cb0f651eb63e587ac8f431f2c3d047db8fda1f8a3ebc7ed0fb51e7e3f6879e8f1b1fb43c647d38fda1f4a3b3c80f0ecd1f0640787dc8f7f203c3eb477d8efa1faa3d1c77d0f450d263e083488eeb1f043f446f58fce1bd23b9c7e70f7d1d1e3f3874680232024008474990121d2235ac7f50d691d9e3f786b487b31dcc1ec46f58eea0f621a4c7670691004637a8010a297034c02a914aa1ef016487b510f81ee015c88750b180fe42c2859c07f2165426e026909aa0d3018c83444a581021292052c07b0149028603d80a0894f020425344ab810212aa144c06105110b8603f82e085b301fc16c42db80fe0b6a16ec07f05b9419e03f906685bf)) (q (ReplayFast.packedGroup 6 0x17c7538541017a02ec81b86df103a0fe47fe479984f201740318dff0316018c13c805d017602b43cc82171b191e66031827900ba37fc3cc8e0308f60b1c6f7479980ba09e40318dff0afa15042bf84ff0a02141427e806300ba37fc29e879910620814459479980ba018c02f8d6703ee01846d68e01017e02ec26386950b8238142c08595061e35bc6bd471f80c2018c02e8dad00be359c09581c51af61a5403a80f7075638141b6830f222d16f604d84ce8a7314742de427988ee11d402e82791bba11d423b805d1c3611bc6fc82c78316360213cc477017e02ec02e82790b8638641638dda84f3141428084ff08ee1a5435082790a721e6423a871f0fd11e662c080bb015a018402f805d00a636cc6d48db51ac236e46d38595060e36bc03c840d09121e6439381cf1b0a214e0c882168e3f148c2a0858100be01744298595112a1c7c6b98d791ad1225670e8d791c11214e05e80bb00c6017c02e8e210ae6185436f86db07f237a444a471f8b0213f401180131b0215d4223844b0996194c6c181cf0e3e1854463885f03fe026c429471f80ba014c6e68e0f060601e4206871f0911360e02e8d830c2a377c0c88d949b0723d489d86e89b0314f42bf4d79881a4ac4442d16b09111fa623784770a0213f405d80ad00ba37d46e88df7269216542ba84c7042e20c445982051b1514e628284ff08ee11bc34a82790b0202fc05d80ad00c2017c02e85390b8615043f488851ba236ac6b28dfb1af24d241878575042e35ba3f4c0bb017e170c2a080bd00c2017c02e8d6d1b663db46c086df0fd20fe46f348858a7a22126b7c0bd01760174029807501ee07543f492af229a445c39c836d03360fe40fe8d8890bf231c1e7885e8a7338646fb859b248214e42bb4279817e02ec030805f00ba014c01185c11c32376c6da8d6f1c420c3c30a82791b0601d40ea87270f161df4342865b095a382c9588541058d09e605f80bb0b8209e4163c18b0af909e602e80611b6a388430a806300be09e46f482c70ae61b7c36d8894858f018c030805f0d721af436086470742225213cc01f0176417c02e80611b6a388430a830f017e02f4031805f00460ee41fc8dbb06da1b7c11182790ae61d4435e82c70ce612b4705534980ba11bc23b8df5031615fa6eac40d0911221601180130cb2112a40ec05306e20c3440e911290c7218c442824311e5207e02e807300f2207c6a984c31ba94d1e9a18dd2a68b17442f94141828204f4882534388ee11f47de534188ee11d470f533f80c6017470c8477205d4cf6031805f08ee3a9c0b68f0684e7455438282730e394cee031805d1c3a18546ff4f6d817e02ec031805f0b863db42e04e719ce236840b68edaa06f018c02f851b0add3dbe02e8e189edb148c2b74ef382da3bca6f4c05f00ba35bc1b88de89ec340dc7b68f610c1a3dba81bd33b206a183c81b533b8c22185482653398fd620da99bc35307414cd6031805f00ba3a1c6e9816d1dd944a602f805d1d16375c0b68eee8fd7018c03085db0c850b1e3c891290cbe1fac1638581075a417a999c66d0cde18f2998c23106760b6a997c303000d1ffe18187fea65b1af4360823aa6570b84994c353077d4c9e2ad817f02c51e5e29f81348eb7421c233471989ee119a33cc5e30cf11c5e05980b10d250b0e26184150949066624586850eea1e5a005c3b105ce0b0c0cc800100161c62161c73f0e7a1d6c38b82c3000602128afc1df0622457a38cc3010e3105360ea80f702994c9602b81dd0e494c8e292932188461b0a98fc17702c509e61848278a63b013c224531b862a0bc411882daa633071409c531783b6053298ac49323a54c4e3be8684a62313cc3348423094d4c3e3ed87baa61b1fec985c7cf0be54c2636486e2a60f146c982c6df0d851ac63588362a60710bc980c5d30be54bfe2918599247215ca97ec42d0ca217ca97dc1e524d94be633090fb0dd94bde2179228a5eb126c26652f38f421f52917c6030c02014491752f18dbe15a2977c5a70b114bb604d82faa2ff005c8bf51a1810201fc8d052eb9f92377c2398fd4a5d336a47a084731e854b9e79c8f450cbe3d3a972c07b00fe09a417e52e39cf63cec1b88f86a5c3020403d84ca91df020403e859c91c323bc47085a911c523be2d285b111dd4b7e35a92dd8f5a14c296dc7fb20a94b6633d86eea5af01ec03f82faa5ab098417b52d389be4b4634387750e494b3e2e985f4a59b1b3489e52cb890e1622964c5130a654b1e040807d119d430636c90c0a58b121c33248cf8a3a167a44bc07b00fe0bf230fc61f0d852236467889707be2232467c3dd07ca233a37ec25d05f90de637e8812846b0de411a8804a5871eb42994ec38f5a21a64019054909f3b0c43483cb078a213a960c5a70b154afe040807d230921a643488491d874624445c07b00fa0722434c86911153ae63e5881290d33ae41ea88689d73009405a83a902c122962d388a49117227444580b5016e0fc48c4807b1d724afc1ee8ec2a57f39040de8ee89d870f844574eb980fa3ae476181ff07ba22a295ec04b01411dbe0ab851b0ede14fa95dc23704721b0a95cc359256f1b0c11c83c2a56b413c2d292b38f6e1f142e4448f89b6103422d916b091d4ac626f840d0c2a116a957c0f70ec94ab603c84dd0e394aae10e8248a553038c17880a0a54f) (q (ReplayFast.packedGroup 6 0x1743a78de90dd220ec0c58d7e9bd31534126805d0d3e38426cac8f31bb235fe0c28d8691e7062c0c18d908e9f01746c98ddd10a6386a309c54d0e9e184a478c5db0c051f46030805d1b6636a41638daa8c27184c35287d091bf193c32888f090371af435b856e8fa3018411e805d056d1d3e2a6869f0c251c9630a86571b5d184e126805d1c2201741268e131bae0b1c0c58df3081200f42388e150c26029e05382ad1b8d029e02f805d1ad6073c0308db1043a036405381408c2701740398075103235646bf81fd038a206a0a0c30300a6453439287ff002243f430b861301f203ec13a876702821fe4371883a814f018402e8db10606017c6b580bf0176014c053845709b609dc7038751002203dc6bf86458b2a17022a6c24d00c2017c2a686450fa20b1c0c588df11e611cc6ca80d30d3e3d5c74e821d02da455440c8705055a1d3c7cd83030fde115c13b47f780ea1fda6cac2c70d3e23de4298efc91e7062c2be854111e6018c34f88531e0923ce34f80d30c92018c02f8ea502da20ec8aa86e90e0a196432b87f90e5220dc41c87e30ba21b2407c80fb0ecd237e2a68645049a237c23982a700c61a7c79748df8fa215341638645049a237c2a682a70c89237e34f8f2a8fa31914324824d1b2a1f4423986450c92093401180130cae23d422c8de911be37dc32c88f30896174481b88f70d8a1bb498588109bef406c34b90229bd3018430a869f1ec91f46322824d00c61a7c81546458a9a09343e88645107a36d46dc4dbb8db640da6dac0bf015a11cc8109043208e143425784bf110a40fa41ec64500c2018c320867b00be0b1c0c58db508e6369c7ad901d0d3a214c7cf883d1e0536d603080630c8219ec02f902d1ec63aa434e88531f4a3c2441ec0d5060605b40e78731107a20ea322c06100c6190402f847f08f236d46dc82c7031615f480a8e9b0aaa05b43f586449b7302fc05d8063205e170c36d8f6c9b6b018c6dd869920551f462a6824d017602b40318db51b7211fc3e88dbb0f323c1a6ddc063058e218e4298efa8fa311fc031805f0fa20b1c0c58e9b02da36ea3e8c0d308fe02fc056806300be3a9c809902b02da143425784c51caa00cc03487070e26021c3e881bb03fe218c6ddc83b0c9e20e2431c01f0026218c1d4813690c70b8c0318013004210f4092826f1e62218c32788c69b73018c02f8ea92062062c4298f0902da20e441d90ab261136d62a6824d00c2017c029847308f2369c6da90211eb6062c2be854110a63c0c069816d1b5e20ec40c861508ae207441ec3f5107936d62a682c708f2093482180611ed236bc30a8699209536be6ca88f49b4f3ac41638ea0910b103426d80bf0176182c2e185c10a821604442845a8c8b20ec32888368c83191435b864090a702ec05688529b2b42ac3744d89839e3ada2a6c24d0a9a36240c2870c9b1309340318d850d3e3f726c2cfcf08f23f92386c0631b09153602f854d02d64cd4239870d0afe14f4742816d1dd51c36746816d1de1153612680bf015a018c030805f00ba014c2a68195107620647e78e8d1e923f74778847308f2073c28680d31f861ba47f286970d4612fc3fc8fe71f1e3f6482c84e3061e185420692d30e624cbc89a845a8a9b0934031870d0a9a36162bf853d1b0735bc6c0c69f1af51c3603185770a7a1c346bdcd7b08fe11cc7e94d7b9f7a11e47e3470d80ba018c1268d6f0d2e4bac05f80ad0d46143405d83310b863f12198c4af00c6018402f805308e600dc7a18e871dda3e2c18780d3039e01a438287070e1a3b3438986f91f960cc426081ff010e39126b7cfcd10bf11cc7e0454d849a018402f8023003e004c01085410aea35a4239847910be3f7c7a38e8b1dde3f047f085550a9a034c0e7844b1af217bc2fd8f230d8600d48aa821d0e0a1c1c39487490fc6052c12780f706da0dc41af8ec906ba0edc7da485f88f211cc05f80ad0a1a35bc42f4d798046004c88e485f88f211cc2a0806100ba008c0098d79089620cc32c82b91e9a0aec130869d1fd6185442f4d7980c2017c0298f411f8e3a1477586970d46034c0e78fc91f1201a4271830f0c2a1c243908d73a65e002422d4d6f806600d46b7869f1f8d35be01180130896131472685ff1c5935a60318fcd1ac3018402e88b38d3e09e635282ba849b018c030805f00ba008c00f80130042141413c824d1ba63d0c7438fd109024d0c7e78fd30a7a15fc2bb907b089605ac2a085550a9a3bb42f785fb0bfe073c3618f21006a455410e87050e0e1ca43a487e30296093c07b836d06e20d7c763835d076e3ec23ccc183042d093612680bf017622cc0c587989167093405f80bb0afa1e662e1933e849b1e6423e827900c6017c126816b112a4cf41638e9b02da3bea44ac0bb015a085a419c6530db61faa418c6c70dd91fa624d8670849b1e6423e848104f213fc282824d10761ba43fd87f910061e9c82c87c90b9220642a0806300c2017c029853710661fa429e8e9b1eaa207486b883c903b0dc418691128fd31504031806100be3a9c7af9037107a1b1436f881d0de109362a080630046004c0c581832062404c783824d0fd2112a126c05f00c63a9c0e780611ebe00842f785ff1e6200d48aa821d0e0a1c1c39487490fc6052c126800501ee0dc417187ef1da23ff418490b31f011fa603180611ebe) (ReplayFast.packedGroup 6 0x3f9c2a186150cae23723f3c329014e02fc056850d00c6018402f805d00a637246ff8d6d1b6613840ee869f1c3611c43088df5097e13147048d5b0fce033c997432980ba0ca46ec832f00c61a8c6c2432f80c60cbc7e784771fb90ca635283288fa3404c23f90308edf11cc23c90208e1b168c1be805f00ba36447088d6d0b8a150c46d432986520ab43b7875f0e191dbe031805d212a386a3afc47708f2410a3a7c309223d1c9636f876e8e3f00cc87c470d80c6172c1568fa28a73203489c432f80ba3762127c6151071093619787490ebd082e70384b51ab108060118013089617bc069806300c2017c00f847709023a1c7e98f43039e35e47908035043a4554383870b0e921d1c127820b06be45c206bcefb08ee3bf2053c24d11d6035c100853911ce116432786c911b61b8c3fd87a7014e11dc23987250e1a15d438f472591d6193c02f82c7031620d4392869f1d3a05b447b4725858e017c6d3816d0c2f214c78140a7849a035c29c88e711d6193c100806100ba029c30b8db71bf2185423787eb1c45029e12688eb0a72239c32782010d921b8c401873501ae208c030805d0e4a062c41a817102ea1f4423780a70d3e36c2053c46f08ae115402e86150e9e00f441e8697014e384a41ec21d039e017470b86a31b9a03640a040a780ba1a5c05347d191d6239c32786c90dc61fe482c87d10c2a1bb44764725849a23ac29c88e70c9e080436486e30ff61e9c06b806100ba36a430a8ddf0d2e375c2378dd10a7a1c7e29b88d28a73080412680d70cae14e4475806300c2017432086170e3e062c2be87251bf211bc3f5c6991c291c7e6ee84711ba1185e475805d058e14f46ee87250aed14e60318023002611dc32b883d1af614f42bb88330895080606b824d0a721c7c23b84790402185c47386571b69185e05f80ad00c2116430b88db1ed23d9481b850d097e1a5c47686b70ce23dac33e88e88e3f14e412688eb00ba1c7c3f588e70c9e386a3f5c0bf017636ec2e18f6e8e3f14e406b824d017e02ec030805d0c9238646d9861711ce36ec2e1461791d6185c30a86e30ff2495c476453981ae0934030805d11a614e46d9871f1bea11bc238842f1c22386c3f588e48e3f093447588d300ba14e470c80d700c6008c00984270896111c38f9095044d1c7e257806100ba36cc25f8e090e3e1fae34b86532676239a38fc06100ba36cc70d88850c22239a29cc24d11d6035c239847911a6089e20886e8840311e4239847700c240847ac82271bed035e126806300ba035c10088d30a7237fc809847f085e40c432c88e48a73018c02e857f0316374c9a18d688403035c12688eb00c614e4100871f0c9212043278d7b107a239a38fc2010a72035c12688770e3e018c9a1870c8e3f20d4031805f0e3e3aa40b6873390a63c2238fc57d11d6195c47386c90dc61fe482c88c111da018402f86f107b60f841ef8893114e1b7c99b42018a72035c12688eb00c6017c02e8dd31ace37bc0c588350afa15043928e030e62239421688d110a6363446081cf04021a7c0fd8dfd099e1a544288e0509b21c7a398c06300ba23ac6e9818b0afa1c9432c8e028e4b193c32888e71066239229cc0d7017e02ec031902f0a7e146c29c40d7849a23ac41180bb00c6017c02e87330fd61c9429e843d0c26239432890311bfe3f3c75382a701ae3cc41568fa306062354783933d039e1f743f7873106da13647fe880f2065235605d80ad0f311c9627e806300ba008c009844b0e4a008c009844b00c601741638dd3090219647e947eb849a008c00987eb089623541638d6891ab23ac0318659206236e432788e68fd7093447587330fd6018c29e843d11ca194434f903090ef047c092885107aa21da3f5c0631f9a0b1c8154733817e02b428680230026111c29e844900c60174392cdff0cb2172a309c06300c23d7a2e5d02b090240c2208c7fb081f1e9c29b42278c2a195c4734225844e08943b343738c2a0c3c390878708b60034208840f222e0dcc1b7854d8dc61d9c3fc424d8a9a0934031806100ba184c2e58dfd1ba637fc0c587250d3e1a6446f472580ba018c6fe869f00c2018c02e8dad1c061a643078e048c27184c2a6824d0b961c94399874f1b2a235430a87ea9b2b19ec03180610c92183446fc641118f20e410288c68e9f01743a788df058e23cc34c8e151aff11c46f948f39c4611c46fd48df80ba384434c8e1c8e9f01743a7805d0d2e0a9c6d248d580c201746db82a71b2d1fae399824d0a9a184c3f5867b049a018c03086411b5d1fae02e869f0e9f0a9c6cf47338e4a09342a685cb00c2017c02e8dd71b52358c6ec8733039e15fc2be8ddd0a7a150434b86a31ba2377c6df840909c6185406c932f08b51c96126854d00c201743a78dd71b521ccc6ee86970e4a377a3a7c54d049a02fc056806100ba062c7088e191b661d3c28684710c2212bc6fa84bf1c12221447a925f11be10f446a474f8c26153402e8da1054e386a399c05d0a9a09346ec80611b52008c00984710c22374429e8577089620cc47a925f11a9172e02e85cb0f8e1ff439981751b2a20ec37390d90dd21b1441c86490ca24ce2309c54d049a018402e823d0c26172c3e387fd0e6605d43a7864908e20ae43e888f30c2220ec41c86510dce20dc36287ea8e9f153412686130b961f1c39981750ffa)))) (q (q (ReplayFast.packedGroup 6 0x4322479c1e721a923b618d906691d7011c04f48d391a6239405048e98952129c0178421240e0b7a473c2ab05621a9a472c0190036237e16d80c5094d23760d4859c91b706a446ac59b0d820f0a469c0b101660b6c01784a691a313e418f80c68dff494437f9056918f06a441048c186a60e62453c79d0be922568ed904e9127477c3734885869a0efa051c0e5014521de27c886383e61702429c3c7078a247a428c04d026d20f64ed83c5079627aa41dc3c5079627b241ccfdb1fd6197c7bc4837886649fa41ac5110a911b5636a86cb0da2353a417c477001d172e2e590948ebf386c2e5c75f0b95209e2168ccc8e2b00cc38a4825843a0c3413a482381be4752410c51d0b35207e0f68138903b1b0c87f88198bce00c23ffc6c721ce1bb23f5c41320d11f9e31387188f3308c4858471581961c54034421183c60384108464589e219123cac5e9093219c23c3c0ff070647323c1c1ef07f11d2611482888e8b0b4417c47318e921d42386c04b01391bee022807089131b242e8930d0dc91156244879503351026289853086e71c0c3764009855a0022104c595036905060668208814f01cc03c8e3480cf1ba4031c5130281014e3e485cc801f003c23e847f2059003e8088481202d002614f8602800f073c8a54005839e034c37d4001814e019c002800106e61154003869f00ba018c4298d8d1c06062c0308dad0d323814307806300c2190446388e6800f018c030805f00ba138434f80531b5635946fc818b10a607742a186111b16001c6e1869d0c8223cc6ca88e6800f184418180d9000e116c004800f0ffd014e34f84e100c2017c02e840908e235c40c5854310a607746c98db70d32018c030805d0c8223cc029830f0c2a239c41c882508b61e1c101872088ab35841b9c001000a018c02e83731ba637442378dd686e70014000874500ce029c031806100ba014c46a84550f061a541b98e051bde36b46fe84e5061e036c2e288230e622394216837c86e70014000874500ce062c05385a300c6017c2be857f0a7615cc36d869511aa1e0c2a084550c92018402e84e10e1a0dcc23785c51b5637ec30a88e686e7018402e80531b62385c30a88e7107223d4412820306e51e0e031805d0ecb362c6c7846f1b191d16031805d0e8a37bc6fe847b1c051d161988df908de3852399c06300c21b6c321470d80be01746b2861388de35aa198c4751afd000603180610002184c23e847f06623d7434f8f6286631c34309847f0002019c03183310e8a1a7c3994745800a018c6c04331817e1c34056850d0c2600dc23f8001000a019c053806300a607dc06981d30e8a35ec99a86970d4601a47ea83310e0a139418788230e391d162d1806300be1a7c754816d031620d4031805f0afe15f429d882f0ae607fc36f882702560eaa386c61308fe11f40008067014e168c05e80bb00c6017c7e68ea5205a062c1568fa10afe15f429d85730dbe214c1fc8f051ff60dc43ee46fb82da1d14034461785da0222309c001000a019c05380631f7a184c03190110316017c74d889501ae17140b688348c27018c00280011f7a019c02f8e9b0d3e184c0b688628c27018c80b818b107619243278651107220dc2ed8600849f20043744001800205ac23c847708e60014033805f049e184c0b68e9d0d3e3a82309c0bb015a184c10b8efc8c271a7c30b424f80c6360a000c47908ee11cc05384e1000a019c031806100ba014c30981dd0a86093c6b78d7b1e821a5c35192eb1f12185406a8d730001093e033818b014e019c002847308ee11e4309854303ba138440c806100a6093c7ab901d00020ab47cd424f9032018c03080530d3e3d6c0008f9f0d3a190412790268c27017c7428e9d1d42062c02f80611cee1a5c75186150cae20e2002c005058e019a22ac05f00ba074c0ee8d5e86fb1bec2834279843a09d2100c6ff0dd10036031805f0d7a1adc2b940058046004c002800d08960174030865904f1003629e8066800b019c29e805d00ce029c030805f00a60804270837d1bae3a2c7a3847903ba150c7f08d7920f63c8c8948eef006a034c03487050f061ca40a587e3000a0034139845a86fb029c100805d00ce11dc23a907b1b0e036c2e2805d20f6361c02f8d630a8607740118013088e12bc40f84e100ba017c6b180611b52014c2bf88eb02d60dcc40e83f511d9080603380a700c63f3483d8eed0b8a01740318dd3266a0804776432f8d820ca635d857282831bfc2984067814e0ca43f3832f00ce050405d80ad0f321c320a0c06300ba37fa033c32f00ce018c2e5861300be40ac7d18ea709ae0c0c1538f3111aa3c1c2e288230fdd019e19785a306fa018402f84e10ebe11e423b8f651d563e9c15381dd0a8603543b28f33104205ac033821d0ffe11540a047e78652029c3f387eb0d3e20f23b2c4e100a607742a1882100030354181871d0eca1c140008068907b02fc056850d095e018402f805d00a6007c009883d08f21dbc7d58f691d6212fc26280d50606077481f8e5b255a00cc15b87110e0a021c1b48069037605ac097483d817e02b428684af00c6018402f8053003e004c7d18ea71ebe1f4406a81dd060612fc26290291caa01e426e92ad006643cc3888705010e0bb403481bb1e6205ac84047eb8fce029c0318d850d2e168c1be806300c2017c7e78e8d1e92) (ReplayFast.packedGroup 6 0x199458987e50fb61ef440a8b3b0b4e480c86b88f5032e0f6c9958aeaa6df12149b7851326e24abc93a8b60a6e32dc493ac5d324e94dbe2428b5716ba2d7c2e986650fc21ff489c90550c92192c5778b5926db0a14320536b89e612b420a86990b794d665ad935916814da61078134a1c71b1c87153678d521b8a9b1c1a103914d7e04d936308724d7c9b2c0bf09594d8e04d85bd220e139c3009361884612b29afc0810872110425680310166030c0d281c9021e085a9aec0ef03914d6e3de88170dd94d662428b7b26af4abc5b2406180c238822a6c5d70d9215329aac65926a74d3c17080c5095a4d4621184150c014d3e11c822b0c054d36170802f09594d2e8ed9256a69326ec1e88b1ca67f4a8c4da533da63e4c2a99dc6bd0d6e15a27c5c7db07b63e2a99cc4270c014cde0f4810703694cd61f08af6a6631acc299532f884e181a98fc3d5261b0f344fc530b937e0f4459052eb8ff61ba293ac66524ea14ca969d0fd1ed54ac61ed8197077d4abe9009256a55b0f3463452aba4ae4c3c80a4da59b2a3692951c3d1162d43f61ea83cd13f5335e2d385a919ad0186009806121f94a6e1ea89faa4bf1ef492bc51325dd487658b8b1316322c84591921b8a264bbc3b6c6c70ed9477e298854508de171a8e6c03106b6452e29386c280c313cc2488509018602cc05f833b00c11d7e5ad8b7916f6452c5a741518ae615a40a8857e8b97172c3af50678a26419c2c750bfa0b244d2833d0bf0a613a162d390d680c30b3404084850d4e085474284cf013200c432c80609a1b16c46864da79e02419c5a88da716e9419e36386e307ea1fec33e87b7169a413c5ac4f0196be27048338b5280c30d6c32482bf0cae01841df83db1e0236541e683d513f227ec8ce89f49e03381c6fb91cd1e014756293815d244147361e889bf138226ec8cec67d07e93c065ad89bd16ca2db45bd85a703fe10bc7804061857e065c0308e071bee0f444df89b9137645e686c9171885e45ae91487faa29716c429c51298b4e14e2742c4c31d0a0bfc88fc05108954476300860705e6441e34f84ce8653441c16480c725f6078c19483bea22f169c3288538a2271aec1df51078a16133a87ec01321cf12b4861c02d003604da859c3d5138942c61ea89ef256a27b284acb5b16ca4ad45a75081a53637623e1c7b50f85419e0ff92b480c336541ea83cd1e4227bc4fd89f300c2480a3b6c76d0dc901862e9921b0f75004e0308012a06f438429b4ec3a33a06526ddcec324a101862498497010236ec0305029879a2fb2799cb01078a2c4a030c061013607242cd810520520064799811b05c240ce0608216a0533f5409a820d1ec536ee04084970926018404d81a703463d8c1708fd5062636ea80bd0a90dd12c3e59183c5161d3d8e010822b22d20bfa030c09b059206a416692810392166c08288f70d721b047b183bf25f6079410b80611f030fe40c1839c901b2034373401380263e0280ac5d70cfa199a808c5a90b913fae368867b21e21a543768643102611443d885449fbf08ac3034fdba2721b8c3658b529f033e046d08f811af13f5617080bd00613f2e32a86029f03166c3609241077e3e041ed83d5079a27e44f889fb13da3f263638fbd8e0644d27d3c81522693e8e3ed8f8b902a1bba6bdc5d31af641527c0c59b0d820efc1ed82cd059214ac9208493092e02047b18e071ae6031c1f78f6b1ede0f444db89bf136626a489a8f79a0b641527b7cb1924962c527b5c9c107a22c8a7b2c44104d6181a7b1c0ad01263ccc0184f5f86861f2c3f04f5b83c2031a799c50b067a133c02882fe9e633b44790c3d5079a27c2768c9b707a22c62751c6590c0534de3278d369c6b0f346464d8580ae444a009cd851d4638d40094ecd84c2181a764c6c70cfa175c44986669d473a8c15f8e01890a36847004eb78ff644e271ac6a51c693aa68ef93089d4f09843044ea38026124c040850b1ae636ba743c6c720c9004e0098de91bbd3a1617f85ff0d4d39de13086029cab1fec3714e45a3fa1e9c3ef85310d5e199271ac26105fd38866d08d789c2f07f44ab4e13879626b2009c2cd0362133c24b8081002611046b980308027133c24984970025383e58d8e0b87a226e2703ce0707aa0f344f54e0793620f4458940138102112c00980511b7236ba6d2c9bd07a22c7a6b9cda51ae5381632c86089c0326ac6fb4dfb840a23ea6fbcb1b164219446c0431b84620c6c1704de98032005c17080c10365377e08081369b9b03c46ddc25f05fd36e619c82fe9b6b48743f04d858926125c04c80931b0936ce619867d187136be16481af018d369e33e90c29b0b36140408da1059206bc0638da587aa0f344254da1879a0f546cbc3c713ad36561e683d513ed36166c281b11af12bee36386cd15f536160408d7300620b346bccd7913570f441e289aa9b07415457d4d8196422c7c58d8b231aff44e42e98d7ba3be19926bcc9ad07962bf26b9c84107a221b26b7c1e10429066626f819880170c140054d6b84c645e26b4c1d7220d122632584888e4b15d439243eb86160faa6b0c0eb0fe91fce06a87f2906b1b2c41a482f89fa20ba30bc0390c2d1f4618d9330866311e4198476f8ede1f426acc0352555276e18b92a28b2314542c847ed81b21fb2322c1ed0c8908260f6820891ef078c98f48f587c2)) (q (ReplayFast.packedGroup 6 0x14ac0d8859a8f4310cc244479ba43a4e74703879b057e48749ce84851b4a0f341ea89f313d21e2421987e10fca1e743d08837097608f4041937aa75f26bc4d98e45886642923cdc485243a4e7415f8e071c8a2c4458d8b1f08661e243cd87e09c8b4c2c6d28f6b07a21b1c4d789b9086639129d6c6db0c794eae1a99268a66b4cd45bd4db596222c6c58a8b1f08661e242888db4a753106c27784a6a74f1b041df539d8352166c46a852b08420b3425380b30186421c04a81c90236085a90ec01311b6369a8d1c26105f1439e20a8ecc9ec706d48d14ed186a60fbc1de4da7a73a369c06190e69b4f004c6d383c107860d4c1ad83f9066a214417c4da780264e7484c81b5005a0d6c25683bd018a0f6c1fc91d51c0e00b425684f30a1242642428da71e42121484c802d095a14242798da7079a0f5487e92af13dd369e7688f6306761a9c3248657243a15dc6d353a587864e8e1de81eb03694e4e8b4939304b20be29d0c33b05f54e7e26086a505f54e760408013092e124c46a81af036235cc9a65393a2d200c49c6c09905f54d368b482f905f602641298030919b100437588cca67f12fc273853f0a3e14742564d79802635e43b6933f271a4e4c82f934d0136072408f8216a7371fec3db904ea69b445c009533f816202cc9a6497b83fe07ec4bd51179c421db66bc876d26ca4e641668fd5023e15f46bc83290ed93f5604090530a7e105450fc11700610ca604d82cd01024d949cc90530592426488b853d0b7a139c28580c703420ca40e4476d9af2287c3b682cd01024d949cc9053087a14fc164939b0afa044c7ea4f639ec62c7a94dc5b10b11287e16680811af24d949cc9053143d445e040853f0ad610fc20a8f5f81fe00c250fc76d059a0b246bc82bf2732369450f939b0afa0b2416682bf143e4e6c9b28081273e0b249b282bf010212142118491030a05f40c4939d03ea0fbc1ed83b50d861b1488b83cd07aa27cc4f689c513de174c3c485151ebd445e99f930b1ed63b4488b8e0e943f4d9404084850a7e109c25f8415095a00c405980c309e6044c94d8215143e1e243f0879d26024ad632490b186761a9a50fce0f143e34ec5128d0b1a3e32244bd85b103f63c3a50fca1f21624ad410281ff12114ad678785a7256942c68588e179c2e27ca50fca1f1a0634bc63f81ff0b523c3a9cfc11300614e7606391690126142c079539b8aea4a6c0975399803610fc04c92b3895a1424267529ba13200b41ad91d5095a0efc8bdc0c307f144760ff890c9c03172485486e28edb0b346bc936501023804829876ca12b020429f841522f537de641904f18ed1db66bc8e01032e0b349b282bf0102121484a8101025e00c420a853f0aea37dc1e68f2121fa0f544fc89ef24061db488e4df79b4a4c2c7b58df71aff19446bf511da23a285450f8a35256628ca88ed11d253607fc95a86c70dce1fec40187b70f92480c2e493978b52340a95acd17256a34ba94dd29b18e631fc959c6c72406169c28a87b90f6e1ff43d887c50dc6151423a85c6a23b34b46a58c972406169c0ff92b29bef382c6fb5095859a020421e81011fab00c4211911c9ec72d947b189bc8edb19443b64f6383fe4252700c017003606d406184ac9af3020428e84970926166c9cb8d790136069c0d181291ec63f526bccd790a3a166c9cb8da09af314742cd93971af137a628e859b020214742cd9397010237a424b82bf1faa08e411592171c014e5e2498497010206a46b98dae9b9b0bcc17882b29b5f06c41668daf0062024c21f8dcd099d4e56061816082ab05542b55393805600b41709391818a12b29c6c0c101864d329b6c1eb07ed482e3db920aa6ab00b400d8134a053144c93c86e8985b0f145844061960a0f1458c401380c2004c587cf33078e40a2009c01300c230b4587939126aa12149c686c726da4abc1e683c717e54e361e6938ca7232c3c9c7c3cd078e2fea9c6c3c717f94d4e1e6925f878e2fc2587d25f271a490c58752aba6122dda92fcc2d057e12149c68b21161e497c5b793530ca62d9c9558b74a4bf1e241e287e524be2c129c6cb0326eb0f1458b4c2da6ea121461683cd19464abc646538b879a3282616c3c718594dd65ad937516f54e261e68c7ea70b0f3464c5383879a325a9bfc34306c54d960119364a6e30f346514d418a4a00c2030c01300c24d6416682c921320afc242935f1a824dfc9c1937124864e149c3c3cd18c94e1604d82bf0ba619941e687e50fb61ef440a8c630b4e4bbc901904f1062435c287819718be19f41ed81c918ce4cac36d91890ae54dc69b883cd18d94dc62429371079a19942e98c98a7074e049c183cd18d54e0e24293710f1212149578d38a7030f34652537f859a4d7c6a690cb0d8e4db615f8485079a31fc9b5c5d321c7224c33250cb879a321a6a6c3cd19093506009806126b24dfc956936b2132144c6a090e324f241545f386e70dd21b24324936d1a99350628984851a82354486592eea6ff4d649bec3cd19054dee19d82fea6b30b349af9358a6e3144c04d8081090a1f843f287a90f7a163c0cb8535084e16f427384ad004600b400d9370a6f313f42de53778da60f843775375a4862de29b9c42f0a694dc60e4813501de083610680c6a6df49e43725359859a0b2484c82bf090a4d649b5936f167a2ce45a28b430ba6) (q (ReplayFast.packedGroup 6 0x4f0425540139b4e103c9af80130136096417e541b868650663f891fca82f0f4c55f5415886648a26dac2851b69503e28985d30d8e495c2d387b90f761ef43e587db102e0d043c4925b21ad0ba62e991390ff61f3c3ef85f505d21e223cec79d081e12149fe940f2811504e1e98a90a8230f4c5445409a80650249578b18a81f50341e683d3255e2a22a06c3cd28170f4c5435409a55e5012a03c3cf14ad50161e78a4ea8072c5c1e78a4ca7fb4ad49fcc3cd26b30f4c54952b594b23dbe1e78b228f3b103c9ac92b52802121425484e709e63dbc3ce93cb879a323a3ced3831a9a495c3dc87bb0f3a1f6c3c483cd057e4f2c62d4f6f9ede4d2c28993ef079a4fe462953ef879a32229a5c3cd18f93dbe363934b2712174c1e68f6f18a14ad69ac840f2802121425484e709e64ad45b78b3327de2d7295ad2b516c22cac9f78b54a56b1b1c9fe85d326962ca47b7c433256a3dba9fec6c726962d5a9acc40f26b24ff4a00cda700264fea9fec48527f94ffe1e68c90a7fb4e141e68c8718ba4fbe28993f8a6b34fbc207848513822dc45af851327f22cd49ac93fb86764bb29fcc4330a621eac3e9879f0fb620dc25d8789047a020c15f82fca7e30afc9f853ef87aa4fba9fbc2db07794fd6070809ca7e70d4c1e18ed103694fc60cb834107854fbe0dd840f27de06ec86184aa9ec706d47b153ef9b4e234a7b1cf6307814fb61e78b20a7ab0f3c58d5133857e1e224d7c9af0fa93e9e1e78b109aff16a437649b187ae26ea43dc4590c9e1b9c40087d70c3114d62e886c92265103e29a840f10f626c497d8e069363121443d93d51362103c7d38c6927da236c15f8c6518d635fc63653ed9422265c5048a0f0486174c36390658ca241927d3c48510f64f541e689b1968226c45a28b3d167606a494088db0b362cdc15f86c10f120efc3ed83db1f4d48163048603088248129f5c67b0cc243ec9bb51df8fbe237a43dd3eb081e14d443d92fb27aa4f441e693ea8f671f243d987ad0da214442d491dea7d7103c29a887b25f64f547c052fb8fca124c0d488db0b361af4360909d077e181c18e84c308820b6c0e4936900424bea9f4c6bf21394f8e1a993db8dba0e724c6c52325e121ee43d840f131a2a441e98b20931b21ec207898d15be0f4c5bc498d90f64f54207848527b626340d4928111b6166c15f86c10f120efc3ed83db102a0f345b38b51226a2df24c6c3cd079e26329edc3cd16dd3fae1e689b890f7103c43d8feb24eb0f349ed4feb9fd621ec9ea840f090a42fc9e881a911b6166c15f850f24e942fe1e98a8a9fd70f3443dc40f10f6360652a83cf163d21ee9ea8535081e21ec58d8493090a26b45918b1903524a0446d859b162a0afc3cc8d810a1e1ae435e85a90c92192c7f5863f163921ee9ea85350926103c242887b079e29644c68a4127c6293c94083e10ff242fc52553e7879e294243dc87b079e0d4c52c898d03524a0446d83bf14960afc1ed87890fb6205489a8a4e90f70d4c3f289b910f606a446d83bf063a0fbc16d927d00324da6048936903914f965be867d16e945b619f916ca7c74154520539da73a2c8a9f0c65126054f461e98992a5e712ec97985f6a79f4bcc98053218092029229ac40f0a6a236c9ea8f8107a6236c1e689929f0326341e789ac91ef108499048e98ca64ed4472c64105161a9a46fc5d70cfa1982469c3d127a108de46f88e511a61e6404088e903524a040e480c501861274843859b217608dc35c813511ee3e0229ac40f0a6a4f3c9efc3cd27bb0f4c54153cf881e237c9e782bf090a2c945a08b3d0ba61e243f08b4327af1e7497e4db58dba230229ad3d5081e237c9e782bf090a4f5c6da853527b70f4c547453587a62a045458535132536d64d692811b694f5e9ea840f11be4f3c15f83cd090a4f5c9ecc3cf14a94f5e1e78a51148e263429ac4330f1206a43f0859b0f52143c29a53d5881e4f4e1e883d527a30f5c52248df805600b446f53cf91ca4ef42539087047208ac9e3c4470c0d4ec6024809ea43b4f1c1fc440f881e48749d853cd86760be23cdc64b2611103e3cd91a3081d4f1e05880c5066a129c17d801b013d468e19d91a2a73b19f458e440fa43a4e742078f30a75f0f344db52db87aa2c62207d21d273a369490e939d081e4cf22cbc0e5013d103e3cd921d273a121446a8597081e0f541e689f313d210cc9e64f6f8be6418c89c49af8f5a14da3d0c6cb18f5103e9d484850f42103c4dc89c1135e10cc7b789a920aa1fec3e7878f106e12ec11e808305f93dbe1a983bd07b64f1c9d789b3217e1e92207c7a127520f445918b1b162210cc7b78ae7081e4b6a9e6c33b05f20bec11e8083106e4bcc25d53cb906e4f2619d823d05f13dbe1a983bd07b63dbc9e3c6dd278b15a42b981570afd1e869e289b9135e1e844dd53c587a22c8c58d8b11163a10cc3258eb7a4523ada9e1c4230bd94f062118659245d4efe1ea8a0aa7634e74703479ba43a1e6c9ce8da4a1c70af441182fe8f371e6c90e90e327614ef62118415261b196430050e3859a0afc9ce84850fca4edc1ea930d21c64eee1e689f4a1c7175c36490e2a7730f3462d53b78bb6194c301860104d6105484384a6a76b176c7e553b3935e0f4458853b18f3648749ce82bf1ed64c2c9d993b126914ece2428ec8a763176c329922e8fcb) (ReplayFast.packedGroup 6 0x35e601784ad0a120d6421e9391099e07141e14491802621049b28d7b2732124404d8fd5284a133c194d39f023e0ca42be44918026020442093651af64e648298243090a1db488985d3269a14fc7c58491095a00b409785751af2194489c87fb0f9e4f242fa5113a346383a7c5c35327e604041e14d7b8026090c42088d31af6444c9ac8a51256a121475486c70ba64d940948f8b26ad29469ea8a50a6b3139c28586a50d3e12b400d826f023e0eac80ac07105793e2ea12812926ca42640408485099e045c0e280310846405433d86910cc23e2c85d5015a02a4d02889d36506a6444c9a081a526b1504604b843f099d4d660408129006210540e284cea6830f0c1df831d05b5444e273933f095a108c9838f01823e15f26bdd365087a50849de93911af6133c2568353012e12426bdc43d28424ef49c884cf095a0f0c04b81a5210d234e12188d29af32c8c7808b688487210412184ab0846108425484f30186031484c84851af2174c1e68d7b0d8e3aa48fe85d30fbe1e2415f911f0f9e4bf462b4d7b9af61b1436686c306a62e926bdc6e70ff61f3c6bd4da7a7560fe4889879c9af3210412184ab082a108c25484f309ce426424283cd1af2105421184851b4e1b1c37387fb10061ff43ef87c911be108c242934118fe324c80a92aca68323a462b8c810b4e3e0628085c69b4f4c3464c4d799922322447486010c92369a121cd79002621041ea8f811b5e0f349ac934104854d663639358a683174c84c848526b23aa4a0585a7283a19ec83286510dca200c32b87c90c823fa481a85c705324d02832c3d315193fd6a1282cd27f5090e2e98c9115121b1c12190649f03174c00984851f021db49cf83cd13e227ec4f78ea90b4e27d4a0e867b0cae42c26bcc01307aa21041e68d791b5e42fc24294211fea4d64a0594110b4e0f4c9f88a8c9af3004c6bc89f29b5f1db49fd4d799b5e35e48d15391a77a4e447ef542986a64c1a9d0c5e727420ef435c83f9284f0a1c32354258a7a3f529d0c02b06b220741de86dd07f14e4e2d88d0aa69b130c9d051178d7e0ef287ed13b0dcd36be21e9421277a133c25680c50166030c7ef809d002e3d8a4e0c51d0a7e105498e48418026231c420933c9127178412b860290832104009889321fa27044638081092e124c7c0851d118e166c3f2886d11a606bc6d79392a1fb0f3400988c71382234a6f4c5db0ca618024e0c0130a3a231c2cd8493092e06bc3f280811bd200049c948939082004c4639117138226b47c08013118e1f9424290fd13ea224c4fd49c1879a004c46388d30026231c3f2848521fa26ec4e088938d92224a88bc3d50026231c3f28841090a0f444698b230d8e43f458e88939126237a87ed3b504b24eda425c6db0d8521064208013118e3e044254d7ba5fa3172425c8410026231c46948419af6124c24b80130a3a166c0d787e5118e020488b8841079a0f54425934ca12b0d4c1f683bc9083124c24b8081108221b49a648418926125c04083d110824d326bdc013118e35ec98f8d7b0026231c1e690fd0d8e42541ea91fd13d2174c3e792fca7d7139c9ebc4f30d4d487682c90c8a12b0f544f94d7b8026231c9858013118e3dac9d4851d0b3606bc24294251af621b45888b1b1632174c9f593d7243a0ef435d86bf06b21e7433d869b283a0be417d85a92136011c58a857521294f5e2e98485057e1e249eb87e0a7d73aa458e4d7ba75206bc2428e0f0ba60f4475489a9137635ec90e83bd0d761afc9f5879c9af7121415f8d7aa84b004c4638f6b06a6004c28e87e5118e02042428e0f1ae63aa49a486dd27561b0c25385e7016600c447592b1809a4dea956c5a70f72204c901840fa562435a009c013081e4ab45a050fb8cfa237c87d92a4a8470f4c5584fdf9fbe0b6a59fcb39168a2ceca008b3ea843139c9de84aca803169c9f84ff5a132176c32988e90c0213cc21c84ac912b0fe41de440f80263fd42078895079a5002a0fd0ab2271507633090fb1061500600983d328022a0a248c081018a030c248803107f20d6c1de5413a51a4c0244ad099090a12a425584f308460f346308c6d18d6318c36385a727e2319c3ce86db112a317a754c8df0c963aa27fac40f00262ce459d9099090a2d142d38ff5283a4ef425685092825507684c84850952139ca09c4f311d24fc459f4ff580262cec2078b39168a169c5898485167a4fc459f8ff5280250261e78a489feb103c0098b39168a169c25484ab164a03140618421082a4eac5a28b1315d60fe41f0842d1fe94fc646f90fb23bd4b76217930325ba1f529e8c8d31f030f341ea93d091a7234c7c0539ba7361b8a9e5c3cd15014f061e68a86a6af2c741e78a52a23f4eac1fc83bd202b1aec3cec6570c79004e009840f0f393f7e2f08fde8f3b12143ce901526fa4abc71a5015a6ae2d6a3ced37116f5199e1e694128b1f105488f4013881e1e740099099277a12b427984ab0a1223a49fe84852812163c6a693c12795163e24294090cce4d2c1e986c7159a163c3fd864f2271163e2eb85130f6e1f7c3f8858f27e24052333d2af07a61b1c5438ac30bae19f437387fb0ff21f7c82c866726ee1bbc15f8a6324b30f6c92c5405a80a2c629e0d2570b4e1ef440b91df26bf0f3464e51df8cfa1b3c3764da7a2720f343fd91df1915004e3ce840f0026))))) (q (q (q (ReplayFast.packedGroup 6 0x2372985c4f10b854ae603e801d276d46768218f110b8a411a827d395077922069ea939890671d7c4198441110248d49cf904e9b07119432048819b0616ec3af80131066000422084390a5a467495c888127314ae603e80b5016e0fe49db4881821e10e401383591101467622084390ca61a7c37084cb215e01ec9cc4d838ebe20cc2208d83233a48d600f8134a33b360c1a98b47209f1d7c419844108724e6401581349d93095c9024d83906600041a98b470872043c32c8881910248125a3c07d004e4d02440c4410872427403e8257273121d636386cd0d922f92419c5bb106521ce2f082570c0d0b4e7ef80bd05a64e62419c75f0026133495c84c68ebf04ac91a875f0a3a231c0d4859f09e24d323afd04f246a110c21d843d168e1d7c28d811f273e20cc439940490674ed441986db045e4e62439cfa70a0221cc5bc8b7d16ba2dd42d3930a90e721cc2e387c70ffa360c86c8ec890e74ad42d394028ebf48d421d843d0956413c22185bb280a1d7c986811f273e15f49ca903d10ea22042438872968f48d4221843b06a61d7c28d811f0dbe50a49cf90af26824e640d080bf24b91d7e8279235087a16eca02930d168e065c9a083c3023e0efc84e934f0afa0f6c9da86490d2a1d7c8ce93e520912d1e9868fa70a0250045a38b4f090e1f0aa00d403241745242d2920aa7f7121c28087c29f4f3e9c52353f38d9a1b2c57653c9879e29023e1c5c70f8616329b2ca4b079e2c5291ad2350a3a4b1c46381a90a7e167c85484f126ca170a81dc48720754c369868b5f0b4a2d4a986c5a90b4e2d1a91ad3c9023e4e7c9868129022e17842ef9235210e4fa605d925d8b8200328ced2ab0ff61f7c9ab8d81256a175c33e925d26ae36048ce92b4a7ab02f416d53c9823e15f429f86bd26194aae89c92aaa76f0efc1e0807f27294e8603e807f07814e7e05580b5042e222a9ccd39500624e5e0d29340a72b0d641ad8030a7231b343658b96a717426425493950ae53c06780853ea5674acc266537d8d961b345df53718afa14fa827d04f0a3a4b1c46381a90b3e13c485485c3269a14fc9b2c555215e4d049acc6bf26194d3621e8415094d42be1ac85e10d85413e82793f897cf2f9c373504fa09e10f42138f6b24ea42bca0652258bae19f492e92a4a15f169c1e683d31502121c28084b9244a171a827d04f215e3daa81dc50120754c7e36385a7215742ac37350afa15e37a493a931f28194cfe2d48c6ea63f169c1e683d315022a34985c48727e142be85784cd25731a7c30086090d7e071484e52358bc2177c50f520f8bc2176c3ad511f8c024fa430451138c8618fc27b8464a09f020482784f10c8a1704854c0c103e642ea827c35f0ed93fd61e68a929f1716a43ff4f6b87a60f345444e358a2a4a6a6fbd20f226908de46d92fb046d36be84e86069af716a486f4be78d8e1b345f34a55838206d23b6c2290eda2de4114876d1ed62d945ad801316f62c7c36385a71b4a047c6bd892a8edb08a49c5876d045238d41148f6b26fa08a49b88f6b095212ac210802d018642641148013090a1b1c1e68da5023e1b9c3fd87fd0f6e4ab46fb86bb06a605842b9476d8452004c6d78b1f079e29543b68da504524fec52a4ea9947a0f446504daf9d523e2c6d780129f1708a493a4591832e16427b5c013118e3aa61148da494670f3464948418b4e4e5a121c3e1226908a64208229095610542118421095213cc1219099090a28cc5ae8b6716fa169c9f88b751bd24eac3ce8b6f15f21aec36d8b51209e1eec3de87db102e1e2492d90c89467210412182290956108c00d802f095213cc9b29099002612145198fd5023e35349c08f6b079a323ca008c9c865307148d24229848621041948b5d16ce004c9b29099090a2df42d38ea927321db49cf930b01364bb42de82fd0d361a84a12822927e219045ba4ea984860ca46bcd40716410ca65198d79002621049cc936506523fd42de432980260ca499f4d798486199a5e7cbcf190a0f8469a4a538dba179c3614a3384864c7a4d8c04701c6027246fcc9707a228ca469c5b10b4e343a248c9b114a5090e1218841092212ac20a8423003600bc25484f309ce030c05993652132004c24288d311be3f5408f82171af23aa47648f6b8f3a3bf636d857c9d931b1c58e8b6316b224a46d3c5a71af7081487e4d7996462cd45b4892f040a10b42808efc91bf12ac2118421005a12a427980c3018a426424281b51ed63aa46d3934891a7090c420849109561054211801311a6047c46f930d16ae2c6c5b089270b4e08142e48a51a152433a46fd30d16e1234e4208243092212a4255802d11a6030c0628f631ed612ac016802f11be4edc70748df857e1214764934891a7090c42084910956108c210802f095213cc06180c5213212149de82db14a24ad4754911f26ad12464208491005600bc25680c50186234c16693fb1ec5234e4208491005e12b42798509018603141ac80190026090c9b29099010212144698d79256a35ec21388df22264d5a6bdc359256a00bc25684f30186031484c84cf1f1648d435c86bd1af64d5a91bc799077948d604081c521764ae41fc86dd26ad35e66bc8a50a2274e842e982bf0f321e2491b864091bf174c46f864b246935ee3238d7b0f3222527c5c081090a43ec1ed81c5217535ee35e86b9284d) (ReplayFast.packedGroup 6 0x4b72927d24f0de150ee89a83ff0b9150de10285c8a86b17243e294338f4e4b22a17c3d3162d50b61e68b70a307169c8c15425869a42fa4b7c5a70b5225ba99fc5a7267d3e8e7d1940b8ba6198a0bbc1770add4ade95b9340a80306a4903859f27aa4c2a9fdca592496292a9f3c42f08114d661e78aa8a5f731fc1e78ac08cc34c3c330527ba85a4a3a467c1a9119d42fe85f83cd27cd42fe85f8b1aa26749d46c050e5a032502c58b5067890e10cc20490670f56065c3ed9133078540661e694029d934f745894e518b4a17223dac7b50f9922068df846c8f3f15b42b784f50b811d7e215901b203212cc72840bb8392011c09a400d801a50bc3af80bb1fb5003600680bb285e501205dc0bb03520d344409341004219643cf42278166170a006c2270019220605d81a90ebe510a113c0bb035222141a6909d268200bc1ed8127044e3b243af860721ca22048eec3cf23b32b8c9258abaa1cb0f6c0d48ca5110241769258c78844f1d7c006822701753f7e82e86e6844f06a41a6909d1d924d040108fdf0f3e181c3248427044d2ae663b83cf1571334e36591dc999f109c8724b3f81861432561d2cd17352ace15f91e4956313c4254460584ca181254ac5250d851f0e1e78aaa817702ec3e1865900021e7e1a69359034a049c5a392fb0c02180c21c825a8823169c36391d90f72204c96090d7032e0f6c44240bb8ebe02eca1d80bb0f3e50dc2088ace8f3f2b4c1e78c90882302ec20894410c9210ac399806322711cce56883cf191d10463af87c3069a02eca1281972802510205dc75f0f860d3405d84110f5250c45568733090e2a52399c5a70c924fc439991390ffa4ab2399c65319f1104605d86490f860d342088ac50a261ccc66994330f3e161c86347338b4e2ac43fd9139218e3342208c0bb0c921ccc943943f085649ec20891388e6702ec3e1873324ae50f2399c649069a169c8638ab10ff644e43994ab18a261e9c3db85312582109c0cb8b3e8e672a7c1e78c5a81771d7c3e1834d284a065c05d87a928621ccc55647a995620f3c6364733952a169c9fd40bb8ebe1f0c1a69425032e02ec56285130e661e943da92c128691cce1a68127168e14c4213860100024bea05dc7a9250e1ea4a1f87c30ebe1ea41a68127284a069490c8b470856140490687330f860d3405d8c85190243643fd87f90fbe416491240bb8f860d3409383cf15662b0c56380bb0c9e19f436183f50dbe0f8453147a98ebe1f0c1a69425032e511428985a725821ee43de87b70ffa1ea440b87c523be50cc29885c7084e11ec6f49139199d2b1664183cf158950d6a198cd28e672acc2ed86db0e661b0c2929434a88b50cca1e5443869a3f7aa20ca99079e314a54aca95079e3132a1fcc51079e2a5aa1ecaa1079e3172a1dcaa728730f3c6315437957e0f3c63e4acf991a0f3c5675435888e096c30254338856431c2d39067090e2b8665183cf15c150c663083cf1549483690690a4956731bc1e78ab2a85f0d7c00650c7885614048638408a85b1ee43d48408a85714542d290b6a84f109c20454259d924d0484e8019005e111c302523d8b52477a11bc3c3247a0efa006c75f0f86003411b54218a2249da85dc3f9217508de0d482371fbe1b042cf93bd223f13c42534fdf87860efc18e8fdea1c310ac8524237835208dc2ce4b2b8b464a0257bc27f0c8521a61d390dc8f87003488f875f0f862cac4348b3316862d7492b8b7890d3447c006875f0f862cac87094031f4e144c215879f0812121c3d6886915ed438688f875f1fb52cae5958af116ce2cec8708b54a4af144c92b479f885614043cf52b5885640da92bc42b0a02121c3cfc53109721e7c3d550e1885636be36690e108111f0e88f8353001a1f0ca0294031b5e1ee495a8d811f4e121c92b4daf8f5210242158fa6967f3b246d747c38ebe2c945a28b3916822cec24385a70a022cfc3e181970ca64d62a0ec64f15b9502628990609fbf3f7c16d9407803200bc2235401890e10ac83353e5808a0ada9accec9213a180a88fc00d223e4fe41e983cd1ed649d45408a87255f121c95752c18a264b029a7c65904ce182297dc5e10bbe4e6292ec4390c0d46260009394a23f1d7c9ef51078cce35e283acc6b079a2d0a838d3df1fb7502458948338036025c22092b285a719f433140bf86861b341bb40bb834a06840d4807d0bc2177c843925d27310036419875f05a610e4220800d017e19647648603213a1b0435d83531102110421c80bb098a072483d9071231241d2764c6bf0bc24d02440d2810a464afc2dc859f2462072483d88810d761b7c91e83c291031b0c7b69394817f0efc1e092b906b2220205dc6c3215e0d6c1da9087095a132c03d9395017602f48d2400d90660b4c220843900fa06a40d081a50cb202fc006825700024e62006d205001a180a05fc07d0b8202fc764908685a73f6c88f91070d3e01ec04b84c7277a0b4c9ac83c29fb71d7c0d481a11fb6170432284eb098d3f6e0d2807d0026133426380970d3e180430486bd0d7e1adc00691ca906720cc3af92fb03524f542e1934d0882124c2cf852b017e02e421c80310d820f0c9a786490d7213d427c86bd0f32191c28780c521760f6c2d193e51af23f6c29c87f916ee2d4c3d790d2a7cb199c29c93f8a7ab02d4854534d89d6124c26352fba5f6)) (q (ReplayFast.packedGroup 6 0x1ad635a880d9586199c2e9801306a60d348ec83d310191ad656186670ba6004c1a9834d06823f6c9fe944f27e650bc1e78513162a1ecc35a4ac380261b04a004819823e4e7c1a9835b06b21b0446381a90b3e16e485d8129017a02c40188217092e02840e446678cce004c1a68d788f971b6c36183498bca20620bbc5e715ed004e0bb80131ed505de0bb8013288505de095801302ee2b3a174c1a9077d05de009944302ee0ba4363834906d608f4328944886930d240bb82e900261f2a1a4c17705d20d243638013155a338242bc513103b16c410d47cb8f620e8c1e78ac318c51ec69218aa686931b1c0d483bf07860f6c15f8ac485d31f2c009812b288505de0098b67025605da07ec6db1039004e009927501f9004e07e80131ef20ba41a483cd0b4e1b1c9cb8b4707a6215c89e8a830dce146c3fd87f910061ff43ef90590f924ab491285c7090a121c54684fd0f622a02436c6c704361b9a1a4c3cd0b4e0f4c542851504360d22174c2e927f920362c5851524f61c0e1e68a5c8b170f34542440f8a26086e3fd87f90f6e4164207858a81fb0ba46c080131ef20ba410d811f01fa2914489820514b21b1c2d390fc81fb03f410d851b00263de41749397168e1c0c36385a7079e21b44068be70dda4e7452993ab02524e625f3c8130ffa0d22406c86d0b4e146c57390550ff61fe440187fd0fbe41643e492ad244a171c242848726ae13f458887b18db604a440e84c68e070ba47b7421b80263de417487cb0d8e169c10d83cf14921ab41ed83bf032e476a356c6c71019086e10d87fb0693194489c421b97ce2c4a07ec0131ef20ba4381836d0ba6160498693fd0d8e4d9482e851503760eb43569135032e204440993410fe21ec410d80fd0a8e0d2439f926e8e07004c7bc82e927e637dc5258f6f079e2c54381913520bb0f6c1df819719a5292e5258a410b4a145482a87f90f5e42dc08f89129bef004c2c08f7905d21f2c7ed940f20ce3e9ca27848527e60f3c58a920b0e06065c6fb4fbd849e17d2562c6e70ff61fe43ef90590f12435c24285a30b39004e1748013158a1b7c7de851b256e06a4a06851b0dbe4adc0d494029f7b2b1400982e921ca4e5c0d4852325020efc9a0859f0b7216dc1f68019004200bc253936924f92b16562905d281a3de40d483bf07b60f4c36383cd1f7a2a12562c7cb158a2b241e9905d85d2417483182e928060ba40d483bf07b647749fd8a48a3bb06a41df83db079e4d949258b1280270ba490080131b4e4762009d20105d2477490082e900264762900c2e92402500c6d3c1a91b4e4a02900c2e920ba0ba4a018013835208dc9ea80130b39477656291d9a85e4f02831c7cb05d2417656294029ef30ba48834d4d9a9a2d726d3c5b9046d2b1628e940085d304ac0bb87cb158a0ba2667c25504c600c2562c8b708222b143638aad8ca22a9682e86e294db16b42d5941a916f1b1c0d483bf07b61b9c3fd87f90f4e4164299945921ad0ba65568a6d02ee1f2c17486c7116e512411e91dc916f0474363864b116e0f3c5528da7122d22de08e9397168e22dc63386dd07460a141b59237073a35ac1f7944502c50ba62e986c72862169c57086510dc60ba41e787fb1006121424387cf0f9231342f98ccf0b8d2b865418a611ef223d2536c1770f962ab40d4909d21120f0c15f86c714da4f541d1823694db06a42ce848526d5295ea118b448f9705dc3e593fd0f52295c57091dd047a19448314a5795c24a1c52b83cf14da42a682a905d8ff62f9e3e793e094af4b345d2491987f20c9419086408f974ff43d487cb035248023e5c1a907860afc5a38177046e42a4903859d0a1e121429987ab0f5a1f6c401878917cd05de006817728a51cce1a186d30f9505de399891914ad02ee0d486c10d760d4c1ad9401240e167c95f85b70b7242ec05e80b10176510425393a9003602840e4818502ed2466399891890d31b7c43449198cce4fb2399c9190e6529ae29285e5109520de21989af106d24669428a6b023a41745718a91123208148ec8ac70b4e50d28ecc34d035222141e1909d26820f6c844823907121b0c29191d8a0bb417494483cf243951162929268a43b32142d3921d032e10bca22521d869a480684e91dd8746422282ec34d0352221484e83db21120e2495b8523079e4172535d28523ba48045718ac7152229ac2d388f528662042900d28524020f3c5d15201a3ba4874442819725120f3c6429201258148768ee83db243944de2d392c1226e432290ed289079e321496485a7243a1e928eec34d168e06a4442823707b642a494091dd20bb417465254598b46143c9034773801a1dcaa2bc3cd15e54d669ac8c64a8ab0034a29cad7079e325aa28ca8f150e29742e9851324f5513e52692cd148150be1e7942e94af199c52b544d8dd2200c39a816ea8971e04388424f8fa6093a8edd1db251d418e83186e8a837037418390f2a4f71b34a0d520b8b4a482c667927aa8931b8c831d063259d2ad61e78ab4a88f1ebc3fc5445a4f6321293fc42d091129a61e78a68a3d32e541e78a608f6b1ed493f4acba3d212e23b9cacb079e32222dac7230ee616d291bc353246e2302a0bd41716a91ab636885150b621ab4378539780564e5a65bc5b1196d510e7b59404a883125c08d93948177085c05d543f97360f3c532543d8a26) (q (ReplayFast.packedGroup 6 0xf1c5f98bf10b4e3f6a54ac6df15291b5636a8df6a90f0bf417f833505c152160f28236a8fb072408a947c94870f145215483890e43eaa40c64f16ed293e5418409150d293686787f920b252041ef83c721ae293c2d38a4ca9030f34521547f8d1219ca8a5c6db229551f603e8030a8f717749da86530d1250c4339946b91da51ba92bd43124ad2b469f68216958f01f403f83c2882f10e45688447158e128c20b8af6a7d73ddc7c782e71c954f5e38b86a6a78f02049e353bd8b8219147b9c1f3077d3c5e71c93bd223e38f690c859927d651aa0a8c6bd0d6e1784a348573109e054271cd3bd095612b428493d69c5f38bc7b98e3d05d63c72717ce2f05ca0bb471c4e2f9c5e0b9c78b54799e6a39641768fa8a8ef4cfc982547589d6170aa39c11d042d51c60409205034e0722a37c6411af24212a36c1a71d394c1629193049b0735e46c1546ba77a129aa34d13f25e1519e2ee86a10d3648bc9085465815e2cfaa31c1e902c551860288600828b402c7578f671daa05147c1545f83d2041c0b0545d83d6417a9e3c4150061495e92b92109aa333fc6a88d42a4af17749d58019005e4f1a863cbb308122f2a6a8cd5119aa495c69a4db3863a0b82564cdb3078e0f245274ac7953e2b1c5578ac9218d516e2d387fea8b30e741cc945583de058aa28c3250d25513e27a8466a86b3c4470d8fab1d621f747b453d5a7aa2b8a9f4cc4b07ba2fa20a8c6b70d7a05449f454318bba484433b822b2755476e24b84c68fe738647c18fa90fe63d9a7d0cf0f201610047d44f9b9732169c5cd4063a3b6018a6e3cdc71f3611cc7d04f6d9eda00c2890c0c1018a119c89040bda10e00c428680bd259950be2388dfea7d3421c9f48030a84b46ec38c86a69fcf3edc7f186eb1fcd508e29581a72832507688f859ea83316642cd84a7034e421aa07c1a30b3550363449210846b1b1c11a90cea80b0f241e78bfc84b7045412d52758dba4cfc36150e5a1ca49d2924d2490a6d4e069c08b7c8c1b3f9c7f28f771f9e3f64206860d2803197c0cc53fb85be4eac908410b82161b0a9f6c0b1015e0fda9eacd510582312a6e9c4750902374a9e2c6df22954f0630186bf06d54eb6a0e8ae2a75719dc34682d8a73b180c2ef85e1273304540184abb957616a45685397869e0d44018533f86aa4cfa888c04b22214e2e061846695a715742a886c295932b442d38ac6957b2b4c56485a515794dae825900d0dd6411a9b4c6df088e104c9e2533f86ae00c296fc4eb0a194b3634986a69fbf1b1c7ef52898b76167c0d185c309f213ac3534d318ff61fe43d390591a621bbc7b590e7078e10245f843738d8e0dca943c2051a1149d65fd83e51745342628085cc99af16a4684497199ae25c2911cfdd1f9e11dc6ec521d97fa0f1c591520ba73a2c7a6d9cdb318694806624867d1889477636f852706ae1b0a869c5150b62434a698c6ef1a621bb2643cc87191d34c69bb83df1712169c5c346f38de64a9469885a71a79476e62e842b18d9437636f90dca3b3026c26551af82ae0e5a38acdd90e2a392a89fc57f244615da7bcc3df07c22e12643d0b71ef1018e6528c9f18da321c03190d892f33edc7c784011de125de1ee894a92e333642d88ce092df25bc4bb85b112e125d64bc85a512e93dbe99f8f6ea1fb1b8436150e797da0f945ca50e587c20f7c5c750bb82be488285bcc850b4e323a85ac103020a1b0a850d06703911ad636386b4a0cf02cc0618216a0c7079c2e1420d841e0832830c1e507ed41768a18ff5830a07227edcbf117d6431c5f64f7998b632148638c6a9edf31f46458c710b6211647e84f6b96322c5c5888b130b4e431a74ec52b0b3537de3648d1a91ab177416886731bee06a446a83c1064a07cc8d24df79d3a37da796c3e1226d3a76168809b04c20bf274dc08f05f537de16885dd0cee19cc27990e70949360690388dd0a52129a6bcc6db0c7d359674e8d6508ee3a6a66fc56f235e15a2558cab104512f9e5d0895b028631da5e3c5d325f92d1e239817095c30afc5704af78352167a3dac7b520c12b862428664959f02c405783f8958b104c2344ac38576010c15a480d8b62203252cc8750dc5292e0a18e8c94931b7431f48b7999e0daa40cc5130a2231ba406c51521691dce89f85068e07428479646b58da21b4c5e340bb8a26145466f400d80261dcc009800d284a004c00690bf025602ec009800d0d6a42fc38192fb079e2aa42088ad88e07319464c841118fd1ad605d8013001a1ad455488b715b11ad6009800d079e319445b8c9881775154009c01301763daa009c0bb00260d34a0240bb817649d400980bb069a3602333cab1271502ee35a866700260d4c1a686bf0d7602ec406811f07562924a0683d30e061b3437383cd27f21fe42d3905923be1bb440c8a8c94930d4c1a686bf0d76500c5248a4514b229041f085a70d592926a018f6f0d8e169c1e78ae720aa1fe482c91df0dda4d5c40cc67b0cae4eb431f90990f32194441c480d80261ad405d866706a60d34406881923b23fd42d383cd28a22b8240cc3d3101b004c35a80bb0cce0d4c1a6880d289e2922406c0130d6a02ec1a68667068250bc2e993fd0d8e0f3c5898513085e4b7a05dc34d103202ea35ac80d00260d341a9866715861ad452593f30ba60d04a1793650a2a5062525ca4b1499) (ReplayFast.packedGroup 6 0x2284152828d06da1c543f987170182085ca1a872d12e2234c2e5864f227a13f4a0b920d1a0922867658f771d1a3f8c7e78fb71fb2161c8b047f38cb215fc15287150d2614242e5472d9f421fca38ac28d0cb2060c2dd857f095e4dac353871509fa25c44698f170c9e490c1e28c2a86470eac1918e8d1fc6150c7e7460d943e216c0a28023251202f421c8cd70afe12bc0dd80ff0a82196430180f5004a4a44191c65911260b7c1d583f31d963ddc7468fb70616469c39d872d262e0dc47a4828b051238e4a1283230c19216e32c8603143e02f4a3d94310cb2008c91c86030afe495a0c1c29f1499051605e810119ad02f608f800100464a2432c8893028a18042ef80bd021e00c4843815180fa020405a918711dd02f632c81450c02177c44991cb00464a24959807b0179051601192890cb2224c21c81830d7a051408793c7006201f42cf41458306176c0118439143e196444991cb02d64a240dd8f83004a02d405b80b9241e0fdc34985c102a215dc0a283a7010201f47f38fd91d963f8c2c388e2828b02d405c85c1016e01f416f884f05120514470885b0792228282ec14f07393e0e32c8023030617f421c810f2409060e0118a1f0cb2224c8e582df0c064aa403d80810306132a38ad2b91f060c2c805418380fa01ec012816b037641740e486a5211a060c03d93eb0e294af619b86910d4d4ae67c1902f2092411c7b3903d0c221034a0052a980464a2432c8893087202f26b4c4dd1ad14a4699f93c4a51311049a751cb8046287c32c88930bba180430184412862000408793c69edb0cdc34686a6943f008c32c8893001a1774300843d088210e450f91cb093606a446e8af7230a1ae429585771ed9472e8e5800ca4af48c425f9143211a172a8e5c0230cb217743008439088210f48e580010afe287c32c85dd0c020eb444981bb291a4e5401881a507860b5407f90b524ae16ec94486dd281a48c4a47528988d21b841b683891d1a3b2c7e78fe324de150c39d872d0299495e9e28237018607cc847856aa397008c32c85dd0c02110421c8893143e46f600080bc943f01f403f80b5016e469495c40bd821e00c2011c6591126008c130833b23464ed4304860305fe01fc35f86b70bbe1774025808f237a02f400f8a1ea35f1b741429112a223037c05050338bbe10ec3004f6f8d265242005ce591f063ea476a900b019e002a78bd29118ce322c9068c749c7b182430185df088d37de2e694428047196444986590046526c0008d2520a637dc30486010d7e1adc08b91ca9bef008ca4d80011a4a10ec50f4d2588864d3a564c5e104ae09f41aa823a95770a4c1d04a4d872e0a2c30189318d7e1adc1cd487384fa08ea20bc3ab00e20ae2011c0230cb2105c92b921910e64d3c30085df000237dca119419292a421c01880b50b85202e31b86c281fb0f7c4984023a146196420b925701fa34c45648023015e02cc38b86a709fa44441cf81c920be38f42d1880a804703f46988ac90cb2105c92b9219257a4aa41338257252e111c2098d25074e29341d38447004600a49b492df0d4e41fc27c91af05021a4a526c659082e495c78b92190aee4a249f58fe51c7a3f8c9d68abb149a3dba692d1432066349292bc5dd245e495a564c0fd082e2b22698c659276a176c1428f6b04ce4642564c3370cb24864954826705420a2c14f8447082652842bf8577227e46bc0edc1f307ed03f685186592432105ca4e83f32552099c2fe82570002111c917835d0052104c92b81db01fa15dc9448e3d27fa34c433d8641051a3f9a0edd49d082e196495485fd245e495c90c83f32146095c1ae86c30dc2099c223841327f637dc71e85550aca2b247c78fd91f9e3ddc7db8e8d00f2016c26d830b03b6528c064871721e61a9c07293eaa9473e3c95e92df27d6392c7ee80d121e52b262d182a529461c5c35384fd10174ff488390cf06e6200c4058ac8a9471b842aa92df0b95527685186592432105c19f83372552099c2fe825705420a7c0008447245e0d74014841321fe527407e857729433f94a4fcfcf08f23762a4ec0010dc237dca33c5990b3e474c0f680c69bef4ff48838df7079e2932954c659218f180c35f86b7009e46f27b5c6dd0c8534c68518447005e0d748de86c5084e441c69890ce882f196400685dd0c02180c1338257082e10eca4d8a4f8002287a20bc659001a177430090a319ae00342ee8659245e4844345860304ce519c05080af2432180433b92a915ee170406f80e1088e104c20b83a706a644fc15d8195072a46f220bc00d0bba1964917860304ce48643008af7001a484433d8f6b27fa0034908867b088e109c5278c87079e105a527d0cf06e61fec3fc87a720b2293c9bb90c70b4e14045d45467801a177432c922f0cee484418f868b0c02180c1338447004600a485194670d32335c10681c90342031c03780f29ed7109c9fe9107219e3f7c3fd87f910061e9c82c87c9149e4ddc86383ff0b99293e7b583d3149d526e08f939ea933178412c8602a92f1a2434882e0a59b02c48195143839204048a14d25a0ce0e7c9664cd7809e04d2469c8d319ae3492a4ad2bf284600c2a49c6a10c114fa69f48ca4a52f4a5c17080b1018a0c7ca48c50d0d4d523e1fd83f903ca0722a46c031034a4edaa45c525084952261a990dc9fb751942e04df79ed6)))) (q (q (ReplayFast.packedGroup 6 0x1afc31e54e19dd205b474154df87f20f02007c64908f2003aa6ec015004a04ba96ac07b00fe4b52a6dc0b507f122b61e288aca9b30d4c56354d7810201fc33b54d58a7a112aa69c3cd110d48ae03f807d2455534691c91bb0995533e017802d06b9533615a82b7074e532e87482fea99319443659412a98f00b429493178b3e4c5c2cc54c5a9860b3482754c3806206c49db54c18bba00b4168835b23de465c1e184f303621292a5fc07f0102465aa5ec2d10e8a52ee17e80e3013d52e612e82f8a96f10cc98054b5864a19caa59c7cf0bf14fbe9f78b60a96313147324d6f879a31c24c1c33705020aea4bacd6f077d25be4b78975130502a606e80a8a95f1b741d054ad9e9a3a441b88fb8a9570f1c49254a982020822a53c08f05fd164e2a99084884310842c984aca94b42d4018481f8b3e207c2cc4e55a4523952a51c2cd0785463e00c918ea94310f429f5291a52200c2a4ec49b11b93ade21586511d6d475e27c84f123ad3dce0f68f72a9230154a484d8f81aa036406e8d8ea923015c02d8d669abf07540e68d5e804300bc01380210032413aa47c51b28ff1b7c0ab856ea223169c41850ad8d961694856403f807e4442904c51b241151ee027853ea17b429428890bca597145496554718bc651fa919c4c1008e48ca74ec1011d39518e1d191b2a86b1a248eb54319f62184479f4ec180ee01d476041778db605dc8908030a85f327c5fb83e5173d1c9e0e880db0e4d506618f82e0a81b13a423554018cb247b29fdc42d0be54fae3598548a79737640b68e8ca78b37240b68e7e88af016c22b871ca75b00ac09753a7805211229cec03301094dae07b8146a6d34aec16c53618832112295cc01725714c5e0f681b2a57b0144018843b153502a618380a8a57300b422452a9837a00e40435257944e242c10289f4a0df07c48375243820e518a91ac0e7042d13be277841b08d9241e91a820503fe241a91ac95103fa27b2918d2311922257c0fe89faa46348c451681fb130548c610281ff1221483e27284d90b8d483602b805906f5472e87482b2a34f126c2cf518382f6458607f8164a2b31b248ac4a9da2424cfc86e4a9b80a209ba523ca9b2796291a54dca9f1536193c54e4a9b953644ee13293b49537194454d51218bca1184321510984ca224c83b86030832013c87ac1110061428635e859b0b3e108c88f4eb99d721bc2843cc3107ca2f4280ec5e30c7d4056829853e8b6716cc3914fcb8bba3f2a7f3c4a30b313f76293856e9fb3037426b90f49357174c3e987db135617d27c7c051278d017e02f93b7020e00c27c1c2d505920032316c1c503690b7631685be84730b7416c82390ce13dde08382088147139c26080a3013e006c0248745094d3d7e2ee86729e2f3d241b88fb69de7178c8f743798da20de489a4e8f83524e9a38fc0cb0e3d392e72583a09bb73a3c7798dda9d9712143384e638cda129a725c3db0d5938e6239901c9ad344ec86c4c2b8b4e103a55ec6bf0d6e0e72526c34507ba0dda50fc7cf0fbe494c4d5d40b047a238e15f82f88a7714ec36148e1a3de0b4488b48a18d360bfa1f5c1d707d5216e32b92bc8fe7026c26647b1879a26aa30bc0cf0c2d09ce02c82728edf0cec12e82bc8e9f013c85181308e5b013c223460d89623c32296c3d113a511564e983d117410e260ff85c883b3169c864400b8cb2002c13293c10752049c9cf802380024e72005c0230016026c130937a8017008c94486591126002c21e9033022e02f40c1c001006102f603d80810999002e05e8023251248d405e857f0046287c94486591126002c6f486090c021af435f86b70bbe03440c181d9071200c4a36934d0b8607c422a90d10e2911561d58fc31fca11c47e7438980fa02042cf41d98afe4afc7af881a8307008c0058de90cb218042ef80d10bba02f4959857f21d205163b78df5285e386a068d2392376131a005c0bd0afe008c50f92890cb2224c21c8cd701a21af42ee85db0bfa0514005946d034e513c2cf92310926060c2e181e728e1060e0ae881a8017051416f86b70d7e1af466b857f030611a408083890b7603d42bf84af0376002c7e78fe31fb23b2c270840d0b0e076422a400b81fe002c9f6838500e20adc35284178afe172a005c5bb0afe06ec1d08e6305260a642e584c51c5e002c55e88d323061ec455f4389a46242849b041458756051405883372029060e890814502b305742b7944f0ad905161d58289082e0cfc15a40d18cb2224c0118a1f017a335c0a2852b034e167c24d82df00461964944843919ae14ac0d3859f0926126c25f923128da03d40dd8159071246bc84280d082b3196430180f5004a513c06894770b86434406081590d26060c35340d18afe0eac1f98fdd1d963ddc7258fcf1f6e135403a81d7234e0c2c068805b22110c8e0ae839c828b287c32c889310b60b7c0a28603004602f421c8cd701ea15fc0dd83230c160e242dd91af07560fcc7658f771fc63edc8d3873b0ea61d3c7a4828b051e38e47c78dd91fb2015406a8d6887131b6c85a4323817a335c07f80230872183423485bb143e196442d81450c064a2405e8cd701ea0094213857f095e06ec191933f0a5a0e2238ac39b051a0e821c4c6590c0615fc38a93ed00861b0c1c494a08e2b196430186c30d8a4ff42bf865911260b7c2dd81831c72) (q (ReplayFast.packedGroup 6 0x2f2e355853296bf432c5af4bbf84ba518a5d5cbf1079627ba565c02d003604ba175c08109e24a72172c2eb1c7e38c41728e3a957f34142d48d20956b00b42524aa783da417a532c6b90d820e6a4a1d4f108fa37fa436c07306020b9c8794857890e2b2c965481da4224d843384813a7963bc22c8c51b2941150e1a9930a8027004c2c886bb0a8633b4867862b0d721aec36d854326164d2a009c0130b2233b435c86bb0db6150c9858b55101b16c428a886c802704ac009462b8a2a20722c8c6db002616440958b488b231b6c6b745438db6150c5538c1c8a87004c5328ced0db61b7436286b70d761ae42a1862b1286050c82b87f90f5e20346138f010016204c6188c351a2215f4328812922c23ac430f85909027150c213800b299230c2315c11f002516462248547894619c22a1c01314ca33b45c4811f025652aa009c6b90d761b6c00985432616002c61883c51911150e2c8801319da1b7435d85431a3e16c486786ad1026421a2a1cced219e1fe43d790590a86164453280010d8a3c7c2a385150b6220c486b88f50a8a19ec1ed83e508a2190413f8bf30d6e1aec00683bf23da19c40d28267278e18022a3cabf0792309c00691ed04ca505a2a1c5910026299467685470a86195468f454380261b6c35d86b92616195461883c50a85151e36d85810b76192489c87f90f5e18ac36d86c50aee14542d886ad0a8e0dc47b3481399ce215c68f454399da19242c88a6517e60d141f282350a72150c31486db0dba15dc1f98ffc8b231b6c63880131a163c7c55a40138d8a47f45328ced0db61e9c009859124a2204c36d8aa7878a31c2409c6db19da299400985910f4e1aec35c8813154e391436d86c50d761ae49858c051a222ab461a4aa7a6163072409c6db0d8a508489e8d008b231edc3628cd9154e2efc6708971175630442c8896520ae511c40645918b220f8463145918a2a1adc35d90c91026047459d87330ba633a41688590977f336435d86b9261630445d5cb8912ca04741e38b3a97130f941a281430469004e5328ced0db61aec35c83d300262cec5c4930b079230425c4ccd919c21b1486787f90f5e203408e896480272eac5c48ced219e14441e483cf177e314c1718bf30026344463e4bbf8d7616c410d8bf297131b6c5c44bab8f4e1b6c5c48e4528712e261e78c7094cb1b745c48a6507a62bc409586dd23ae33b489c87fb0db62efca108bb297131b7494d8bd119da475c89c87fb0f6e1e9c36d8bbf0d8a2e245d98e4517562f2c5528bd297971b745d98d111a4e509c5e54d278dba1b6c5df8bb30a22344469387f297131b7494d8bd123ae1b6c36286b917363c04213941317a651c41688b88a5373c7c36e943ea3af1b74005865117a1349e5e5848525352e261e28b889a231b6c35c91a70f82068c8eb4ced9a4e2da436d8d110d8a1b9c3fd87a7025649446764d278d721aec36d8d27078e30e4985d20726162bda8ebd1d70b854ffe04d937aa6173dcc9854d279a4e4ffc5b44d27aa0a1fec3d38d26aa0f19442fc4d279a4e04ac9648cecaa0b1b6c82b8d10aa0707cc2e1550185a219da950c49b0ced46c626384cd14ab039404e41e183c2040452a4097812e10fc26645918cee0f0c24285909eeb1afc35b83989e3f09849da4f1989ae077c38e4939864a4a82316c1010c5903f607e893907c20f9449d42eb9e323dd41758f1e9e330bb41738f1881b7036c8d854ff8bba181aa7ec4130fcd53ee1df82e0a9f318cc31d86c2901718c440554f7a5760b82236c4f708d905a60f781688217134c205848a8213042408554f583a20c1438e54f389da170a935d0ff24d545460f881628c4b0c7c279866d0d2510862788420829b05348a8926e8c3f189430f54f1a9e237d423b901aa9e311bc2398e10a7730dac0268130a4ab4ee4599521da43a0f1492a54b9878e2fb2379c6ef0d8e1bca53fca91078a29faa17c33b2971311e8da83c9079e2bf25f2d42f188e0f745f24bdf97be32641ee8c40a7d34fa45ce83e517e94fa61f083df17152e36a1783e107be2e324bbc5590a9e1b0a49cc0fd12ee257a3a4c749057903f607e8938a1cb43949f454efa0aa2f7aa76cb9b07ca2fcaa75c3d1134953a61e28a72a9cf4cfc90f54e582be537e36f856c8b1314542c451b5879a0f4c1e38a6e90a7318462692cb18bd1d1e429893b079a2472397c16d029504de02781368cc3198417e414783aa1cbc39e8747028e46d40cd501d8d124072a6ec3c303d60ef207ec0fd126537e61ef83e1171130962e08151018d30665de8c1907ba31b2456cc2517920f7463d489d88ee11bc6fc485d88f640aa424c85d1092192444e826507524f0244ec85d001622749e848ab8a36212a42ec8ad0ca2217443e83cd1189217691588ab0dfa0f2442e547d850a0aea96ac015004e09bc46cc66125ad235e73b93d0913b0cec96a485980fe2364a3888d6909351f444594dd2456537c37e8859113a0f2442454dfa9ba48ac44e83c510911bf603d807f0df9227691583d107962272a69c43d0179198600a80270cc151f605a80ab042d0076963801d00f600a40128015004e04c4a3e81348cc30cec1374589890e19842c4415181720542465c0b7016a01fc03e94d929bd22b605b80b5119622b4a6983f6915b232c9d088aca9a748aca694679810201fc33c54e38d76) (ReplayFast.packedGroup 6 0x20443e792530c964cf2334c5e30cd236264dd933d27a226b43d882d1108635cc33a8f5f23de26e435f85e9077a53746c489a907da07c4056c2d10e8a45a424a84a1297a005c0564d898c960db48ac823d0e8a0cd41fc4d75a7660f34a2040ad9ec6030c252408b86724e4c0458745015a02ac25194c7272a06c49094ab5816602bc0588ab51ec526fe2ee8ecc86130f2c1e389be858b088c18482c49abf357c0e681d51ccd357e6c48e5e9abb357c6ba81cf1ab955062f582cf0ce54e4e16882fa96631af4598933a9cc713cc731516fa0fa35e2468c07f11a127568b789d513cd2d265b485b1169134ee9c98d3aa0b7415482d9376aa7f1db48f954f3a9e641f2a52c05d00825292a9ec1e504291c861f99395046d01de03b83010e4154ee1688f5eaa731aec35f863e8e1b132c38684c6aa6f026c95955358c9a17449fd4873859e17ac4395533a9421af490b55318d9e169c378552f8a3615d499a93bd082614faa96d33f006217ac98353a7802a4e9a9b9c46721750806328820126e554ae11e8606aa4f13cc252551f859619d2a8ec65118fd53cea27881aa21b02dc99f910ca21f0144887516f93aa45baa63c25304be00c24eac9d5298e27ea886c6df221a539aa78c23329f20a141ae54c787ca2712a58c6210b7d27561ef83dd13a9523e633867d18d1519e5b089b903fe2c6a6b4cd6911e9513688c85cca88f08140fd89de86170c341858f38a8830f544f44a51839a44624bfca51191a28a40fd897e9d4f196475353e98aae47449204bdfa7d22f7a4f0cbf507a22782a11c6bb0d8253daa0dc6bf0d761b0495d831b283218fa2a2c5150b6215129ffc6cb0a2a169437194470a892f2636686c717911b6635a86d917d14f661e6872690af169428088569a6b234c69a53bd8226048c018493981de24e29cec6cf2a394e360f994f28e5f073c3974d7f8da235fa44ec47511394dae24b94c6a5530334954536783ce085a051c0e50145405e01590169bab136c6ea410b8962042a613c6db184d4d1e0c487f4988f0b8c62353358aea523a890c6db2241421e0e39086837307a40dc531381ca52c294bc22b252d4b4627893bca49b148ca33511d8102510288cc4d928354336365887aa02f005ca1146d58d8e1b52529c35514a508a632d82288e931d2415d4e55809a43323c5c1d526d51c3e3c5870f00d1360e0c38d6096f70b9c9ce4b7985b237fca8f80c51b06119a261c04b082a130c2244b6d8b2a420a5b2c0cf223202120efc1df0dd64b424a1d4f11286404a5a0d3471f992c7e35b86bf1f192c2e09481170691294652881fd040a27da528d11d12b526f62198e5490ff405c86f47c79f021f143e387cf0ffa4d9c97e472796ca2c7c5bd872716162dec43f8b650b9229445bc492b8eda237243fc87f168226f45b68b4f16f121fe5b28b1f040a24ac0ff887e937b2d9458f81ff001626f28b5d16b0dd147de9d491f2a1b30f74a934d69a49a0e225b9c14328992d6e1dd938d27292d3e32892f725d52cc69d48598961716a42d38b5b169d06fe8a481bf1ca1220ea1087fa8e4f168c393487f823e26f2393cb0b0a8216ec5bc8b31137a2d945bc905710062dec2a0800b16da1ecc5a0851d1e02109c3288b6510fe220c244872696632d9482b88030f920e2458f4b0b96f22c7c9ec8b0b16ca2dec19d90cf06e6200c33d87c923ee1a9a585cb4f0cae2de45b9864916ca2dec86c853910060f6c3e48f81166235a458f8389266a0f7c10289bd0dbe2c2c4958353001a055c38a93fe8e4f44e440187c90a721ffc188941f09fe17249898726aa530d043f85527868a43025adc3c507a22d6c5859281137954962138536a287450c17f493989da24e2698cd311bd140ae2e8864d0c31250e4a1902aaa47542482883bca9c353846e755218db615baa8fc2df05b2178c0628466aa3b175c33e861aa81f519c25080c70b7316e4a07551b8cb239daa8cc49b103e14ac098804f008e4bd2a8bc53d2795535602794d4aa2b0e9c1d18132aa27176c425551181da085aa87c56f01fe337aa86c2d70475542e76f8e7502da36a2a84c32105115416190878783d60fe20f8c23d0a6905ee28d853f009e11240168419082615a42b781f102f605843c39306a5b30d143f846a98b9e1aa496c8672a9574a8435e91a6a87f015c02a8172a8733dd431f542787be44d2a0bd18b0ced501e2ab9242a79f1444365936ea2ef0c940f981c907ee06a443b4d5b82da356a003c16d000d264e56585ed2172006409744ff89fe16aca0f4991a2ee264c1e28990a2ef0f3c8bb4df387ae0f445444df19be612cc6f853cb809e4d5422553a5803200ac0985205805600bca03920508954d86093811506910e4e0278392a697012c1c9527189ba49c294ec0ab016a085286ec27d21b935060828d40a5370b44a6088d52749475e87894510779467e216864d279e12f286bd1f904d2181a865c1010369165e0238596a10f03844754f8da37e11a27c4d23104263bc2779d3970d8538fe7bc8b96858719dc17e84f3058538ee4698d429c63541c328928c9bff00bc16c82df063e1e526dfcdbf1f1a11f47c44d6f83123582693c2d105f91ac63e787690d6217d2688c51b0a3e46ba682d43528e215c49994d018d123bca676c68d233d33861a583a52429309e2f284610c792f4e1a583a521b9))) (q (ReplayFast.packedGroup 6 0xa1436e88490c920e9c54e806d009a0ae2ac4c6511635559e3288b06aac70a1436e86492ac550e632889729f130a1436e86492b1e50e42be801f1f12558e1a583a32acd3e2632495932b12565200fd591003e3e22a1cd58f050a0e9cab195912b2650e4acac65116c1564e3288b4aa8731924a1c55918ca22dc27c4c3a31f11563e1428649079a561cac695890ca231caac6c6511911562686787f90f5e41643638fc91afe16a41ed867b2a725624320558b8ca233d2ac4c451295e04ec2a555878ca23262ac2c9f307ae2a2aac1cb7116c22d2c86787b31005559eab38399073a4fb40f791451585558e1d382850dba417442486492ac5560619d93d0aaff0f1c5f7557d83e6031aab1c34b02420d24ab141b7820206daabdc119030555e6ab489f29c1f0f34707505d86ae41729c3d387167955de49383cd12ad007e36e811d06962124324801f0746518c1428d6b07320e748909454aaeb0f6c7e454398dba3f24aae867b07b650e2ab9c129149d55c61e683c5160d55b6ab68bf4aacb55945fa556f847a3c5aab6c3c915153fae7f589f2aad70f5c56a556987a20f5458d5567a112098c1a988490c921b74142839d01fe22dc1a491bf1ed555961e38b1aaac73dac8df91aeaac309f412a82b8aabf4cfc54a555d8b520dcaaadcb6b2ab30f54517458f8b1e16f2425cd411095555e131909d2a9b04040985337893246c283cc34d024e484c0d2954c9faf06a41a68e81252207cc11b437982860de2404c30710113c2e33d8c26800b00d40024e4986a607b41df4e47a66e0e82721c51b0f95078e058907882cf078c0b34e099fa63f842378fc68c1b18340b68df51c2212c4704460d9dfe18347854d579c9235566aa84b30962390a6aacfbf096e391a105cd55041612c425b8d569c9339247eb84b51f8155569e28ee4aaa74484780532d84fe4cb2688c1ef0ae5234635e8d1080030004468463b800218ea40dc00110352d560008b5490a3000442848438002210a54ac00115292d260008b48aa5f0004a97552d800254b272ac0011ca9531e00094c6a77b00049de510d80024432390c0010e412c2e0008b0aa81f0004a074939800224e25adc00116b545b6000916ca82f0004a0b50d78002435a175c00105d5481600092049a8300046a0434980020d223e5c0010f954d860009360953b000454e4ef380023bca676c00119d944560009114a4d700049354f8f80023e3aa73c00129cd531600094c4a4eb000493a54c38002530a8fcc00123f130960008c24a39b00048e652bd80024af280ac001202905de0008176a09f000482751098002442287ac00121e952560009494a91b0004a46420d80020832926c00124994f1e00093c6a8ef0004a3b425b8002096a9cbc001272d4cfe000933ea23b000488e4ccf8002333a9dbc001276d3f560008fd4a53f000494f526d800249b24edc00113b545a600091689d2f000474b5173800245ca6b5c0011ad541fe000907ea2eb00048ba40c78002031a829c00120a5554611e9398aa9f0d341d49244aa9b462c8f7554ba9ba432aaa4c64123261a9aaa3d3a90b41551621393790b99550e2429434a883026c17e52eba82a4baa046c001234e06c43e0849b0772505c33a907f0a160234265511785a2445ca804e8f9d1e2bda9d9c6c115ed4e661d490889fcf13e48c34e67800206a490381271ccd00c600088431fce00c29cac6c3231700048c5530d822222da948c12722b122de00088b6a4fb000412a8ccf0bd221428acc00111b6481c1668842a15f10dc29f50418002049c9cc4a49850e29226f8c0ff02c5042608481629aab37c46aa4f5788e63d5a817c51125b13c162398f04a05b19f47d14f5f828639aa7adc42724753c5e04d82fe9d333c5c7464e81869a0ba2736c7e90d7a1f02733c6c1108638e616b83c29c2b0b4490983c10d7e0d4c0f9880f23dd20be4178e151c7240b2701c6710cee0c7c9b4489d863a508a417c82f113a380a5aac5090a1630925a4d0af2399007e016801f1ad6518a430c2ff0f3120e650e8a130b6228b233cc31b05f118ee03e8f5a85cb4c345a48b5481531364054405d8532104c14e8295284a399c14a804508260a74147805d11e20b9405c827f27790b9620988f10c7618e4232851b022608cc01893c700fe01ec424867905ee0b9441c88609ccf01142098071015602cc84784670c6609fca5248f191e2112a42ec47110b9397e810903108de410a6c4c97118d935ce817904108ea411a5e5c0b524560fda40dc6df0ade206c3608a9497931b2c5e44a95952a4a421f5ce6d1d32100474041d783ae0fac1d887770e720672428c6c3108714ac29480308cd3214409b8606815b1e9c5e5408ba7a226b43d882d1108635cc3349501011602bca6e835b06764e4c3a294c709324ec2045c9ad0f624f4433491ef0d1a02b455a950105a2210c6b983f9018e0ef41e0835b011606d2334c0ad27a226b43d882d10d7e178c1de94dd07f20c946c440ada7a226b43d882d1108635cc1a98ed1077a0fb433487451a4e038c0638ab50bd233b40568674956b540427991ee8cd326b43d893d105a20d4c1de83ed1da235cc334950123de13cc93e93d1135a1ec416888431ae645a49c9809301162ad2334c23d135a1ec49e882d106a60ef41ed92d30bba178c4dc89bb0d9e19a433a867b0dde) (q (ReplayFast.packedGroup 6 0x2b3613294628e3f396470c8eaf0e3e3b52386cb0507be2c620a9ce6501c64f5a0a7c15307de0e5a036c96f1fc5014e04e912d27ad007e00f800b029e01b402992d280db1924449884904ca41dc30185df064e1cb2029c01f001601b402982130c92224c424864f026640cc6929053267e060c6b98acd02b211a446b8ef11e0e1c3423c8d9082b31b7c0ac4acd801604cc819857d0dbe057456e83db243e0e8438a82930c1250948ea85a306e619ec353931312fb0bfc9e848d7a4ae07ec0ff897c80db007c324889300da40cc143c849277901b600f905d00a60a1c00f905d00a6053c0058e9d003e41741d38649159a235c2348fcf08e211e47e18dd900da111a566d219074e055ca3f8b49159a104c300505d909219248844e9d803e014c0a7800b050e15dc0ab83a7003e192446b8acc9ae7193ca7248d78bbe235a566d219159a24c41ed8add8d5a168c910958128492b36300919b0c052ade88f876c9557519486a4861a7620bea379d3130d4d0a5642486490c12180c22191f8829f007c0058649052a1bcca8a814e8e1b0a940388299055618248f6871720d9053e00f86490016053c14a86f30e1a0994099439b909219241cd470d803e19249e0801f0c92053c005829502661bce21e923f29410e6e0c191f905ef10e43004295829e014c00f800b109219242bf857d206610f436f86090c020344026909b0bc247e4193815d23aa168c38a83db0d5a0a1e14383cd2901053e00f814f04c22124324800b22124f420a7c01f0736110421c88490c92224c0c1814f074e1c348d7857700a6002c30186b712624174876806f052a0f6c32491ed158a109c8d7857710920bdc353867b20fe3a74324864f1ae61bcc6998d1b0b4a34fa379c6f3249225c217bc3db0aee131443082f71c5e193c5668add1556492c55b50ed857a065419f953c87371c3400f91af0aee212432486090c021afc35b8ea7269e0e9c8fc905d029e0a041478195073643b40f292159a62133a8d7c8490c9244fe819843d0c0217849de470d803e1c342c8c5750b211c3600f805302ae002c42486490e1a2d2430084390882224cad5881a9693177ca79470d803e014c36f800b109219248d7843908824cfc4498869074e060c14092150a4e56ac89f81db03e634c438684f928a217745a4470d90921924353833f22da0cec278870cab5748e48399425067e0cec38651af82ae1b7c029801f109219243048601235a1af435f85df10d21c54140828b284a44fc0f98d310d4e444e27c94509a63142c28480c6850f193c64f4053803e212432486dd1bd24ed42ed805100a60a1c00f8d3100a646bc00f4a9d8166030c10a4053803e37a49da80510bb621243249113153a014c819851b24e9444e6f493b500a2212421c933f00a2176c424825715290a1e8199113050e26428d7cde90bb6192421c91ae80a71b7422392190afe4484613846100a615a2ac2d5a32b0956a63278c929a6f194469b5565aae25592ad3c3cd26ad2fde54683c917ed5396a7289f4a17342e48ee55a5a2da0adaad1c3d1079e267aad0c33b0e89567e1e589f2ab3b0f1c5fa559b878a307aaccc3c917e9565e64c83d11469563e08e8632a52b089c386401f8c9e007a620cc41078a326200fc651003e28cc5b58bbf252956361e28c8aaaf704ac3195563879a30b45df8a7b878a0f3c53d45a190861682a9cc3cd169954861e88a16aa3b0cec16892eca9cb0f5458e54af87ae2a32a52cd1324a233baa34c51b0ae54d2e3278d469a7734ec68f45b98a4616e211cc2390ce9207e28e881e9f1302bc05985c0844f02bc1134e4b87a227725bcc51d0d852cc6a3d81829323414c93a498d878a2c0231cc2cd05f118ce4c883d107ae0f2c5374563808e0bfa2afc3ed07de031a260cc89222231fa193c12d2af506ce29f8437277905de263934b099501ae35e86330ae5014e31c86312a42057c1c793052261007e7c48a9d0c920a1436e901d00d605dcac481b32b2a007c33d9591078a3f7c1b9956707b6168c1a994af064e157c4c6401f9f1205dc0359595153a06ccac486490dba0a1480e95390c82007c0298327840a564486783c51006559c3e4953f245a19445ab401f850a192432095391f1205dc03586dd003e014e2b19590803f3e2454e857f02ee01ac14286490c82118c6bc86bd03665624aca82051092539400f916d219e1a9c40184fd00a506ce328892682ef2a74ab1406b86be0f3403541398ca23192035d5871f122a7432486dd050a4074424958d00d635e4a9c86410ac605dc2bf855b07420f6c35685a72a3a2084a9f81eb161604e20bbc6dd050a3e2454e864900d654e4320856308c635e42f386bd2b1a4074424856d29ca05748b683490d4e13f498f951d166205dc2858387158505de35386bd16621664260850b0eda445419392b116f101aeac68f89153a433c3fc90590d8e192414291210cf61bbc1b9911107b6168ca8e806b0afe52940bb406b8a46192414291210dba21242b681b3267e0e0c03545638b46158c725506d8d4e41b415b455f8d7a157c7b5498da38651a20d9c523238626320bbc51b0c920a1436e901d10922084a9f91c323aa42ec0bb812903654f9602893e480d71a443478285109219241cb815f018e45b4035947ca94b212499f8649050a0d5435f86dd009a529434d82b6953b) (ReplayFast.packedGroup 6 0x167a33cc679056d06ae0168017209e4edc16481ab018d2fde3b6859c97cb3dcc11b4b8d971a2f92429c85318d129ee53d8bf6852b1b2414a4c47822e47e255fcabf0b4e34324ddc7871375268662389a1079e27d2623c3d1295d31065cf83d113a1301e1a6922480a701240294bd19ad62f0a1a8c6c106a2337a5e1c36b024e4e5a549c1f303de15aa52dca93079e0f1452d4a9396fe0f2452e4a45801a290e8da8c47148629123c3c3d10f0d26ee4fd83d71525269e1e883cf131e26744cc83e11f911e1e1e789a68923124454141df89ca077a143c34d21120a1c3c3909c89230f245f6439b87922faa143c34d2112478c1de419387a6263a05fc0bf032612444248649050e0e6c430c2650047049c011439b8ca202fc327819309220e6c56a4491803e192415ad42f04ba0cec82882ff056e0ad41d490e8852b1b2c3668bc2850f0a1c0c9849104ca046414a439b879e56a2143c649017e0e6c143819304ca431c83b42878c9e1944143439b83261244324928904ca224c1cd860306a21af435b863302024ada248c64f0ca202fc143d56b145d064e0c980bf0ca2193c1438b6b001619443278b6b0c9226ec3278490850f02fc143865100162182519c3c5180d0a1e0c99057017e0a1c32489bb9376054e19d8ea704c2054c17f49bb887a3a9a430c3cd2b5120c643082f8850f193c32895588327415c3278651017e19240c9828716d60cec1308f17247e0bfa143c00b0c9e194405f8a328327415c32780bf003e1924143883113762d8ca8d833b1d4e09848d185df05fe4144a129313056a0adc1d58193031a2c740ff9096906302fc32793bf017e0a1c82b864f003e130436691fd0f4e549475344c1879a2e7a143c64f0ca2556a09cc3bd2a0a0f0a05fd1fb1e3e47ec05f825d23f602fc09c88490c920464143834d025a04ac72181250afa0ceca1782ff059a43a482982b7101653e4353931302890a1e8fd80bf0c920ceca1794e505fe0c6c0add0e9056d02fe328801f02b62f2437387f920b202fc11e82870dce1fec3b483cd26fe2e72143c01f15e62c6cac895950486564a05fc65123f6007c0ad8bc90dce1fe43b59059017e0cec09c864905f20bfc166945118820a1c00d851f0d320cc408f867b1046027c15b822704e2202ca9f834125a620c426090a710822f42198c437098e476c2dd876c801f003c1988def08f637f2620c33b05f20b3417f86490d4e0a1c28f8c41057a047c989818b0a7d310608f9313031214fa0adc0bf23f604e436d8c4104a6056c99c91fb04be094c09c833b003e19241d5913108c2448414786991ba7374c6eb84791f9944c628d86db109219248c4880b23862b0c0578acf298a017c8989468a67321243248575277a1184890828d051e527a0adc6db1882097c129833b003e21243248c270d4e531c8c491cd277a0eac0ad9465020208da0adc64926721b6c424850b1a622b0c0ad8f7300d5310619d801f1092192417c82ff059a514408f85750366208c0bd82bc817f47ec19d801f0ca204e44248bdf07e602fc620825304be414c9a78f01278219ec7ef8c99079a56429e0c6490d4e1fac320828d051e3ec423c8dcea69f04e46208253003e2f7c19d864925a64f047ef86ad0cf61a9c143934f252e0bec07293b0a69f4dac6d082e49883007c5ef8649269e19ec7ef8c40a69f0cec35382f906360ad46c182b6817f19448fd833b0c92007c09c934f04a6146c36d83f317be50e41d587b326721b34a7b86e705f61fe4874876b057609c405f8377068a559aa1cc8490c9215d47db828d22424ef20d9c5750a3606ca9e0c3f317be084c1d58ee91b42519a9a7c2f906360ad415b8187075547ee9a793b504ca415e56e934e933f07b42e147b3973a0f145c5427f933e0f3c4f9413982723c7c09c913b15ba04e20d6c843035a167a09cc65104fe007c3d98bb52b16336c09c83e11f92339a3d9c27f0ca24f04328827f269e54f482b91fb0f660f847e4950e8f67415440187b3191147ee3248c732872416c82a833b0cf6200c35387c909fa47ec6855057803e2f04a8a9056aa7b09fc9a786510c92539400f8bc90dce200ca9e87b319120f34ac1553d98e60f34ac9551590061ecc5e8550f8dfe342a9e0cd170dfe562a13fd51527824d3c36d801f1092192412e833b285e0bfc87482b704fe0c6c1a680471a8253e42bf950eaa2b4d3c9e0864929cb0974aa783a9285e506c1b5548185fe514687483ab05794f069e09591079a561a9e0c6512782433c3fc905928a20f8447a85a32ae20f441e689b92b2a4a040ec8b56a8a34d3c19d865118ca562464a83d513e6567464490cf10061f24a288c55255e3e045958c7ea8a31b1c78b93d7847a39629e0c01f24ad4d3e3288a8b94f24d3c545800d2b454d3e1e7800d07ae27ca99cc0b105062b0a53cca79079e5662533c3cf14cd4cc61d4834d2112095413181110692212a92bd4571739492e1a4863e8d1f1a3c2318640a4930a3c152839ca2a303fc8a8523f812a38f290cd0b5026146be04984caa3370af41c282b6a25b149c0ac5109870e0af24c8c43b132143b62908e64a1ab173c99c505d8cfa3f7a74ec3532449399613382570305396637387fb0f4e1da499883628bc3177c2f083269ae710e4aaf49918bb6110c4c84add80164f420a9d31302a51c7e409896f0e3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c430293a5069a48ac5df89fd1183425c04c92b0916b0f445068a07120a2cac980460584ba0d34915812726c204548124171869a48ac0968e42807b02fc01e8a6f007a02fc460800d02e236ec9c881730dc61fec10fd421295d05c601e800d118202fc0b8817304421e1c10f81432b0a19542ed93390a7a18123c3c90107ae2452110c9c507ae297210fc03d001a268c05f88c102e24e4437187fb0f9e4c04213821f02e61fe43d7942b16e607f44f7857d2475087e6f989f082e72a141eb89ec82e3269c3c3403d977e087c5c28f1f0c1602fc37187fb0f4e05c40b9930d02e6182c78f8bbf043e05c405f8b850dc61fec3ef87cf0ff2088449d9301259e47842e99421007a2fb45ca894f116a29ca49dc0bf170a1b8c3fd92f727d5088605f8bbf170a1b8c53a87fa82e708843058f1f177e087c0b880bf170a1b8c40187c90ff21ebc3fd87a7078a05cc6188c13128a2e2c60f90a50a2208140a1854908de17320b9c3c5017e2e1437188030f921cd43fd87cf1276251c9809421182224f45c182050286173423e8172928f0f1405f8c3527d6251c9759229040a5514604493b878a1f3c610893f181a30749808205282a109c2e69379180108863058f1f177e087c0b880bf170a1b8c3fd837b25ee20f20b8c12b017e2e1437187fb0fbe1f3c1bd89e326024b3c8f085d3007a0884124874d103205c4429cb7f0796271240cc901079624ea0b8c6e310061cd43fc87fb02862dcc0b881fd00aa29cc4eb474d93e20f2c5f9424990762fba110c3d1078a270c4ee88ff288e2dca10fc3ad177e3c7c171835f017e1ba43fd87f90f9e1e9c3db87df13a606ec095896327224c3451f86f526024b3c2e9874d084e00f4124821f04421e243b384850a1e1fcc57b88191b12214a4b1cbbf13a604ac05f86e910061f2439a87fb0f4e3c7c4b1896524a2259c6738a191769259691589731a164a245e0496384ba48ac4e98bbf025615e405f90890dd2200c3e487fb0f4e45844b186cb24a225945d98935040a380472885a325222ec24b2c6e90ff61e9c92887f920b22fe44b2824312d92fe637488030e6a050c5b981711d62100c03282ad2789285605f8ce9177228644b4496393a604ac05f86e90ff6285437487fb0f9e4c0409592f70dd2200c3e4873519b2258c595c205151f17340bac47d02e9285697b8cdc93a702fc37487fb0f4e2efc78f89d31656285453a925113d6318c5ca894f03fa2dca53ad2f718bd28fe634925118ed28563d383d1142a494450389c9120a28661028b72942b0f4497b8a0493a73c7c05f89d3147e286464489f318e6255c50a9596947f02fc64689f71946256c63b8a158b5221fa4e9c0bf0dd21fe482c8bbf1e3e0f444e98a19144a273c50a82432b2d2866915825d069a04b408c834923f61b0c3629413084e4dc24e9c9d3143228fc1218a2894df18cc53e8a6f0dba0d2c14283a307320e7408a945494df18cc52d8b850dc61fec3fc87a70ed629bc53c86550bb61814213812b14ea2a3c1e48bed214a2fba547c917214a2a1253ac3cf078a245c8528a7494df2e1437187f90ed61fec52d86330ba604ac5478a6f07922fb4a108bee94df245c542902f14dd2a3e3198b8502561b8c3fc876b0ff6296c1e783c5122e508453a4a7d94fa2a3c1e48bf894fb0f3c1e28a7ca6df14449b74dbb879e0f444cc898f1b76265aa57ca83293f0f5c4f548c1869a1b7414283a311820e741f78df0a8cf10b4a095445932a27a41eb8a80932b0f3c1e889949347268c54783d713ed268e1e783d113452e1636586cd27220f145c2543993b226f441e53eb982a0f1463449d993b22fac1e589e893c7278c5fc83cb13ed4f0637187fb0f9e504c97b8bc717fe4efe1e28c4ca76f195c9db49e387a20f144f149d987a20f144ec52b3812636e284bc1311096040407f82371ee641f62bf907ca06b006c04c804f2565409642590970f952256a6e88949c3f409481a84731c3d3ffe7ff8deb08e63fda323c6db0d7e191c9cb53bb809e112a9dbc33b299619e2873c57b1fc92ffe217842d17fd0e6e1cd8a809833306487383e1078a2e0a9abd22b069a390e08c8e42979702dc5e5464788c2191a9a7d2bf0a461f2a551c34b0dba0e8c142839d02ba51146674a73868a4b6410ec5190439245e5418a731546436448b53399fca460e8c18eb0a183050c9f590c0a65b555c844524799ba050c4b451e387524e5c9235065ab4e41949ab47c38f86319a595d1e307a24c32554c6cd079a2cf46d790ab16562d5a4f0caa907ae28221bdc37b13c1059eabb83ab079a08145a58ef102ce292a944c20525114c36639925118c94a262e4816f0b46050c9488cdb2592340a2eccce724a2342a28bc00d14f10dee1e2959e843b1dac0a190c106f6087418682770ea200442ec85170ecd491e87a802b116d48fe33e905a82d306548638168a3fb0ea498651fba12e414a8f1ca0924a228528dad34907aa4eea898d52118e9431e07f8194a12f0b34996505d96960f346394f31a1563cc269dc3ff1f91201e1818806901f07ac40743318eda0cc48c48f7296db2db45f24841908234ea82bc88523ca06847c180c69fd7192c5b84c2d985a2c727e6c3c7248d37f65b8905d16d501b6409806c9bdf02549584d6baad23faa2d0c1af0b4116760d78d0d0b3a1b047b94d0d835e) (ReplayFast.packedGroup 6 0x1f5c432894f12b220d6288836f8bae153422c861d06de20d2432c21d272202fc2bd81430faa460c32c81430dc61fe43d787fb0f9e219441a845927c2324a432cc6518ce174c43d867d18d913061e883c513850d1e1e883cf131d09fe1e683d1135109361e883cf11f1087610e824d11fa02fc13f83ab098221fc1a3886710ca2e5a433c21d017e130443f88fd049a09fc1d58347079a2bb4432c4590cb240cc2348fd2868f0a5405f86e3120222c42eb88010fae1fec3e780bf15da219c4328af31482116486692cf001a10a411f82450c3a19fc57282750ea2004428c83470fe124062eb83ab052a02fc37187fb0f9e24044858907079a21ec33e8ba49217109c5629301178211642be8fce920f1f7c3e78bc1259e2f1c11e883b174d24063ef87cf15e64b3c9808bc7047a109c41d8ae890ff087413f92728983087413f88fd09822bd2355ca8507a62c5210ec27f043a2914126427f8256093210ec24d11fa0a5405f86e30ff61f3c13f86ab02560eac19d800b043a175c43f887b10aa19f44af487f98e64b3c5e3823d1e2e313a10ec295017e1b8c58e821d19251aae14a80bf0dc61fe43d7876b12b62f9c63b8c9b08b243042a4854b0d5e21ec3758ca284ff093447e8295017e1b8c3fd87cf04fe04ac1d5833b00161aac2eb83cd10fe433433e8855125d21fe5a5887f2ade4b3a43fcb4b178e2c9a355c6ab07560f345a688558afa1f568b08a4a8d570f3449445e1930a344c86c8c3a85a70be417f9051239509fe126812b27b1093612693d104fe09942f0824d017e084c2be82d31a4a1964052903311263c4472d81bd1dae01f419342d38afa084c13f826511fa02fc16986591d463c4458f903108b2241c50945e1a42e534c2f042d384ca215408c812d23f23a8a13fc24d11fa09fc16983d104410b4e2be8213139627444e789c50faa122422c8a491e0d09fe169857d049a23f414a80bf0dc61fe43d787fb04fe1aacac287cf2602109c91d83d7150a2a34543887f15111aae4f886ab13e627b4480942b09123d6c4f7427f85a6093447e83d10afa0a5405f86e30ff21ebc355827f0afa1b8c3fd87cf2602109c91d83cf1332266c4ce887f88b24ffa355ca17145e242c7ad94c885a7268c126c8fd06760934130865905fe0ad4a28424d849a0eac109857d1de21aac16983d50faa2712169d16107aa0f3474689ed02862402126c33b05c623f414a80bf0dc61fec3ef835f04ba50bc15f905105fe43a412682130afa21fc62082d31db63b947708d9106063564398827893eb1214488c69f098d21fe12e833b0afa0d7c47e942f20a2093408c8165057e0a5405f86e30ff61f7c43f85d712220f44331867d04260b4c4af8f5f18f50b4e2eb82d3246124462eb80bf0dc61fec3ef86630cfa48c44888b731435242e5138a17121650ac510487f8ff2416440089f507a244c46498c8b12b2327c4d5887f0dd644d24faca271476285c12189f4849b0bfc87482e3042615f44bf8edb1dca3b846c883031ab203541264a6f9e1a3bc41588d9108fa11dc77f8ac51e0d25ee2348144903320644bd8e17191129262138469083a14fa512ca4527a128361a691fc835700940d54a098bb62d22503c3ef1c9127f6915907880d71adc03549dd874655824e9c8ef22b127364778e668db31b2c36c45458da215123e3c6510f8d26de0658b7a92c7009c4b149a78bce29224b9c0ef26cd25b6016901685ef177c17b489d876a2272161c2c30ce521b6067886c828f0d2c9dc40f781ee051a4b2c523281d258e00c9204929b0364a7a40db83a6036a4a3d3a12985017e9d0805e928b4b9486b493da742531249dd3a1209d096e12d8bc2922b0f34634942118ed24262e99301259e2f1c5568427047a20ec59248fd82760eac05f86570afa3f92458c3cd048f0f4c52e421d879a4e443fd87df0f9e1fe405f85d326024b3c5e391e1048e2914213823d06c220ec3f88b93129a313c458821c9077510457087f2885310a42ea85f2903327cc484820514491f564e6820511f91aae35589ad123e07f458c46ab87a237ec4db465587c22dc2124c83b1c96092209dc13b0caa563c32a813b075202fc1a69089023a47c411e89a32b0a512436389ba8cab04ec05f8f1f023a553c09289e3107a0dec0b8caa50d564b7209dc13b017e05c40068a7d0256230432a8acd28c629e411e92cf28921f5435592c28cab04ec0b8800d14b61b3409d8171001a02fc53e812b11822a9489d8a7882e304ec01e80bf0c66268c40c81710caa088436694af154a44ecac246558afe084c1e783d1132e23e44ce898f040a1b347888aa50caa56120b8c1710c65240e2f288ff8bce0c9a460c491116b0f3ca744819a4562a8ca31413b827609749db460582de0f441e2944713be270c37486cd1006504c39a87c9151d05be40c83d1078a23fa09dc03d0c0a05c41a68f1f0db602fc37487fb10061e9c39a87c902de22d464489f312ae3194299850f02761b0a45ac0bf007a181437487fb10061cd43e4816f0f9e05c497b88b4827721fc0fe813a916b318c63489eb129e4c040fe8a8e82df1e9c3028171069a3c7c36d83d1116a289450489090a66143c0b786c2916b0f443d387cf02e218149d2834d24562efc36d88b5282a14cc28786c3122a05bc460890282df50dc102813b8b4605bc09d907c922b)) (q (ReplayFast.packedGroup 6 0x441328e05084e04ec09f85e10bb240dc43345e18046124400882651c0a109c09d813f0bc2181232acc4d090e3182302c6cd206e52ba2f0c13b027e17661328ea30cb2224c2ef86330a5f48ac193449180464f4400882611e3e0a521b2d5251289008e0088659004641543fd87a706ca549483b40238022059c006802306ca04ac45a4023802219641b28265025622e40114365802229140b3c65904c23c7c0fc8294802300440b383652b09059e00886cd017e059c09d83650dc61fec3fc87df20b212441e78ad5247e2b62248cc931932301cab6439b87360f141e78a7084eb1c345b44167948a004613a825d02760d940088167067612441e88a2f247e28d2248c6cd1e2e4ad4665923f198d09d61b2801102ce02fc1d5852f04ea195c2bf8fe48023059c3668011017e0d944ab86e30ff620043fc88030f4e1f5c82c8735092204ec64985d70a6e326433e939d254a18641b88b46892302fc36686e30ff61f7c3d387690a5e2c6cabc834306c64b2481b9565047a31fc29984272502148c57b86af10764d5488f436582ce1b3405f8aa4852b0eac01e416786ca059c14a87d510cd0a565418491001a527a0b3c36502ce04ec14a85d920aa1fec3fc87df20b20f4441e8a0b069a489450845d986ca059c09d86cd017e31943718801067626aca478c6c852b059c1b2813b017e0a5482a87fb0ff21f7c82c85d919de0f14609834d244a33d22ecd05510021fec3ef87cf0d9a22ec5e38cad067626ac33e8cb2852b09743668c650ba61b8c3fd87cf0fbe4c04213829486cb059c1b2813b02561b3405f86e30ff61f7c3fc90590a9718cc4d0834d244a26ea1b2c13b017e0d942a5812b0d9a1b8c3fc90590ff61f7c1e8837b145e0d3491295968a9702fc09d83650d9a1b8c2a4c7fb0fbe50bc15f8789090a0ad43e79301084e04ac3fc905907a22f1c302834d122227fc9128a0286cb02fc366813b0a921b34371812b19261fe482c87fb0fbe097401e8365193248941bd4549817e1b8c3fd87cf2602109c09587df027615245e389d9285e0ad415f89f50f11152605f86e307fb0d3405f87fb0f9e4c0421387df027650bc15a82bf0f1212145e389110ff241643fd87df18ba489462b4167944a02fc0b383fd120e381a1fec6cd0dc61fec3ef87cf18ca2c4c2e99301259e0f54213823d13d60a5641d823f978e31320b3c0bf02ce0a5411f8e0e86df2f1c6ba429582ce02fc11f8295002204a419d8657048a4b5c12983cd16e2293c785905a852b08fc13ac3cd0caa37f211fc6cd0dc61fec3e783ab259e08f4122823e843b35842398ddc82cf02fc0b380bf043a091619d8657290108fe967823d007908761d5803d02cf08f436686e30ff61da4a24937f163500f619d82d2802300f40088bc5043a1bfc5dc403d8022059c01e8ab882cf059c11f8244807b08740088167007a02fc14a86e3110631a450a8cdc848b059c01e8011043a091413a8d191a2a10bc2444275843a00440b3803d048a02fc14a936e848b02fc14a86e30ff21ebc3b588010fae33c44b48cdd19ee491c22c902b2182152c3758cfc82cf02fc00886e90ff61c9c10e8914802321940b38011048a002c1a3424580220dbc11fc03d027f196415a401190ca02fc1b7803d052a1b8c40087fb0f9e059c10e83fd00224f845334011852a1b8c3fc87af10021f5c3fd87cf126a223c4488baf176a2edc53094490ba610a48668459048a08fc33f861d04ea1d440088519027e15221fec7a70f9e0cec1fe93e124a22f021fecbb5176e26ac33e8bbc86df08742bd80bf07563f9432c80bf10ca1ba43fd87cf043a059c43f93e128422f02139d0510565081e28886cd06dd07e6972802282cf0ff443290550ff61e9c0b381f9040e196483b842700160f441e790a51331081e0fc83fd10ca1b341038aad2b45081e0fc8167007a0ff443290550ff21ebc3b588010fae1b3405f800d155a178441a959a83f3059c01e83fd0d9a08742bd82b50cb207e434f8aad0426206453741f982ce097419d8f17043a15ec17f90e9007a0ad432c942f20a20afc1fe886520aa200c3e487fb0fbe1e9c3668aad0bb252942eb86630cca137c33e8079120a100c10281f9040e3c746e482731e7924166848cca82cf08742bd8865017e0eac7f2865907fa1b342bd8aad02ce4fba1fec865043a0ff443383fd10ca08743eac00d11690ff63ea803d10ca41543fc87af0ed61b3410e857b017e097419d82b50cb2242c1e88a05120a282c22c90c1028645841fe8e7e92173c5c82a88030f921fec3d3890b12ce32ac94385d8921741543fd87cf178e329c4b08a1919511f5610e857b10ca02fc1d58fe50cb2381c1d587d520aa1fe43b587fb0fbe1b3405f890b1176003448b83c507a62c02485c0bf0d9a0eac3ea9413120e242a3eac57b12ce1f5466d490b801a0f145ff4907a0aa1fec3ef87cf0d9a24069c383cd121123f61e889c891f30f349e448bba892174ca0988b1847a109c41d487f879a2baa18ac315051121ee1e28c0090cf0f441e7899690cb4e4410e80bf0dc61fec3d38865172a49445cb4865843a02fc2bd886502760eac32b8fe490cb08749c880bf0dc61fec2bd87cf10ca317c9f08c7310ce099445d8659056a008c0b94867a7221b8c3fd87cf27c231cc1d586591fc9219610e9391017e1b8c3fc87af1002) (q (ReplayFast.packedGroup 6 0x87c596423f823e24020dfc011037e08fc35586550a3218ca355c011023a1956512823f847e054c0df423f8022047411f45058066050211fc6cd017e1b8c40187c90ff61e3c3b481bf02e60044282823e8c0f0f1c5f545b7a4be2c5a2a6c89722d2529c06345058ff61e9c3b48011021e046c29b92c9084e141495f91f91d99141658b88bd26fe47e4a95423f823e318c589811f078e2fb462688b9021e046c9bf91f9047a181c7c08501084e1cb42d184b90a4a481c32a41bf802206fc11f8a8b017e0474a2292eb024a52ba11fc23f037e0d9600880bf06861b34092954f287108fe41a81bf817e06fc11f4249918a4dfc29992c9047a143c3578c7f0b724a0457b85b7090a45a44718664847f1b3437187fb0f4e1f3c11f8aad18aa10ac29b41bf8022047c36680bf0a9905ce0088173037e14141b282488a3309949cc4511a4560484088853723f24cba124c249017e1b3437287fb079e0f4443394211331092605f954f0d9a1b943fd883d28420922282c431037d0d96008811d037d054e78f865902a5081e13086591bde38f20dfc36502e602fc0df83d10d9a1b943fc9059040d06fe00581be843f1b3405f86e50ff61f7c3e78909001a2ab44c641bf843e05cc05f81bf06ca1b3437287fb0f4e0f447039251136506fe282821f06ca2d2c0df8b3c8a0b087c3668173017e1b943fd83cd0fbe1f3c4848a4489ff047c563888f27790d961e68172843f1c340b980bf0d9a1b943fc9059079a0f44103c5d91366090c96941bf817e1b349b74173840e1aac36680bf0dc61fec3d38431037e05cc92894ae837f1b3410380bf0dc61fec0df801108621e9c10f8c5f048304840888364843f081c35586cd017e004421886e30ff61e9c9288330837f02fc36686e30ff61f3c27f82410d56087c05f86cd09fe1b8c3fd87cf037e090663993e118bd06fe35584ff017e081c00886cd04821b8c3fd87a70faa4c3437188030f921fe482c87fb0f6e504ca10842718c620f40df812118c231b489a85a907b642ac49e84fd23b513fe1038431824a00421a1d54f06f50cc6aa7883c84831b943fd89ed284227aa103c6ab002202fc12083310d9a1b8c3fc87af10021f5c3fd87a706862c5458990a5040e109c6f48b1c86871b341a186e30ff60f542888e0713da194c4304331848202fc36686e306622c6458a89ad10061f243fc90590ff61edc1e581bf15fa2c5ca9f85a31f024b4c5888d7f087a37a49054331817e1b3437188030f921fe482c83d51e4236844f6833113d210f46f492d3247a46d2198c0bf0a023e0485685a32a7e27ba120c0bf0d9a1b8c3fd87b3017e1b342a686e310061f243fd87b70f9e09044d68b19162a21c458d93010796109c0df8afd162e54fc28e85a3269a048c79885c309fa0cc46864241817e1b3437187f90ed60d0c90690590ff61f3c1ea8f211ad627b442685d308524c04967824125a649ec21891350b5213fc28c83e907ce3cc428291048a9b1b8c1b7c7fb0f9e0dbc6b545119c0e46d41ea85110a991ece3d395790ba61ecc1a183d50fe2381c288c51113d9223e1ac82cd10ff552c1e14639805e0ceca63863890cb39949da48618f4e144485290d50fe108fe11f8c648d57002c05f8011023e218436686e50ff61f7c3d387cf023a4c3492885d326024b3c2198c4f11621aaa430c0bf00221b3437287fb0f9e047c3ef8c65047e22ec00688c0906b047400847d58f4e1f546328c7321c231523eac7cf02e208fa3d9cb1324a22c523a8c51d283a2082386c11f00211bfe47e8b948c0b0f3c1e689128bc30f441e688fa8bb30f449d74549a5b627c2296c3cd16751246a5c8b1287fb420c3b643478252311a14ac11729a647e20b3c5bd278e4762008c01102ce2e841a38a6904c23c7c09f8294868f00440b38ba117b629a40088167174214b419d801102ce02fc1a3813b04ba2f8478b86c9175a26f40958bb8868f0044939816780220ff40b38221868e08821fec491027600440b380bf027e0ff437485490ff61f3c1e889c927c2273a2a4c01102ce12441fe813b027e02fc1e88549139d0ff609d813f017e2e7c5ce930907fa214a248c01102ce091e13f90b315cd091653092c914c5059e00881f1048a00440b3813b017e097409f833b0dfa0bfc78b8875048e4f043d9424794b21fe482c87fb0f4e21d41a68fd7038a0efc1ed824725922f344de8ba8848f2ecc5db8bbd2a622ec2122c12b02cd07c60068a5a82cf00440b3817591f2091c5734167802202fc0f8816702ea515a0f8c011017e059c5ce81758ba63ef411e8245052900460ba8011134600440ba81f086c7196443041f1801a29f20bac363027604fc24881f1017e1b3400886e310061f2439a87fb0f9e25fc1e8890d146228dc0ba8a28892307c419d92d7017e1b3400886e310061f243fd87a702ce0d8c12e8f17078a04ac24885d9187a26f460445d99fae4b2405f8d2b25d632fa248c969182a33a467e8fd7040a48b4671436383e200449ec41f18022256c05f86cd0dc61fec0f889f707aa1c9c09d813f192a326c40187c90e6a1f3c646897f02eb17340ba934483e3004405f86cd0dc61fec0f8813b0e4e0d0c3b48245047a0d8a0f8c01102ce325419d80bf0d9a1b8c3fd8c9b03e2097478b8c59282a04ac63441f183e20a52011d2311e21004636680230922) (ReplayFast.packedGroup 6 0x1fec3e787a70bf214dc4f04969a28e34ba4b3c4a3262d258635d86c103e634424a2c5790b7625124afd4d71529256e24c867692b313c433a494f9082493a4a2c9111fc524d625091d280d701ac425449d8b72127492649179bba3bd40b68e90922b2afc69985a51a35244e55f8d3e88231044694491191a638ec69a85a51a392436622890b87922b6a484c46f204d241e8df856e920b2b5c1e48c3e8ed31da43ea4903a34222f2480c5e90d7a478c8c5857f02b11d3e48085728b97003c3a785ca920305f42b448fd88e63cba47dd3a928e248e247cd19325be15aa3b4c7690895238e2a991f68ccf199c01684aa8e9f14f43a746218c4225da464c5cb23221f5242fc8c910be11cc23e8ffa91933fc46f084771fd9220e4418d70917b178c42548bba4721c6490848b588fa11dc7cc48ab8bc622aa458ceab1d3e35b2448c12b0889223e7138d5b1c551f563ea888f08f611f470d488f9c2211fc82148839d5a11f475048618a3e0c9a42fcde308de3792429c081082a0c9a417d243072d127624e80c68cbb20bc6d446139aca19743098d66909b16ec4b78fe8907f020424c91e2907b112c41ac02d026120be7a184771e8d1fc633986750102462a3ead021203612046fa47b3888a10c2355c0cb01a638a21a1c3431ddd198633086aa8f630aa47f247698826172a3a8c02d003604c2396ce1b2356396a386c46512851bfe6ce8d9f08de366a355cdb11b5611bc6d646618cc211f423b8f548cc33d5c7ae465f9b8611bc6e2400f801e20ba32ec47d08e63a9232ace0d1b7a197c711427f84fe1954240847b1ba119566ee847d1f8d164609680708a77374c29d4431968210c442f8dd68a7737747f084771fa51306915834d120614ea198c3311f85115621789af26050b061608aae88634d0c2378dd0868711f4775421986d6013410c43319bb211cc7e74313947a0f5c56f427f9fc2375c23f8fc0849347e499f9306848f14743a884150b3d09061a9936b267d08fe934834924e9088678b9441062653da0adc33b050a195c0ad82fe83e3314c2198c6282e707c40b984550023004408e817303e249ca091d4d3242e044c09191f883e308fc0b9801103e20474aa7826c83e307c4110423f848e0cc41208173002202fc124834304fe0f141e68ae515d608fc8148aee86872b9c5ca83c707aa2dfc4e2823f20522e62124c34304922e5a1a1c00b04fd09269e78b94848f09040b980bf0dd21fec3ef87cf24ae28942e99301259e109c11e883b048d090605f86e90ff61e9c2188331049205cc00883430442090437f443182e6091c1a1c00b04910cc60b980110e1a0494123426d8982214a124c26d02e602fc124833107a2271c4e792eb13910cc65c98b9d25d62e52124c431049109b6008811d049305cc124827f049205cc05f870d24ae0f3457592eb15d109260b98011017e2e4c5ce8ae721664bac08f8b94837f15dc7a44173837e05cc4d18835037e05cc89941bf82e609240df80112a9e278a124c173037e3692103c1a9214106fe008811d037e05cc9ec41bf82e600440df811f18d2232436680bf0dc61fec3e7820718b2002c93c8c950d5e144c64185b9262a45a478b823d0be9081e3668173017e004408f8c69137a002c64a41bf82e631dc0b986cd002202fc371811f110631a20b9c26d02e618cc005824882e700440df82070d9a02fc37287fb0f4e092413681730662002c12087b086631644005883c84db0924008826d0a322b72136c01102e606fc124800b040e02fcaa7833107a20f3413689b51b5e109c6f491b5247e4b4a198d54f0b22381a124c20700220924198863304920d0c85485168687004408f820704922304198c0bf001a4f44ad186cd0ca9092619880bf002205cc0df820704921ec4092883d0d9a2ab41bd43318022553c05f801102e606fc10382490662381c12486cd07a20f3455689b886631b342a48427079a504c70542498d9a0f341248331023a5592198c11f047e047459e902916ad081e19883430c6619740088519040d197619883430c660d0c19895850d9a004410380bf0cab1b943fd87cf2aa24b3a1a1c835040d0cc600881bf040e0cc497281210222251421c91e286630044103811d024a0cc408e90a90685092637282490ff515262ba91b88a23174ca0988b1259d08fe2918af7223a369a103ca25047e00440b981bf0d9a02fc2c8800b0a92381c37187fb0ff24164103826d25a60dbc90d8513222230ac32e952886df2c5c1b2c3d513dd09b629192d304da1ffc2d182290b31081e1038da115f909b633e8f1f236908fe13680bf002205cc0df823f0d9a55e45568e0684db02fc0088173037e08fc2ba851b0a7e109c36694132af108fe366811f047e1b943fd824918fe40a463242498fbe22ea11fc5b9043e4c548b48f17047a1b3437287fb0f9e1da43d387df259e2c6c9c382492ac9087e03f807b0cc20bea103c3c71c2506fe0b986cd037e41543fd87f920b2081c10f8a250fbe1e9c00880bf07a20f3c4ca8633107e0d340928867137a4b24ac2899b0a22148c136909d03621f2c2a5421f802204745128207840e054c10f820706c9087e1038153040e0dbc82a42078022047410f8011023e081a10fc1bf079a00440b9811f20aa1fec3ef87cf0d9a02fc11f821f023e1b344de957127de10ac2808aa8843f)))) (q (q (ReplayFast.packedGroup 6 0xa1a0cac1550329078648a8912832b0074092857682f31b8c3ff87fb24ee25c20aac0dd245600740908a0d005e3504016834d0f961bf405281252a9e159c35b948b084e06540c4806f02f205542b581b50b464c54612856502e6078429b87ab0f4a1f6c82c854b0625159616a895a832b007409080dd2a9e48ac50680a50ace00bc6a086fd005a0d343768155036a16642b2819527ea23cc26541559ee60552376c6fd01ba48ac00e8a0d0242553c05285670d6e522c21386c5005e3504016834d0aaa1bb42cc81b48ddb0374915801d141a00bc37e80a5024a553c09080c10b420a1c3ca867b0dda40dc41644119a6e193c32884108ddb1d7c29b87a520b226ec37786ed179e42dc2d3937717a91d7e67581e119ca169c67f46fd814a0374915801d141a00b4aa7834d024220fc24b8287018206d22b3c34d11ee43fc8d8445f8c9e1944ad48d4720b62f6219bc3cf29d5029600e80dd0a320494aa78121014a48ac506802f069a117ca9186fd066e48e48df86e10ab2159c22e884f0f5a20b4222875f2889213e15d8195067e276c4ba43378dfa037400e8519024a111419b818904e61eb606e801d02f201bc0c4845f2456283401690892a9e0d34090946511f214340da86e1018a49f4143427384e6397a19bc6fd01ba48ac00e8a0d005e0d3422f95230a320494222954f05760cdc19f8287028a17a422285772916127c286800e8dfb0374915801d141a0d3422f8519024a111484482a90dfa46fc37085590ace065455590808f3f1a7c4a146fd888a1a4634f843088bf42249158a0d024a553c99886570aee134c348841b08be50d414380b10a1a216a348c64111ca0a3c55594651d85134e3448691050d09ce42e901b08ea404a0f0cceb141e31ac67f8d69177505a60f081e502d1037631992450d7e546c06e41b7a9760be206ec633003a09740929245069e1aec36083f3024209cc42781b7067650bc3d680dd02e60c6c1708853056603040c481790f3d0376a17825d0676048437e91e3256649141a783f302d620fc3ca82cb286a33b414482b505661a7c0c4818102f207d42dd85411f2a40148018ef91ea63a6474a80dd060601e42698d848f5b2f7c8728c190ca205cc217883f0a6e50d43d6880314b1214e2bb85bb1222402a215c83d085633ca139c63304ba0ceca1790e305fe195c4118272862b0af418a82b8909f263c9b5802521e910ae215842f199120f6216842f196120d62a99546905b219ca57482983fa07ec64748138be220623b7c6bd29ae414a3a4d18b0d1243f20ffc98103fe25722c8d4d719da1fc2260cd4f1a7a2f8c51c8d6919390d464ae83c5129101b68028de708ee3ff200ec21300da02ac9158bcb0fea007442780b9016a084c2e0835129c2376c44688a9114a22ba1a8c82d079620a2036c35100da1304319834d2659130603682130c660d34143899901621644260824d90260932260c119069a0a1c06081b52112098c058809d0b220cdc12a84c10a7a548c15d869f0afa133c47184308c4b1b3c81644c19dfa13022b0c667084901b6036835184ba0d4412e803d0cae1dba1a8c7f521d2041607482fe80db15842bf899704c60d443a48131020a04048d3802d0432099441e82130c4a16ec41a8237015e010c03648358afe04c4016821310a518962bf82630e92099412a88bd0f0e0efc11c86248e930d349cb8dff13291c365c6864d17bd08e623387192472031411c4351932e098c13282550ac220f42bf83510e9220d49cb8183020215fc1098853046e02bc061946500861c32429c3f3103a11a4312c6251ac20cc240ec65728e2178ca1a868928d51d264cb826504c615842bf835104aa20f41098835272e060c45e81010e921e1e390938b15251d263128d61237623e44098145067e1d22312c6250ed2204c1518749852224ca312c2a105520a3ca1289791d32397c5ce864d173d0d4610c80ff0d821aec35f834d272e05941a8841b1c0515864cb826304ca095411e9053064e00b42f489530e921fd415082a9051e03ac0578acf0d4e0584344881d069a06d41de86c30c4a00c437085610aaa522c21386c50426214a126c24d0f0d214e74c8979173a38c45d1481d8d4e1a2401685e91346207420d885312cf3ee47d884751f69214e5c68bdf0c9a38223a4c99704c6095419389530bd200b482982650e920d3436188530afa1b8432b94350d12270420d88e528ca06d2429c34d04c6254c2f4825526ae214ca9184a30ce21a5434d82ba8e93265c12a8263064e00b4829821312ce1d240b2896e92a710dc99b4853805a0d340da85e928ca214c4bb841321010d0e1a18d8691f7254c2d3895490a700b40da94651ee626642b5853d08611d264cb825504c60c9c2f4821311f6268c4298499014a09542f489a308361264016826320a60d9c45e899b01620cfc16c80f30e921a5c3f8499b87e6266c07e899c93474eac338499d8bd2109442f849f0a1920769e393ab1039266e2f4881312ee14f42128431093e126428648fb8bd200b40b080c1015e030c16c895b0cee23ec286885312860d9c569493392f23a644994967805a259a4b7c3f30afa204c07e896e836b06d411b4999a8be456c1df496f8b7625bc8054997a11218ca4cac6bf12b64e5a4c7d36b02a2060a4c6c17d1fc907861a683bf24c607840ca49858dc6) (ReplayFast.packedGroup 6 0x82632b8641007a00441d4834d133251bc20d90850bce2db4297907c839713dc1e783d6807b34040e5928b039600441d486570d1250d42f1946f052651c416b828d0b4215fc35384e71a0248cc14c8319069a2664104875f024e09ec96889030f2a106c488839f190e00f47d042098afe084c208820929d61c0c28b84d28413257428b8a90839700441d486570d1250d42f1946f052651c416b85a10afe1a9c14c831903960824109841124623c446c8847f1dfd072e00883a90cae1a24a1a85e328de0a4ca3882d7051a16842bf86a7053209c416a8d0106320d3491581cb04131d7c13d906b083605120e5c57f0822072c811904b08fe38720e5c4110426433c3fc876b0ff61b1c2bf86a72466072c10483db0dd60efca548fa0841315fc10492f506e908263d383cf048a0ddc359861883971b1c2bf86a7246613f44cc81cb07b61bac1df90ab02020824a3c8a888b430d3491588ab023204b4430857d278e14fa0e5c2130d4e10442bf90cf0d5a1fe43b581cb06eb51941fc85a10539072e27287e91a623e6c47d81cb06ea5554738888f00ae20223d2c2cd04ba0d3444a833305f11e665fe83cb13f509ee1a6922b00220da409381152082462c13d475f869a06a45f289cc8e8b0d3412e82d10e8a0ccc44a427baa1a0b5c13d88948dfb19ec97c46ef99420f14624454b8d6a34e42a58987192e08144a74143842648c40a18e6a8ddb05cc46f4693a3e606d2321c2830f32225231ec63d078a0f2c4fc463d93ca0f445fd43d793f20f5c54846198a6620b22d0c2131fe63be44098f268acf48e48b186708a97325c5ee83e11a95146606280dd27ed050e68e898b02862fa228bc88f1ce20bb4aaa44f7934a0f4454844d3930e10bc4b541ff83fe243a00ec01d14fd106620c8ffe847348e411c802f02c110761329400883310646f084791fd9106623f84711bc50f763868c1917be10bc1ee44118ea24eea1eecb8d21ca2f7c9a2887525190d3e2168bff085e4efa18cc2651f950b7e16f83e507c22faa16fcb8107be2e4a160d47525290a762bf900c814323bc421859a807b2b3c48c80a126c500761e483cf17f5004600e801124560d34095908917a2491408e800d0bd200f433888f7053a1b84008834d003a04ac9158bd1023a2664922800d0bd200f4338825125a2106c2bf856a853b105420d8657184e19042bc828f028909460d485290946167a06ec0c522f5018e9ac92c925f500f6008834d003a0474922800d211209549158bd10d2a134ca91803d09321a6434d84cb01222b0a01ec011003a0d34922800d02564224132811d0afe1a5434584d3088a00f456787f50a1a1f5201ec011211209541a69523003a0474095857f133209949158e81077e3a6482b81c1067e25e40318b9517462e4c75b8b9c8023007418c803d01ba007414e8011248a50bca0d82b48023007400580dd007a0a7400890e507e60944209841905822414208900f0c9a2432160c63d023a3bf47db4251805e0b7c00883f3025641dc8728905083a0944613841709ee10bc485864d1fed09462bb8ff304a23df214ec5e9032a19c492282b50836538a01ec0dd07e6007432b82c1007a0654008834f053a1054209869f099602441ee811d0df50a761a7801d005e00f406e819505be004416086590cae0fcc0958905083a13dc217869f098e106c7f6885f14f6185414e8f5089ef33ec67c867d19fd10767fc8f7f04a310bc128434f805e007401e80dd032a0b7c16086590cae22441a743dd87ba10462088a7a882f4804625441194fa19f4a028ae287bb400480484771bd90d3e00883f30256241441e8ff91ef64f5453d867d14f9065600d802d005e1e540b087f10946065201ec6570079065616c80b1018202840ca42c18cb2195c32490e5171a2f7c0959179183109ce2e886190f7e17d2128ccfb0582305a125c6b90d6e1092001c24b000609420cad05f28e6072206ec01d01ba09cc0ca831317a2104c34c84c6832b00740ca831997a20c4e08e939e832b007406e8273005e107c0958313005e5064a17801121ca00bca0c841d0826006c27b83f3001610ac7f78f7b032a118438b86932326028418c8ff11c9e3e4c25982e7153d0c4ea1a89a3007b097408e803c832b065442942738102106c5e840dd803a037413986950d32132c095811d21d2105a157cbd10bd20a1e6ff895a84e7007408e801d01ba02045e884990022105409590e507e615fc7f98ffd08de11c434a8699200d06562cc859f09f2267a0aacc3919220f745eb40dd803a047406e924504ba0d3ca1794970079037600e819507e603740aa41618bd2268a0aac12b001611140a28d6104e5037609586970cb211144a181550fea0dac05880af0166045436086bb26d2058406e4195a2ca00720bcc8751c6105a628b88c114fa20dc1cd40a5814a22b20aac943055209ca06ec0dd0a1a1a5c075814481bb250c13990e9211a0abc14e82a912f23a647178a5c814b38fc1f28f7917dd007600e812101ba48acaa78a0d014a1bf40aa84132361055637e80a501ba48ac00e8a0d005e422428c81252a9e0d340908155062603047b985a1032a0a1c3ca816905520a3c33d85e9005a0d3491581790d721d220bcc34d0d86190c2878fe3122221d44dd897111a610440bc4313805a0d340da85290b32170c06284f90f2a)) (q (ReplayFast.packedGroup 6 0x16a42d38c2312ca30ba0a1c35105fe2e8c6528bfb068a0f2c1bc89f918f23c5c0478c5b12ca321485b8ba303b2205c3e48f80812300441d4803d00d60cec12e82ff028650bc16592d707e602441e281551296302c5c8905510061f249434155878a0b8c3568fdf1f92433c2d685a71006201439a87c90efe0554047816f040a50fc2e684052232228c4b2889e82df25044b2893e82ab0f441e2821302de211c4228205289a3b8a048c011075200f4035833b04ba0bfc0a180830122326462e8bfd174a0f2c82a89fb0ff61e3c05484890976550c64f40a9886604ac636409180d60cec12e82ff285e0b2c96b803d0d5a3f24048826d172e05547cd409180220ea401e806b06764b5ca1782cb04ba0bfc3568fc9036a433c40187c90ff21dac3fd87710b4e16b42d585a30d8e3f7c0a182bf05c6196c1f9835f012206ec04780a9068a08d41d98377027a0c3c0cd873b0e7e1d2c37c8775065a1a1478d860f1ab23e5c1588dc081532fbc4b28bf08123084c1bd80a907960d144f783b3032e208404840a993ae226c44c81fd1dc602a42e641b582de254447d8155811e25920a1c2e307e6026c109816f04da41543fc880320b21f240a183c507a2081442389e7108a3b8c2e485cd14da3f7a0a1c7990d5a3f7c0ec85a30cf639b45d540a382aa37e4a76406b807a00740a1803d0146207411c865100d5050e01e8a7880d704ac03540a3807a18ca048c57f088a0d3c7f9406d90520b6c1028a2a80d700f400883f307520f742bf829d05621a7c036403d807a01ac09f8011007a01ac3a28173245602447eb825d06763c5c1a682ff038a0efc1ed80a3046e030c25483a90256071ca1782bf13320ad42bf84451aa243a4a3286490286189422a8cf882872624668860d1161028e6a48cc91a8a352ca418d2c812301ac12e833b05fe011c041874502e600443d2803d07520d34915809102320c9c0a1809f0b2e208c15a80af0c9206d419b86ed014647cc2d18ea9098208246a18cd50a02467a104d1df0cfa287c40840a3842605cc24284150145050e03587a504ba48ac0488327086e00441d482130e8a05cc19d82ff007a0ad4874869f098e476c24290990147035c918897f05b6235c1ff90fa812301ac12e833b05fe011c3d28745007a0d34915801107521d44aa681310bda0efc85a86e10afe1e1a035d22b01460d8c051800d014604ac035803d250a514c217853725261eac2e887d30c9a17ca035c011014600f43af83a90afe01ac33d809110ea1b9c3fd87a700c61f3c22f92f70f861ea48f4953520b63132048c34d0d1a22543368011075215fc01e899924561a6426384cb0726458c04886e119da3dcc2b5406b81461d7c01e801107520d344cc922b024e045413d918b0ce201ac37088f6814700f400883a90146082420e814284130d348eb80c30a3213cc27c802b0d264e920a1c1cb02860b5401e88750dce1fec3e78208828700441d481430426028c33d803d1032117c1a6868d112a19ac33682d724560464430812d064e1d2434a8f110a7a25dca4542d5807a028c1a6868d112a19b4828869b0d2a1a6416a84c7047a109c0bc958485ab0adc89184ca82870b5400883a901460d3434688950cda00f4828836908220cfc0a181ca867f0cfc15b869d1362132219fd1231b06132216ac011075215fc05182b10d2e1d4420887e71285050e43a9585134220b4a22864b1379028e16a803d069a48ac008833f014609948f6889307ad028e0a180a287af548c28c82452b49050e0088143067f360c473414380220da400882d5007a0ea49158143023204b43f8918b20a20b5c33882b7064e106c24f833f0f2a14342e5414380220b5401e834d075210443a8857f028625ea16ac011075200f432c82b105aa028a19bd23923e6513c941926086334d0412290ca85ab19241a6922b05aa1b8419b8319023204b41bad18b16f10c663708f8d0afa0c6219bc34d0c920b543708f8d0afa48ac43f82d706320464096886127290c66208879e85ab084c1a6922b02860464096851b0fe2462c36182d70ce21b14193841b278e126425181b528ca0b5406b833705b7257441489f885ab1b943fd87cf2b0a08264d095352889035e3b280d708fa3c120a1c9990ea215fca798671247215ac7b98645046d01ae96892390ad500f600883a9069a266491583ad06be00f40b9806b0376050c171825d067637bc3d28fd702560bfc9b081c7038a212c2bc85bb12223c3c7d48eaf1daa49bc39b840307b1050e035803d001901ae32b834d245600441d4806b0286097419d82ff21d2011c15b8637101618c48fd9218828700f4051c173039501ae01e81730cae00441d4834d133248ac104825d067650bc78f87a505fe1a9c16490e9008e4c4c0518597056e34c47b9859d00d615f44888143208e3cd480f85f10a95091606082db29b908261a6803d0c86004412282d506d200441d4857d0412195c320803d02e60d349158119025a0c648f9923b1ee613d48b6906c863315f41098999036a16ec48880af1ece40f48248f0f1e6a3abc038830f00f2137c3f78e1885ab195c1a6803d0c8648ac89088ff1af1091600883a90cae0d3401e86430c8226642bf8245069a4e943a8851908c9091632b834d24561b6c34791211af245bc35e85e71ee64adc8b685c10362333c0c18041056d) (q (ReplayFast.packedGroup 6 0x60c991800d063248dc1ed801f00d602948f9406b807e00f4029809100c61b7c91b83db21120d2c84e81012456098c12a8183237e350400f954d014a1d3a031c03f007a0d2c029809121120954122909d020248ac131818300c6003418c849710860b042cc4063812200f402986d5007e422411e801f00c604acac286e30ff61f3c2fc944924a6209a031c03f00a60034048803d00a600fc844823d003e1b54035958480a700fc01e834b0122018c088812100a6009c0a14053824a04ac36f834b025a04640298d6114aa01bc21b9323099901be0c18ccf04fa01bc4ee4053823204b409586df069604c421b84cf28c60274029829127da0e62098c34b116d048601e81110dbe018c1a580910c66047408a836b024e4e7c45b82551a8215fc54a91bf120e048434f933b02be35844c18b5482434c8c0bb4111aaf600fc01e809106960dac11e801f14f21b5437187fb0f4e1f3c9679253147e0f14621406f8d460aca031d57b00c501ae37187fb0f4e1f3ca2492531a3233347228cf680c7055411e803f02d218ca01fc15504aa00fc031806f025601aa037c063245605541318255007a0d2c0a3803f00c602440378155007a007c2bc8fe524560d2c14882a904120fbc6f8816117a2028e34a879480c700fc037815504c6095401e834b0122018c4af814f0bd223b40518119064e1fc403d80810d32132a051c0a304c60954090813080c700fc037815504c6095401e809100c6046409f81b480c700fc037815504c600f400f834b012215ec05195192a9a08647f2821306da0a44154839703fa4fb404e403f80de05541318255007a007c1a5836d012204440a7803f02561dbc990806324560c9c08c821302de15f410483ef0f620652104c82f077d06566f890cb03f9018eabd803f812200f40aa8111029e01bc00f857b1fca00fc048803d02aa04440a7806f0552065201fc091007a0554088814f007e1b5411e801f027a018a0cac57b069608640b0c2130499053e131825506961b7c4af839d073217a40ae8bcb199d00fe0aa8255022201bc32d803d003e0244104857b02c20aec561803f0162053a0b0c06f012200f40aa825504c605842bd8239055218cc08a813f199e065434b894284130a8c873414f85b20822088c06f02aa098c12a803d003e0d2c0488291051e0444095876f029e48ac1938119042617a498386c3072a245c426816f82de00c42518d0d0d16170a0a7d57b0221051e480895e82230554131803d06960954088895f00de02440908147273e462a090c34b12be0094480411182aa0a44037803d003e0244873406f824a088c01e81210daa04740b5815504c608f432d801f012204449158a0d107e17a43ca85650d1608940a78d31018e01bc94c8577130a109c4a14225880e12bc148828f253215dc81f903109b6122c3c987090e5a29543b4411184c609541128111107e06d44d18bcb1ee908d66768672844b098c12a8291022220fc0da89a3179626344984223807a04840928222824304440904223807a047436a801f0dc61fecac2882d282a5112104cf691cb63e147d580cf04460b9c3ac4161a2fe11347c7816083fb16ec38f41b5a3160a1c0c1412182420d2c6708bd3179609f48c58a948337060c251941682df1fc403f918b0a8e060a0aad4630079050e01485ed260d04fe05a8bcb29ae058c498413da45609445e840fda58e0dd2031c6e30ff61e9c03187cf0bea494c35787a70a661f0a054c5d10c3502962d185391375028e18982ae81230e8c01e406ba45604b44a98326807b00f40358265280205cc00e806b227604fa035c03d00d605cc87286ef003a097419d942f05fe0afc18d8091078a0f445c78c3f18962794369809b011e3e8c33d84170cae5522048c06b007a00440b9801d285e0c6c15f833b25ae1bbc1d4835121ca325c5d18ca517f6323c369834507963e8c1bc89f90cf619f463c8def193a195c36d8115249501ae008803d075201ac12e833b285e4b5c16582ff0122439407e8bdf014604f440187c901520ffc1e283d10b92275478b808f014a4a1c60540a587c248b42d480a5170d02a601e806b04ba0cec17f809121ca2f7c09e87fb0f1e020c0a18bfd0796275478b8c5d0152122425d95431719050e00883a9007a01ac12e833b25ae0bfca17809121ca2f7c05182cb06be050c1f2826d1e2e023c16f87c7014616a47cd80a592ca02920a1d0e5014603f45ef813d10061f240b782e316fe226c44c814307ce0fa40dd8f170dea0f6416f8723040605520b7d20f0b560dca0aac5cd0b92140c78c414396fe0fa41f38899113643943638bdf014603f409e88030f92084c4ea81fd1af6437c2e6922d014a168c3758fd917e23b9c29186890cda1f0438691f305be26f460c413d8ca21ba2048c03d012204f461b83c5191d04f6048806b0676097417f8083285e0afc16592d7002200f41d4813d078a0f446188c3913be433c78b87fb180a1e3c0a184890976550c6194143886604ac608413d85fe020c6448c9117e62e6c46188bf12aa1d345c48f17011e31c4629896518fa0d1436386ad1fbe433c11a87fb0ff204f43b8878f0ed60ecc1bb85850b0e0c3c96c8225097617442ea8277086a1bda048c06b0676097417f942f05964b5c008803d075202441a88143078a0f441028b8f18962794369808f249e) (ReplayFast.packedGroup 6 0x4cfa1e5c6dd079511561a9833b272647ac90982d1011e0fbc22a823488bf0f141e38b2088ab17a40d2918b298e0254693432386ae0c8a226c15f03ce2994910444391ee12aa1f2c35507c910be2178b24887714742a1443585aa55ca1e8c35701fe0f42184c309161a0f544f2441d86a647aa19fc6dd050a0cfa208c6cf08b216a485e44078bd253ca202ccd5086633fa1ffcf291e5611dc37f41b7a57606da0d5c55f03550fa6189818287cb094c43941ed8f821fa495091a7044e07b400043d1850a4f6a1e5d3db01fe51621d9c35521b90ea636387a0873b0d4c11f433f8cae407218ac6a5099508ee0b386990f29076e27c86a683470b3c1e54179a21a05e2010c2cd0041061e4b28319292905e61fb81db01864dca0a7c42f085a31320a0c2f906360aca08dc33b2725028e04580a301360b8c0b981bb0bde004419d8def043e3c5c9769393047a0b2c1f9811b0a12142c69886510dd21fec34f8141075601c46ee8f911c9a3ee4182814e82831e9c0dd820d0392047c0d186b1073a0f140a0414f80662d9208dc0a3011605cc19d8f17047a4bb42de91d9084e19b4353865702f1028e328808b0476232c00880a30a1605cc0a783ab0d3e3f942bf86a50d322b0c094879506ca0c8408d414f81461a64045817311961e541d985eb07a1028e04581730146061ca088011029e3db408d8a42830f10dc24c84c6829f05cc04580a3282208ec46586950751046e465918904722252051c6510022028c1d5857f1fca05cc2f786950f2a4eec26790e9014615fc00883ab2101028e328831501463f940c380a3062a022c2f7811b0ed1028e0b9808b0bde046c051814e862b062419f8173011617bc08d814f08961e5424c868903160c520a7c011017a053a19fc08b067e01f403d8ff4867f022c08d8173002217bc0a780a38146112a0a7c08b023605cc26390db0932290c0878365231246f416b814f067e225218ac01107ca0ae418a90510bd619da1f3d51700390f96137822b22cd0f7624c818287b33f3461643d7822e531a1d4c7950472293c01587f087470ea435e83a287a3043c08d81828767046c08783b2879751b4018414182d60f2c7f28ef51f7239340c481d1028200cc6ee43cb82d6061c0c58f11201a396c70d81d10a090ece3ca867305ae060a1d4c49b15ed0e8e24d87e9293a06a42ce8fe6873b2c049648b0286ef08f41ed86a90be90d961bb948c8117004404542c19c6e185472b408b9c4205cc0458d0127a1022e045864b2369093e24a867481174f441ce808b079a4f441ce824f01163884790817303b20f6c96985390b4e0d920ecc2d105b623848f583c10d360b02045cafb0dca1fe482c8e2125a605cc1d1808b02e62c5c0ec8ae6874705cc0458b18873b093c0b993d106ea38821cac49b02a2148c98a91850f8207b41ca84cb01263094676951e872b1a64a8f8d3086f71744866437985a222521bbc2d712750dd60a8808c86d734c48d7427ba22209ec977408d8936540488b86bd0119093e0088d75049e0f34127817301170f44045424f86d60f54127864b017e0dac58e837527a5093e1a2823d085a093ca83436b93f619441b543759a0238821b5c345047a44e41b4c7fb0f9e0d8e21685f8868b00441a282091c1e00441049579068b0d140088d74868b00441a24195832a521a1a7c5b10b110d169e88e21068a014c1a74351850a17b21a7cda5003e4b4c3639466868b00440b993d100a6388219fc0c1063a08d2196c65126950c66014849c8627009c31c41ad802e06b2134c02d225907e613481f8861f150436c42db8bd2256a16ac51f215d0b1600894f083bf0c440ef41ad816a06b2018c8ef00610b0e2d1919c858301f45ad42b5966a54d45bb41d983b244441ed867b11c10abea9a8f810a0210b45e385a70b5212e42478482854710cc2fc429da58e147491d8a5313210a460088a248413002c1044287878a2c4213dc67b1d950656023819484bb15d412e427780224b4a136c0111c0d0826104815303950996062870082b3146c21d815904c7110c21d824884bb146c9049335289e10ec29f42559096060c36084610ae5093628d947b159605640974245802205d211dc011148508e616b8a4e83270f540c94225a80205ca111c2d105850876059809e841353fc0e58209043352f40258d268413004471041fd8db647320e5c01127a106d68eb91690d4d06560db88eb01620b820bbce47077d05be32491ed017d05a6047935c82c343fc0984147828e1b0a0aac027005217b20a7c0bd2315051e11d9052828743dc89582c4827f48e438c8674827b13bc23686748277316c6508487190904c611791c0824b121c97941219dba39cc0b68da28123012ca43406b9b8e22d432f403d9a621a9a00ecfd31f8e0874704401180d6024400e908904c609541a6924524562f44008803d152a17a4006403d812200741a6924500d60034048806b003a04ac01e811d027a2512037d36d20c2072200ec09100222efc00e406b80de02441a6924500d504461478396814b10cc3da406f807a18f2035c03d0395007601e801c807f19cc33a85e9094900f601f8bbf0079018e0c18d4101fe15b2029d4bd008e349a01fc03f159a00f201fc091007e195c09d80110dba0a1480e403f80c600f436f809100a642241a5803f213a0404915826304aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3af2044c2710bfe12bc13782e30111138e6d484e31e8611e42a8c6971e99138e7a491950aa63d04067847f1e9912d67a481d303a2073c7a58f3f1cea155c9c6432b81d603bc7a4950b015e05ac6f8855b01fe0b9e974853d0022335a043c0eb0656021c974410782d6542c2ab9150810f3d241738f4b06563d040788f3b060e03ac6d4805501ca38cc01980ef1dbe154c08390851e8a137c25a87f71d7a021c8d542e79e920cac0788f3b060e03ac6d480e51c6600cc03980ef1dbe032427281d325d243bc083c0eb01de02cc057816b2332542a043c7070e261c141958f4101e23cec18380eb1b5201540728e33006601cc0778edf0192138c4a6871d1e7e073c73a8107010e12d47a285951eee06e40dd89b707723ce2043c089010e0b9c0dd92a71e71138e26f8f450b2a3e221b3d0b51ca90cae7a485791e86138c0788f3b060e03ac6d480e51c6600cc03980ef019202bc195836721de05ac6f8950a86cf03bc76f81d3039a073c7a58ebd1cea05f4a03432b81de3b7c19581d3039e3d2c2ab8e74865715e47a184e301e23cec18380eb1b5201540728e33006601cc0778edf019202bc055914d0e3a1c4c3ae90ef02d6542c2b5832b0aa215740ae8f150a7a08bc935836719ad15e60788f3b060e03ac6d480e51c6600cc03980ef1dbe03243f58f49232a156c7a5950b09ca074c877456d9b523d1c32e847d0b7e3d022b5d1032a15102e0d482d1081514ae0088b3c8a33007c29c41a7834e14ac8d3445987460032220c00b0b7a476420a93ba83470bfc17c80950345102e70a88da86f34d7c1bc44018a3a12aa1f5c2c905f5066e0d8819a86f300445ba42e986f247ac19289fc856b034c3a04293a1ca028c5ef42718bfe1112101c6d70d9e2fa20fdc34d112906be1e680110e4d05be20584b524e2512c043413989d655f2090c53d19ad02a658e8929040a2d8a002c28d002204845bb86c902721b943fd87cf02de2dc400283a701460ad2002c01102422ddc138816f16e21b2414681390dca20043eb80a916460a4c14c829b075624bc1c2838b000a19ec36481390dca200c3e48b6923ea1a9a0b7c01102422ddc364828d02721b9440087d711120a6c13891ed041210f439381730c12258c2eb83a70716110430e845108b22d4c2bf881a827305bc7f5412180220a4c1468121003e414432782f920c90486363801105260a64146829b04e21b9440088030fae1f2409c83a7070a0e04140838b02424e7439391ed03f621bc48f8b1b10d621c4054867b0d061a0435384fd16324c7c58b81af15fa0f242e6941f03ee074c10186eb21e614620d7c3bf05d206bc698834483f7004436386e510021f5c9ce872703f61d1c20e860483f7004436386e510021f5c9ce872710061f2400283c503f602a433d83eb0d4e13f42e68b0487d719ec36386e510061f2420e80110d4e13f46fb41fb878a47b4583841d217d04860088b1d1252558c00280110d8e1b9440187c916c648b45ac82e9236900160fb8401040a07ec09083eb000a37aa09cc6c70dca1fe43b5827120a215ac57a8b1d149a429c5848341027115ae0b991ed20a21b1c37287f90ed64164138856b16362bcc9bb8a4d214e19ec58383410ce617aca91456b82e609c436386e510021f5c82880a90cf619cc17c86bf0bd6548c521456580324eb22a5d039121241122a3d07f00f645da2a1c12920a514de05f83f484471104a7f88328433177446a82d129fe088c95082188a670f6c20e4523817e3a1a273d49b253912661bf83aa884b0b7c59a43e78d6e1afc55d8930873b0c0c13c432b81b20bb43aa81fb06550a0e3a9827882cb156c0b242318ca2024611881730dba0a0a028c05101210b16a6c839c850708c40b98657058a0f9c1418425025249d41429552884b195c11888d102e50a0e1188173050a195c14182c50c7e195c1188173050a0b147b585ef22361a6c9f243e7802217bc96a88971196290a162c0110d7e2c2c2f792d5112e2b1c52142838bde08c40b9828329362c2a141c657050a0a0c31f843f086e234408f9275002202ac97092d500e21a7415b42838cae23440948657050a3dac05e9275083610dc21284611e0108c619f85e329ae1a24a1a94710bde195ca3782310a46207419d8def0d4e3f5482984e7050612641eb8f1685070a0c00894650a1a153408f8169051a3bf408082c507cd148e00886570146047ca1a947107563f9477e857d1a0a4ccc2a992808a2f148c4208d1688e3145c238847f1b1909be115801104dd14be90986bf2a0114962ee953b05a23d9416d893b23120c941bc43b78d4a0bfa13dc7fb0ff21edc82c827a819f189c94c4077819e01da086c3b70219148e42089688a333b8c73e816d1b81145e77d84791b151416a4283be88030fac200816d1b95140e05891a889ef17a4ab9443d841210f43044309868a0c22270cf4309c23d2a269c01f07e913368ff914505f5132614582fa882331ac6478c9d18f2104465244c18a4a522c2b984f10b8105e626082611e3e05e4a43809923f249740c144c187ca17744df8f651ae50c8e36f832288bf117c9c78b0c897713bca068ac5098d12ae24d9316853b34c42654159a4760a740ac44a98246082224ec2d52a6643b4a50448f8bba1fa20bcc017005a0574293817929cd11b6300860300a22a5221cc4390882) (ReplayFast.packedGroup 6 0xa074c7270a6e19f40ad892881cf24c400283a081c716c463f40cf819e318a06dc3df09a5033e008852c81570de487280aa81971b2410140aba8623ee2053c3b91b6502763f6894d0eb9019600b835b2426027202dc011025d01160268344804f01147a493471b52009c7a0805b08fa3d1a02dc0271e823d246b780651b51009e7a480870aee02ac04380451e92016c01384450016033a02dc1890df5009e7a48541004e3d0c0438da901b63d1c8ae8e7500b641ec76f405b9b52016c2628e33097e3d1423c84db081a032c05384af01c6116c8d581cf0e0a115c39487810fc6052c24580f901f61b5c2eb867f0e85038e6d480cb0066016c38740db804e11dc7a140ab9e9203fc73a81011d7a016c05585410f161cac3898087214612bc0138f430afe41ec0c48edf1b52034c23b8f47098a471471940ab810e06fa013c04f010e44042098447095e02ac75e8027019e00ac07a810301fe39d406d85db229606fa06dc1d50826016c91c846908ce513c8b188bb1e8a150406284d11e961e2c2c3872b0e721e440cf848d075a0b8497340cf802204da013c087009e104c88080cf004e0094424875b0ca63d32067c087009e44042098045019e043c3fa8da901b6443c2fe8f4d216a423c27484811e8d036e022810f0fea021c027910101b617ec15c40db809e440420990b50c0618a423485591e91033e043804f2202104c12d818323f204d47a48087037602ac75e805b008a46549a3817d030a3d2c6d48e751dbe034c07b80cf045a25dc2bb40cf8e16034c02d91551e2902ae043804f220201f408091f90826111c05581c510ca5342055c04f2202004433440879e9214f47a080ab1e8e01149a3808681573d246b7853d1b523d04032c47f0d3e3d3202dc05b1e8e0194459405b82d602ac7a0805b016a030c7a4804f0a7a033c20987d92776423c233854f0bb63bcc85a8120819f033c27e865c819f02ac7a0816b008a1bea02dc0cf00b63b7c0b59510819f02ac7a084fd02d6011456186fb0cba0acc887853d1e9102ae032808788fa36a202dc05b1b5201960b580450fe9016e0fb816b00ca542c7a480ff00b6021c2ad816502c60f2c061846a81130044099408780ca07dc7a4950b01fe05ac173407780fa4c640e2862d0abe4c54475405b80ca07dc7a481071e96542c069816b00b638cc03b834b01fe04847a0803300ca4ba423e855b210a3d1c83492431e8a2b2c75e81bb02dd01de03281f71e92542c07f816b02ca0b9a02dc06503ee3d24083950b01fe034c02a816b00b601dc0b280450cba4ba42628b3e80ef07a475e81ef1e7e0304023807b1e96074c07f836d06a60d541a5933f02be04bc09a81bb014214f403b8f3906160ec40438c1b0b0e3d1420d92e8810f0ec403a85af076201d40ce81d70e7a16ca03bcdcd05b1016e02386bf0d76542c07f816b0ad604241a5855b026a14f497440459e9201dc7a380b30156016c0438f4d090211ec6d48f4101d2037c073804508261f648ca8f3b1c663b7c23385410ab6153c7a585c503a639d402b80cf060a0c1c1808f3f1e9e3ce431791c3076a49d404440cf80ee3d1c26b807301920df42da84af096616042b88f4481130c148758f3e810f016c03b8f470166021ca7e80cf0c4e3d042ad85530ada48e473a8f4b01d2037c0738f451aaa029c02b8f3b1c663b7c04487110f02036c08583010cb643c479c408780b601dc7a380b301563d3c26c80871e9605fc7a085bf08261f64a58860b0c4218a42ad8e7500ae07740788da9031e3cec07180ed1c663b7ca8580730b8a14f402790b50c8e06f409b8f3f03760c4415a41bd815e02c40559189267e0fc20c7c0571e963d3c06480af016202ac0c78e33009603848c4933f1dbe0fc479f88cd03bd063e03b8f471e9e0c1c7a581dd00ae13640648073264a077c3ba8f3f0d0a196c44e886d1e7103c603b8f4709b2032407480df1e7638cc1838073224a03c20bfc0871e9601dc7a384d9019211f46d480e901be039c79d8e331dbe12dc04485c50ee5021e03b8f4709b2016c06480b3015e46542c985531e823d14232847d00f212c4016801b1b52063c07480df264e3b7c79d8e331cea02241838057039e449202dc0771e8e032432e8f4301d2037c073805b09aa11bc23a8f3b1c663b7c7a08f4d00e603c43888713010e3d3c183914d01b607340e78f4b1d7a39d40bf9406810f03a479d805b00ee3d1c26a80e71dbe037c719807301e21c444a68f3f0f021d5c02281bd06563d2c0438f451baa160443b408781d23cec0738edf01be38cc039894d1e7e10541388f3904de021a195c0e91e76037c719804500ee3d1c0738edf01e21c443ab81bd0e361e8c26a80c90b8a141a138c66d113a108430f871684df00e43ab807300ee3d1c059830124ca1fdc06d865b1d7a3d2c2ca84ac837b01dc7a380b3095e12cc7a284151cc6129c2248f390cb617fc9328f1481e3011404484af09663d1420a91568113185c043c2a91e2901de07280eb1c6636a419591ab010e3d3c0758da901de3b7c0728e3301e23cec06480ab0e0a1c1c3848713096a3d24271807701123d0423f8550811314f483984130fd653f402786350c5e23c42a7836680ef36a402a803300e63d0c97484e108f214f4027894d00ee3d3479f8f3901123c5430b8755095e06ec0de90a3254e)) (q (ReplayFast.packedGroup 6 0x4498385eb0bd200f4002805d260e17a445591d500c604fa002c01111564c1c08b815d0dbe487c1f383a105360012031c6df00224c1c2f585e9007a018c16588ab23aa119c061815d0dbe0fdc1f3871505fd018e08b8025002e4c1c2f488ab00c6475423380d10439018e08b86df00224c1c2f585e9007a19bc40f8f8905e2045c01293070cde0b2c03f88ab0022146c475853f098e04e434f800480bb07cc2f485eb07ee47fc26693ed228a02dc06280472632218c0c194ab022e20c201ec51b158e484c16893bd020203dc72a82fc800b1b7c28d8575006a057456586bf0e2a0be43359425000a475201ad2d7159639542b1812e800b15d435f86a71ac213f436f841d0a7a084c2d185570742487c002801f006611c2002c21302de00cc91880050d8e0f1c855818e806701b40ff40258066009429e8088804b01740ae86df1fba09a4012829f0069009602e802502ba0d5c36f8714804b01740ae86df1fba09a4008852706ae00949898035054e470c35340258dbe00b401280170056018c0f9815d1fba13d4134805d00660d5c099803d02b2218a01ec6570a4e00940158a9b25720bec8e1831d007901760198011026614f412683d100ba0aac874897c80bb0d5c0088133049a057436f8fdd0a4e00b401280170056018c27a8285074207cc84582b722d24f4201ac52706ae53e419140338056009401693bd214645f402e803502d604040ae836d276a0e9c1348e6f1d7606140c491dd1db236642fd80d321f23c940198e2d09024c4c791405d802e00940158270806b0e9c11e803506ae057490f8323005a005c886802b004a1b7c7ee806309ea0b7402e81f3218e031c07682bc806b0d5c0ae921f047a00ac012802d277a05ac08080f506da1504a6a81850312428c25791dd0bf6466c01a8d631b0e35dc0a4872b0e264aa40bc8d52806b12bc080815d01ea0db42a0803504ea1aac03487050e0e1ca438981491cd239849548e2484eb08f48ee85fb06ae057490f80250056466c080817993620bc41e1817884e310e42fe8a9484df508c17d402180420032135c6b5061e347211ac541107216a411a425b8f3e051212cc2931f6d09566be8ed308ee3b3a11cc2a7053e1a9a11ac5a5144503fe0d480fe83bb1c9c05f92ce82db4e0c5b74057819a409c01d854100ae35847118473209640e42ad8eb302da01a438287290e5e0db41164057a04e00ec822854b096e11f48258e230556156c2a982a51f5a3acc82682991e6e015c0ee84d71ee20bb4403422d80220eaa101c5a9287503eea5f80fa81e303c455b41f78d964e6a0f7c1e5089907ae2f1840683d3535c11a41e7a9a612720efd4d3227d075e1d383b283ab00ac18941ad805606b2086c1eb0219074e36d8254839b01fc11c41bf8a9e20d20dec6591126098475391a30676521ca0c86f282e3039459f911481b71774a5f95011f1e1494a6040618abe107201fd443007e2d8c06d8d0100c1036e58c872716ce02fc06d80cf02e206f206dcb1901b606f65b0800b0bb1036e5b3803f16c62c6411885d8807f00fc0308b67288602fc32582d123462d8201fc60b16322da45b392ab0ff2416406d8af126ee23d433d85a3037a510c0b982d12a7623848f78b6101ba1af404580a3240e00fa06dc60b16ce4aac3fd87df16d22c6406d8727037e134c33d81bd288621e41a982d12a7647bc9098b610d7a1adc29a823d05fa17640d280952729036e2eb867d0cc6036c1fa82bf24b2063a0dfd44307b6107413a41bd878a063a0cfc33507d50676027804729260bfa07dc0fb0431063e5f98011079a2c120bfd2bb05f905f61608e5c82ef007c22f4037806600dc729416f9e123c0c2398d9282c72d745a881631665059690b820881e3041c1fe40e9879a0044001c003124e002c0b24003800603a449780f10e8d000e4978003125903c6496891f01e205bc4908d01125249fc496416f9056028c04685191246169c49241658bc2247a0b1d2cb0e4d05462af81728297004456e4137a8c2180a090d0e51f6d044e1a98176821f1c9c33e8b7c820f0044083845927a1042e9219407239d042616a8b30820f0044089810b02a204242ce8107021e0dd404d8093184a42540b9933c821f0cec0a8810b02120264087809b020e044c17c934d002206c4a6384372185044e08581510212026408781b10136167416682c9030634c48ed84370022377a087c59f0d82528c421410b8676042c24b8081298e0bfc17c8099059a060a085c10b0936041c210849709261654040802b002e0d6c4a38f73078649b48b482c90126142c17f92150e42043ca8194770dbe057407985fd02620a9414793e2821f0d6c7b980170056251c390821320c6044ca3b86df0bfa0e4a085c107092e124c2ca8081238e079c8b48f1725da427c02682c9030634c408b8440820f23bc08387e511de1664294810901320fa2084c59d09960c541f58d30820f0234081c0110ed903fe9d983c281f71774a80825904d65304251818281f3144c13d40f7808e04040e2812e81e30f6c1f083df1236107448e40e98c0a247a001c91f0c0a02fc89c87f920b21fec3ef87cf02e61c9c3a3835300064b3c4938f1f244a24a2001c23d05c61d1c0b98353017e44e440087d70ff61f7c1b68727123e03a41ed83e3077a0afc0ad89290cfa4e74a0582790e62) (q (ReplayFast.packedGroup 6 0xc095812900f64dea044c7d105fd01ee03180f701120f0c1df82f1221101be0af815d00ba001400186df0a3601bc29f81290aae02c403d8b7913a64d3c2cc882127864c640bf40b18b7a1a8c78b407b80de04a4031851b0a7e155c2ad80b1055a057403781290a3614fc2ad855700c602c4897838b05fe08441b682e30d3e01ec1ff86ff08fa23f2058c15f000a000c36f84430d3e1a5419d84fb05f205047c1854c80df000c03780b1025a40d41a2933c8163057402d406f82ba001436f851b2476155c9f4859911ee01bc097893d070e46ca037c6df000a146c2cc88f710422de402e80030032011c2f682fd05fe029c1568db480bb001498385df00ba098444b806f02ba09241318609008e0ab417f406f800a4c1c504826100ba0b1c7024069801604bc026819c80bb3494002851b2a264c1c2ef8261112e0924134832304ba018c02e82970a7a182202ec2610cb20af2028c025025d00de00c81b6800b1afc01b8ecd000900f66508ca502764fc2002c0370a3602f401e8037000a0d5c1aa835306961afc00186df00a2222c09490150306035406b80ed016203041408071057644841c1837f00ba4bfc2a980690a0601ba02ec6df20be13048e3845102ee0172076c00500a204a41aa83571116060c06a80d706a6000ca118e9b000a0144094835506ae222c0c180d501ae0d4c001942325da00dc01e86bf0dbe01c418c80f328fa0aec1c780ec81e7014406a8003000a00dc01e812911160d541ab81830632035c1a9942325da1afc36f838307024484076cf6f0186117426040d786a60a7c14582f506660ce40e48319021a06e41cb40d580a204a401e83530006022619d80630cf101461a5835706aa0d4c001812f2136022418440078676001a01ec0d5007a014206ac0370a9102f62ba853e807b0d2c1a9803c80a3000c1a5835306aa0d5c01b8051017a114432480050d7e146c09787971116156c2a981d30676017205ec0bd011206cc0c1812f08361fca02ec45f0dd21fec40088030f9e1e3c3eb87c92aca4874363805d1f9a450433e902a80bb1e3401f8727055e26ac33e8b2e80a301a402882ad05620a9c02e407b81ae217c0358661104a42448a9405d87061b7c28d837f070201a401b800506a6000c17c94f70a060172034d335006e00141ab835506a60d2c35f80030a3602f40448183025e522c8e3849700d1014699a803706ae0d541a9834b0d7e000c36f851b06760144874814121d2087ca63948b0862140c0b840518676521c17d82a929ee140c2184037806e0d541ab805100f6060c209933521d210dc131834b00061b7c28d80f72a2e091c2b4856f02f641bc91140c786f2105c1e3810e80a3000c1a98355290e09841aa800306a6521c1a583570a7a014436f851b043e531c19d841305f615bc94b94f707060aa4281922280a3146c08494d311b2521a01bc35506a6000c028400580060d4c1aa8005006e022604c804d290d00de002835306960222002c00509ce4cfa002c355005254bc00283530006084c01b81c7018e03040af81e5284613241cb40c7842e5444058826e806f0d54014952f04260d4c00186df0a3600da002c35706aa0d4c00186df0a36139c0c1952f000a084c01bd4870442421a002c00500520d5c36f8037086e098c29e817a806f0d4c1aa80292a5e084c0e380030fe60a9c14f8007a52e0bea002c355005254bc152837f07020e0c1ab86df0a364f1c20d857312e601ba001c011000a1afc1aa8357018e03540018081278e060c20d849f000e03b4846839f006e10c2076c007018e00141aa835700060044040818308364cd4097851b094601a435f81c905e6023c33980ed0dbe0e342a3857281db001435f80070a36000c063835506ae02040c1841b094601a40089335025e0724179808f01da057c2c840ed800a1afc003851b0006031c1aa83570102060c20d84a300d2004499a812f039203549e3849f011e143487480ed070210c2076d0e900df0e5c01bc2a7001d001e28d80c7000a0d5c008835500064f1c040818308364cd409784a300d2127c35f80d50dbe018c0038673059600dc1c1838106fe15cc03782f1253e0722037c2ff210e023c286805d86da035c330885f0c2601ac3f687dd061a1d8414186fe806f00dc17f808f0a1a10c201bc2f1039207bca8840078cda1a6c17c40038022001435f835506ae031c06a86df0a3619c433b807f0306000c131853d082651fc0bd92f10ade04bc0af8001011e36e435f86710cee000417784f906a61a648c391c901e60aa41a9845f003e3f92001c00506aa1afc33b807f2a5e004400286bf06aa0d5c06380d50ce219dc03f8183025e1a64a45851b0f2e154c8f9855b03761174165867b06a6002c34d869501da08f4179806f00060a940884003aaca117c00f86e911061fec40186b10f9200fc0018007166a516c02e400784164a1c6848037000d03b61ab812f00c6153445080f7210e466c0fa40d581a219dc03f818303662b2c21b87f281a302041ee40c7809e013402380c7076e133a063c011000a0d4c044c04d02520c22036c6732a4e19da034c35706a62a9c85d905e80c743a4082807080bb2ca41e38c02806b035418190930739001636f8011260e17ac2f48005067600d201ec1291c4100d628d92d7277a4e540948034800b4c1c0ae81eb0dbe) (ReplayFast.packedGroup 6 0x8b4021817300a2001c16a841319be488c35d9465046d01461f98120808708b410f918b00860fcc02882592639014620a84130ce21a649114043a316010c003401d8256045c0188129023e0014028800b043e001c00e85e92a020b449098e1508360f048ad832e803b047c018851b0252045c095853d00a2002c10f8007005e0164027800500b60724047801d2a7e4b7c02a401d82e605b4116805706f2193402e91930d3e007202ec17306f21934065822d04fe10c41a186a108a20b4c6df823d04e64e04201867d1941016e0b9800b043e001c0178059045a013c0e390670a0a0e7c35d80550cce355c92a4059a38e16f43f9897301a21db202bc0290db60d24230856080ab06fc116843080a300141f9853d023e00c4094804f02560014116800b00a243945ef8293046219445c68a590ba21fec3e793fb084a0b7c1e38c0a80a33ebc6e7847d08fe3ed434f8fb8809f423403880df039100c619d811702560714094807d023e001402082fb05fe060c1fd822d00623e3c32280510eda013a028c07d0306106c16880d10946417c05794650fea10c2018c12b038a0bfc094811700fa01040c182fb000a0fec08f8069045a146c171805105a2462c16594350ce2533c36182890d321a5456180af20be00c419b85550156259c5ef86511fc9014608f822d07f604a408b807d030604ac0e081c528be013c1dd8a6b2a46021c02887170d2a2b0a028c173045a014402b8e931dee0dc402a405782e60de4116860f0c2a015c77a8eed05521a7c209834280af016411681d100aa4b8ca568e8906e20aa434f807909be01ba02acba3126e08145ea405180b23a0c7208fb31f0e3ba47dd81cf00e6033418184df21e5013e0b994cf2832439453580c71f75010e20a95008083453c17f403ba67a022c6b54037802205b200cc02f0bd60062012c07f00d90066167806c801f00441ae400783064624a5140058082006402e800500061b7c28d8161009e1b7c002801900860a9c02b888b07ae0a948df800f00ba01040088051009e1b7c0028019004a010c15380570022222c1eb88f70d3246fc146829f054a0db4171816f00b613442759469070e001c17980f700f601547608419013a3e7c2398fa4800f00640128043054a0a9c36f8003000a013c14f805711160f5c47b91bf02de01ac02d84eb28d20e1c3f98699051a06ec1b682e3000e00dc1d6803a80d7034c06c8dca80b7013c36f8003000a00640128043054e015c44583d711ee0a7c15291bf02de1fcc34c828d04a606ec1b682e30a1a03240478169000e0bec01b83ad119e029c7ed803b8832387c8af83110dd613943bb877b0ef21c4c3be87630d0e454c0be8f9f0076021202bc0410032017400280030dbe146c0b08043009e009400c80050dbe526c83383d711ee46fc15287f300b5010e0278041004a006402e800500061b7c28d9307045e04c40b093c3083e1fcc02b8043211a419c02dc39f001d015e28d86df0006001402e8019008205849838131083e0aa43484043809e04ac00c805d0a36013436f8005004a08bc001804102c24c1c9e18155202a04c420f90b90086011c028c01f06f219340b64043808643a4924828f1ade02bc05981c90732042c0da945c809f0104012805d000a000c98380111325011e6ee8fd308e63f1a020c01904be146c00292690dbe006401280411caa4e7c02d404180ba001498385cf003208f408c8117267a007c7de8d6a804b001439293350a3653e44344019804a152400c4025804a006402e918f274e54ba012c01902ae152421f8024806f3c4c02b8e5c8033017400280030dbe146c44b803700a2006400d804705fe521ca1485ed008253e423183a10672157a020c0510032006c001805d008e521ca1485ed05fe0bf41648041009e00dc44b86df28d2281c8ba800f0c460ab455e405180ba001400186df0a364c1c028806b04660d42035c051000a4c1c02e800300d601d401b86df000a0e8498380510a36179c95d846705fa031405980c300ee469203dcdbd1b6e19540a14075806e1b7c00283a1260e014402e80030a3651a40f9806b00564aec17e82f9062e0ca402d406b82b617b2028c005260e00dc031802500061b7c017802d0bca107c47b946900a20e840f9805b00d636cc8a282f880d71b7c00283a107da0eb4a348003222607cca48836d0a820b8c0dd854d09a213ac833833b05f2029c309814d00d601d403c825480eb363c03a90f306060c1c75f40759abe35740e780351d6901be6c790f306060c1c73c4051800a00dc36f8063260e107ca48946911ee0094001836d0a820b8c0088acb03761fcc02883ad140e01ec467862d011e071c03783c326524b7c0008075029a4c6c1c28e931cd239ec5288e8a80f7022417e406fa6520e146bb8ec708e63b12028c31b2799009644b80050dbe146c29e856f29be104ca27851b260e08fc5858024806f225c02e80050dbe146c0ae8037009e43fc2248183257651040088050806f01ec0ae80030dbe146c03780370a7e4fa481a805a806f00dc0ca406f800a4c1c03d806f02ba225c02e8003016246cc2b2812f1326011c17e82c905fe057c44b80030a3614fc2ab80bd21964cac1c8868f22d102f641080a71b6902c6002815d00061b7c28d838b225e044c99483bd2476042c95d88f7064e03c203dc06f000a)))) (q (q (ReplayFast.packedGroup 6 0x441a2823d00261fec3e7801f27a235ac29a92cf236a34046d2402b8bd600ac16b8359016a4a849d140e380222dc206fc36d011600446b5406980d24b02066c5a70199036e3f080d18a261cca066c5131d7103260478095083a0d4c2af9213156a06948c540c7843e115205ec6592932004401180b98432036c8d640b7848e3c0205ac3591c7102ce008956480fb004403e40afaaca007c58792eb00fb031c1e6860680bf0044a01404fa6ca0f4c2c5404b80224fba019c01127122d5a014c0110029008e00a800b0379005632c80290cb2526401180151ee63c7c75391a30676098416482ff0066076c0da403389d6153498940298d7e39da00ac07f002a00a405b94d9006602d405c85c28047008c027865929320d4ca6c846d0bb6177c753833b04c20bfc02583e9284a4752027c0230cb2526478f8ea70676546c13086bd0d6e177c17c82ff284a0b2402585730f06017a019c8950d7e1aec8e694db1275008e32c8e7700661afc01185db009e196475381530676098421380bd020e4acc06f82ff01c64c4c8ce80bf082224447d0404f80661afc01f8153020e0f5450e8a2b145a203450940338d7e008c56385df0cb252646f7948c8047013c06e80c301660f6c35e876d0b3202bc276800b042a4cf432c867b0046007c019807d0aed00ce32c904705860b9406480cc80470314019801f09a6008a019c91100663c3a057c76d009e196405784e9216102be27d85090016054a027c6bf158e176c35b86bd0eda1964a4c91d71102166405791690d4e013c2af80e501d60bfc2fe80d10289013e0b9804e815f475c56380af07de0544027d523009d03461a985770afa034427f40ed820e4b443b640e98ff241643fd87df236a4b4c9128da481c7078c54e863b042a14141f783be81bf15dc091857c81b31774168922f232d035e63a80112a7103561a3816481a70354069823d01ae098463240d3819e31b406c85a918be169c63085a318d6034c45c80df01c605cc63286df0412041c920800b23a24bfa071c0d318da523c6348c6b18ce003c325879b0ff61fe43ef905928160fd41d78e9d17d9037e1ca8345034616e449a916881b300445898c6b01a631b4356837307b619eca4788e12971035e63580d30a6a319a06ac0111d91034e0088b1301a631a42488d0127b9034e838865b18da3c7c63285d318d6034c0b9823d0cae0a1419d94cc81a7148c63540d18a3e4632066c3d5142503261ea8234818f0a1c57f40c58afa00142bf40c181c6326205ec1e70cb2077c2be40b181ba540a055c42d085d02a62f7821e814f00445ac83cd19010276008901881134d4c5814087879a0dba042c01116bd01f613084a880f70824111829502c901e67f486111fa101de0088d4c80eb0b440cd921280e703a44ae40719bd241ac4744069a61e4b12027c9111ec20de201cc0fb2535004e00f86e8801f17bc0458173014600e402780690062526c00c8f01084e4ae48c7848900e6194400785010dd2200c3e485cd00e204ac08f8fcd0151003e2f7817300d200e404580a30062526c00c8f01231e4ae403984270912063cac6804f0bde05cc03480390116028c018949b00323c048c792b900e619449be86e50ff61f3c97e85cf0026003c361406980d2013c01c82450d9a022c32886e50ff6200440187cf0f1e1e343e482af02564ff2027c043011600e4051804f15320e6c03a85a3118e2a5c2d38aa080eb010c051804f14be291c36686e50ff2416454088f51541013e0458039014605cc2f780312936006478092b9231e013c039c05d09863e3c693405d85a2445c297880f0ce9013e04580390252022c01c80a30bde00c40b9949b00323c04213804f231e4ae49e3918b0ce219ec02e955d06f631745198071807208c4045405d90f6313a00cc5210a3a147c00c81290305013e244808b0072028c1188cc0807300e45a780ce80732d3c03880a300720f3402e40398ca201c404581bb00861f1c21685010dd2122402787fb1002200c2a087cf0f1e1e343e484292a0e12e425e84831a1213740668039010a1e1422d4071814605cc0388073189a2e5421686cd0a0212243738c670ff61e3caa184b880e7028c328814f22d501c605181f1019e19448b5406f97de01b61e3806b80222c52034c011288501760088b24809f00441e283cd014605cc045803f009e017457f8b2708162ca466981f7032e1214297405d879a4fcc37287f920b24bac59b8aeb04862d1202dc40b18a2169c07c86bf081d01661a682e880ab44e440187c90b523e043fc87af1f1614e4188854503ee434c22981988087010c17189bb00aa04ac02182e327f9010e1e7804307920f4c0088afc8087010c02a82e3001a0164008805b0bd250a4051823105c60f4c86787fb1f4e41943e7953480b70164171800d119601540948117231207341b2918b2a5a52d444a405980220164325805505c608c4832405980aa232c171800d00ae0f4c172853907b6016402d83bf06a6047c116405b85c601541e9803f1196003402b819726ca334ca01405987a6015446582e3001a015c17285bb023e15f47f140578a3a0944985812923110156171801100a34ff483886c70ca245c4371404fa0e24bac7d3404380220b8c9e84031800a0074008803a803b146c00e853f023e00c4094804f0256045c002800b043e) (q (ReplayFast.packedGroup 6 0xcc4b68134808f004c3fd801f2829005e02380a3002e004c3fd801f25ee025a023c0ad001a028ca6c801f00261fec00b8047084e52cc11e80510f9e4c040468d9480a3037c78b4047801a02b404680a3008e039404d8050808f005c05180130ff6007c006804701523c5a023c0a3002e004c3fd801f0152003405680a3000a0d4ca6c801706be007c17f82f90132024c16690530a7e4d1c02393bd0189011e5659269031612ec348804680a30d4ca6c80e50132024c17880c7098e014443f40e58d4a133a06fd441059a01b435285bc80db10dc03640c786a64254a6e8d30815b005c05180130ff61f7c3e7801f001a02b406385d326024b3c1e68427047a20ec6cb40c7811a450400b40ad87aa005a046c08d0146007c00987fb002e02a611e86b080c3536468082d100c2022416d813f092a1a2c28484fa811b005c1af800d06763c5cad08e2080af388444b8353011a03a2028d1db127a124c0a840178146004c3fd87cf0022005c0ee823d0fbe1c9c00685d3003e4c04213883b00a200cc710835325a603a436e828502260f6c894803e80a3041c00880a300261fec3e7801703ba08f43ef8727001a174c00f9301084e20ec71040178022028c00988030f9200341f28051067e015c054808d09360e5401f80ad002e026420084ab0996143c27e82010b8e2d142d48b36815b126c1208843234e16640f691d121a21adc07340a98146003419d801100a2015c05482d1212a3b449c98f63012606ac676824e815300440288e2080af02a40064051801a547400680a307ca004400987fb0bde087c0758051034e00cca198f3280a30cec78b8def0476531a027c35300ae045c09486df01f90036008805100224f4452185ef00765364512800d285217ac27b400d801e00449e88a43001a10ec019400d8022290c9fe88cb27a2290c0079443001a007c00983532252169c31583db0436013c1df850f0dbe06940949394814f2dc401f83e11d0901be165806f195d021e00f9171002501be04d82ff000a163c265406d887e293a035c0130011010e63c80a7000201ac639804301a60ea403780130ff6007ca0a8c4f0f4e2ab49f3808718ed010e035804318e501ae00580a6808701ac63c8043001e2a14009801f0ff601b463b86b1047a5684abf406d98f2003c00987f920b21fec3ef80a700da2fbc11880d71d3a31ea053c9ed00220f5458a4097879a034a044d4d9083a0b44030907f12b102160568e5880ef09840044071a97e045c95e4009844a00ea000c17300761774a8d803b0cb200eca5f91ad23da01c401d91ad00ee177404480110ace025c004867b10ea46b421380010dce00cc3fd87f90f4e416405340098bba47b435380090109029e20480cf2222295a04bd1ad097e1a649084077807608241308076811300ec32c807704c210f203bc14b007501c612b826104ce1774a1a8689103a4d449e381fd210a01dc038403b801e00ec0088089173a037c04b8c73003a42fa04bc089173a037c01d8097023e255a04bc54102d608b442a4089802242fc0088d6b0022515c01d8173011202cc20580971a020cb204bc3e1003a145c3564089807600745e4801102e6022400883e12859022637287f920b255941e6905d08162dc401985b1219100ee0088173270e00ec85f95650816022401994330ff5022686794ee810f0e8c0194085854214ea000c5dd026e47b4a5f82f70936123c950831f0456210c0c191a70f8206b40d8800106d6268a03bd4bf23121f940d889471ee61c8202fc0c92725016e168841d01920ddc17e40598192349a019c085010e016c01982e300164bea019c05b006603e49c440338112017c02d8077006605cc0438059002223545814059810e2d5c02c8c288113016c1e380f901e9017e02d808700162b0202dc077001e00ce01982e307a6017a019c011006602240088033078a16da019c09700b6196c0148032813b026c0cf835329b20c5414e92ed008206841f794fa80670d4c03b80130ff241643fd87df00b64894053803300b601dc00987fb0fbe1f3c00f86c7010e08c4288809d296e31441e680111651027606983cd00222ce204bc05b0cb6021c04b800d14ed025e1e28a8680b7021c02d80770016025c02192fa812f0274543405b80ee004c3fc9059010e03e402d801d012e31fc6958d031a3e509c0728fc8812f021c02d80f9018e025c8c080eb823e0314008821f07ca10d204bc011043e54741a980ed0fe6025c21b80ea818f021c02d801d01f201dc00980f301f6042400880c68213200c3e480771a46341c082cd3b202103ee079808700b6007403b80130ff61f3c07d8077010e08c465e95351a4103ee00987f920b203ec6019427196903ee00988030f9220043c687fb0f1e1f3c00f82ae81e7016c03b8087003a320c6378c7d1f9204ac1ed8b17083a4d4a02dc0f900ee007c009808701f603cc63f8c8317e2034c63e951d25d6016a079c08701f603cc00881052a3a4f62082c011011103ce00880fb01f201dc00987fb003e041408480c701e632fa084cc03282a303a063c0c7010d0416043821f1a56115461440fb878e00449ba40f98016021a07bc8d5002903d60088b5681e7505467140ebaa6e026c225918901d604ac0768315008103aea9b8a4f089503962998c28810f004404383d52545021e04389b4816b) (ReplayFast.packedGroup 6 0xcc0098087000a00d43dd87bd0da2121c3ed88170de2496c3324037803a012c1e68042802706bc0094001800200da039c00100e5022e000826a807b000401e40878002058a042c00106f101f6000845e80f700042024077800241d203ac001027501c6000842a80df0004488406b80023542033c0010175018e00090b680b7000464340598002441a02bc00126790156000888680a30004687404b80022d42023c001191d00ee0008cb0806b000459940298002316a012c0011989007e0008b208033000457c401780022d0a009c0011941003e0008ba2801b0004652400980023352002cb7d0003000400880051ad600a49e84001801200440028001001a002c85f9565003a5364028825304be414c0368f00801b004c00780090002232c22a80170a42147c02a8e650019005e00788cb0012000422a8011000a005ca1485dd217d005e00788cb0012000422a8011000a3c0485f80090002003c4658455002200340318070801f0024000800f0a3a004c1a9820728524c2a009c011000a002cab2400f801600cc00280090002004c00890bf2aca00741a9905d0c560062004c00f001609b4004800f04c201ac3fd87a70412002c03b8f1f00224b2402b8032801f00440028017001e35aa00bc04b000a4e12007c00900220014363800f00b2102c019913d270d003e86787fb002205cc00b80af001237bc0b9801f219e00440078353004a023200bc01f0012012c008809b06764bb478b9143047a4b34042910b002e033a00fc009003e002c014401f802200146b5801f00960f341e38009000a2fd446284550075007e02583cd078e004400280bf17ea326464a817306a644e41d387fb0ff21f7c82c922519260a146da948907b631cc29c85a312560302004c075003e1b34025836d27ae002200fc011006a007c0ba403585220154037807500261fec3d385dd297e011c10494ff0872109c01a4047809601d402d86c727ad00d60338035008d01d69ef804a80df015400581930095016e9fc804b809600440028d6b00960044710804b00de098403587f920b21fec3ef80771e3e016c008821906a61c9c912934880530984a00802880df012c0e5406385ae2b2202dc04b04ed00a601481bc80b30014059404b802200fc002804b001614ac071887d160e2c6c86787fb0ff2200c3ef90590f9201546f781d500b21c9c00b8173165a0d4c9578e9d0066080c5b5884312da1f2c82e4059800a004458d887d0816115401980a715e501560088005217d012e0088005078a002c58d4047881214c4019850f03d900d698280328033006464c40258ffa00142d3862b255a103c012801d1972121c68a402599e2121c6554019879a038a00bc005020e05cc019801306a602743fd87fd090a03b4a1992ad025633d2007c0050095003603d92c701a9001600b8005001e007c00987fb0f9e00341a2823d06c500360068025047a225c023800d006a006435c86c1001e1af417e809520a609f40a34019806a0afc0958025000a003c0098035008e1474019800d002e00643fd87df0ff2146c360850f00aa174c39383cd2282010c3158ca280ab4b1439383cd06c2010c3658766804b003c00987fb0f9e007c1b180048033147428f86bd004a0062023c00f001a011c02a8017068a016c02c80130ff61f3c0088005006a54d411883d880b700d400b8047068a04a401a8017008e0d1408b80130ff61f3c0088005178e54d43939141079a0b1464d4055801a225c023c00f000a08f400f83690025011658586c2800b00d400b800d008a016c023808b068a007c0098005047a1fec3e792cf18ba313c62c8c532aea1072023c035001a007402d8045002e08c40078c530086194462e8c5706a65574027867d18a601540194045808a005c1e68046809f14749854045878a01140c78651002e00d42f7800d0062300489c88030f920412022c0450ca205cc89c87f920b21fec3ef8017006a17bc006803100c601bc28c804f0b463a748f980b501220782037c017006a17bc006803102e6018c1a9913910061f243fc90590ff61f7c3db87cf07b64ca41de8197057e01bc9678e9d281608f43758345012206a406b90c5006501be65d8cc3229216a40198389119e2802031c06307b64ca4322810280c744e43fd87cf006a005c28c85a30eda013c967823d02560d12027ccbb1f92330a022c651002e00d42f7800d0062003c20e83db0a320fd433d9541008a00cc8948cb6808b0d4ca6c804f008a01d201ac035001d016e00b807c808f004459a40358022007c00987fb0f9e00d411e801700c60a8c00f80130ff61f3c96787f920b200342f780af1aea011c10f805b03ba0f3462c4063803e004c3fd87cf006a08f4967800d0ff2416400b85ef01a6494c0578e07008e0f3442c805b0e4d00d600987fb0f4e005c008803500664f9c06980cf00c60f3459240638026200c3e488010f1a1fec3c787cf003e0abc0234035801a005c1a2806f018a17bc22280130ff6007c1b682e3067637bc0498f9d00c652cc7e190211bea0a6c01a406f801a005c1a28087019e17bc222889700261fec3e7801f06760e9c6f782ff05f2023c04993011f8e3f0c34f85771f82075c0c3850100dd024e04380d3002e00441e680aa806b00d47ac404781260f34069804718b9024e00987fb003e2d14a0a8b34811b))) (q (ReplayFast.packedGroup 6 0xf02002c01b0012003400580010026000c442800500460084442800507820afc99485d300221e2400780db01a500260cb800d0036002401280290b4e009c00f803b251e1edc1e687c5000a50dc08e80728013000c006800b0002002402380270026174c00e87b90f761f6c96282bf23ca0ef4002802306a601dc068800e804f169c0018d01222e238420e8085090a19ec065935b24050026006802b0026009c1e680088057002c00080030ba600743dd87db079a4b145598004803b121c9018e352812014400e80ce80232214015400d801a0044015c3cd0009008624380428037026c001819f11960764010801b022a049c4428167034234c200dc00303b20084465802b0136067c01680ed0eda03c41ad86450036059c8b991c6805b232c04d819f00160a743f980c30342471c10693ca8057000c0ec801f825600da00cc59b0065005e2cf8032802b06a4019400580fa0014004807c800b015c00f8005000600fc01b801700563a3c019801507820ef40cb83531e5a006200ac00300563a3c019801f006e005c010803f0026005400085d3000a0afc7c1802d00321b4c1f080cd226e0d040cb94fa805b000c0158e8f006600dc00b803f0026005400085d3000a4ca404e819700d200d2015c0030026005400085d3000a1214078876d0846106c2d1864527e20efc99480850d7600643ce86d30df9002602a82d10006015c88b88e1078254742799311034245a474d8008804f000c8f34009a9ae33b2003c01100b1000e0048003002200da001c009000e00c40018659293202e2003c007005651c4042802729b20fbc1a983c30072065c00085d1005a4e4c693833d22d20a2c11e808903d233b42f48675027a1214250803300de16347b087b90c92229a016c007001200ac0138353078653640648053005a0124113802f23e606c425183e8805f001c013835307860fbc3164027800e002401580dd159e046c016840b00ba009c252402da762014a013d47109de02c43708acf010a00bc016801b094623dca84809f0fe2047c037834d0d2a126403c802680570b6c01e806100ba5474015819f03f6015a015c02b010202640c1810100c900f619e92668013001c9e68011009e001c1ed8009007a196406c403d809651c404280010ba208f4367803d079a00a406984330bee015c3e6840b20b2018c378403d8ba202ac01f85f700ae1f3420590592a6200ca004c23d0022013c003804107b6004c00a800100ae01340428009032e06a402280328013004c0048033009643ec243803d00e900262e980ff090a072487d8083001201ec979404d809e004402b8007009a06a407f88db07864ea40f983530cae2462026c04f002208f40098015000200cc0268197008b01dc02285130149013600383c3009a00cc0098011002a00042e9821f047a013c00383db06820d4c8c4833b0cae0bec041805b00ce11844b0891880cf00cc037806701163ae202dc5d3001201ec092404f8022041c003804100ae471c976810d0d4a013a003c01100ae016c019801100fe0ee402080070391016e15f82d100d601fc0088057077201042c080150002004c011805b0392020c036803c80ff0ee4020807e80d701041dc806b00ff471c02f406b802201ac1dc8041010e015c003c2d1002a0ed416683b9063a01fc103896d011e02540118bf7000e214422281f3184a13c427a824a810f072402b406b802201ac02b406d8ba6121c962842d089d01ae1688011004601aa020c33b012201040f28ad0808301b4000804103ca017c008808706fe02349c982ff0026008c11e8091042e03bc0278045106e01da048c041074e021a046c08707da010402f801125ae01b40f2808f1d2e03240e180950136085c0098023234a06340c882cd011a000422288c91286192427a80a100ee50f4019408d89d2111412d40878082017c0f283f901ba0c9418e92ed05f20e7c11c406d8082079403680bd010e085410980e1074a4e4c00a40878cb207e407b406d8cb2079403680ef00160852020c04100e3004403e406da24e1a9a020c04100bf004402b404180820c740cf92ed210d012e00283cd0019010602081e50096017c10b906701c24e4c17d83b5159e004407b8023009e01b47c48227040e4c12036c0130eda3604038405fa5ae083406e805f00824b5c08e820f01ee083406e8353009e012c009802300da021c46e80718066000403884451f823efc6e88fc50902160c24392dd0075021e27a87b280db0bac114404faa3a03b48ec404b83ca060491a404183ca03bc10b818100820c8434f82ba8083079407782150082085c08e80f725ae24e469891150096008c1688674809703bc8c9844520f60cc2020c1e501de08548ff826525da0e7a01bc0570047008c00e821f006e026c03e81070b761db43f98315008201b201bc03700f9011601a8043879a00a201bc043006e00f61e68034806f010c00e80370116004c01180010ba600f402283cd00950116009803300de145424391b7079a0d040434043803a008c0008029008e010c009842d10ae00cc01ec51d035202da01bc01d0026008c00085d3006e00f403e83530d3e013c0198ab100de16ec04383cd005240ec023403d80fa008c00980010ba600dc10f801d06a6013c019806f010e0f340068029007a0d3c042867b0dba269c2a18044810f) (q (ReplayFast.packedGroup 1 0xf0499483bf057e1b0435d86bf002e006424293a90b464fc43c48011010a1f6c007879d102a1b4c9134009800a005400e40058012001400ec2d10006) (ReplayFast.packedGroup 0 0x1c038805f0036002c00080090026001400a800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36942 : (runProg 6 (evenMask 217) (s36942,get4 s36942 0) p36942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h74 h84 h96 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have good : Claims4 f s36942 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7781,(R u1 Z5 1)⟩,⟨Z775,Z5008,Z775,Z775⟩,⟨Z1614,Z5533,Z1614,Z1614⟩,⟨(R (R Z2607 u118 118) u122 122),Z6866,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4298,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),(R Z5236 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1837 36),(R Z5627 u96 96),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2842,Z7246,Z2842,Z2842⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4738 u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u7 Z1132 7),Z5330,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2041 36),(R Z5789 u112 112),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3339,Z7465,Z3339,Z3339⟩⟩,⟨⟨(R u74 Z583 74),(R (R Z4887 u112 112) u124 124),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1369,Z5420,Z1369,Z1369⟩,⟨Z2295,(R Z6775 u44 44),Z2295,Z2295⟩,⟨Z3620,(R Z7669 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3939,(R Z7813 u44 44),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),Z5031,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),Z5555,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z6882,Z2642,Z2642⟩⟩,⟨⟨Z296,Z4388,Z296,Z296⟩,⟨(R u84 Z1008 84),(R Z5267 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1911,(R (R Z5648 u96 96) u124 124),Z1911,Z1911⟩,⟨(R u128 (R u120 Z2922 120) 128),Z7270,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u74 Z480 74),Z4788,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u71 Z1172 71),(R (R Z5350 u96 96) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z5818 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R Z7524 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z628,Z4932,Z628,Z628⟩,⟨Z1393,(R Z5439 u96 96),Z1393,Z1393⟩,⟨(R Z2347 u125 125),(R Z6802 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3677,Z7713,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4058,(R Z7843 u44 44),(R u74 (R u65 Z63 65) 74)⟩,⟨Z873,Z5193,Z873,Z873⟩,⟨Z1757,(R Z5576 u127 127),Z1757,Z1757⟩,⟨Z2662,(R Z6992 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4442 u96 96) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1032,Z5286,Z1032,Z1032⟩,⟨Z1954,(R Z5733 u112 112),Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z7341,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,Z4818,Z499,Z499⟩,⟨Z1235,Z5378,Z1235,Z1235⟩,⟨Z2189,(R (R Z5848 u112 112) u124 124),Z2189,Z2189⟩,⟨Z3469,(R Z7589 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u74 Z679 74),(R Z4951 u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5475,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6830,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3756,(R Z7743 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4240,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z5212,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,(R Z5609 u96 96),Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7178 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4624 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1075,(R Z5309 u127 127),Z1075,Z1075⟩,⟨(R u7 Z1995 7),(R Z5761 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z7419 u44 44),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z540,Z4849,Z540,Z540⟩,⟨(R u30 Z1293 30),(R Z5397 u112 112),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2232,Z6751,Z2232,Z2232⟩,⟨Z3547,Z7615,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),Z4973,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1560,Z5499,Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z6848,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3805,(R Z7761 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z7790,(R u1 Z14 1)⟩,⟨Z779,Z5015,Z779,Z779⟩,⟨(R u1 Z1663 1),Z5538,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6870 u44 44),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨Z270,(R Z4312 u127 127),Z270,Z270⟩,⟨Z969,(R (R Z5240 u96 96) u112 112),Z969,Z969⟩,⟨Z1893,(R (R Z5632 u96 96) u112 112),Z1893,Z1893⟩,⟨(R u120 Z2852 120),(R Z7251 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4745,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),Z5335,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2059 120),(R Z5794 u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3353,Z7472,Z3353,Z3353⟩⟩,⟨⟨(R u74 Z587 74),(R Z4899 u124 124),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨Z1374,(R Z5424 u112 112),Z1374,Z1374⟩,⟨(R (R Z2316 u46 46) u61 61),Z6784,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3649,(R Z7689 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3976,(R Z7819 u44 44),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z5038 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1715 36),Z5560,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2647,(R Z6936 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z317 7),(R Z4396 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1012 84),Z5271,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1921,(R Z5710 u112 112),Z1921,Z1921⟩,⟨(R u57 Z2939 57),Z7276,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z484 74),Z4794,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1182,Z5365,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,Z7539,Z3422,Z3422⟩⟩,⟨⟨Z635,Z4937,Z635,Z635⟩,⟨(R u84 Z1434 84),Z5456,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2407,(R Z6808 u28 28),Z2407,Z2407⟩,⟨Z3710,(R Z7727 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R Z7850 u44 44),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),Z5198,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1761 u100 100),(R Z5582 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2666,(R Z6996 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z334,(R Z4456 u96 96),Z334,Z334⟩,⟨Z1051,(R Z5291 u127 127),Z1051,Z1051⟩,⟨(R Z1973 u118 118),(R Z5741 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3020 57),(R Z7357 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z517,(R Z4824 u124 124),Z517,Z517⟩,⟨Z1256,(R Z5383 u112 112),Z1256,Z1256⟩,⟨(R Z2213 u44 44),(R Z5858 u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3489,(R (R Z7593 u28 28) u44 44),Z3489,Z3489⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4956,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5480 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6835 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3762,(R Z7747 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4260,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z908,Z5218,Z908,Z908⟩,⟨(R Z1815 u100 100),(R Z5613 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2757,(R Z7192 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),(R Z4658 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1081 30),Z5316,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2010 71),(R Z5770 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7444 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z545,Z4864,Z545,Z545⟩,⟨(R u74 Z1328 74),(R (R Z5402 u112 112) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2236,Z6758,Z2236,Z2236⟩,⟨Z3564,(R Z7628 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R Z4980 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1572,(R (R Z5508 u124 124) u127 127),Z1572,Z1572⟩,⟨(R u121 Z2550 121),Z6853,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3824,(R Z7766 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7798,(R u1 Z18 1)⟩,⟨(R Z805 u96 96),(R Z5020 u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u1 Z1675 1),(R Z5544 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2623,(R Z6874 u44 44),Z2623,Z2623⟩⟩,⟨⟨Z288,Z4331,Z288,Z288⟩,⟨(R u84 Z1000 84),(R (R Z5245 u96 96) u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1898,(R (R (R Z5637 u96 96) u112 112) u127 127),Z1898,Z1898⟩,⟨(R u120 Z2858 120),(R Z7255 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4750 u127 127),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u7 Z1149 7),(R Z5341 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R (R Z5801 u112 112) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R Z7484 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z591,Z4923,Z591,Z591⟩,⟨Z1384,(R Z5430 u127 127),Z1384,Z1384⟩,⟨(R Z2321 u61 61),(R Z6789 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3663,(R Z7695 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,(R Z7828 u44 44),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z5043,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1728 36),(R Z5566 u112 112),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2652,Z6957,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R Z4425 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1016 84),(R Z5276 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1925,(R Z5715 u124 124),Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R Z7288 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4799,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5369,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5830 u124 124),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3428,(R Z7548 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z644,Z4942,Z644,Z644⟩,⟨Z1461,Z5465,Z1461,Z1461⟩,⟨Z2413,Z6813,Z2413,Z2413⟩,⟨Z3719,(R Z7734 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4094 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z890 u20 20),Z5202,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1765,(R Z5600 u96 96),Z1765,Z1765⟩,⟨(R u36 Z2680 36),(R Z7012 u44 44),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4526 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1058,(R (R Z5296 u112 112) u124 124),Z1058,Z1058⟩,⟨Z1977,(R Z5748 u124 124),Z1977,Z1977⟩,⟨(R u57 Z3030 57),(R Z7379 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z523,(R Z4829 u96 96),Z523,Z523⟩,⟨(R u121 Z1271 121),(R Z5388 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R (R Z5871 u124 124) u127 127),Z2219,Z2219⟩,⟨Z3500,Z7597,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),Z4961,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5488 u112 112),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2509 57),(R Z6840 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,(R Z7751 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4264 u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z917,Z5224,Z917,Z917⟩,⟨(R u36 Z1821 36),(R (R Z5618 u96 96) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7211 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4674,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1105,(R Z5320 u112 112),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5775,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7449 u28 28) u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4869 u112 112),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1358,(R Z5407 u127 127),Z1358,Z1358⟩,⟨Z2240,Z6762,Z2240,Z2240⟩,⟨Z3591,Z7632,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4984 u96 96) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1600 u96 96),(R Z5513 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2576,Z6857,Z2576,Z2576⟩,⟨Z3835,Z7771,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R Z7804 u44 44),(R u65 Z22 65)⟩,⟨(R (R Z810 u96 96) u112 112),Z5025,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u65 Z1695 65),(R Z5550 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,(R Z6878 u44 44),Z2634,Z2634⟩⟩,⟨⟨Z292,(R Z4369 u96 96),Z292,Z292⟩,⟨(R u84 Z1004 84),(R Z5261 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1903,(R (R Z5642 u96 96) u127 127),Z1903,Z1903⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7263,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u74 Z476 74),(R Z4782 u124 124),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u71 Z1165 71),(R (R Z5345 u96 96) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z5807,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3378,Z7510,Z3378,Z3378⟩⟩,⟨⟨Z620,Z4928,Z620,Z620⟩,⟨Z1389,(R Z5435 u96 96),Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6796 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3670,Z7705,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,Z7832,(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z5049 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,(R (R Z5571 u112 112) u127 127),Z1744,Z1744⟩,⟨Z2658,(R Z6978 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),(R Z4432 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1020 84),Z5281,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5719,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z7297 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4812 u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u84 Z1220 84),Z5374,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2164,(R (R Z5841 u112 112) u124 124),Z2164,Z2164⟩,⟨Z3443,(R Z7568 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z651,Z4946,Z651,Z651⟩,⟨Z1487,Z5469,Z1487,Z1487⟩,⟨Z2440,Z6817,Z2440,Z2440⟩,⟨Z3737,(R Z7739 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4204 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R Z5207 u127 127),Z897,Z897⟩,⟨(R u36 Z1773 36),(R Z5604 u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z7031 u44 44),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4576,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1070,(R Z5302 u127 127),Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R Z5754 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z7401 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z531,(R Z4833 u96 96),Z531,Z531⟩,⟨(R u121 Z1279 121),Z5392,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6726,Z2223,Z2223⟩,⟨Z3519,(R Z7608 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),Z4968,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u30 Z1521 30),Z5494,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u57 Z2524 57),(R (R Z6844 u28 28) u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3786,(R (R Z7755 u28 28) u44 44),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4288 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z5229,Z943,Z943⟩,⟨(R u36 Z1828 36),(R (R Z5623 u96 96) u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2771 u125 125),Z7226,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z4734,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5325 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),(R Z5781 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z7457 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z574 74),(R Z4882 u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1364 u28 28),(R Z5413 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6771,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3610,(R Z7650 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z768,(R (R Z4989 u96 96) u124 124),Z768,Z768⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5517 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6861,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3858,Z7775,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7783 u44 44),(R u1 Z6 1)⟩,⟨Z776,(R Z5011 u127 127),Z776,Z776⟩,⟨(R u30 Z1620 30),Z5534,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6867,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z247,Z4299,Z247,Z247⟩,⟨(R u84 Z950 84),(R Z5237 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5628 u96 96),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2843,(R Z7248 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4740,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u7 Z1135 7),Z5332,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2045,Z5790,Z2045,Z2045⟩,⟨Z3341,Z7466,Z3341,Z3341⟩⟩,⟨⟨(R u74 Z584 74),(R (R Z4888 u112 112) u127 127),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1370,Z5421,Z1370,Z1370⟩,⟨Z2306,Z6776,Z2306,Z2306⟩,⟨Z3642,(R Z7682 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3947 u112 112),(R Z7814 u44 44),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z5035 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z5557 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6883,Z2643,Z2643⟩⟩,⟨⟨Z297,Z4391,Z297,Z297⟩,⟨(R u84 Z1009 84),Z5268,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1914,(R (R Z5649 u96 96) u127 127),Z1914,Z1914⟩,⟨(R u120 Z2923 120),Z7271,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u74 Z481 74),Z4791,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u71 Z1174 71),(R (R Z5351 u96 96) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z5819 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3386,(R Z7526 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z629,Z4933,Z629,Z629⟩,⟨(R u84 Z1422 84),(R (R Z5441 u96 96) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,Z6804,Z2401,Z2401⟩,⟨Z3696,(R Z7714 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R Z7844 u44 44),(R u65 Z64 65)⟩,⟨Z882,Z5194,Z882,Z882⟩,⟨Z1758,Z5577,Z1758,Z1758⟩,⟨Z2663,(R Z6993 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4443 u96 96) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1044,Z5287,Z1044,Z1044⟩,⟨Z1957,(R Z5734 u112 112),Z1957,Z1957⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7353 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z503,(R Z4819 u112 112),Z503,Z503⟩,⟨(R u57 Z1239 57),(R Z5380 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R (R Z5852 u112 112) u124 124) u127 127),Z2207,Z2207⟩,⟨Z3470,(R Z7590 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z680,Z4952,Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),Z5476,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6831,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3758,(R (R Z7744 u28 28) u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4246 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z5214,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1808,(R (R Z5610 u96 96) u112 112),Z1808,Z1808⟩,⟨(R (R Z2741 u54 54) u61 61),Z7179,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4648 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1076,(R (R Z5312 u124 124) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7435,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z541,Z4859,Z541,Z541⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5398 u112 112),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2233,(R Z6754 u28 28),Z2233,Z2233⟩,⟨Z3548,Z7616,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z736 71),Z4975,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1562,(R Z5501 u124 124),Z1562,Z1562⟩,⟨(R u121 Z2544 121),Z6849,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3806,(R (R Z7763 u28 28) u44 44),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R Z7791 u44 44),(R u1 Z15 1)⟩,⟨Z780,Z5016,Z780,Z780⟩,⟨(R u1 Z1666 1),(R Z5541 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6871,Z2613,Z2613⟩⟩,⟨⟨Z285,Z4316,Z285,Z285⟩,⟨(R u84 Z997 84),(R Z5241 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1894,(R (R Z5633 u96 96) u112 112),Z1894,Z1894⟩,⟨(R u120 Z2854 120),(R Z7252 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4746,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5336,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2072 120),(R Z5796 u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3355,(R Z7475 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u74 Z588 74),(R (R Z4903 u124 124) u127 127),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1375,Z5425,Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z6785,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3651,(R Z7690 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3988,(R Z7823 u44 44),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z5040 u112 112) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1723 36),Z5561,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2648,(R Z6942 u44 44),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z318 71),Z4400,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1013 84),Z5272,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1922,Z5711,Z1922,Z1922⟩,⟨(R u57 Z2940 57),(R Z7283 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z485 74),Z4795,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1203 u20 20),(R Z5366 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z5824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,Z7541,Z3424,Z3424⟩⟩,⟨⟨Z637,Z4938,Z637,Z637⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5457 u112 112),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2409,Z6810,Z2409,Z2409⟩,⟨Z3712,(R Z7728 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4070 u96 96),(R Z7851 u44 44),(R u65 Z68 65)⟩,⟨(R Z886 u20 20),Z5199,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1762 u100 100),(R (R Z5586 u124 124) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,(R (R Z6997 u28 28) u44 44),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4464 u96 96) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1053,(R Z5292 u112 112),Z1053,Z1053⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5742 u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z7358 u28 28) u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z518,(R Z4825 u127 127),Z518,Z518⟩,⟨(R u121 Z1265 121),Z5384,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2214 u44 44),(R (R Z5862 u124 124) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3491,(R Z7594 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z705,Z4957,Z705,Z705⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5481 u112 112),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6837,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3763,(R Z7748 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4261 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z909,(R Z5220 u124 124),Z909,Z909⟩,⟨(R Z1816 u100 100),(R (R Z5615 u96 96) u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2758,(R Z7198 u44 44),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4666 u112 112) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,Z5317,Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R (R Z5772 u112 112) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3231,(R Z7445 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z546,(R Z4866 u124 124),Z546,Z546⟩,⟨(R (R Z1336 u94 94) u122 122),Z5403,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2237,Z6759,Z2237,Z2237⟩,⟨Z3572,(R Z7629 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R Z4981 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1579,(R Z5510 u96 96),Z1579,Z1579⟩,⟨(R u121 Z2551 121),Z6854,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3825,(R Z7768 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R Z7799 u44 44),(R u65 Z19 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5022 u112 112),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u65 Z1689 65),Z5545,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z6875,Z2629,Z2629⟩⟩,⟨⟨Z289,(R Z4342 u112 112),Z289,Z289⟩,⟨(R u84 Z1001 84),(R (R Z5246 u96 96) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1899,(R Z5638 u96 96),Z1899,Z1899⟩,⟨(R Z2877 u127 127),(R Z7256 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u74 Z470 74),Z4768,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u71 Z1158 71),(R Z5342 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5802,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z7488,Z3373,Z3373⟩⟩,⟨⟨Z592,(R Z4924 u96 96),Z592,Z592⟩,⟨Z1386,(R Z5432 u96 96),Z1386,Z1386⟩,⟨Z2332,Z6791,Z2332,Z2332⟩,⟨Z3665,Z7697,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,(R Z7829 u44 44),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z5045 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R Z5567 u112 112),Z1729,Z1729⟩,⟨Z2655,(R Z6961 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),(R Z4426 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1017 84),Z5277,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R Z5716 u127 127),Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z7292,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4800 u96 96),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1209 84),(R Z5371 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R Z5831 u127 127),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3434,(R Z7557 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z646,Z4943,Z646,Z646⟩,⟨(R Z1473 u61 61),(R Z5466 u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2418,(R Z6814 u44 44),Z2418,Z2418⟩,⟨Z3722,(R Z7735 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,⟨(R u84 Z891 84),Z5203,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1767 36),(R (R Z5601 u96 96) u112 112),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u120 Z2693 120),Z7014,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4562 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1060,(R (R Z5297 u112 112) u127 127),Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R Z5749 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z7383,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z525,(R Z4830 u96 96),Z525,Z525⟩,⟨(R u121 Z1274 121),(R Z5389 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,(R Z6721 u28 28),Z2220,Z2220⟩,⟨Z3501,(R Z7601 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),Z4962,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5490 u112 112),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2512 57),(R Z6841 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,(R Z7752 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4270,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,Z5225,Z935,Z935⟩,⟨(R u36 Z1822 36),(R Z5619 u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7213,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z386,(R Z4686 u124 124),Z386,Z386⟩,⟨Z1108,Z5321,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5777 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7450 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4870,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1361,Z5408,Z1361,Z1361⟩,⟨Z2241,Z6763,Z2241,Z2241⟩,⟨Z3598,(R Z7639 u44 44),Z3598,Z3598⟩⟩,⟨⟨(R u71 Z751 71),(R Z4985 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5514 u96 96) u112 112),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6858,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3837,(R Z7772 u44 44),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3899,(R Z7808 u44 44),(R u65 Z23 65)⟩,⟨Z811,(R Z5028 u127 127),Z811,Z811⟩,⟨(R u65 Z1698 65),Z5551,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z6879 u44 44),Z2635,Z2635⟩⟩,⟨⟨Z293,(R Z4371 u96 96),Z293,Z293⟩,⟨(R u84 Z1005 84),Z5262,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1905,(R Z5643 u96 96),Z1905,Z1905⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7265,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u74 Z477 74),Z4784,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u71 Z1167 71),(R Z5346 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5810 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3380,Z7513,Z3380,Z3380⟩⟩,⟨⟨Z621,Z4929,Z621,Z621⟩,⟨Z1390,(R (R Z5436 u96 96) u112 112),Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),Z6798,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3671,Z7707,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4042 u124 124),Z7834,(R u1 Z42 1)⟩,⟨Z859,(R Z5050 u127 127),Z859,Z859⟩,⟨Z1746,Z5572,Z1746,Z1746⟩,⟨Z2659,Z6980,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),(R Z4436 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1021 84),(R Z5283 u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5721,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z7310 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R Z4813 u96 96),Z493,Z493⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5375 u112 112),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u74 Z2166 74),(R (R Z5842 u112 112) u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3445,(R Z7578 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z652,Z4947,Z652,Z652⟩,⟨Z1490,(R Z5471 u124 124),Z1490,Z1490⟩,⟨(R (R Z2448 u112 112) u127 127),Z6826,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3738,(R Z7740 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4220,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z5208,Z899,Z899⟩,⟨Z1791,(R (R Z5606 u96 96) u124 124),Z1791,Z1791⟩,⟨Z2719,(R Z7032 u44 44),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),(R Z4594 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1072,(R Z5305 u124 124),Z1072,Z1072⟩,⟨(R u7 Z1990 7),Z5755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),(R Z7407 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z532,(R Z4834 u96 96),Z532,Z532⟩,⟨(R u121 Z1280 121),Z5393,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6727 u44 44),Z2224,Z2224⟩,⟨Z3524,Z7610,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),Z4969,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z5495,Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z6845 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3789,(R Z7757 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4290,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z944 84),Z5230,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z1830 36),(R (R Z5624 u96 96) u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2825,(R Z7238 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z402 1),Z4735,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5326 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2024,(R Z5784 u124 124),Z2024,Z2024⟩,⟨Z3328,Z7461,Z3328,Z3328⟩⟩,⟨⟨(R u74 Z575 74),(R Z4883 u112 112),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1365 u28 28),(R Z5414 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6772,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3612,Z7652,Z3612,Z3612⟩⟩,⟨⟨Z770,(R (R Z4990 u96 96) u127 127),Z770,Z770⟩,⟨(R Z1605 u127 127),(R (R Z5519 u96 96) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2589,Z6862,Z2589,Z2589⟩,⟨Z3859,Z7777,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R Z7787 u44 44),(R u1 Z12 1)⟩,⟨Z777,Z5012,Z777,Z777⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5535 u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2610 u122 122),Z6868,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z268,(R Z4306 u124 124),Z268,Z268⟩,⟨(R u84 Z952 84),(R Z5238 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R (R Z5630 u96 96) u124 124),Z1871,Z1871⟩,⟨(R Z2848 u56 56),(R Z7249 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4741,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u7 Z1137 7),(R Z5333 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2048 36),Z5791,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3351,Z7469,Z3351,Z3351⟩⟩,⟨⟨(R u74 Z585 74),Z4889,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1372,Z5422,Z1372,Z1372⟩,⟨Z2308,Z6780,Z2308,Z2308⟩,⟨Z3644,(R Z7683 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3955,Z7815,(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R Z5036 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,(R Z5558 u127 127),Z1706,Z1706⟩,⟨Z2644,(R Z6907 u28 28),Z2644,Z2644⟩⟩,⟨⟨Z298,Z4392,Z298,Z298⟩,⟨(R u84 Z1010 84),Z5269,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1919,Z1919⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7273,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u74 Z482 74),(R Z4792 u112 112),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u71 Z1175 71),Z5363,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R (R Z5821 u112 112) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3388,(R Z7529 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z631,(R Z4935 u124 124),Z631,Z631⟩,⟨Z1423,(R (R Z5442 u96 96) u127 127),Z1423,Z1423⟩,⟨Z2402,Z6805,Z2402,Z2402⟩,⟨Z3707,Z7716,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4065,Z7848,(R u65 Z65 65)⟩,⟨Z883,(R Z5195 u96 96),Z883,Z883⟩,⟨(R Z1759 u100 100),(R Z5579 u124 124),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2664,(R Z6994 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),(R Z4448 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1046,Z5288,Z1046,Z1046⟩,⟨Z1963,(R (R Z5736 u112 112) u124 124),Z1963,Z1963⟩,⟨Z3018,(R Z7354 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z514,Z4820,Z514,Z514⟩,⟨(R u57 Z1248 57),(R Z5381 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),(R Z5855 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3471,(R Z7591 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u74 Z683 74),(R Z4953 u96 96),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5477,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2463,Z6832,Z2463,Z2463⟩,⟨Z3759,(R Z7745 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4253,Z141,Z141⟩,⟨(R u84 Z905 84),(R Z5215 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1813 u100 100),(R Z5611 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7185,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4650 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1077,Z5313,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5766 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7440 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z543,(R Z4861 u112 112),Z543,Z543⟩,⟨(R u74 Z1317 74),(R Z5399 u112 112),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2234,Z6756,Z2234,Z2234⟩,⟨Z3550,(R Z7623 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R Z4977 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1566,(R Z5502 u127 127),Z1566,Z1566⟩,⟨(R u121 Z2547 121),Z6851,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3808,(R (R Z7764 u28 28) u44 44),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z7792 u44 44),(R u1 Z16 1)⟩,⟨Z785,Z5017,Z785,Z785⟩,⟨(R u1 Z1672 1),Z5542,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6872,Z2619,Z2619⟩⟩,⟨⟨Z286,(R Z4320 u96 96),Z286,Z286⟩,⟨(R u84 Z998 84),(R Z5242 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1895,(R (R Z5634 u96 96) u112 112),Z1895,Z1895⟩,⟨(R u120 Z2855 120),(R (R Z7253 u28 28) u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4747,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5338 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5797 u112 112),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3357,(R Z7479 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z589,Z4921,Z589,Z589⟩,⟨Z1379,Z5426,Z1379,Z1379⟩,⟨(R (R Z2319 u46 46) u61 61),Z6786,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3656,(R Z7692 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3996,Z7825,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z5041 u112 112) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1724 36),Z5562,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2649,(R Z6949 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z319 71),(R Z4416 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1014 84),Z5273,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1923,Z5712,Z1923,Z1923⟩,⟨(R u57 Z2941 57),Z7285,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4797 u124 124),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5367,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2131,(R Z5826 u124 124),Z2131,Z2131⟩,⟨Z3425,(R Z7542 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z638,(R Z4939 u96 96),Z638,Z638⟩,⟨Z1447,Z5460,Z1447,Z1447⟩,⟨Z2411,Z6811,Z2411,Z2411⟩,⟨Z3713,Z7732,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4071 u96 96),Z7852,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z887 u20 20),Z5200,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,(R Z5598 u96 96),Z1763,Z1763⟩,⟨(R u36 Z2669 36),(R Z6999 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4467 u96 96) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1054,(R Z5293 u112 112),Z1054,Z1054⟩,⟨(R (R Z1975 u110 110) u118 118),Z5743,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3022 57),Z7367,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R Z4827 u96 96),Z519,Z519⟩,⟨(R u121 Z1268 121),Z5385,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,(R Z5865 u127 127),Z2216,Z2216⟩,⟨Z3493,(R Z7595 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z707 7),(R Z4959 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5482,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6838,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3775,(R Z7749 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4262 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z910,(R Z5221 u127 127),Z910,Z910⟩,⟨Z1817,(R (R Z5616 u96 96) u127 127),Z1817,Z1817⟩,⟨Z2761,Z7200,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4670 u112 112) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,Z5318,Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R (R Z5773 u112 112) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7446 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z551,(R Z4867 u127 127),Z551,Z551⟩,⟨Z1341,Z5404,Z1341,Z1341⟩,⟨Z2238,(R Z6760 u44 44),Z2238,Z2238⟩,⟨Z3575,Z7630,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),(R Z4982 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,(R Z5511 u96 96),Z1590,Z1590⟩,⟨Z2556,Z6855,Z2556,Z2556⟩,⟨Z3830,Z7769,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z7800,(R u65 Z20 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z5023,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u65 Z1692 65),Z5547,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6876,Z2632,Z2632⟩⟩,⟨⟨Z290,Z4350,Z290,Z290⟩,⟨(R u84 Z1002 84),Z5258,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1900,(R Z5639 u96 96),Z1900,Z1900⟩,⟨(R u128 (R u120 Z2909 120) 128),(R Z7261 u44 44),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u74 Z472 74),(R Z4771 u96 96),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u71 Z1161 71),(R Z5343 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z5803,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R Z7491 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z597,Z4926,Z597,Z597⟩,⟨Z1387,(R Z5433 u96 96),Z1387,Z1387⟩,⟨Z2336,Z6792,Z2336,Z2336⟩,⟨Z3666,(R Z7701 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4022 u112 112),Z7830,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z5046 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1731,(R Z5568 u112 112),Z1731,Z1731⟩,⟨Z2656,Z6965,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),(R Z4429 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1018 84),(R Z5278 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1931,Z5717,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7293,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u74 Z490 74),Z4803,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u120 Z1212 120),(R Z5372 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z5837 u124 124) u127 127),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3437,(R Z7561 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z647,Z4944,Z647,Z647⟩,⟨Z1484,Z5467,Z1484,Z1484⟩,⟨Z2423,Z6815,Z2423,Z2423⟩,⟨Z3733,(R Z7736 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4104,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z5204,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1768 36),(R Z5602 u96 96),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u84 Z2696 84),(R Z7018 u44 44),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1064,Z5298,Z1064,Z1064⟩,⟨(R u7 Z1984 7),(R (R Z5752 u124 124) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z7392 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z526,(R (R Z4831 u96 96) u112 112),Z526,Z526⟩,⟨(R u121 Z1276 121),(R Z5390 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,Z6723,Z2221,Z2221⟩,⟨Z3505,Z7605,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4965 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5492 u112 112) u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2515 57),(R Z6842 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3782,(R Z7753 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4282,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z938 u20 20),Z5226,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1824 36),(R Z5620 u96 96),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7217 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z387,(R Z4702 u124 124),Z387,Z387⟩,⟨Z1114,Z5322,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5778 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z7451 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4875 u127 127),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R Z1362 u28 28),(R Z5410 u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2272,Z6764,Z2272,Z2272⟩,⟨Z3602,Z7641,Z3602,Z3602⟩⟩,⟨⟨Z754,(R Z4986 u96 96),Z754,Z754⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5515 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6859 u44 44),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3840,Z7773,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3915,Z7810,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z5029 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5552 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,(R Z6880 u44 44),Z2637,Z2637⟩⟩,⟨⟨Z294,(R Z4372 u96 96),Z294,Z294⟩,⟨(R u84 Z1006 84),Z5263,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1908,(R (R Z5645 u96 96) u124 124),Z1908,Z1908⟩,⟨(R u120 Z2914 120),Z7267,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u74 Z478 74),Z4785,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u71 Z1169 71),(R Z5347 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R (R Z5816 u124 124) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,(R Z7518 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z623,(R Z4930 u112 112),Z623,Z623⟩,⟨Z1391,(R Z5437 u96 96),Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),Z6799,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3672,(R Z7708 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u127 127),(R Z7837 u44 44),(R u1 Z45 1)⟩,⟨Z864,(R Z5052 u124 124),Z864,Z864⟩,⟨Z1755,Z5573,Z1755,Z1755⟩,⟨Z2660,(R Z6988 u44 44),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),(R Z4440 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1022 84),(R Z5284 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5725 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z7322 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z496,Z4816,Z496,Z496⟩,⟨(R u120 Z1224 120),Z5376,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u74 Z2177 74),(R (R Z5845 u112 112) u124 124),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3446,(R Z7584 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z654,Z4948,Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5472 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2449 u112 112),Z6827,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3739,(R Z7741 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4232,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R Z5209 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1802,(R (R Z5607 u96 96) u127 127),Z1802,Z1802⟩,⟨Z2731,Z7036,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z344 7),Z4602,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1073,(R Z5306 u127 127),Z1073,Z1073⟩,⟨(R u7 Z1992 7),Z5757,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z7409,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,(R (R Z4836 u96 96) u124 124),Z535,Z535⟩,⟨Z1282,(R Z5395 u124 124),Z1282,Z1282⟩,⟨Z2225,Z6748,Z2225,Z2225⟩,⟨Z3545,Z7613,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),Z4970,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,(R Z5497 u124 124),Z1554,Z1554⟩,⟨(R u121 Z2538 121),(R Z6846 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3801,(R (R Z7759 u28 28) u44 44),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z945 84),Z5231,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1831 36),(R (R Z5625 u96 96) u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2836,Z7239,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z404 1),Z4736,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5327 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2030,(R Z5785 u127 127),Z2030,Z2030⟩,⟨Z3333,Z7463,Z3333,Z3333⟩⟩,⟨⟨(R u74 Z576 74),(R Z4884 u112 112),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R Z1366 u28 28),(R (R Z5417 u124 124) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6773,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3613,(R Z7656 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z771,(R Z5005 u112 112),Z771,Z771⟩,⟨(R u30 Z1608 30),(R (R Z5520 u96 96) u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2596,Z6864,Z2596,Z2596⟩,⟨Z3860,(R Z7778 u44 44),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3866,Z7789,(R u1 Z13 1)⟩,⟨Z778,(R Z5014 u112 112),Z778,Z778⟩,⟨Z1659,Z5537,Z1659,Z1659⟩,⟨(R (R Z2611 u118 118) u122 122),Z6869,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z269,(R Z4308 u124 124),Z269,Z269⟩,⟨Z958,(R Z5239 u96 96),Z958,Z958⟩,⟨Z1879,(R (R Z5631 u96 96) u127 127),Z1879,Z1879⟩,⟨(R Z2850 u56 56),(R Z7250 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4742,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5334,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u56 56),Z5792,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3352,(R Z7470 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z586 74),(R Z4892 u124 124),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1373,Z5423,Z1373,Z1373⟩,⟨Z2310,(R Z6783 u28 28),Z2310,Z2310⟩,⟨Z3645,(R Z7688 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3974,Z7817,(R u65 Z29 65)⟩,⟨(R u1 Z827 1),(R Z5037 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,(R Z5559 u112 112),Z1712,Z1712⟩,⟨Z2645,(R Z6913 u44 44),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z310 7),(R Z4394 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1011 84),(R Z5270 u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1920,Z5708,Z1920,Z1920⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7274 u44 44),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u74 Z483 74),Z4793,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1177,Z5364,Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R (R Z5822 u112 112) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3390,(R Z7535 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z632,(R Z4936 u127 127),Z632,Z632⟩,⟨(R u84 Z1428 84),Z5455,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2404,Z6807,Z2404,Z2404⟩,⟨Z3708,(R Z7723 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4067,(R Z7849 u44 44),(R u74 (R u65 Z66 65) 74)⟩,⟨Z884,Z5197,Z884,Z884⟩,⟨(R Z1760 u100 100),(R Z5580 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,(R Z6995 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),(R Z4450 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1049,(R Z5290 u124 124),Z1049,Z1049⟩,⟨(R (R Z1971 u110 110) u118 118),Z5738,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),(R Z7355 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z515,Z4822,Z515,Z515⟩,⟨(R u57 Z1254 57),Z5382,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u44 44),(R Z5856 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3472,(R Z7592 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u74 Z689 74),Z4955,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5479 u124 124),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6834,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3760,(R Z7746 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4255,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z906 84),Z5216,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),(R Z5612 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2745 u61 61),Z7189,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4654 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R Z5314 u96 96),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z5768 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7443,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z544,Z4862,Z544,Z544⟩,⟨(R u74 Z1322 74),(R (R Z5401 u112 112) u124 124),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2235,Z6757,Z2235,Z2235⟩,⟨Z3560,(R Z7627 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u71 Z740 71),(R Z4978 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1571,(R Z5505 u127 127),Z1571,Z1571⟩,⟨(R u121 Z2548 121),(R Z6852 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,(R (R Z7765 u28 28) u44 44),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,Z7796,(R u1 Z17 1)⟩,⟨Z795,(R Z5019 u124 124),Z795,Z795⟩,⟨(R u1 Z1674 1),Z5543,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2620,Z6873,Z2620,Z2620⟩⟩,⟨⟨Z287,Z4329,Z287,Z287⟩,⟨(R u84 Z999 84),(R Z5243 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,(R (R (R Z5636 u96 96) u112 112) u124 124),Z1897,Z1897⟩,⟨(R u120 Z2857 120),(R Z7254 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u74 Z467 74),(R Z4749 u124 124),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u7 Z1148 7),(R Z5339 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z5800 u112 112) u124 124),Z2083,Z2083⟩,⟨Z3359,(R Z7483 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z590,Z4922,Z590,Z590⟩,⟨Z1381,(R Z5429 u124 124),Z1381,Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),Z6788,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3661,(R (R Z7693 u28 28) u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3998 u96 96),(R Z7827 u44 44),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z5042,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1726 36),(R Z5564 u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2651,(R Z6955 u44 44),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),(R Z4420 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1015 84),(R Z5275 u124 124),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7287 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z487 74),(R Z4798 u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5368,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2136,(R Z5827 u127 127),Z2136,Z2136⟩,⟨Z3427,Z7547,Z3427,Z3427⟩⟩,⟨⟨Z641,Z4941,Z641,Z641⟩,⟨(R u30 Z1449 30),Z5464,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2412,Z6812,Z2412,Z2412⟩,⟨Z3716,(R Z7733 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4072 u96 96),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z888 u20 20),(R Z5201 u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1764 u100 100),(R Z5599 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u36 Z2674 36),Z7001,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4468 u96 96) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1056,(R Z5294 u112 112),Z1056,Z1056⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5745 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3029 57),Z7377,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z522,(R Z4828 u96 96),Z522,Z522⟩,⟨(R u121 Z1270 121),Z5386,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R (R Z5868 u124 124) u127 127),Z2217,Z2217⟩,⟨Z3498,(R Z7596 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),Z4960,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5486 u124 124),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2507,(R Z6839 u28 28),Z2507,Z2507⟩,⟨Z3776,(R (R Z7750 u28 28) u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4263 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z915,(R Z5222 u96 96),Z915,Z915⟩,⟨(R u36 Z1819 36),(R Z5617 u96 96),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2764,(R Z7205 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4672 u112 112) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1103,Z5319,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5774,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7448 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4868,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1355,(R Z5406 u124 124),Z1355,Z1355⟩,⟨Z2239,Z6761,Z2239,Z2239⟩,⟨Z3579,Z7631,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z748 71),(R Z4983 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,(R Z5512 u96 96),Z1591,Z1591⟩,⟨Z2560,Z6856,Z2560,Z2560⟩,⟨Z3833,Z7770,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7801,(R u65 Z21 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5024,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1694 65),(R Z5549 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,Z6877,Z2633,Z2633⟩⟩,⟨⟨Z291,(R Z4368 u127 127),Z291,Z291⟩,⟨(R u84 Z1003 84),Z5260,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1902,(R (R Z5641 u96 96) u124 124),Z1902,Z1902⟩,⟨(R u120 Z2910 120),Z7262,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u74 Z473 74),Z4774,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u71 Z1163 71),(R Z5344 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),(R Z5806 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3376,(R Z7508 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨Z1388,(R Z5434 u96 96),Z1388,Z1388⟩,⟨Z2339,Z6793,Z2339,Z2339⟩,⟨Z3668,Z7703,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4026,Z7831,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z5047,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R (R Z5570 u112 112) u124 124),Z1743,Z1743⟩,⟨Z2657,Z6969,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),(R Z4430 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1019 84),Z5280,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1937,(R Z5718 u112 112),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z7294,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4811 u124 124),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5373,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R Z5838 u112 112),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3441,Z7566,Z3441,Z3441⟩⟩,⟨⟨Z650,(R Z4945 u112 112),Z650,Z650⟩,⟨Z1485,Z5468,Z1485,Z1485⟩,⟨Z2438,Z6816,Z2438,Z2438⟩,⟨Z3735,(R (R Z7737 u28 28) u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4202 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),(R Z5206 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1771 36),(R Z5603 u96 96),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7020,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4572,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1067,(R Z5301 u124 124),Z1067,Z1067⟩,⟨(R u7 Z1986 7),Z5753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z7393 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z529,(R Z4832 u96 96),Z529,Z529⟩,⟨(R u121 Z1277 121),Z5391,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z6725,Z2222,Z2222⟩,⟨Z3517,Z7607,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R Z4966 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5493 u112 112) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2518 57),(R Z6843 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,(R Z7754 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4286 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),Z5227,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1825 36),(R Z5621 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7219,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4730 u124 124) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),Z5323,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),Z5779,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3325,(R Z7452 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u74 Z573 74),(R Z4876 u112 112),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1363 u28 28),(R Z5411 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z6769 u28 28),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3608,(R (R Z7648 u28 28) u44 44),Z3608,Z3608⟩⟩,⟨⟨Z758,(R Z4987 u96 96),Z758,Z758⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5516 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6860,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3854,Z7774,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R Z7812 u44 44),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5030,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z5553,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6881,Z2640,Z2640⟩⟩,⟨⟨Z295,Z4387,Z295,Z295⟩,⟨(R u84 Z1007 84),(R Z5266 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1909,(R (R Z5646 u96 96) u127 127),Z1909,Z1909⟩,⟨(R u128 (R u120 Z2921 120) 128),(R Z7268 u44 44),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u74 Z479 74),(R Z4786 u96 96),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u71 Z1171 71),(R Z5348 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z5817 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z7520,Z3384,Z3384⟩⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨Z1392,(R Z5438 u96 96),Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),Z6801,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3675,Z7710,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R Z7838 u44 44),(R u65 Z62 65)⟩,⟨Z871,(R Z5053 u127 127),Z871,Z871⟩,⟨Z1756,(R Z5575 u124 124),Z1756,Z1756⟩,⟨Z2661,Z6990,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4441 u96 96) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1023,(R Z5285 u112 112),Z1023,Z1023⟩,⟨Z1951,Z5728,Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z7331,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z497,Z4817,Z497,Z497⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5377,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5846 u112 112) u127 127),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3447,(R Z7588 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u30 Z655 30),(R Z4950 u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5474 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6829 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3754,(R Z7742 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4234,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),Z5211,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1803,(R Z5608 u96 96),Z1803,Z1803⟩,⟨Z2735,Z7175,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),(R Z4614 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1074,(R Z5308 u124 124),Z1074,Z1074⟩,⟨(R u7 Z1993 7),(R Z5759 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R Z7413 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z538,(R (R Z4837 u96 96) u127 127),Z538,Z538⟩,⟨Z1288,(R Z5396 u127 127),Z1288,Z1288⟩,⟨Z2230,Z6749,Z2230,Z2230⟩,⟨Z3546,(R Z7614 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R Z4972 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,(R Z5498 u127 127),Z1557,Z1557⟩,⟨(R u121 Z2541 121),(R Z6847 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3803,(R Z7760 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4297,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z947 84),(R Z5233 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1834 36),(R Z5626 u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2838,(R Z7244 u44 44),Z2838,Z2838⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4737,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5329,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u36 Z2035 36),(R (R Z5788 u124 124) u127 127),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3337,(R Z7464 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z581,(R Z4885 u112 112),Z581,Z581⟩,⟨Z1368,(R Z5418 u96 96),Z1368,Z1368⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6774,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3619,Z7659,Z3619,Z3619⟩⟩,⟨⟨Z774,Z5007,Z774,Z774⟩,⟨(R u30 Z1609 30),Z5532,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2602,(R Z6865 u44 44),Z2602,Z2602⟩,⟨Z3861,Z7780,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36942 ok36942)
